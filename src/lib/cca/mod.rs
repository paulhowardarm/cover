mod profile;
pub use profile::CcaCorimProfile;
use std::borrow::Cow;

use ccatoken::{
    store::{Cpak, ITrustAnchorStore, MemoTrustAnchorStore},
    token::{Evidence, PlatformClaims, RealmClaims},
    token::{PLATFORM_PROFILE, PLATFORM_PROFILE_2024, REALM_PROFILE, REALM_PROFILE_2024},
};
use corim_rs::{
    CryptoKeyTypeChoice, EnvironmentMap, MeasuredElementTypeChoice,
    core::{
        Bytes, Digest, HashAlgorithm, RawValueType, RawValueTypeChoice, TaggedBytes,
        TaggedUeidType, Text, UeidType, Uri,
    },
    corim::ProfileTypeChoice,
    triples::{
        ClassIdTypeChoice, ClassMapBuilder, EnvironmentMapBuilder, InstanceIdTypeChoice,
        MeasurementValuesMapBuilder,
    },
};
use ear::claim::TRUSTWORTHY_INSTANCE;

use crate::ect::{CmType, Ect, ElementEct, ElementMap};
use crate::policy::Policy;
use crate::result::Error;
use crate::scheme::Scheme;
use crate::{authority::jwk_to_crypto_key, custom_error};

pub const PSA_IMPL_ID_TAG: u64 = 600;
pub const PSA_REFVAL_ID_TAG: u64 = 601;
pub const CCA_CONFIG_TAG: u64 = 602;

// Due to how extension are implemented in corim-rs, extension fields are serialized using integers
// (since their string names are not available in CBOR); this means that the evidence claims need
// to use the same values in order for the to match.
pub const SWC_LABEL_LABEL: i64 = 1;
pub const SWC_VERSION_LABEL: i64 = 4;
pub const SWC_SIGNER_ID_LABEL: i64 = 5;
pub const RAW_INT_LABEL: i64 = -1;

pub const LC_UNKNOWN: i64 = 0;
pub const LC_ASSEMBLY_AND_TEST: i64 = 1;
pub const LC_CCA_ROT_PROVISIONING: i64 = 2;
pub const LC_SECURED: i64 = 3;
pub const LC_NON_CCA_PLATFORM_DEBUG: i64 = 4;
pub const LC_RECOVERABLE_CCA_PLATFORM_DEBUG: i64 = 5;
pub const LC_DECOMMISSIONED: i64 = 6;

/// Arm [Confidential Computing
/// Architecture](https://www.arm.com/architecture/security-features/arm-confidential-compute-architecture)
/// attestation scheme. Evidence is composed of plaform and realm components, each evaluated
/// according to its own policy.

#[derive(Debug, Default)]
pub struct CcaScheme;

impl CcaScheme {
    pub fn new() -> Self {
        CcaScheme {}
    }
}

impl Scheme for CcaScheme {
    fn name(&self) -> String {
        "cca".to_string()
    }

    fn evidence_mediatype(&self) -> String {
        "application/cmw+cbor".to_string()
    }

    fn get_supported_corim_profiles(&self) -> Vec<String> {
        CcaCorimProfile::all()
    }

    fn match_evidence(&self, evidence: &[u8]) -> bool {
        Evidence::decode(evidence).is_ok()
    }

    fn get_trust_anchor_id<'a>(&self, evidence: &[u8]) -> Result<EnvironmentMap<'a>, Error> {
        let evidence = Evidence::decode(evidence).map_err(Error::custom)?;
        EnvironmentMapBuilder::new()
            .class(
                ClassMapBuilder::default()
                    .class_id(ClassIdTypeChoice::Bytes(
                        evidence.platform_claims.impl_id().as_slice().into(),
                    ))
                    .build()
                    .unwrap(),
            )
            .instance(InstanceIdTypeChoice::Ueid(TaggedUeidType::from(
                UeidType::try_from(evidence.platform_claims.inst_id().as_slice())?,
            )))
            .build()
            .map_err(Error::custom)
    }

    fn validate_and_parse_evidence<'a>(
        &self,
        evidence: &[u8],
        trust_anchors: &[CryptoKeyTypeChoice<'a>],
    ) -> Result<Vec<Ect<'a>>, Error> {
        let [trust_anchor] = trust_anchors else {
            return Err(Error::custom(format!(
                "CCA supports exactly one trust anchor, found {}",
                trust_anchors.len()
            )));
        };

        let key: Cow<'_, str> = match trust_anchor {
            // As per draft-ydb-rats-cca-endorsements-04, CPAK public key uses the tagged-pkix-base64-key-type
            // variant of the $crypto-key-type-choice.
            // Key is a PEM-encoded SubjectPublicKeyInfo [RFC5280] using the encoding defined in Section 13 of [RFC7468].
            CryptoKeyTypeChoice::PkixBase64Key(pem_key) => {
                Cow::Owned(crate::util::pem_spki_to_jwk_string(pem_key.as_bytes())?)
            }
            _ => {
                return Err(Error::custom(format!(
                    "unsupported trust anchor type: {:?}; CCA requires PKIX base64",
                    trust_anchor
                )));
            }
        };

        let evidence = Evidence::decode(evidence).map_err(Error::custom)?;
        let ta_store = create_store(&evidence, key.as_ref())?;

        cca_to_ects(evidence, ta_store).map_err(Error::custom)
    }

    fn get_policies(&self) -> Vec<crate::policy::Policy> {
        vec![
            Policy {
                id: "platform".to_string(),
                path: "platform.rego".to_string(),
                text: include_str!("platform.rego").to_string(),
            },
            Policy {
                id: "realm".to_string(),
                path: "realm.rego".to_string(),
                text: include_str!("realm.rego").to_string(),
            },
        ]
    }

    fn apply_reference_value_transforms<'a>(
        &self,
        rv_condition: ElementEct<'a>,
    ) -> Result<ElementEct<'a>, Error> {
        use digest::DynDigest;
        use sha2::{Digest as Sha2Digest, Sha256, Sha384, Sha512};
        use sha3::{Sha3_224, Sha3_256, Sha3_384, Sha3_512};

        // Clone a mutable version in which to make changes
        let mut ect = rv_condition.clone();

        // Visit elements whose mkey is "cca.software-component", and transform the reference digests
        // into zero-extended digests.
        if let Some(element_list) = &mut ect.element_list {
            for element in element_list {
                if let Some(MeasuredElementTypeChoice::Tstr(mkey)) = &element.mkey
                    && mkey == "cca.software-component"
                    && let Some(digests) = &mut element.mval.digests
                {
                    for digest in digests {
                        let mut h: Box<dyn DynDigest> = match digest.alg {
                            HashAlgorithm::Sha256 => Box::new(Sha256::new()),
                            HashAlgorithm::Sha384 => Box::new(Sha384::new()),
                            HashAlgorithm::Sha512 => Box::new(Sha512::new()),
                            HashAlgorithm::Sha3_224 => Box::new(Sha3_224::new()),
                            HashAlgorithm::Sha3_256 => Box::new(Sha3_256::new()),
                            HashAlgorithm::Sha3_384 => Box::new(Sha3_384::new()),
                            HashAlgorithm::Sha3_512 => Box::new(Sha3_512::new()),
                            _ => {
                                return Err(custom_error!(
                                    "Reference value digest has unsupported algorithm {}",
                                    digest.alg
                                ));
                            }
                        };

                        // Perform a hash-extend from zero: write the zeroes, then write the original digest,
                        // before finally computing the new digest over that combination.
                        let width = digest.val.len();
                        h.update(vec![0; width].as_slice());
                        h.update(digest.val.as_slice());
                        let new_digest = h.finalize();
                        digest.val = new_digest.as_ref().into();

                        // Make sure we don't have an unexpected change of the digest width
                        if digest.val.len() != width {
                            return Err(custom_error!(
                                "Hash extension of reference value has unexpectedly altered the digest width from {} bytes to {}",
                                width,
                                digest.val.len()
                            ));
                        }
                    }
                }
            }
        }

        Ok(ect)
    }
}

// there is no way to simply use a key to verify the signature on the Evidence. We need to
// create a store containing the key tying it to the evidence via its implementation and
// instance IDs.
fn create_store(evidence: &Evidence, key: &str) -> Result<MemoTrustAnchorStore, Error> {
    let raw_key: Box<serde_json::value::RawValue> =
        serde_json::from_str(key).map_err(Error::custom)?;

    let store_contents = vec![Cpak {
        raw_pkey: raw_key,
        pkey: None,
        impl_id: *evidence.platform_claims.impl_id(),
        inst_id: *evidence.platform_claims.inst_id(),
    }];

    let json = serde_json::to_string(&store_contents).map_err(Error::custom)?;

    let mut store = MemoTrustAnchorStore::new();

    store.load_json(json.as_str()).map_err(Error::custom)?;

    Ok(store)
}

fn cca_to_ects<'a, S: ITrustAnchorStore>(
    mut evidence: Evidence,
    ta_store: S,
) -> Result<Vec<Ect<'a>>, Error> {
    evidence.verify(&ta_store).map_err(Error::custom)?;
    let (plat_tv, realm_tv) = evidence.get_trust_vectors();
    if plat_tv.instance_identity != TRUSTWORTHY_INSTANCE
        || realm_tv.instance_identity != TRUSTWORTHY_INSTANCE
    {
        return Err(Error::SignatureValidation);
    }

    let inst_id = evidence.platform_claims.inst_id();
    let authority = match ta_store.lookup(inst_id) {
        None => Err(Error::custom("could not find CPAK")),
        Some(cpak) => match cpak.pkey {
            Some(key) => jwk_to_crypto_key(key),
            None => Err(Error::custom("no JWK inside CPAK")),
        },
    }?;

    Ok(vec![
        platform_to_ect(&evidence.platform_claims, &authority)?,
        realm_to_ect(&evidence.realm_claims)?,
    ])
}

fn platform_to_ect<'a>(
    plat: &PlatformClaims,
    cpak_pub: &CryptoKeyTypeChoice<'a>,
) -> Result<Ect<'a>, Error> {
    if !(plat.profile() == PLATFORM_PROFILE || plat.profile() == PLATFORM_PROFILE_2024) {
        return Err(Error::custom(format!(
            "unsupported EAT platform profile {}",
            plat.profile()
        )));
    }

    let mut ect = ElementEct::new()
        .cmtype(CmType::Evidence)
        .environment(
            EnvironmentMapBuilder::default()
                .class(
                    ClassMapBuilder::default()
                        .class_id(ClassIdTypeChoice::Bytes(plat.impl_id().as_slice().into()))
                        .build()
                        .unwrap(),
                )
                // Adding instance id as per transformation function given in
                // "A-Corim-profile-for-cca-endorsements" rev-04 draft section 3.1.5.1
                // https://www.ietf.org/archive/id/draft-ydb-rats-cca-endorsements-04.html#figure-15
                .instance(InstanceIdTypeChoice::Ueid(TaggedUeidType::from(
                    UeidType::try_from(plat.inst_id().as_slice())?,
                )))
                .build()
                .unwrap(),
        )
        .profile(ProfileTypeChoice::Uri(Uri::from(Text::from(
            plat.profile().to_string(),
        ))));

    ect.add_authority(cpak_pub.clone());

    let plat_hash_alg = HashAlgorithm::try_from(plat.hash_alg().as_str()).map_err(Error::custom)?;

    let cfg_element = ElementMap {
        mkey: Some("cca.platform-config".into()),
        mval: MeasurementValuesMapBuilder::new()
            .raw(RawValueType {
                raw_value: RawValueTypeChoice::TaggedBytes(TaggedBytes::from(Bytes::from(
                    plat.config().clone(),
                ))),
                raw_value_mask: None,
            })
            .build()
            .map_err(Error::custom)?,
    };

    ect.add_element(cfg_element);

    // Transformation of platform lifecycle claim is not provided in draft-ydp-rats-cca-endorsements-04
    // However, a lifecyle element-map is created so that it can be checked during the policy evaluation.
    let lifecycle_elt = ElementMap {
        mkey: Some(corim_rs::triples::MeasuredElementTypeChoice::Tstr(
            "lifecycle".into(),
        )),
        mval: MeasurementValuesMapBuilder::new()
            .add_extension(
                RAW_INT_LABEL.into(),
                corim_rs::ExtensionValue::Int(
                    match plat.lifecycle() {
                        0x0000..=0x00ff => Ok(LC_UNKNOWN),
                        0x1000..=0x10ff => Ok(LC_ASSEMBLY_AND_TEST),
                        0x2000..=0x20ff => Ok(LC_CCA_ROT_PROVISIONING),
                        0x3000..=0x30ff => Ok(LC_SECURED),
                        0x4000..=0x40ff => Ok(LC_NON_CCA_PLATFORM_DEBUG),
                        0x5000..=0x50ff => Ok(LC_RECOVERABLE_CCA_PLATFORM_DEBUG),
                        0x6000..=0x60ff => Ok(LC_DECOMMISSIONED),
                        lc => Err(Error::custom(format!("invalid lifecycle value: {}", lc))),
                    }?
                    .into(),
                ),
            )
            .build()
            .map_err(Error::custom)?,
    };

    ect.add_element(lifecycle_elt);

    for sw_comp in plat.sw_components().iter() {
        let mut mval_builder = MeasurementValuesMapBuilder::new()
            .cryptokeys(vec![CryptoKeyTypeChoice::Bytes(
                sw_comp.signer_id.clone().as_slice().into(),
            )])
            .digest(vec![Digest {
                alg: match &sw_comp.hash_alg {
                    Some(cca_alg) => {
                        HashAlgorithm::try_from(cca_alg.as_str()).map_err(Error::custom)
                    }
                    None => Ok(plat_hash_alg.clone()),
                }?,
                val: sw_comp.mval.clone().into(),
            }]);

        if let Some(mtyp) = &sw_comp.mtyp {
            mval_builder = mval_builder.name(mtyp.clone().into())
        }

        if let Some(version) = &sw_comp.version {
            mval_builder = mval_builder.version(corim_rs::VersionMap {
                version: version.clone().into(),
                version_scheme: None,
            })
        }

        let element = ElementMap {
            mkey: Some("cca.software-component".into()),
            mval: mval_builder.build().map_err(Error::custom)?,
        };

        ect.add_element(element);
    }

    if let Some(plat_tbb_rotpk_list) = plat.tbb_rotpk() {
        for rotpk_item in plat_tbb_rotpk_list {
            let mkey = Some(
                Cow::<str>::Owned(format!(
                    "cca.rotpk.{}.{}",
                    rotpk_item.name, rotpk_item.index
                ))
                .into(),
            );
            let element = ElementMap {
                mkey,
                mval: MeasurementValuesMapBuilder::new()
                    .raw(RawValueType {
                        raw_value: RawValueTypeChoice::TaggedBytes(TaggedBytes::from(Bytes::from(
                            rotpk_item.hash.clone(),
                        ))),
                        raw_value_mask: None,
                    })
                    .build()
                    .map_err(Error::custom)?,
            };

            ect.add_element(element);
        }
    }

    if let Some(plat_manufacture_config) = plat.manufacturing_config() {
        let element = ElementMap {
            mkey: Some("cca.platform-manufacturing-config".into()),
            mval: MeasurementValuesMapBuilder::new()
                .raw(RawValueType {
                    raw_value: RawValueTypeChoice::TaggedBytes(TaggedBytes::from(Bytes::from(
                        plat_manufacture_config.clone(),
                    ))),
                    raw_value_mask: None,
                })
                .build()
                .map_err(Error::custom)?,
        };
        ect.add_element(element);
    }

    Ok(Ect::from(ect))
}

fn realm_to_ect<'a>(realm: &RealmClaims) -> Result<Ect<'a>, Error> {
    if !(realm.profile() == REALM_PROFILE || realm.profile() == REALM_PROFILE_2024) {
        return Err(Error::custom(format!(
            "unsupported EAT realm profile {}",
            realm.profile()
        )));
    }

    let mut ect = ElementEct::new()
        .cmtype(CmType::Evidence)
        .environment(
            EnvironmentMapBuilder::default()
                .class(
                    ClassMapBuilder::default()
                        .class_id(ClassIdTypeChoice::Bytes(TaggedBytes::from(Bytes::from(
                            realm.rim().clone(),
                        ))))
                        .build()
                        .unwrap(),
                )
                .build()
                .unwrap(),
        )
        .profile(ProfileTypeChoice::Uri(Uri::from(Text::from(
            realm.profile().to_string(),
        ))));

    let hash_alg = HashAlgorithm::try_from(realm.hash_alg().as_str()).map_err(Error::custom)?;

    let authority: CryptoKeyTypeChoice =
        ciborium::from_reader(realm.get_realm_key().map_err(Error::custom)?.as_slice())
            .map_err(Error::custom)?;
    ect.add_authority(authority);

    ect.add_element(ElementMap {
        mkey: Some("cca.rim".into()),
        mval: MeasurementValuesMapBuilder::new()
            .digest(vec![Digest {
                alg: hash_alg.clone(),
                val: realm.rim().clone().into(),
            }])
            .build()
            .map_err(Error::custom)?,
    });

    for (i, rem) in realm.rem().iter().enumerate() {
        ect.add_element(ElementMap {
            mkey: Some(Cow::<str>::Owned(format!("cca.rem{i}")).into()),
            mval: MeasurementValuesMapBuilder::new()
                .digest(vec![Digest {
                    alg: hash_alg.clone(),
                    val: rem.clone().into(),
                }])
                .build()
                .map_err(Error::custom)?,
        });
    }

    ect.add_element(ElementMap {
        mkey: Some("cca.rpv".into()),
        mval: MeasurementValuesMapBuilder::new()
            .raw(RawValueType {
                raw_value: RawValueTypeChoice::TaggedBytes(TaggedBytes::from(Bytes::from(
                    realm.perso(),
                ))),
                raw_value_mask: None,
            })
            .build()
            .map_err(Error::custom)?,
    });

    Ok(Ect::from(ect))
}

#[cfg(test)]
mod test {
    use corim_rs::PkixBase64KeyType;
    use test_case::test_case;

    use super::*;

    // Helper function to wrap a single Digest up as an ElementEct for a reference value.
    // This function is used in testing the zero-extension of reference value digests.
    fn software_component_reference(digest: Digest) -> ElementEct<'static> {
        let mut ect = ElementEct::new().cmtype(CmType::ReferenceValues);
        ect.add_element(ElementMap {
            mkey: Some("cca.software-component".into()),
            mval: MeasurementValuesMapBuilder::new()
                .digest(vec![digest])
                .build()
                .unwrap(),
        });
        ect
    }

    // Expected values were computed independently with Python's hashlib over
    // a digest-width zero prefix followed by the sample bytes 0, 1, ..., width - 1.
    #[test_case(HashAlgorithm::Sha256, 32, "uyJ1xJ8orVLK5tVeNKl0pYx6O6Jvl26Oy756U2kY3HM"; "sha256")]
    #[test_case(HashAlgorithm::Sha384, 48, "_oP3QtHKtccJoMQkcpgx-_-bW7l0imGPC26gT-H95NVG9AQOf8lYey5rra2myUGw"; "sha384")]
    #[test_case(HashAlgorithm::Sha512, 64, "MxfMPDxo6t9gglygSppNI4xzzSrXVdKsR5NS7m5WEnpfyMZdzFBzJGrIKxvgeXxL3MGmwGGVVY0ZVXOfpgfbAw"; "sha512")]
    #[test_case(HashAlgorithm::Sha3_224, 28, "QqmKukFlTRrrCXYq6SbU3krMoqit-EttL7HhHQ"; "sha3_224")]
    #[test_case(HashAlgorithm::Sha3_256, 32, "-Gfl3wiy1DzB49aj3rRUVF5XRpi5od1B6lYwiiHbpgE"; "sha3_256")]
    #[test_case(HashAlgorithm::Sha3_384, 48, "Jvr7ZiLDOuhmIS634FnwxRymqSw7WZhhIM2ObG0_R157Udhfi8S29zEGRUHbFdC-"; "sha3_384")]
    #[test_case(HashAlgorithm::Sha3_512, 64, "FlZrMZBHRX0TQD7KpXx2Tlz43a56lpsMLdHOSN_SM38sSWJqAdBL9NaMoaigqj9NFEy1fPdpfnX47-kG2r9gOw"; "sha3_512")]
    fn extends_reference_digest(alg: HashAlgorithm, width: u8, expected: &str) {
        let ect = software_component_reference(Digest {
            alg: alg.clone(),
            val: (0..width).collect::<Vec<_>>().into(),
        });
        let transformed = CcaScheme::new()
            .apply_reference_value_transforms(ect)
            .unwrap();
        let elements = transformed.element_list.unwrap();
        let [component] = elements.as_slice() else {
            panic!("expected one software component");
        };
        let expected_digest = Digest {
            alg,
            val: Bytes::try_from(expected).unwrap(),
        };
        assert_eq!(component.mval.digests, Some(vec![expected_digest]));
    }

    #[test]
    fn rejects_unsupported_reference_digest() {
        let alg = HashAlgorithm::Sha256_128;
        let ect = software_component_reference(Digest {
            alg: alg.clone(),
            val: (0..16).collect::<Vec<u8>>().into(),
        });
        let error = CcaScheme::new()
            .apply_reference_value_transforms(ect)
            .unwrap_err();
        assert_eq!(
            error.to_string(),
            format!("Reference value digest has unsupported algorithm {alg}")
        );
    }

    #[test]
    fn evidence_to_ect() {
        let token = include_bytes!("../../../test/cca/cca-token-04.cbor");
        let pem_key = include_str!("../../../test/cca/keys/iak-ec256.pub.pem");

        let scheme = CcaScheme::new();

        let key =
            CryptoKeyTypeChoice::PkixBase64Key(PkixBase64KeyType::from(Cow::Borrowed(pem_key)));

        let ects = scheme
            .validate_and_parse_evidence(token.as_slice(), std::slice::from_ref(&key))
            .unwrap();
        assert_eq!(ects.len(), 2);
    }
}
