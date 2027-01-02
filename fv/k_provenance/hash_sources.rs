//! Offline K-only facade. Keep the underlying hash and its consumers outside K concrete.
use std::{collections::BTreeMap, sync::OnceLock};

pub use vlean_hash::{
    from_u32s, role, tag, to_u32s, Digest, ADDRESS_FIELDS, F, INLINE, NAT_BASE_BITS, NAT_MAX_WORDS,
    ZERO,
};

struct Source {
    concrete: Digest,
    tagged: Digest,
}

fn sources() -> &'static BTreeMap<String, Source> {
    static SOURCES: OnceLock<BTreeMap<String, Source>> = OnceLock::new();
    SOURCES.get_or_init(|| {
        let path = std::env::var_os("VLEAN_K_PROVENANCE_TAGS").expect("audit tag file");
        std::fs::read_to_string(path)
            .expect("read audit tag file")
            .lines()
            .map(|line| {
                let (label, words) = line.split_once('\t').unwrap();
                let words: Vec<u32> = words
                    .split_whitespace()
                    .map(|n| n.parse().unwrap())
                    .collect();
                assert_eq!(words.len(), 16);
                let concrete = from_u32s(words[..8].try_into().unwrap());
                let tagged = from_u32s(words[8..].try_into().unwrap());
                (label.to_owned(), Source { concrete, tagged })
            })
            .collect()
    })
}

fn tag_digest(label: &str, concrete: Digest) -> Digest {
    let source = sources()
        .get(label)
        .unwrap_or_else(|| panic!("unclassified K setup source: {label}"));
    assert_eq!(concrete, source.concrete, "K setup source {label}");
    source.tagged
}

// The left state is always zero at the constant-fold boundary in Spec::hash_start.
// A padded header identifies the full input, even if its trailing scalar fields are zero.
pub fn fold_header(left: &Digest, right: &Digest) -> Digest {
    assert_eq!(*left, ZERO);
    let inputs = to_u32s(right);
    let labels: Vec<_> = sources()
        .keys()
        .filter_map(|label| {
            let (tag, fields) = label.strip_prefix("header ")?.split_once(" [")?;
            let fields = fields.strip_suffix(']').unwrap();
            let mut padded = [0; 8];
            padded[0] = tag.parse().unwrap();
            for (i, field) in fields.split(", ").filter(|s| !s.is_empty()).enumerate() {
                padded[1 + i] = field.parse().unwrap();
            }
            (inputs == padded).then_some(label)
        })
        .collect();
    assert_eq!(
        labels.len(),
        1,
        "unclassified or ambiguous folded header {inputs:?}"
    );
    tag_digest(labels[0], vlean_hash::compress(left, right))
}

fn header_result(tag: u32, fields: &[u64], digest: Digest) -> Digest {
    tag_digest(&format!("header {tag} {fields:?}"), digest)
}

pub fn hash_tagged(tag: u32, fields: &[u64], payload: &[Digest]) -> vlean_hash::Result<Digest> {
    assert!(payload.is_empty());
    vlean_hash::hash_tagged(tag, fields, payload).map(|d| header_result(tag, fields, d))
}

pub fn name_anon() -> Digest {
    header_result(tag::NAME_ANON, &[], vlean_hash::name_anon())
}

pub fn name_str(parent: &Digest, spelling: &str) -> vlean_hash::Result<Digest> {
    assert_eq!(*parent, name_anon());
    // Tag only the result used as a coefficient. The eagerReduce name is
    // consumed by reserved_address, which resolves it using the concrete API.
    let digest = vlean_hash::name_str(&vlean_hash::name_anon(), spelling)?;
    Ok(match spelling {
        "_nested" => tag_digest("name _nested", digest),
        "eagerReduce" => digest,
        _ => panic!("unclassified K name source: {spelling}"),
    })
}

pub fn export_empty() -> Digest {
    header_result(tag::EXPORT_EMPTY, &[], vlean_hash::export_empty())
}

pub fn axiom_set(addresses: &[Digest]) -> vlean_hash::Result<Digest> {
    assert!(addresses.is_empty());
    vlean_hash::axiom_set(addresses).map(|d| header_result(tag::AXSET, &[0], d))
}

fn address(spelling: &str, digest: Digest) -> Digest {
    tag_digest(&format!("reserved address {spelling}"), digest)
}

macro_rules! address_functions {
    ($($function:ident => $spelling:literal),+ $(,)?) => {
        $(pub fn $function() -> Digest {
            address($spelling, vlean_hash::$function())
        })+
    };
}

address_functions! {
    nat_address => "Nat",
    string_address => "String",
    char_address => "Char",
    char_of_nat_address => "Char.ofNat",
    list_nil_address => "List.nil",
    list_cons_address => "List.cons",
    string_of_list_address => "String.ofList",
    nat_ble_address => "Nat.ble",
    nat_beq_address => "Nat.beq",
    nat_sub_address => "Nat.sub",
    nat_mul_address => "Nat.mul",
    nat_div_address => "Nat.div",
    nat_mod_address => "Nat.mod",
    nat_gcd_address => "Nat.gcd",
    nat_land_address => "Nat.land",
    nat_lor_address => "Nat.lor",
    nat_xor_address => "Nat.xor",
    nat_pow_address => "Nat.pow",
    nat_shift_left_address => "Nat.shiftLeft",
    nat_shift_right_address => "Nat.shiftRight",
    nat_add_address => "Nat.add",
}

pub fn nat_constructor_address(successor: bool) -> Digest {
    address(
        if successor { "Nat.succ" } else { "Nat.zero" },
        vlean_hash::nat_constructor_address(successor),
    )
}

pub fn bool_constructor_address(value: bool) -> Digest {
    address(
        if value { "Bool.true" } else { "Bool.false" },
        vlean_hash::bool_constructor_address(value),
    )
}

pub mod reserved {
    use super::*;
    pub use native::{ReservedName, NAT_SUCC_CLASS};
    use vlean_hash::reserved as native;

    pub fn reserved_names() -> &'static [ReservedName] {
        static NAMES: OnceLock<Vec<ReservedName>> = OnceLock::new();
        NAMES.get_or_init(|| {
            native::reserved_names()
                .iter()
                .map(|entry| ReservedName {
                    spelling: entry.spelling,
                    name: tag_digest(&format!("reserved name {}", entry.spelling), entry.name),
                    address: address(entry.spelling, entry.address),
                })
                .collect()
        })
    }

    pub fn reserved_address(name: &Digest) -> Option<Digest> {
        // Use the full native name to identify the source, and the original API
        // to obtain the value. In K this is the eagerReduce guard.
        let entry = native::reserved_names()
            .iter()
            .find(|entry| entry.name == *name)?;
        native::reserved_address(name).map(|d| address(entry.spelling, d))
    }

    pub fn nat_primitive_addresses() -> [Digest; 15] {
        let spellings = [
            "Nat.add",
            "Nat.sub",
            "Nat.mul",
            "Nat.div",
            "Nat.mod",
            "Nat.gcd",
            "Nat.pow",
            "Nat.beq",
            "Nat.ble",
            "Nat.land",
            "Nat.lor",
            "Nat.xor",
            "Nat.shiftLeft",
            "Nat.shiftRight",
            "Nat.succ",
        ];
        let native = native::nat_primitive_addresses();
        std::array::from_fn(|i| address(spellings[i], native[i]))
    }

    pub fn binder_annotations() -> [(Digest, u64); 4] {
        let spellings = ["optParam", "autoParam", "outParam", "semiOutParam"];
        let native = native::binder_annotations();
        std::array::from_fn(|i| (address(spellings[i], native[i].0), native[i].1))
    }
}

pub mod quotient {
    use super::*;
    use vlean_hash::quotient::{Member, Package};

    pub fn package() -> &'static Package {
        static PACKAGE: OnceLock<Package> = OnceLock::new();
        PACKAGE.get_or_init(|| {
            let native = vlean_hash::quotient::package();
            Package {
                eq: address("Eq", native.eq),
                eq_ty: tag_digest("Eq type", native.eq_ty),
                members: std::array::from_fn(|i| {
                    let member = &native.members[i];
                    let tagged = |part, digest| tag_digest(&format!("quotient {i} {part}"), digest);
                    Member {
                        universes: member.universes,
                        ty: tagged("type", member.ty),
                        name: tagged("name", member.name),
                        hashes: vlean_hash::AddrInfo {
                            address: tagged("address", member.hashes.address),
                            info: tagged("info", member.hashes.info),
                        },
                    }
                }),
            }
        })
    }
}

pub fn core(address: &Digest, info: &Digest, axioms: &Digest) -> Digest {
    assert_eq!(*axioms, axiom_set(&[]).unwrap());
    let index = quotient::package()
        .members
        .iter()
        .position(|m| m.hashes.address == *address && m.hashes.info == *info)
        .expect("unclassified K quotient core");
    let member = &vlean_hash::quotient::package().members[index];
    let native = vlean_hash::core(
        &member.hashes.address,
        &member.hashes.info,
        &vlean_hash::axiom_set(&[]).unwrap(),
    );
    tag_digest(&format!("quotient {index} core"), native)
}
