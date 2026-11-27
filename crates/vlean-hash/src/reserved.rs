use super::*;

pub struct ReservedName {
    pub spelling: &'static str,
    pub name: Digest,
    pub address: Digest,
}

use crate::reserved_pins::ADDRESSES;

pub(crate) fn pinned_address(spelling: &str) -> Digest {
    let (_, words) = ADDRESSES
        .iter()
        .find(|&&(name, _)| name == spelling)
        .expect("known reserved spelling");
    from_u32s(*words)
}

pub fn binder_annotations() -> [(Digest, u64); 4] {
    [
        ("optParam", 2),
        ("autoParam", 2),
        ("outParam", 1),
        ("semiOutParam", 1),
    ]
    .map(|(name, arity)| (pinned_address(name), arity))
}

pub fn reserved_names() -> &'static [ReservedName] {
    static NAMES: OnceLock<Vec<ReservedName>> = OnceLock::new();
    NAMES.get_or_init(|| {
        ADDRESSES
            .iter()
            .map(|&(spelling, words)| {
                let name = spelling.split('.').fold(name_anon(), |parent, part| {
                    name_str(&parent, part).expect("kernel name component")
                });
                ReservedName {
                    spelling,
                    name,
                    address: from_u32s(words),
                }
            })
            .collect()
    })
}

pub fn reserved_address(name: &Digest) -> Option<Digest> {
    reserved_names()
        .iter()
        .find(|entry| entry.name == *name)
        .map(|entry| entry.address)
}
