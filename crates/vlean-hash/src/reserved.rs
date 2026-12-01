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

/// Class of `Nat.succ` among the primitives the pinned kernel's `reduce_nat` evaluates.
pub const NAT_SUCC_CLASS: u32 = 15;

/// Addresses of the primitives the pinned kernel's `reduce_nat` evaluates, in class order
/// starting at 1: the fourteen binary functions, then `Nat.succ` (`NAT_SUCC_CLASS`).
pub fn nat_primitive_addresses() -> [Digest; 15] {
    [
        nat_add_address(),
        nat_sub_address(),
        nat_mul_address(),
        nat_div_address(),
        nat_mod_address(),
        nat_gcd_address(),
        nat_pow_address(),
        nat_beq_address(),
        nat_ble_address(),
        nat_land_address(),
        nat_lor_address(),
        nat_xor_address(),
        nat_shift_left_address(),
        nat_shift_right_address(),
        nat_constructor_address(true),
    ]
}

/// The primitive class of a constant address, or 0 for every other constant.
pub fn nat_primitive_class(address: &Digest) -> u32 {
    nat_primitive_addresses()
        .iter()
        .position(|pin| pin == address)
        .map_or(0, |i| i as u32 + 1)
}
