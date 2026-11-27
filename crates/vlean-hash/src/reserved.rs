use super::*;

pub struct ReservedName {
    pub spelling: &'static str,
    pub name: Digest,
    pub address: Digest,
}

pub fn binder_annotations() -> [(Digest, u64); 4] {
    [
        (
            from_u32s([
                0x3b89552f, 0x208be067, 0x5edae3c1, 0x5618972f, 0x452f7c97, 0x15e26eec, 0x5386fd57,
                0x46a24944,
            ]),
            2,
        ),
        (
            from_u32s([
                0x02f171fb, 0x0f0a9129, 0x4cd8c631, 0x008111cd, 0x0034158e, 0x52d00331, 0x60013efe,
                0x69330aa0,
            ]),
            2,
        ),
        (
            from_u32s([
                0x28b43575, 0x60b857f2, 0x14f91261, 0x3c845460, 0x2d0ade01, 0x45e183a0, 0x1376ad8e,
                0x31c3f08f,
            ]),
            1,
        ),
        (
            from_u32s([
                0x50a29911, 0x68c84a90, 0x3f6bc70e, 0x2a1b7a0f, 0x2b5d8055, 0x133d0e60, 0x31272089,
                0x3a62b9e3,
            ]),
            1,
        ),
    ]
}

pub fn reserved_names() -> &'static [ReservedName] {
    static NAMES: OnceLock<Vec<ReservedName>> = OnceLock::new();
    NAMES.get_or_init(|| {
        let annotations = binder_annotations();
        let package = quotient::package();
        [
            ("Nat", nat_address()),
            ("Nat.zero", nat_constructor_address(false)),
            ("Nat.succ", nat_constructor_address(true)),
            ("Bool.true", bool_constructor_address(true)),
            ("Bool.false", bool_constructor_address(false)),
            ("String", string_address()),
            ("String.ofList", string_of_list_address()),
            ("Char", char_address()),
            ("Char.ofNat", char_of_nat_address()),
            ("List.nil", list_nil_address()),
            ("List.cons", list_cons_address()),
            ("Eq", package.eq),
            (
                "eagerReduce",
                from_u32s([
                    0x63dfd1af, 0x0537c320, 0x0a1f7bd5, 0x67ce72fe, 0x075ca100, 0x1043172d,
                    0x577fba03, 0x6721af47,
                ]),
            ),
            ("Nat.add", nat_add_address()),
            ("Nat.ble", nat_ble_address()),
            ("Nat.beq", nat_beq_address()),
            ("Nat.sub", nat_sub_address()),
            ("Nat.mul", nat_mul_address()),
            ("Nat.div", nat_div_address()),
            ("Nat.mod", nat_mod_address()),
            ("Nat.gcd", nat_gcd_address()),
            ("Nat.pow", nat_pow_address()),
            ("Nat.land", nat_land_address()),
            ("Nat.lor", nat_lor_address()),
            ("Nat.xor", nat_xor_address()),
            ("Nat.shiftLeft", nat_shift_left_address()),
            ("Nat.shiftRight", nat_shift_right_address()),
            ("Quot", package.members[0].hashes.address),
            ("Quot.mk", package.members[1].hashes.address),
            ("Quot.lift", package.members[2].hashes.address),
            ("Quot.ind", package.members[3].hashes.address),
            ("optParam", annotations[0].0),
            ("autoParam", annotations[1].0),
            ("outParam", annotations[2].0),
            ("semiOutParam", annotations[3].0),
        ]
        .into_iter()
        .map(|(spelling, address)| {
            let name = spelling.split('.').fold(name_anon(), |parent, part| {
                name_str(&parent, part).expect("kernel name component")
            });
            ReservedName {
                spelling,
                name,
                address,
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
