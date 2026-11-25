//! The pinned primitive addresses of `vlean_hash` are the importer's addresses of the real `Init`
//! declarations. `tests/lean/LiteralAdmission.ndjson` is a Lean v4.36.0 export whose dependency
//! closure contains the literal types, String expansion constants and initial Nat primitives.
//! The remaining Nat operations and the quotient package use their own export fixtures.

use std::io::Cursor;

use vlean_hash as hash;

const LITERALS: &str = include_str!("../../../tests/lean/LiteralAdmission.ndjson");

fn address(importer: &vlean_import::Import, name: &str) -> hash::Digest {
    importer
        .decls
        .iter()
        .find(|d| importer.name_string(d.name) == name)
        .unwrap_or_else(|| panic!("{name} is not in the export"))
        .address
}

#[test]
fn pinned_primitive_addresses_match_the_init_export() {
    let mut importer = vlean_import::Import::new();
    importer.read(Cursor::new(LITERALS)).unwrap();
    assert_eq!(address(&importer, "Nat"), hash::nat_address());
    for (name, successor) in [("Nat.zero", false), ("Nat.succ", true)] {
        assert_eq!(
            address(&importer, name),
            hash::nat_constructor_address(successor)
        );
    }
    assert_eq!(address(&importer, "Nat.add"), hash::nat_add_address());
    assert_eq!(address(&importer, "Nat.ble"), hash::nat_ble_address());
    for (name, value) in [("Bool.true", true), ("Bool.false", false)] {
        assert_eq!(
            address(&importer, name),
            hash::bool_constructor_address(value)
        );
    }
    assert_eq!(address(&importer, "String"), hash::string_address());
    for (name, expected) in [
        ("Char", hash::char_address()),
        ("Char.ofNat", hash::char_of_nat_address()),
        ("List.nil", hash::list_nil_address()),
        ("List.cons", hash::list_cons_address()),
        ("String.ofList", hash::string_of_list_address()),
    ] {
        assert_eq!(address(&importer, name), expected, "{name}");
    }
}

#[test]
fn natural_arithmetic_addresses_match_the_init_export() {
    let mut importer = vlean_import::Import::new();
    importer
        .read(Cursor::new(include_str!(
            "../../../tests/lean/NatArithmetic.ndjson"
        )))
        .unwrap();
    assert_eq!(address(&importer, "Nat.beq"), hash::nat_beq_address());
    assert_eq!(address(&importer, "Nat.mul"), hash::nat_mul_address());
    assert_eq!(address(&importer, "Nat.div"), hash::nat_div_address());
    assert_eq!(address(&importer, "Nat.mod"), hash::nat_mod_address());
    assert_eq!(address(&importer, "Nat.gcd"), hash::nat_gcd_address());
    assert_eq!(address(&importer, "Nat.land"), hash::nat_land_address());
    assert_eq!(address(&importer, "Nat.lor"), hash::nat_lor_address());
    assert_eq!(address(&importer, "Nat.xor"), hash::nat_xor_address());
    assert_eq!(address(&importer, "Nat.pow"), hash::nat_pow_address());
    assert_eq!(
        address(&importer, "Nat.shiftLeft"),
        hash::nat_shift_left_address()
    );
    assert_eq!(
        address(&importer, "Nat.shiftRight"),
        hash::nat_shift_right_address()
    );
    assert_eq!(address(&importer, "Nat.sub"), hash::nat_sub_address());
}

#[test]
fn quotient_templates_match_the_pinned_export() {
    let mut importer = vlean_import::Import::new();
    importer
        .read(Cursor::new(include_str!(
            "../../../tests/lean/VectorAttach.ndjson"
        )))
        .unwrap();
    let package = hash::quotient::package();
    assert_eq!(address(&importer, "Eq"), package.eq);
    for (name, member) in ["Quot", "Quot.mk", "Quot.lift", "Quot.ind"]
        .into_iter()
        .zip(&package.members)
    {
        let d = importer
            .decls
            .iter()
            .find(|d| importer.name_string(d.name) == name)
            .unwrap();
        assert_eq!(d.address, member.hashes.address, "{name}");
        assert_eq!(d.info, member.hashes.info, "{name}");
        assert!(importer.axiom_sets[d.axioms as usize].is_empty());
    }
}

#[test]
fn reserved_names_match_the_init_exports() {
    let mut seen = std::collections::HashSet::new();
    for fixture in [
        LITERALS,
        include_str!("../../../tests/lean/NatArithmetic.ndjson"),
        include_str!("../../../tests/lean/VectorAttach.ndjson"),
        include_str!("../../../tests/lean/KernelNames.ndjson"),
    ] {
        let mut importer = vlean_import::Import::new();
        importer.read(Cursor::new(fixture)).unwrap();
        for decl in &importer.decls {
            let name = importer.name_string(decl.name);
            if let Some(entry) = hash::reserved::reserved_names()
                .iter()
                .find(|e| e.spelling == name)
            {
                assert_eq!(entry.address, decl.address, "{name}");
                seen.insert(name);
            }
        }
    }
    assert_eq!(seen.len(), hash::reserved::reserved_names().len());
}
