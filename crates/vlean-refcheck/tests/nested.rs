//! Nested blocks are declined by the recorder (the circuit has no nested admission rule), and a
//! family can still use an imported nested type.
use std::io::Cursor;

use vlean_cert::{Certificate, SlotRole};
use vlean_refcheck::check;
use vlean_trace::{
    certificate::{emit_selected, Boundary, NESTED_DECLINED},
    env,
};

const NESTED: &str = include_str!("../../../tests/lean/NestedAdmission.ndjson");

fn emit_from(input: &str, names: &[&str]) -> Result<Certificate, String> {
    let mut source = vlean_import::Import::new();
    source.read(Cursor::new(input)).unwrap();
    let (env, ds) = env::load(Cursor::new(input)).unwrap();
    let boundary = Boundary::from_export(&env, &ds, &mut source).unwrap();
    let names: Vec<_> = names.iter().map(|s| s.to_string()).collect();
    emit_selected(env, ds, boundary, &names).map_err(|e| e.to_string())
}

#[test]
fn a_nested_block_is_declined() {
    for names in [
        &["Rose", "Rose.leaf", "Rose.node", "Rose.rec", "Rose.rec_1"][..],
        &["Rose.rec_1"],
        &["Rose", "Rose.isLeaf"],
    ] {
        let error = emit_from(NESTED, names).unwrap_err();
        assert!(error.contains(NESTED_DECLINED), "{names:?}: {error}");
    }
}

#[test]
fn a_family_can_use_an_imported_nested_type() {
    // The suffix encodes the single-field family RoseBox (α : Type u),
    // with constructor Rose α → RoseBox α, using the fixture's Rose.
    let input = [NESTED, include_str!("data/rose-box.ndjson")].concat();
    let cert = emit_from(&input, &["RoseBox", "RoseBox.mk", "RoseBox.rec"]).unwrap();
    let rose = cert
        .slots
        .rows
        .iter()
        .find(|r| {
            r.node.name
                == vlean_hash::to_u32s(
                    &vlean_hash::name_str(&vlean_hash::name_anon(), "Rose").unwrap(),
                )
        })
        .unwrap();
    assert_eq!(rose.node.role, SlotRole::Imported);
    assert_eq!(check(&cert).unwrap().exports.len(), 3);
}
