//! Common certificate for the two checkers' address-isolation tests.
use std::io::Cursor;
use vlean_cert::Certificate;
use vlean_trace::{
    certificate::{emit_selected, Boundary},
    env,
};

pub fn arithmetic(source: &str, names: &[&str]) -> Certificate {
    let mut importer = vlean_import::Import::new();
    importer.read(Cursor::new(source)).unwrap();
    let (env, decls) = env::load(Cursor::new(source)).unwrap();
    let boundary = Boundary::from_export(&env, &decls, &mut importer).unwrap();
    emit_selected(
        env,
        decls,
        boundary,
        &names.iter().map(|n| n.to_string()).collect::<Vec<_>>(),
    )
    .unwrap()
}

pub fn division_with_modulus_pin() -> Certificate {
    // 3 / 2 and 3 % 2 both equal 1. The identical arithmetic witnesses and
    // actual Nat.div slot satisfy every premise except the pinned Nat.mod address.
    let mut cert = arithmetic(include_str!("NatArithmetic.ndjson"), &["pinDiv"]);
    vlean_refcheck::check(&cert).unwrap();
    let mut extra = cert
        .rules
        .iter()
        .find(|r| r.rule == "red-nat-div")
        .unwrap()
        .clone();
    extra.rule = "red-nat-mod".into();
    cert.rules.push(extra);
    cert
}
