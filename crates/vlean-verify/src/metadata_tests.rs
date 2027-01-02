use super::Export;
use serde_json::{json, Value};
use std::io::Cursor;

const HEADER: &str = r#"{"meta":{"format":{"version":"3.1.0"},"lean":{"version":"4.36.0","githash":"611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"}}}"#;
const SOURCE: &str = include_str!("../../../tests/lean/MetadataPositions.ndjson");

// Decorate one occurrence, leaving other uses of a shared export expression alone.
fn decorate(name: &str, path: &str, domain: bool) -> String {
    let mut rows = Vec::new();
    let mut names = std::collections::HashMap::new();
    let mut terms = std::collections::HashMap::new();
    let mut changes = 0;
    for line in SOURCE.lines() {
        let mut row: Value = serde_json::from_str(line).unwrap();
        if let Some(id) = row["in"].as_u64() {
            names.insert(id, row["str"]["str"].as_str().unwrap_or("").to_owned());
        }
        if let Some(id) = row["ie"].as_u64() {
            terms.insert(id, row.clone());
        }
        let owner = row
            .pointer("/inductive/types/0/name")
            .or_else(|| row.pointer("/opaque/name"))
            .or_else(|| row.pointer("/quot/name"));
        if owner
            .and_then(Value::as_u64)
            .and_then(|id| names.get(&id))
            .is_some_and(|n| n == name)
        {
            let target = row.pointer_mut(path).unwrap();
            let inner = target.as_u64().unwrap();
            let mut parent = terms[&inner].clone();
            let expr = if domain {
                parent["forallE"]["type"].as_u64().unwrap()
            } else {
                inner
            };
            rows.push(json!({"ie":1000,"mdata":{"expr":expr,"data":{}}}));
            if domain {
                parent["ie"] = json!(1001);
                parent["forallE"]["type"] = json!(1000);
                rows.push(parent);
            }
            *target = json!(if domain { 1001 } else { 1000 });
            changes += 1;
        }
        rows.push(row);
    }
    assert_eq!(changes, 1);
    rows.into_iter()
        .map(|r| r.to_string())
        .collect::<Vec<_>>()
        .join("\n")
}

fn refused_by_readers(source: &str, reason: &str) {
    let reader = || Cursor::new(source);
    for error in [
        vlean_import::Import::new()
            .read(reader())
            .unwrap_err()
            .to_string(),
        vlean_trace::env::load(reader()).err().unwrap(),
        Export::read(reader()).err().unwrap().to_string(),
    ] {
        assert!(error.contains(reason), "{error}");
    }
}

#[test]
fn readers_check_the_let_flag_and_universe_names_before_erasure() {
    let plain = include_str!("../../../tests/lean/PhaseA.ndjson");
    let nondep = plain.replacen(r#""nondep":false"#, r#""nondep":true"#, 1);
    assert_ne!(plain, nondep);
    refused_by_readers(&nondep, "nondep");
    let mut rows: Vec<Value> = plain
        .lines()
        .map(|l| serde_json::from_str(l).unwrap())
        .collect();
    let poly = rows
        .iter_mut()
        .find(|r| r.pointer("/def/levelParams/0").is_some())
        .unwrap();
    let param = poly["def"]["levelParams"][0].clone();
    poly["def"]["levelParams"]
        .as_array_mut()
        .unwrap()
        .push(param);
    let duplicate = rows
        .into_iter()
        .map(|r| r.to_string())
        .collect::<Vec<_>>()
        .join("\n");
    refused_by_readers(&duplicate, "duplicate universe parameter");
}

#[test]
fn readers_refuse_metadata_in_kernel_inspected_types() {
    for (name, path, domain) in [
        ("MetadataUnit", "/inductive/ctors/0/type", false),
        ("MetadataField", "/inductive/ctors/0/type", true),
        ("Eq", "/inductive/types/0/type", true),
        ("Eq", "/inductive/ctors/0/type", true),
        ("Quot", "/quot/type", false),
    ] {
        let source = decorate(name, path, domain);
        refused_by_readers(&source, "mdata");
    }
}

#[test]
fn metadata_on_an_opaque_value_preserves_its_interface() {
    let wrapped = decorate("metadataValue", "/opaque/value", false);
    let interface = |source: &str| {
        let mut import = vlean_import::Import::new();
        import.read(Cursor::new(source)).unwrap();
        let (mut env, decls) = vlean_trace::env::load(Cursor::new(source)).unwrap();
        let report = vlean_trace::check_all(&mut env, decls, Default::default());
        assert!(report.failed.is_empty(), "{:?}", report.failed);
        let decl = import
            .decls
            .clone()
            .into_iter()
            .find(|d| import.name_string(d.name) == "metadataValue")
            .unwrap();
        let native = Export::read(Cursor::new(source))
            .unwrap()
            .interpreted(import.name_digest(decl.name))
            .unwrap();
        assert_eq!((native.address, native.info), (decl.address, decl.info));
        (native.address, native.info)
    };
    assert_eq!(interface(SOURCE), interface(&wrapped));
}

#[test]
fn readers_require_defined_expression_children_and_name_prefixes() {
    for (rows, reason) in [
        (
            r#"{"ie":0,"sort":0}
{"ie":0,"sort":0}"#,
            "duplicate expression index",
        ),
        (
            r#"{"ie":2,"mdata":{"expr":1,"data":{}}}"#,
            "expression order",
        ),
        (r#"{"in":2,"str":{"pre":1,"str":"u"}}"#, "unknown name"),
        (
            r#"{"in":3,"str":{"pre":0,"str":"a"}}
{"in":4,"str":{"pre":1,"str":"u"}}"#,
            "unknown name",
        ),
    ] {
        refused_by_readers(&format!("{HEADER}\n{rows}"), reason);
    }
}

#[test]
fn readers_erase_metadata_at_the_root_of_a_theorem_proof() {
    let plain = include_str!("../../../tests/lean/PhaseA.ndjson");
    let mut rows = Vec::new();
    let mut id = 0;
    for line in plain.lines() {
        let mut r: Value = serde_json::from_str(line).unwrap();
        if let Some(thm) = r.get_mut("thm") {
            id += 1;
            let wrapper = 1000 + id;
            rows.push(json!({"ie":wrapper,"mdata":{"expr":thm["value"],"data":{}}}));
            thm["value"] = json!(wrapper);
        }
        rows.push(r);
    }
    assert!(id > 0);
    let wrapped = rows
        .into_iter()
        .map(|r| r.to_string())
        .collect::<Vec<_>>()
        .join("\n");
    let read = |text: &str| {
        let mut import = vlean_import::Import::new();
        import.read(Cursor::new(text)).unwrap();
        let export = Export::read(Cursor::new(text)).unwrap();
        let (mut env, decls) = vlean_trace::env::load(Cursor::new(text)).unwrap();
        assert!(vlean_trace::check_all(&mut env, decls, Default::default())
            .failed
            .is_empty());
        import
            .decls
            .clone()
            .into_iter()
            .map(|d| {
                let ai = export.interpreted(import.name_digest(d.name)).unwrap();
                assert_eq!((ai.address, ai.info), (d.address, d.info));
                (ai.address, ai.info)
            })
            .collect::<Vec<_>>()
    };
    assert_eq!(read(plain), read(&wrapped));
}

fn accepted_by_readers(source: &str) {
    vlean_import::Import::new()
        .read(Cursor::new(source))
        .unwrap();
    vlean_trace::env::load(Cursor::new(source)).unwrap();
    Export::read(Cursor::new(source)).unwrap();
}

#[test]
fn all_readers_require_the_pinned_lean_toolchain() {
    accepted_by_readers(HEADER);
    for other in [
        HEADER.replace("4.36.0", "4.36.1"),
        HEADER.replace("4.36.0", "4.36.0-rc1"),
        HEADER.replace("611c117b", "00000000"),
        r#"{"meta":{"format":{"version":"3.1.0"}}}"#.to_owned(),
    ] {
        refused_by_readers(&other, "unsupported Lean toolchain");
    }
}

#[test]
fn readers_require_one_record_and_strict_table_predecessors() {
    let control = r#"{"meta":{"format":{"version":"3.1.0"},"lean":{"version":"4.36.0","githash":"611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"}}}
{"in":4,"str":{"pre":0,"str":"A"}}
{"il":4,"succ":0}
{"ie":4,"sort":4}
{"axiom":{"name":4,"levelParams":[],"type":4,"isUnsafe":false}}"#;
    accepted_by_readers(control);
    refused_by_readers("", "missing export header");
    for (extra, reason) in [
        (
            r#"{"in":4,"str":{"pre":0,"str":"B"}}"#,
            "duplicate name index",
        ),
        (r#"{"in":3,"str":{"pre":4,"str":"B"}}"#, "name prefix order"),
        (r#"{"ie":5,"natVal":"1a"}"#, "invalid Nat literal"),
        (
            r#"{"ie":5,"bvar":4294967296}"#,
            "expression index exceeds hash field",
        ),
        (r#"{"il":4,"succ":0}"#, "duplicate level index"),
        (r#"{"il":5,"succ":5}"#, "level order"),
        (r#"{"il":3,"max":[0,4]}"#, "level order"),
        (r#"{"il":6,"imax":[0,5]}"#, "level order"),
        (r#"{"ie":4,"sort":0}"#, "duplicate expression index"),
        (r#"{"ie":3,"app":{"fn":4,"arg":4}}"#, "expression order"),
    ] {
        refused_by_readers(&format!("{control}\n{extra}"), reason);
    }
}

#[test]
fn readers_check_constructor_membership_field_counts_and_recursor_names() {
    let rows: Vec<Value> = SOURCE
        .lines()
        .map(|s| serde_json::from_str(s).unwrap())
        .collect();
    accepted_by_readers(SOURCE);
    let index = rows
        .iter()
        .position(|r| r.pointer("/inductive/ctors/1").is_some())
        .unwrap();
    let block = &rows[index]["inductive"];
    let listed = &block["types"][0]["ctors"];
    let mut reversed = listed.as_array().unwrap().clone();
    reversed.reverse();
    for (path, value, reason) in [
        ("/ctors/0/induct", json!(0), "constructor owner or index"),
        ("/ctors/0/cidx", json!(1), "constructor owner or index"),
        (
            "/types/0/ctors",
            json!(reversed),
            "constructor owner or index",
        ),
        (
            "/types/0/ctors",
            json!([listed[0], listed[0]]),
            "duplicate constructor membership",
        ),
        (
            "/types/0/ctors",
            json!([listed[0]]),
            "constructor owner or index",
        ),
        (
            "/ctors",
            json!([block["ctors"][0]]),
            "missing constructor record",
        ),
        (
            "/ctors/0/numFields",
            json!(99),
            "constructor rule field count",
        ),
        ("/recs/0/name", json!(0), "unexpected recursor name"),
    ] {
        let mut changed = rows.clone();
        *changed[index]["inductive"].pointer_mut(path).unwrap() = value;
        let source = changed
            .iter()
            .map(Value::to_string)
            .collect::<Vec<_>>()
            .join("\n");
        refused_by_readers(&source, reason);
    }
}

#[test]
fn readers_reject_two_complete_declarations_on_one_row() {
    accepted_by_readers(SOURCE);
    let mut rows: Vec<Value> = SOURCE
        .lines()
        .map(|s| serde_json::from_str(s).unwrap())
        .collect();
    let extra = rows.iter().find_map(|row| row.get("quot")).unwrap().clone();
    let block = rows
        .iter_mut()
        .find(|row| row.get("inductive").is_some())
        .unwrap();
    block["quot"] = extra;
    let source = rows
        .iter()
        .map(Value::to_string)
        .collect::<Vec<_>>()
        .join("\n");
    refused_by_readers(&source, "ambiguous export record");
}

#[test]
fn readers_require_interned_names_and_well_formed_reducibility_hints() {
    let prefix = format!("{HEADER}\n{}", r#"{"in":1,"str":{"pre":0,"str":"f"}}"#);
    refused_by_readers(
        &format!("{prefix}\n{}", r#"{"in":2,"str":{"pre":0,"str":"f"}}"#),
        "duplicate structural name",
    );
    let mut def = json!({"def":{"name":1,"levelParams":[],"type":0,"value":0,"safety":"safe","hints":"opaque"}});
    for hint in [
        json!("other"),
        json!(7),
        json!({"regular":-1}),
        json!({"regular":4294967297_u64}),
        json!({"regular":1,"extra":0}),
    ] {
        def["def"]["hints"] = hint;
        refused_by_readers(
            &format!("{prefix}\n{}\n{def}", r#"{"ie":0,"sort":0}"#),
            "invalid reducibility hint",
        );
    }
}

#[test]
fn importer_leaves_an_unbound_universe_unaddressed() {
    let source = r#"{"meta":{"format":{"version":"3.1.0"},"lean":{"version":"4.36.0","githash":"611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"}}}
{"in":1,"str":{"pre":0,"str":"u"}}
{"in":2,"str":{"pre":0,"str":"A"}}
{"il":1,"param":1}
{"ie":0,"sort":1}
{"axiom":{"name":2,"levelParams":[],"type":0,"isUnsafe":false}}"#;
    let mut importer = vlean_import::Import::new();
    importer.read(Cursor::new(source)).unwrap();
    assert!(importer.decls.is_empty());
    assert_eq!(importer.skipped.unresolved, [(2, 1)]);
}

#[test]
fn readers_reject_reserved_object_keys() {
    accepted_by_readers(&format!(
        "{HEADER}\n{}",
        r#"{"in":5,"str":{"pre":0,"str":"$serde_json::private::Number"}}"#
    ));
    for row in [
        r#"{"in":5,"str":{"$serde_json::private::RawValue":"{\"pre\":0,\"str\":\"x\",\"str\":\"y\"}"}}"#,
        r#"{"il":5,"succ":{"$serde_json::private::Number":"0"}}"#,
        r#"{"ie":1,"mdata":{"expr":0,"data":[{"\u0024serde_json::private::RawValue":"{}"}]}}"#,
    ] {
        refused_by_readers(&format!("{HEADER}\n{row}"), "reserved export field");
    }
    refused_by_readers(
        r#"{"meta":{"format":{"version":"3.1.0"},"extra":[{"$serde_json::private::Number":"0"}]}}"#,
        "reserved export field",
    );
}

#[test]
fn readers_require_canonical_decimal_naturals() {
    let name = |n: &str| format!(r#"{{"in":5,"num":{{"pre":0,"i":{n}}}}}"#);
    let literal = |n: &str| format!(r#"{{"ie":5,"natVal":{n}}}"#);
    for n in ["0", "184467440737095516170"] {
        accepted_by_readers(&format!(
            "{HEADER}\n{}\n{}",
            name(n),
            literal(&format!(r#""{n}""#))
        ));
    }
    for (n, reason) in [
        ("-0", "invalid natural number"),
        ("00", "invalid number"),
        ("+1", "expected value"),
        ("1e0", "invalid natural number"),
        ("1.0", "invalid natural number"),
    ] {
        refused_by_readers(&format!("{HEADER}\n{}", name(n)), reason);
        refused_by_readers(
            &format!("{HEADER}\n{}", literal(&format!(r#""{n}""#))),
            "invalid Nat literal",
        );
    }
    for (row, reason) in [
        (name(r#""0""#), "invalid numeric name"),
        (literal("0"), "expected a string"),
        (r#"{"il":5,"imax":[0,-0]}"#.into(), "invalid natural number"),
        (
            r#"{"ie":1,"sort":0}
{"ie":2,"lam":{"name":"0","type":1,"body":1}}"#
                .into(),
            "invalid binder name",
        ),
    ] {
        refused_by_readers(&format!("{HEADER}\n{row}"), reason);
    }
}
