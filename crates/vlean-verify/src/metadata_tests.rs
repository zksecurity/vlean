use super::Export;
use serde_json::{json, Value};
use std::io::Cursor;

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
