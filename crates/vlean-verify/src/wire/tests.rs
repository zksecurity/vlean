use super::*;
use crate::{DeclarationIndex, Export};
use serde_json::{json, Value};

const EXAMPLE: [&str; 6] = [
    "4eb417df5e6350e323b8fc7a1cdbe1f76c4be3d866b5e0a153ca947f2382ad07",
    "290dd8a9398ae125520bfbeb0d61150714d14cfd1ee6dd7b428189432b2fbc8c",
    "38aad0986b4421151f7e76412d73ab3d1420293c025f41b4682edd2f10168c60",
    "1ccf03a36a791afb441ec93117fbd6c8669eebd642f13afc271f1bf3056cf3de",
    "5b0728d3189fe71116f9d4bf6d6430a5007a0e50384f25375abbb14a0f44bbb2",
    "0d48f2454c058b8e6242906b3b0e4422529e3d960fa50ddd6769a3204abbca50",
];
#[test]
fn one_leaf_export() -> Result<()> {
    let first = include_str!("../../../../tests/lean/PhaseA.ndjson")
        .lines()
        .take(4)
        .collect::<Vec<_>>()
        .join("\n");
    let export = Export::read(first.as_bytes())?;
    let ai = export.interpreted(h::name_str(&h::name_anon(), "baseP")?)?;
    let [a, _] =
        DeclarationIndex::new(&export).opening("baseP", ai.address.into(), ai.info.into())?;
    let leaf = h::leaf(&h::core(
        &ai.address,
        &ai.info,
        &h::axiom_set(&[ai.address])?,
    ));
    assert_eq!(
        [
            Hex::empty(),
            leaf.into(),
            ai.address.into(),
            ai.info.into(),
            a.2[0],
            a.2[1]
        ]
        .map(|x| x.to_string()),
        EXAMPLE
    );
    Ok(())
}
fn lines(kind: &str) -> Vec<Value> {
    let [e, l, a, i, n, t] = EXAMPLE;
    let a = format!("vleanaddr:v1:lean-4.36.0:{a}");
    let mut leaf = json!({"k":"leaf","address":a,"info":i,"decl":[[48,[7760997,6385249,6579314,17048576,0],[n,t]],[64,[0],[t]]],"set":0});
    if kind == "claim" {
        leaf["k"] = json!("opening");
        leaf["path"] = json!([])
    } else {
        leaf["name"] = json!("baseP")
    }
    let mut rows = vec![
        json!({"k":"header","format":"vlean","version":2,"hash_version":h::HASH_VERSION,"kind":kind,"before":e,"after":l}),
        json!({"k":"set","id":0,"axioms":[a]}),
        leaf,
    ];
    if kind != "list" {
        rows.push(json!({"k":"proof","codec":CODEC,"data":"AQ=="}))
    }
    rows
}
fn encode(rows: &[Value]) -> String {
    rows.iter().map(|v| format!("{v}\n")).collect()
}
fn reject(s: String) {
    assert!(Document::read(s.as_bytes()).is_err(), "accepted {s}")
}
#[test]
fn roundtrip() -> Result<()> {
    for k in ["claim", "list", "publication"] {
        let doc = Document::read(encode(&lines(k)).as_bytes())?;
        let mut out = vec![];
        doc.write(&mut out)?;
        let mut twice = vec![];
        Document::read(out.as_slice())?.write(&mut twice)?;
        assert_eq!(out, twice)
    }
    Ok(())
}
#[test]
fn strict_lookup_escapes_the_display_hint() -> Result<()> {
    let src =
        include_str!("../../../../tests/lean/PhaseBase.ndjson").replace("baseP", r"base\u001bP");
    let data = Export::read(src.as_bytes())?;
    let err = DeclarationIndex::new(&data)
        .opening("base\x1bP", Hex::empty(), Hex::empty())
        .unwrap_err();
    let message = format!("{err:#}");
    assert!(
        message.contains("interface mismatch")
            && message.contains(r"\u{1b}")
            && !message.contains('\x1b'),
        "{message:?}"
    );
    Ok(())
}

#[test]
fn layout_whitespace_and_field_order_are_free() -> Result<()> {
    let input = encode(&lines("publication"))
        .replace(r#""after":"#, r#""after" : "#)
        .replace(r#"{"axioms""#, r#"{  "axioms""#);
    let doc = Document::read(input.as_bytes())?;
    let mut canonical = Vec::new();
    doc.write(&mut canonical)?;
    assert_ne!(canonical, input.as_bytes());
    assert_eq!(Document::read(&canonical[..])?.after, doc.after);
    Ok(())
}

#[test]
fn address_identity_is_checked_in_text_and_preimages() {
    let rows = lines("list");
    let source = encode(&rows);
    for incorrect in [
        "",
        "vleanaddr:v01:lean-4.36.0:",
        "other:v1:lean-4.36.0:",
        "vleanaddr:v2:lean-4.36.0:",
        "vleanaddr:v1:lean-4.36.1:",
    ] {
        reject(source.replace(h::ADDRESS_PREFIX, incorrect));
    }
    for i in 0..4 {
        let mut bad = rows.clone();
        let value = &mut bad[2]["decl"][0][1][i];
        *value = json!(value.as_u64().unwrap() ^ 1);
        // Check the header rule itself. A digest mismatch alone would also
        // reject a modified opening against the unchanged root.
        let declaration: Declaration = serde_json::from_value(bad[2]["decl"].clone()).unwrap();
        assert!(interface(&declaration).is_err());
        reject(encode(&bad));
    }
    // Zero padding would hash identically, but its explicit presence is noncanonical.
    for fields in [
        json!([0]),
        json!([7760997, 6385249, 6579314, 17048576, 0, 0]),
    ] {
        let mut bad = rows.clone();
        bad[2]["decl"][0][1] = fields;
        reject(encode(&bad));
    }
}

#[test]
fn legacy_versions_are_reported_before_decoding_untagged_addresses() {
    let mut rows = lines("list");
    rows[0]["version"] = json!(1);
    rows[0]["hash_version"] = json!(6);
    let legacy = encode(&rows).replace(h::ADDRESS_PREFIX, "");
    for result in [
        Document::read(legacy.as_bytes()),
        Document::read_initial(std::io::Cursor::new(legacy.as_bytes())),
    ] {
        let error = result.err().expect("legacy version accepted");
        assert!(error
            .to_string()
            .contains("wire version 1 and hash version 6"));
    }
}

#[test]
fn malformed_records() {
    let address = format!("{}{}", h::ADDRESS_PREFIX, EXAMPLE[2]);
    for (idx, key, value) in [
        (0, "version", json!(1)),
        (0, "hash_version", json!(4)),
        (0, "kind", json!("other")),
        (0, "format", json!("vlean1")),
        (3, "codec", json!("unknown")),
        (2, "k", json!("surprise")),
        (2, "extra", json!(1)),
        (1, "id", json!("0")),
        (1, "id", json!(1)),
        (2, "set", json!(1)),
        (2, "decl", json!([])),
        (2, "decl", json!([[48, [0], []], [64, [0], []]])),
        (
            2,
            "address",
            json!(format!(
                "{}{}",
                h::ADDRESS_PREFIX,
                EXAMPLE[2].to_uppercase()
            )),
        ),
        (2, "address", json!("aaaa")),
        (2, "info", json!(format!("78000001{}", &EXAMPLE[3][8..]))),
        (1, "axioms", json!([address, address])),
        (3, "data", json!("AQ")),
        (3, "data", json!("AR==")),
        (3, "data", json!("AQ== ")),
        (3, "data", json!("-_==")),
    ] {
        let mut r = lines("publication");
        r[idx][key] = value;
        reject(encode(&r))
    }
    let mut r = lines("publication");
    r[2].as_object_mut().unwrap().remove("set");
    reject(encode(&r));
    for (at, rec) in [
        (2, json!({"k":"set","id":0,"axioms":[]})),
        (2, json!({"k":"set","id":1,"axioms":[]})),
        (2, json!({"k":"set","id":1,"axioms":[address]})),
        (3, json!({"k":"empty"})),
        (1, json!({"k":"node"})),
        (4, json!({"k":"empty"})),
        (1, lines("publication")[0].clone()),
    ] {
        let mut r = lines("publication");
        r.insert(at, rec);
        reject(encode(&r))
    }
    let src = encode(&lines("publication"));
    for s in [
        src.replace("\"version\":2", "\"version\":2,\"version\":2"),
        src.replace("\"set\":0", "\"set\":{\"x\":1,\"x\":1}"),
        src.replace("\"id\":0", "\"id\":1e0"),
        src.replace("\"id\":0", "\"id\":-0"),
        src.replace("\"id\":0", "\"id\":18446744073709551616"),
        src.replace("\"id\":0", "\"id\":0.0"),
        src.replace('\n', "\n\n"),
        src.trim_end().to_owned(),
        src.replace('\n', "\r\n"),
        format!("\u{feff}{src}"),
    ] {
        reject(s)
    }
}
#[test]
fn axiom_order_reports_offending_pair() -> Result<()> {
    let mut rows = lines("list");
    let a = EXAMPLE[1].parse::<Hex>()?.digest();
    let b = EXAMPLE[2].parse::<Hex>()?.digest();
    let info = EXAMPLE[3].parse::<Hex>()?.digest();
    let mut sorted = [EXAMPLE[1], EXAMPLE[2]];
    if h::cmp_digest(&a, &b).is_gt() {
        sorted.reverse();
    }
    rows[1]["axioms"] = json!(sorted.map(|s| format!("{}{s}", h::ADDRESS_PREFIX)));
    rows[0]["after"] = json!(Hex::from(h::leaf(&h::core(
        &b,
        &info,
        &h::axiom_set(&[a, b])?
    ))));
    Document::read(encode(&rows).as_bytes())?;
    rows[1]["axioms"].as_array_mut().unwrap().reverse();
    let err = Document::read(encode(&rows).as_bytes()).err().unwrap();
    let [smaller, larger] = sorted.map(|s| format!("{}{s}", h::ADDRESS_PREFIX));
    assert!(format!("{err:#}").contains(&format!(
        "axiom order: {larger} must be less than {smaller}"
    )));
    Ok(())
}
#[test]
fn lists_preserve_explicit_subtrees() -> Result<()> {
    let mut r = lines("list");
    let leaf = r[2].clone();
    let l = EXAMPLE[1].parse::<Hex>()?.digest();
    let e = h::empty();
    r.extend([
        json!({"k":"empty"}),
        json!({"k":"node"}),
        leaf.clone(),
        leaf,
    ]);
    r[0]["after"] = json!(Hex::from(h::node(&h::node(&h::node(&l, &e), &l), &l)));
    Document::read(encode(&r).as_bytes())?;
    Ok(())
}

#[test]
fn reject_records_outside_their_tree_position() -> Result<()> {
    let leaf = EXAMPLE[1].parse::<Hex>()?.digest();
    let base = json!({"k":"base","root":EXAMPLE[1]});
    let empty_base = json!({"k":"base","root":EXAMPLE[0]});
    let empty = json!({"k":"empty"});
    let node = json!({"k":"node"});
    let pair = Hex::from(h::node(&leaf, &leaf));
    let publication = lines("publication");
    let entry = &publication[2];
    for (shape, root) in [
        (vec![entry.clone(), base.clone(), node.clone()], pair),
        (
            vec![
                base.clone(),
                entry.clone(),
                node.clone(),
                base.clone(),
                node.clone(),
            ],
            h::node(&pair.digest(), &leaf).into(),
        ),
        (
            vec![empty_base, entry.clone(), node.clone()],
            h::node(&h::empty(), &leaf).into(),
        ),
    ] {
        let mut rows = publication.clone();
        rows[0]["after"] = json!(root);
        rows.splice(2..3, shape);
        reject(encode(&rows))
    }
    let mut bare = publication.clone();
    bare[0]["after"] = json!(EXAMPLE[0]);
    bare.splice(1..3, [empty.clone()]);
    reject(encode(&bare));
    for (kind, record) in [
        ("list", base.clone()),
        ("claim", base),
        ("claim", entry.clone()),
        ("publication", lines("claim")[2].clone()),
    ] {
        let mut r = lines(kind);
        r.insert(2, record);
        reject(encode(&r))
    }
    let mut claim = lines("claim");
    claim[2]["path"] = json!([[2, EXAMPLE[1]]]);
    claim[0]["after"] = json!(pair);
    reject(encode(&claim));
    claim.drain(1..3);
    reject(encode(&claim));
    let mut list = lines("list");
    list[0]["before"] = json!(EXAMPLE[1]);
    reject(encode(&list));
    for record in [json!({"k":"empty","x":1}), json!({"k":"node","x":1})] {
        assert!(serde_json::from_value::<Record>(record).is_err())
    }
    Ok(())
}

#[test]
fn initial_publication_checks_framing_without_decoding_backend_proofs() -> Result<()> {
    let first = encode(&lines("publication")[..3]);
    for (tail, valid) in [
        (
            "{\"k\":\"proof\",\"codec\":\"openvm-stark-v1\",\"data\":\"AQ==\"}\n",
            true,
        ),
        (
            "{\"data\":\"AQ==\",\"k\":\"proof\",\"codec\":\"openvm-stark-v1\"}\n",
            true,
        ),
        (
            "{\"k\":\"proof\",\"codec\":\"openvm-stark-v1\",\"data\":\"A\\u0051==\"}\n",
            true,
        ),
        (
            "{\"k\":\"proof\",\"codec\":\"openvm-stark-v1\",\"data\":\"AR==\"}\n",
            false,
        ),
        (
            "{\"k\":\"proof\",\"codec\":\"openvm-stark-v1\",\"data\":\"AQ==\"}\n{}\n",
            false,
        ),
        ("", false),
    ] {
        let input = std::io::Cursor::new(format!("{first}{tail}"));
        assert_eq!(Document::read_initial(input).is_ok(), valid);
    }
    Ok(())
}
