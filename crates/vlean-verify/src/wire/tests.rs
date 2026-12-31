use super::*;
use crate::{DeclarationIndex, Export};
use serde_json::{json, Value};

const EXAMPLE: [&str; 6] = [
    "4eb417df5e6350e323b8fc7a1cdbe1f76c4be3d866b5e0a153ca947f2382ad07",
    "701b4e58403204514d73fc2d275a9e447488f37f402d26fb390444353c81554e",
    "6e3209d269e6c231671763f01e94b6574844eb9d46e59bc81022ccc402c7fa81",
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
    let mut leaf =
        json!({"k":"leaf","address":a,"info":i,"decl":[[48,[0],[n,t]],[64,[0],[t]]],"set":0});
    if kind == "claim" {
        leaf["k"] = json!("opening");
        leaf["path"] = json!([])
    } else {
        leaf["name"] = json!("baseP")
    }
    let mut rows = vec![
        json!({"k":"header","format":"vlean","version":1,"hash_version":h::HASH_VERSION,"kind":kind,"before":e,"after":l}),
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
fn zk_claim_replaces_the_join_and_preserves_only_the_openings() -> Result<()> {
    let mut rows = lines("claim");
    rows[3]["data"] = json!(STANDARD.encode(b"private Join"));
    let claim = Document::read(encode(&rows).as_bytes())?;
    let mut out = Vec::new();
    claim.prepare_zk_claim()?.write(&mut out, b"certificate")?;
    rows[3] = json!({"k":"proof","codec":"vlean-zk-v1","data":STANDARD.encode(b"certificate")});
    let actual = std::str::from_utf8(&out)?
        .lines()
        .map(serde_json::from_str::<Value>)
        .collect::<Result<Vec<_>, _>>()?;
    assert_eq!(actual, rows);
    assert!(Document::read(out.as_slice()).is_err());
    let zk = Document::parse(&mut out.as_slice(), ZK_CODEC)?;
    assert_eq!(zk.proof_for(ZK_CODEC)?, b"certificate");
    assert!(zk.proof_bytes().is_err());
    assert!(zk.prepare_zk_claim().is_err());
    assert!(claim.proof_for(ZK_CODEC).is_err());
    assert_eq!(zk.after, claim.after);
    assert_eq!(claim.proof_bytes()?, b"private Join");

    for kind in ["publication", "list"] {
        let doc = Document::read(encode(&lines(kind)).as_bytes())?;
        assert!(doc.prepare_zk_claim().is_err());
    }
    Ok(())
}

#[test]
fn zk_claim_requires_the_closed_claim_grammar() -> Result<()> {
    let check = |rows: &[Value]| Document::parse(&mut encode(rows).as_bytes(), ZK_CODEC);
    let mut rows = lines("claim");
    assert!(check(&rows).is_err());
    rows[3]["codec"] = json!(ZK_CODEC);
    check(&rows)?;
    for (i, key, value) in [
        (0, "before", json!(EXAMPLE[1])),
        (0, "after", json!(EXAMPLE[0])),
        (2, "path", json!([[0, EXAMPLE[1]]])),
        (3, "data", json!("AR==")),
        (
            3,
            "data",
            json!(STANDARD.encode(vec![0; MAX_ZK_CERTIFICATE_BYTES + 1])),
        ),
    ] {
        let mut bad = rows.clone();
        bad[i][key] = value;
        assert!(check(&bad).is_err());
    }
    assert!(check(&rows[..3]).is_err());
    rows.push(lines("claim").pop().unwrap());
    assert!(check(&rows).is_err());
    Ok(())
}

#[test]
fn zk_opening_limits_count_each_use_of_an_axiom_set_before_proving() -> Result<()> {
    let mut rows = lines("claim");
    let axioms = (0..1024)
        .map(|i| crate::digest([i; 8]))
        .collect::<Result<Vec<_>>>()?;
    let after = h::leaf(&h::core(
        &EXAMPLE[2].parse::<Hex>()?.digest(),
        &EXAMPLE[3].parse::<Hex>()?.digest(),
        &h::axiom_set(&axioms)?,
    ));
    rows[0]["after"] = json!(Hex::from(after));
    rows[1]["axioms"] = json!(axioms.iter().copied().map(Hex::from).collect::<Vec<_>>());
    let mut records = Document::read(encode(&rows).as_bytes())?.records;
    let proof = records.pop().unwrap();
    records.resize(
        2 + MAX_ZK_AXIOM_REFERENCES / axioms.len() + 1,
        records[2].clone(),
    );
    records.push(proof);
    let doc = Document::from_records(records)?;
    let error = doc.prepare_zk_claim().err().unwrap();
    assert!(error
        .to_string()
        .contains("too many ZK claim axiom references"));
    Ok(())
}

#[test]
fn zk_preflight_reserves_the_complete_certificate_line() -> Result<()> {
    let doc = Document::read(encode(&lines("claim")).as_bytes())?;
    let mut out = Vec::new();
    doc.prepare_zk_claim()?
        .write(&mut out, &vec![0xff; MAX_ZK_CERTIFICATE_BYTES])?;
    doc.prepare_zk_claim_with_limit(out.len())?;
    let error = doc
        .prepare_zk_claim_with_limit(out.len() - 1)
        .err()
        .unwrap();
    assert!(error.to_string().contains("oversized ZK claim"));
    Ok(())
}

#[test]
fn zk_reader_stops_before_an_unbounded_record() {
    let bytes = vec![b' '; MAX_ZK_LINE_BYTES + 100];
    let mut input = bytes.as_slice();
    let error = Document::parse(&mut input, ZK_CODEC).err().unwrap();
    assert!(error.to_string().contains("oversized ZK claim"));
    assert_eq!(input.len(), 99);
}

#[test]
fn zk_reader_rejects_trailing_data_at_the_total_limit() -> Result<()> {
    let mut rows = lines("claim");
    rows[3]["codec"] = json!(ZK_CODEC);
    // Pad a valid claim just to the budget using otherwise legal whitespace.
    let mut lines = vec![rows[0].clone(), rows[1].clone()];
    lines.resize(MAX_ZK_CLAIM_BYTES / MAX_ZK_LINE_BYTES - 1, rows[2].clone());
    lines.push(rows[3].clone());
    let mut encoded = Vec::new();
    for row in lines {
        let next = encoded.len() + MAX_ZK_LINE_BYTES;
        serde_json::to_writer(&mut encoded, &row)?;
        encoded.resize(next - 1, b' ');
        encoded.push(b'\n');
    }
    assert_eq!(encoded.len(), MAX_ZK_CLAIM_BYTES);
    Document::parse(&mut encoded.as_slice(), ZK_CODEC)?;
    encoded.push(b' ');
    let error = Document::parse(&mut encoded.as_slice(), ZK_CODEC)
        .err()
        .unwrap();
    assert!(error.to_string().contains("oversized ZK claim"));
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
fn malformed_records() {
    for (idx, key, value) in [
        (0, "version", json!(2)),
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
        (2, "address", json!(EXAMPLE[2].to_uppercase())),
        (2, "address", json!("aaaa")),
        (2, "info", json!(format!("78000001{}", &EXAMPLE[3][8..]))),
        (1, "axioms", json!([EXAMPLE[2], EXAMPLE[2]])),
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
        (2, json!({"k":"set","id":1,"axioms":[EXAMPLE[2]]})),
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
        src.replace("\"version\":1", "\"version\":1,\"version\":1"),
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
    rows[1]["axioms"] = json!(sorted);
    rows[0]["after"] = json!(Hex::from(h::leaf(&h::core(
        &b,
        &info,
        &h::axiom_set(&[a, b])?
    ))));
    Document::read(encode(&rows).as_bytes())?;
    rows[1]["axioms"].as_array_mut().unwrap().reverse();
    let err = Document::read(encode(&rows).as_bytes()).err().unwrap();
    assert!(format!("{err:#}").contains("axiom order"));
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
