use std::io::Cursor;
use vlean_trace::env;

/// Change only the proof of Char.ofNat._proof_1. The theorem address omits
/// its proof, so the address of the definition using it stays pinned.
pub fn string_export_with_axiom(source: &str) -> String {
    use serde_json::{json, Value};
    let (env, _, original) = env::load_with_import(Cursor::new(source)).unwrap();
    let lemma = original
        .decls
        .iter()
        .find(|d| env.name_string(d.name) == "Char.ofNat._proof_1")
        .unwrap()
        .name;
    let rows: Vec<Value> = source
        .lines()
        .map(|line| serde_json::from_str(line).unwrap())
        .collect();
    let fresh = |key: &str| {
        rows.iter()
            .filter_map(|row| row[key].as_u64())
            .max()
            .unwrap()
            + 1
    };
    let ax = fresh("in");
    let proof = fresh("ie");
    let mut bytes = vec![];
    let mut emit = |row: &Value| {
        serde_json::to_writer(&mut bytes, row).unwrap();
        bytes.push(b'\n');
    };
    for mut row in rows {
        if row["thm"]["name"].as_u64() == Some(u64::from(lemma)) {
            assert_eq!(row["thm"]["levelParams"], json!([]));
            emit(&json!({"in": ax, "str": {"pre": 0, "str": "charProofAxiom"}}));
            emit(
                &json!({"axiom": {"name": ax, "type": row["thm"]["type"], "isUnsafe": false, "levelParams": []}}),
            );
            emit(&json!({"ie": proof, "const": {"name": ax, "us": []}}));
            row["thm"]["value"] = json!(proof);
        }
        emit(&row);
    }
    String::from_utf8(bytes).unwrap()
}
