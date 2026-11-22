use serde_json::Value;
use std::{
    collections::BTreeMap,
    fs,
    path::{Path, PathBuf},
    process::Command,
};

const PINS: &str = include_str!("../../../docs/reports/init-row-census/g7/row-pins.tsv");
const EXPORT: &str = "target/c3-native-init.ndjson";
const HASH: &str = "93b61a432ed4241b1d2184de65354e0b98333bf4403a8d63922da18e10b430ba";

fn scratch(label: &str) -> (PathBuf, PathBuf) {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let dir = root.join(format!("target/g7/{label}-{}", std::process::id()));
    fs::create_dir_all(&dir).unwrap();
    (root, dir)
}

#[test]
#[ignore = "requires the pinned Init export"]
fn g7_replayed_rule_counts() {
    let (root, dir) = scratch("pins");
    let expected: BTreeMap<usize, u64> = PINS
        .lines()
        .map(|l| {
            let (index, rows) = l.split_once('\t').unwrap();
            (index.parse().unwrap(), rows.parse().unwrap())
        })
        .collect();
    let indices = dir.join("indices.json");
    fs::write(
        &indices,
        serde_json::to_vec(&expected.keys().collect::<Vec<_>>()).unwrap(),
    )
    .unwrap();
    let scan = dir.join("scan");
    let status = Command::new(env!("CARGO_BIN_EXE_vlean-coverage"))
        .current_dir(root)
        .arg(EXPORT)
        .arg(&scan)
        .arg("--indices")
        .arg(indices)
        .args([
            "--jobs",
            "1",
            "--seconds",
            "240",
            "--private-mib",
            "3072",
            "--max-rows",
            "2097152",
        ])
        .status()
        .unwrap();
    assert!(status.success());
    let summary: Value =
        serde_json::from_slice(&fs::read(scan.join("summary.json")).unwrap()).unwrap();
    assert_eq!(summary["input_sha256"], HASH);
    let mut actual = BTreeMap::new();
    for line in fs::read_to_string(scan.join("units.ndjson"))
        .unwrap()
        .lines()
    {
        let row: Value = serde_json::from_str(line).unwrap();
        assert_eq!(row["class"], "ok", "{row}");
        assert!(actual
            .insert(
                row["index"].as_u64().unwrap() as usize,
                row["rule_rows"].as_u64().unwrap()
            )
            .is_none());
    }
    assert_eq!(actual, expected);
}

#[test]
#[ignore = "requires the pinned Init export"]
fn g7_count_only_surrogate_histogram() {
    let (root, dir) = scratch("count-pin");
    let output = Command::new(env!("CARGO_BIN_EXE_vlean-coverage"))
        .current_dir(root)
        .args(["--count-simple", EXPORT, "48690"])
        .arg(dir.join("manifest.ndjson"))
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let actual: Value = serde_json::from_slice(&output.stdout).unwrap();
    let expected: Value = serde_json::from_str(include_str!(
        "../../../docs/reports/init-row-census/g7/count-only-48690.json"
    ))
    .unwrap();
    assert_eq!(actual, expected);
}
