use super::{members, Declaration, MeasureOptions, Scan};
use serde_json::Value;
use std::io::BufRead;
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

fn with_recorder_stack(run: fn()) {
    std::thread::Builder::new()
        .stack_size(128 << 20)
        .spawn(run)
        .unwrap()
        .join()
        .unwrap()
}

#[test]
#[ignore = "requires the pinned Init export"]
fn g7_replayed_rule_counts() {
    with_recorder_stack(check_counts)
}
fn check_counts() {
    let (root, dir) = scratch("pins");
    let expected: BTreeMap<usize, u64> = PINS
        .lines()
        .map(|l| {
            let (index, rows) = l.split_once('\t').unwrap();
            (index.parse().unwrap(), rows.parse().unwrap())
        })
        .collect();
    let input = root.join(EXPORT);
    let hash = Command::new("sha256sum").arg(&input).output().unwrap();
    assert!(hash.status.success());
    assert_eq!(
        String::from_utf8(hash.stdout)
            .unwrap()
            .split_whitespace()
            .next(),
        Some(HASH)
    );
    let mut scan = Scan::load(&input, &dir.join("manifest.ndjson")).unwrap();
    let mut next = 0;
    let mut actual = BTreeMap::new();
    for &index in expected.keys() {
        let mut events = Vec::new();
        scan.measure(
            &mut next,
            std::iter::once(Ok(index)),
            &mut events,
            MeasureOptions {
                max_rows: 2097152,
                keep: None,
                air: false,
                native_only: false,
            },
        )
        .unwrap();
        let row: Value = serde_json::from_str(&events.lines().last().unwrap().unwrap()).unwrap();
        assert_eq!(row["class"], "ok", "{row}");
        actual.insert(index, row["rule_rows"].as_u64().unwrap());
    }
    assert_eq!(actual, expected);
}

#[test]
#[ignore = "requires the pinned Init export"]
fn g7_count_only_surrogate_histogram() {
    with_recorder_stack(check_histogram)
}
fn check_histogram() {
    let (root, dir) = scratch("count-pin");
    let index = 48690;
    let mut scan = Scan::load(&root.join(EXPORT), &dir.join("manifest.ndjson")).unwrap();
    for d in &scan.decls[..index] {
        for c in members(d) {
            scan.env.add(c.clone());
        }
    }
    let Declaration::Simple(c) = &scan.decls[index] else {
        panic!("expected simple unit")
    };
    let counts =
        vlean_trace::certificate::count_simple(scan.env, &scan.boundary, c.clone()).unwrap();
    let actual = serde_json::json!({"index": index, "rule_rows": counts.rule_counts.values().sum::<usize>(),
        "rule_counts": counts.rule_counts, "peak_live_emission_rows": counts.peak_live_emission_rows});
    let expected: Value = serde_json::from_str(include_str!(
        "../../../docs/reports/init-row-census/g7/count-only-48690.json"
    ))
    .unwrap();
    assert_eq!(actual, expected);
}
