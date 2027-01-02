//! Graphs of a whole export that hold the derivations of some units.
use eyre::Result;
use std::{collections::BTreeMap, fs, path::PathBuf};
use vlean_record::{registry::Unrecorded, Recorder, Registry};

const INPUT: &[u8] = include_bytes!("../../../tests/lean/InitSelected.ndjson");
const LIMIT: u64 = 1 << 24;

struct Output(PathBuf);
impl Drop for Output {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn output(name: &str) -> Result<Output> {
    let name = format!("vlean-requested-{name}-{}", std::process::id());
    let dir = std::env::temp_dir().join(name);
    fs::create_dir(&dir)?;
    Ok(Output(dir))
}

#[test]
fn a_request_for_every_unit_gives_the_exported_graph() -> Result<()> {
    let tmp = output("all")?;
    let (recorder, _) = Recorder::load(INPUT)?;
    let expected = tmp.0.join("export.vreg");
    recorder.export(&expected, 2)?;
    let all: Vec<_> = (0..recorder.declarations().len()).collect();
    for workers in [1, 3] {
        let path = tmp.0.join(format!("{workers}.vreg"));
        let unrecorded = recorder.export_requested(&path, &all, None, workers)?;
        assert!(unrecorded.is_empty());
        assert!(fs::read(&path)? == fs::read(&expected)?);
    }
    Ok(())
}

#[test]
fn units_that_are_not_requested_keep_their_place_without_rows() -> Result<()> {
    let tmp = output("some")?;
    let (mut recorder, _) = Recorder::load(INPUT)?;
    let count = recorder.declarations().len();
    for (name, units) in [
        ("ends", vec![0, count - 1]),
        ("odd", (1..count).step_by(2).collect()),
        ("last", vec![count - 1]),
    ] {
        let paths = [1, 3].map(|workers| (workers, tmp.0.join(format!("{name}-{workers}.vreg"))));
        for (workers, path) in &paths {
            let unrecorded = recorder.export_requested(path, &units, None, *workers)?;
            assert!(unrecorded.is_empty());
        }
        assert!(fs::read(&paths[0].1)? == fs::read(&paths[1].1)?);
        let mut graph = Registry::open(&paths[0].1, LIMIT)?;
        assert_eq!(graph.input_sha256(), recorder.input_sha256());
        assert_eq!(graph.roots().len(), count);
        for dag in graph.partitions() {
            dag.reader().check()?;
        }
        for i in 0..count {
            let names = vlean_record::members(&recorder.declarations()[i])
                .into_iter()
                .map(|c| recorder.name(c));
            assert!(names.eq(graph.roots()[i].names.iter().cloned()));
            if units.contains(&i) {
                assert!(graph.roots()[i].rows > 0);
                let term = graph.read(i, u64::MAX)?;
                assert_eq!(term.certificate, recorder.emit(&[i])?);
            } else {
                assert_eq!(graph.roots()[i].rows, 0);
                assert!(graph.read(i, u64::MAX)?.certificate.exports.is_empty());
            }
        }
    }
    Ok(())
}

#[test]
fn refused_units_are_reported_and_the_others_are_recorded() -> Result<()> {
    let tmp = output("refused")?;
    // Replace the last theorem's proof with its type.
    let input = std::str::from_utf8(INPUT)?.trim_end();
    let (prefix, last) = input.rsplit_once('\n').unwrap();
    let mut row: serde_json::Value = serde_json::from_str(last)?;
    row["thm"]["value"] = row["thm"]["type"].clone();
    let (recorder, _) = Recorder::load(format!("{prefix}\n{row}\n").as_bytes())?;
    let count = recorder.declarations().len();
    let all: Vec<_> = (0..count).collect();
    for workers in [1, 3] {
        let path = tmp.0.join(format!("refused-{workers}.vreg"));
        let unrecorded = recorder.export_requested(&path, &all, None, workers)?;
        assert_eq!(unrecorded.keys().collect::<Vec<_>>(), [&(count - 1)]);
        let Unrecorded::Refused(reason) = &unrecorded[&(count - 1)] else {
            panic!("{unrecorded:?}");
        };
        assert!(
            reason.starts_with("kernel-reject: native-rejection: ")
                && reason.contains("declaration type mismatch"),
            "{reason}"
        );
        let graph = Registry::open(&path, LIMIT)?;
        let (last, rest) = graph.roots().split_last().unwrap();
        assert_eq!(last.rows, 0);
        assert!(rest.iter().all(|root| root.rows > 0));
    }
    assert_eq!(
        fs::read(tmp.0.join("refused-1.vreg"))?,
        fs::read(tmp.0.join("refused-3.vreg"))?
    );
    Ok(())
}

#[test]
fn a_row_limit_is_not_a_refusal() -> Result<()> {
    let tmp = output("limited")?;
    let (recorder, _) = Recorder::load(INPUT)?;
    let all: Vec<_> = (0..recorder.declarations().len()).collect();
    let expected: BTreeMap<_, _> = all.iter().map(|&i| (i, Unrecorded::RowLimit)).collect();
    for workers in [1, 3] {
        let path = tmp.0.join(format!("{workers}.vreg"));
        let unrecorded = recorder.export_requested(&path, &all, Some(0), workers)?;
        assert_eq!(unrecorded, expected);
        // A graph without any rows can still be read.
        let graph = Registry::open(&path, LIMIT)?;
        assert_eq!(graph.roots().len(), all.len());
        assert_eq!(graph.stats().occurrences, 0);
    }
    assert_eq!(
        fs::read(tmp.0.join("1.vreg"))?,
        fs::read(tmp.0.join("3.vreg"))?
    );
    Ok(())
}

#[test]
fn a_request_names_units_of_the_export_in_order() -> Result<()> {
    let tmp = output("invalid")?;
    let (recorder, _) = Recorder::load(INPUT)?;
    let count = recorder.declarations().len();
    for units in [vec![], vec![1, 0], vec![1, 1], vec![0, count]] {
        let path = tmp.0.join("invalid.vreg");
        assert!(recorder.export_requested(&path, &units, None, 1).is_err());
        assert!(!path.exists());
    }
    Ok(())
}
