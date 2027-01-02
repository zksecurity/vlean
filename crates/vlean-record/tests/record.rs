use eyre::Result;
use std::{collections::HashSet, fs, path::PathBuf};
use vlean_dag::{Slot, Table};
use vlean_record::{
    registry::{Derivation, Provider},
    Job, Recorder, Registry,
};

const INPUT: &[u8] = include_bytes!("../../../tests/lean/InitSelected.ndjson");

struct Output(PathBuf);
impl Drop for Output {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn output(name: &str) -> Result<Output> {
    let name = format!("vlean-record-{name}-{}", std::process::id());
    let dir = std::env::temp_dir().join(name);
    fs::create_dir(&dir)?;
    Ok(Output(dir))
}

#[test]
fn standalone_recordings_use_the_same_graph() -> Result<()> {
    let dir = output("standalone")?;
    let input = dir.0.join("input.ndjson");
    fs::write(&input, INPUT)?;
    let (recorder, _) = Recorder::load(INPUT)?;
    for (flag, size) in [("all", usize::MAX), ("3", 3)] {
        let path = dir.0.join(format!("{flag}.vreg"));
        let original = dir.0.join(format!("{flag}.raw"));
        recorder.export_partitioned(&original, 1, size, u64::MAX)?;
        let command = || {
            std::process::Command::new(env!("CARGO_BIN_EXE_vlean-record"))
                .arg(&input)
                .arg(&path)
                .args(["2", "--partition-size", flag])
                .env("VLEAN_RECORD_PARTITION_JOBS", "2")
                .output()
        };
        let out = command()?;
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
        let graph = Registry::open(&path, 1 << 24)?;
        assert_eq!(graph.input_sha256(), recorder.input_sha256());
        assert_eq!(
            graph.checksum(),
            Registry::open(&original, 1 << 24)?.checksum()
        );
        let bytes = fs::read(&path)?;
        let mut expected = b"VLEANEX1".to_vec();
        expected.extend((INPUT.len() as u64).to_le_bytes());
        expected.extend(INPUT);
        expected.extend(fs::read(&original)?);
        assert_eq!(bytes, expected);
        assert!(!command()?.status.success());
        assert_eq!(fs::read(&path)?, bytes);
    }
    let pipe = dir.0.join("stdin.vreg");
    let units = dir.0.join("units.txt");
    fs::write(&units, "0\n")?;
    let command = || -> Result<_> {
        let mut cmd = std::process::Command::new(env!("CARGO_BIN_EXE_vlean-record"));
        cmd.arg("-")
            .stdin(fs::File::open(&input)?)
            .arg(&pipe)
            .args(["2", "--standalone", "--partition-size", "3"]);
        Ok(cmd)
    };
    let out = command()?.arg("--units").arg(&units).output()?;
    assert!(!out.status.success());
    assert!(String::from_utf8_lossy(&out.stderr).contains("requires the full export"));
    assert!(!pipe.exists());
    for flag in ["--bare", "--standalone"] {
        assert!(!command()?.arg(flag).output()?.status.success());
        assert!(!pipe.exists());
    }
    assert!(command()?.output()?.status.success());
    assert_eq!(fs::read(&pipe)?, fs::read(dir.0.join("3.vreg"))?);
    fs::remove_file(&pipe)?;
    fs::write(input, b"invalid export\n")?;
    let out = std::process::Command::new(env!("CARGO_BIN_EXE_vlean-record"))
        .arg(dir.0.join("input.ndjson"))
        .arg(&pipe)
        .arg("2")
        .output()?;
    assert!(!out.status.success());
    assert!(!pipe.exists());
    for entry in fs::read_dir(&dir.0)? {
        let name = entry?.file_name();
        assert!(!name.to_string_lossy().contains(".recording-"), "{name:?}");
    }
    Ok(())
}

#[test]
fn failed_publication_keeps_the_complete_recording() -> Result<()> {
    let dir = output("publication")?;
    let input = dir.0.join("input.ndjson");
    fs::write(&input, INPUT)?;
    let path = dir.0.join("output.vreg");
    // A dangling symlink passes the existence check but prevents the final hard link.
    std::os::unix::fs::symlink("missing", &path)?;
    let child = std::process::Command::new(env!("CARGO_BIN_EXE_vlean-record"))
        .arg(&input)
        .arg(&path)
        .arg("2")
        .stderr(std::process::Stdio::piped())
        .spawn()?;
    let staged = dir.0.join(format!("output.vreg.recording-{}", child.id()));
    let out = child.wait_with_output()?;
    assert!(!out.status.success());
    assert_eq!(fs::read_link(path)?, PathBuf::from("missing"));
    let log = String::from_utf8_lossy(&out.stderr);
    assert!(log.contains(&format!("{staged:?}")), "{log}");
    let graph = Registry::open(&staged, 1 << 24)?;
    assert_eq!(
        graph.input_sha256(),
        Recorder::load(INPUT)?.0.input_sha256()
    );
    Ok(())
}

fn jobs(n: usize) -> Vec<Job> {
    (0..n)
        .map(|i| Job {
            indices: vec![i],
            rows: i as u64,
        })
        .collect()
}

#[test]
fn workers_agree_with_serial_replay_and_preserve_order() -> Result<()> {
    let (mut recorder, _) = Recorder::load(INPUT)?;
    let n = recorder.declarations().len();
    assert!(n > 1);
    let mut jobs = jobs(n);
    jobs.push(Job {
        indices: (0..n).collect(),
        rows: 0,
    });
    let results = recorder.record(&jobs, 3, |i, cert| {
        vlean_refcheck::check(cert)?;
        Ok((i, cert.clone()))
    })?;
    assert_eq!(results.len(), jobs.len());
    for (i, result) in results.into_iter().enumerate() {
        let expected = recorder.emit(&jobs[i].indices).unwrap();
        assert_eq!(result.output, (i, expected));
    }
    Ok(())
}

#[test]
fn replay_preserves_the_exported_declarations_and_axioms() -> Result<()> {
    use vlean_hash as h;
    for input in [
        INPUT,
        include_bytes!("../../../tests/lean/TheoremUniverses.ndjson"),
        include_bytes!("../../../tests/lean/NestedAdmission.ndjson"),
    ] {
        let (mut recorder, meta) = Recorder::load(input)?;
        for i in 0..recorder.declarations().len() {
            let cert = recorder.emit(&[i])?;
            let checked = vlean_refcheck::check(&cert)?;
            let members = vlean_record::members(&recorder.declarations()[i]);
            assert_eq!(checked.exports.len(), members.len());
            for (core, member) in checked.exports.iter().zip(members) {
                let digest = h::core(
                    &h::from_u32s(core.address),
                    &h::from_u32s(core.info),
                    &h::from_u32s(core.axioms),
                );
                let expected = meta.cores[meta.import.by_name[&member.name] as usize];
                assert_eq!(h::to_u32s(&digest), expected, "{}", recorder.name(member));
            }
        }
    }
    Ok(())
}

#[test]
fn repeated_imports_survive_reordering_and_failed_probes() -> Result<()> {
    let input = INPUT;
    let (mut recorder, _) = Recorder::load(input)?;
    let n = recorder.declarations().len();
    let all: Vec<_> = (0..n).collect();
    let (mut cold, _) = Recorder::load(input)?;
    let expected = cold.emit(&all)?;
    // Alternate between importing dependencies and admitting them in the
    // same certificate. A rejected planner probe can occur between the two.
    for i in (0..n).rev() {
        let actual = recorder.emit(&[i])?;
        vlean_refcheck::check(&actual)?;
        let (mut fresh, _) = Recorder::load(input)?;
        assert_eq!(actual, fresh.emit(&[i])?);
        let failure = recorder.try_plan(&all, Some(1), None).unwrap_err();
        assert!(failure.row_limit_hit);
    }
    let actual = recorder.emit(&all)?;
    vlean_refcheck::check(&actual)?;
    assert_eq!(actual, expected);
    recorder.release_scratch();
    assert_eq!(recorder.emit(&all)?, expected);
    Ok(())
}

#[test]
fn invalid_jobs_do_not_pollute_the_next_call() -> Result<()> {
    let (mut recorder, _) = Recorder::load(INPUT)?;
    let n = recorder.declarations().len();
    assert!(recorder.record(&jobs(n), 0, |_, _| Ok(())).is_err());
    for indices in [&[][..], &[n], &[0, 0]] {
        assert!(recorder.emit(indices).is_err());
    }
    let indices = (0..n).collect::<Vec<_>>();
    let cert = recorder.emit(&indices).unwrap();
    vlean_refcheck::check(&cert)?;
    Ok(())
}

/// Replay every premise again and compare it with the graph.
fn compare_with_replay(d: &Derivation) -> Result<()> {
    let observed = vlean_refcheck::dependencies::observe_piece(&d.certificate)?;
    assert_eq!(observed.len(), d.premises.len());
    for (row, observed) in observed.iter().enumerate() {
        let (mut rows, mut imports) = (Vec::new(), Vec::new());
        for premise in d.premises.row(row) {
            let slot = match premise.slot {
                Slot::Ranked(k) => Some(k as usize),
                Slot::Structural => None,
            };
            match premise.provider {
                Provider::Row(provider) => rows.push((slot, d.nodes[provider])),
                Provider::Import {
                    slot: local,
                    symbol,
                } => {
                    let at = d.objects.symbols.iter().position(|&s| s == symbol).unwrap();
                    let slots = &d.certificate.slots;
                    assert_eq!(slots.rows[at].id(slots.providers), Some(local));
                    imports.push((slot.unwrap(), local));
                }
            }
        }
        let mut expected: Vec<_> = observed
            .premises
            .iter()
            .map(|edge| (edge.premise, d.nodes[edge.provider]))
            .collect();
        expected.sort_by_key(|&(slot, _)| (slot.is_none(), slot));
        assert_eq!(rows, expected);
        assert_eq!(imports, observed.imports);
    }
    Ok(())
}

#[test]
fn disk_backed_slots_preserve_the_graph() -> Result<()> {
    let tmp = output("disk-slots")?;
    let input = tmp.0.join("input.ndjson");
    fs::write(&input, INPUT)?;
    let expected = tmp.0.join("expected.vreg");
    let (recorder, _) = Recorder::load(INPUT)?;
    recorder.export(&expected, 1)?;

    let path = tmp.0.join("disk.vreg");
    let run = |limit: &str| {
        std::process::Command::new(env!("CARGO_BIN_EXE_vlean-record"))
            .arg(&input)
            .arg(&path)
            .args(["2", "--bare", "--index-mib", limit])
            .env("VLEAN_RECORD_PROGRESS", "1")
            .output()
    };
    for bad in ["-1", "18446744073709551615"] {
        assert!(!run(bad)?.status.success());
        assert!(!path.exists());
    }
    let result = run("0")?;
    let log = String::from_utf8_lossy(&result.stderr);
    assert!(result.status.success(), "{log}");
    assert!(log.contains("slots_in_ram: 0,"), "{log}");
    assert_eq!(fs::read(path)?, fs::read(expected)?);
    assert_eq!(fs::read_dir(tmp.0.as_path())?.count(), 3);
    Ok(())
}

#[test]
fn partition_jobs_share_the_slot_budget_and_preserve_the_library() -> Result<()> {
    let tmp = output("partition-jobs")?;
    let input = tmp.0.join("input.ndjson");
    fs::write(&input, INPUT)?;
    let path = tmp.0.join("graph.vreg");
    let run = |jobs: Option<&str>, shared: &str| {
        let mut command = std::process::Command::new(env!("CARGO_BIN_EXE_vlean-record"));
        command
            .arg(&input)
            .arg(&path)
            .args(["4", "--index-mib", "9", "--partition-size", "2"])
            .env("VLEAN_RECORD_PROGRESS", "1")
            .env("VLEAN_RECORD_SHARED_WORKERS", shared)
            .env_remove("VLEAN_RECORD_PARTITION_JOBS");
        if let Some(jobs) = jobs {
            command.env("VLEAN_RECORD_PARTITION_JOBS", jobs);
        }
        command.output()
    };
    for bad in ["0", "-1", "", "two"] {
        let result = run(Some(bad), "0")?;
        assert!(!result.status.success());
        let log = String::from_utf8_lossy(&result.stderr);
        assert!(log.contains("VLEAN_RECORD_PARTITION_JOBS"), "{log}");
        assert!(!path.exists());
    }
    let bad = run(Some("3"), "auto")?;
    assert!(!bad.status.success() && !path.exists());
    assert!(String::from_utf8_lossy(&bad.stderr).contains("VLEAN_RECORD_SHARED_WORKERS"));
    let mut expected = None;
    for (jobs, share, shared) in [
        (None, 9 << 20, "0"),
        (Some("1"), 9 << 20, "0"),
        (Some("3"), 3 << 20, "0"),
        (Some("3"), 3 << 20, "1"),
    ] {
        let result = run(jobs, shared)?;
        let log = String::from_utf8_lossy(&result.stderr);
        assert!(result.status.success(), "{log}");
        let slots: Vec<u64> = log
            .lines()
            .filter_map(|line| line.split_once("slots_in_ram: ")?.1.split_once(','))
            .map(|(slots, _)| slots.parse())
            .collect::<Result<_, _>>()?;
        assert!(slots.len() >= 3);
        assert!(slots.iter().all(|&slots| slots <= share), "{slots:?}");
        // Each graph takes one turn in the output.
        let appended = if jobs == Some("3") { slots.len() } else { 0 };
        assert_eq!(log.matches("Appended units").count(), appended);
        let graph = fs::read(&path)?;
        assert_eq!(fs::read_dir(&tmp.0)?.count(), 2);
        fs::remove_file(&path)?;
        assert!(expected.get_or_insert_with(|| graph.clone()) == &graph);
    }
    Ok(())
}

#[test]
fn graphs_are_exact_connected_and_independent_of_workers() -> Result<()> {
    use sha2::{Digest, Sha256};
    for (name, input) in [
        ("init", INPUT),
        (
            "nested",
            include_bytes!("../../../tests/lean/NestedAdmission.ndjson"),
        ),
        (
            "quotient",
            include_bytes!("../../../tests/lean/QuotientCases.ndjson"),
        ),
    ] {
        let (mut recorder, _) = Recorder::load(input)?;
        let tmp = output(name)?;
        let path = tmp.0.join("ok.vreg");
        let stats = recorder.export(&path, 3)?;
        assert!(recorder.export(&path, 2).is_err());
        let serial = tmp.0.join("serial.vreg");
        assert_eq!(recorder.export(&serial, 1)?, stats);
        assert_eq!(fs::read(&path)?, fs::read(&serial)?);
        // Scratch files have no names.
        assert_eq!(fs::read_dir(&tmp.0)?.count(), 2);
        let mut reg = Registry::open(&path, 1 << 20)?;
        assert_eq!(reg.input_sha256(), <[u8; 32]>::from(Sha256::digest(input)));
        assert_eq!(recorder.input_sha256(), reg.input_sha256());
        assert_eq!(reg.stats(), &stats);
        let n = recorder.declarations().len();
        assert_eq!(reg.roots().len(), n);
        let mut reader = reg.partitions()[0].reader();
        reader.check()?;
        let (mut rows, mut nodes) = (HashSet::new(), HashSet::new());
        for i in 0..n {
            let mut ids = Vec::new();
            reg.visit_rule_ids(i, 1 << 27, |id| ids.push(id))?;
            assert!(reg.visit_rule_ids(i, 1, |_| unreachable!()).is_err());
            assert!(reg.visit_node_ids(i, 1, |_| unreachable!()).is_err());
            assert!(reg.read(i, 1).is_err());
            let d = reg.read(i, 1 << 27)?;
            assert_eq!(d.certificate, recorder.emit(&[i])?);
            assert_eq!(reg.roots()[i].rows, d.rules.len() as u64);
            assert_eq!(ids, d.rules);
            assert_eq!(reg.rule_ids(i, 1 << 27)?, d.rules);
            assert_eq!(reader.unit_nodes(i as u64)?, d.nodes);
            compare_with_replay(&d)?;
            // Imports lead to the unit with the admission.
            for premise in (0..d.premises.len()).flat_map(|row| d.premises.row(row)) {
                if let Provider::Import { symbol, .. } = premise.provider {
                    let provider = reader.symbol_unit(symbol)?.unwrap();
                    assert!(provider < i as u64);
                    let unit = reader.unit(provider)?;
                    let exports = reader.values(Table::UnitExports, unit.exports)?;
                    assert!(exports.contains(&symbol));
                }
            }
            rows.extend(d.rules);
            nodes.extend(d.nodes);
        }
        assert_eq!(rows.len() as u64, stats.unique_rules);
        assert_eq!(nodes.len() as u64, stats.unique_nodes);
        assert!(stats.occurrences > stats.unique_nodes);
        assert!(reg.visit_rule_ids(n, u64::MAX, |_| unreachable!()).is_err());
        assert!(reg.read(n, u64::MAX).is_err());
        assert!(Registry::open(&path, 1).is_err());
    }
    Ok(())
}

#[test]
fn an_emission_failure_stops_the_writer_without_a_footer() -> Result<()> {
    // Replace the last theorem's proof with its type. Import succeeds and
    // earlier units can reach the writer before the worker reports failure.
    let input = std::str::from_utf8(INPUT)?.trim_end();
    let (prefix, last) = input.rsplit_once('\n').unwrap();
    let mut row: serde_json::Value = serde_json::from_str(last)?;
    row["thm"]["value"] = row["thm"]["type"].clone();
    let input = format!("{prefix}\n{row}\n");
    let (recorder, _) = Recorder::load(input.as_bytes())?;
    let tmp = output("failed-emission")?;
    for (workers, size) in [
        (1, usize::MAX),
        (3, usize::MAX),
        (3, recorder.declarations().len() - 1),
    ] {
        let path = tmp.0.join(format!("failed-{workers}-{size}.vreg"));
        let error = recorder
            .export_partitioned(&path, workers, size, u64::MAX)
            .unwrap_err();
        assert!(format!("{error:#}").contains("declaration type mismatch"));
        assert!(Registry::open(&path, 1 << 20).is_err());
    }
    Ok(())
}

#[test]
fn damaged_files_are_refused() -> Result<()> {
    use sha2::{Digest, Sha256};
    let (recorder, _) = Recorder::load(INPUT)?;
    let tmp = output("damaged")?;
    let path = tmp.0.join("ok.vreg");
    recorder.export(&path, 3)?;
    let mut bytes = fs::read(&path)?;
    let (body, footer) = bytes.split_at(bytes.len() - 32);
    let checksum = Registry::open(&path, 1 << 20)?.checksum();
    assert_eq!(checksum, <[u8; 32]>::from(Sha256::digest(body)));
    assert_eq!(checksum, footer);
    for i in [7, 9, 60, bytes.len() / 2, bytes.len() - 1] {
        bytes[i] ^= 1;
        fs::write(&path, &bytes)?;
        assert!(Registry::open(&path, 1 << 20).is_err());
        bytes[i] ^= 1;
    }
    for len in [0, 8, 100, bytes.len() - 40, bytes.len() - 1] {
        fs::write(&path, &bytes[..len])?;
        assert!(Registry::open(&path, 1 << 20).is_err());
    }
    Ok(())
}

#[test]
fn readers_work_after_the_file_changes_and_on_other_threads() -> Result<()> {
    let (recorder, _) = Recorder::load(INPUT)?;
    let tmp = output("changed")?;
    let path = tmp.0.join("ok.vreg");
    recorder.export(&path, 3)?;
    let dag = Registry::open(&path, 1 << 20)?.partitions()[0].clone();
    std::thread::scope(|scope| {
        let read = || dag.reader().check();
        let threads: Vec<_> = (0..4).map(|_| scope.spawn(read)).collect();
        threads.into_iter().try_for_each(|t| t.join().unwrap())
    })?;
    // Whatever replaces the contents, reading returns.
    let mut bytes = fs::read(&path)?;
    let mut random = 1u64;
    for _ in 0..200 {
        for _ in 0..20 {
            random = random.wrapping_mul(6364136223846793005).wrapping_add(1);
            let at = (random >> 20) as usize % bytes.len();
            bytes[at] = (random >> 56) as u8;
        }
        fs::write(&path, &bytes)?;
        let mut reader = dag.reader();
        let _ = reader.check();
        for i in 0..dag.units() {
            let _ = reader.unit_nodes(i);
        }
    }
    fs::write(&path, [])?;
    assert!(dag.reader().check().is_err());
    assert!(dag.load(Table::Nodes, 0..1).is_err());
    Ok(())
}

#[test]
fn whole_blocks_preserve_dependencies() -> Result<()> {
    let (mut recorder, _) =
        Recorder::load(&include_bytes!("../../../tests/lean/NestedAdmission.ndjson")[..])?;
    let index = |name| {
        recorder
            .declarations()
            .iter()
            .position(|d| recorder.name(vlean_record::members(d)[0]) == name)
            .unwrap()
    };
    let rose = index("Rose");
    let def = index("Rose.isLeaf");
    let user = index("Rose.leaf_isLeaf");
    let groups = [vec![rose], vec![def, user], vec![rose]].map(|indices| Job { indices, rows: 0 });
    assert!(recorder.emit(&[user, def]).is_err());
    let certs = recorder.record(&groups, 2, |_, cert| {
        vlean_refcheck::check(cert)?;
        Ok(cert.clone())
    })?;
    assert_eq!(certs[0].output, certs[2].output);
    assert_eq!(certs[1].output, recorder.emit(&[def, user]).unwrap());
    Ok(())
}

#[test]
fn partitions_preserve_units_and_keep_separate_namespaces() -> Result<()> {
    let dir = output("partitions")?;
    let (mut recorder, _) = Recorder::load(INPUT)?;
    let n = recorder.declarations().len();
    let size = n.div_ceil(2) + 1;
    assert!(size < n);
    let path = dir.0.join("two.vreg");
    assert!(recorder.export_partitioned(&path, 3, 0, 0).is_err());
    let stats = recorder.export_partitioned(&path, 3, size, u64::MAX)?;
    let other = dir.0.join("serial.vreg");
    recorder.export_partitioned(&other, 1, size, 0)?;
    let bytes = fs::read(&path)?;
    assert_eq!(bytes, fs::read(&other)?);
    let mut reg = Registry::open(&path, 1 << 24)?;
    assert_eq!(reg.stats(), &stats);
    assert_eq!(reg.checksum(), bytes[bytes.len() - 32..]);
    assert_eq!(reg.input_sha256(), recorder.input_sha256());
    assert_eq!(reg.partition_size(), size);
    assert_eq!(reg.partitions().len(), 2);
    let mut crosses = false;
    let mut ids = HashSet::new();
    let mut rows = HashSet::new();
    for graph in reg.partitions() {
        graph.reader().check()?;
        let data = graph.load(Table::UnitNodes, 0..graph.table(Table::UnitNodes).count)?;
        let mut reader = graph.reader();
        for j in 0..graph.units() {
            let at = reader.unit(j)?.nodes.start;
            for (k, node) in reader.unit_nodes(j)?.into_iter().enumerate() {
                assert_eq!(data.get(at as usize + k, 0), node);
            }
        }
    }
    for i in 0..n {
        let term = reg.read(i, 1 << 24)?;
        assert_eq!(term.partition, i / size);
        assert_eq!(term.certificate, recorder.emit(&[i])?);
        compare_with_replay(&term)?;
        let mut nodes = Vec::new();
        reg.visit_node_ids(i, 1 << 24, |id| nodes.push(id))?;
        assert_eq!(nodes, term.nodes);
        assert_eq!(term.rules, reg.rule_ids(i, 1 << 24)?);
        if i >= size {
            assert!(nodes.iter().all(|&id| id >= reg.partitions()[0].nodes()));
            assert!(term
                .rules
                .iter()
                .all(|&id| id >= reg.partitions()[0].rows()));
            let mut reader = reg.partitions()[1].reader();
            for premise in (0..term.premises.len()).flat_map(|row| term.premises.row(row)) {
                if let Provider::Import { symbol, .. } = premise.provider {
                    crosses |= reader.symbol_unit(symbol)?.is_none();
                }
            }
        }
        ids.extend(nodes);
        rows.extend(term.rules);
    }
    assert!(crosses);
    assert_eq!(stats.unique_nodes, ids.len() as u64);
    assert_eq!(stats.unique_rules, rows.len() as u64);
    assert_eq!(reg.read(0, 1 << 24)?.partition, 0);
    let flat = dir.0.join("flat.vreg");
    let single = recorder.export_partitioned(&flat, 2, n, u64::MAX)?;
    assert_eq!(single.occurrences, stats.occurrences);
    assert!(single.unique_nodes < stats.unique_nodes);
    assert_eq!(&fs::read(&flat)?[..8], b"VLEANDG1");
    assert!(vlean_dag::Dag::open(&path, 1 << 24).is_err());

    let second = reg.partitions()[1].file_offset() as usize;
    // Read each embedded graph by itself, then compare the footer against
    // an independent calculation over the original ordered digests.
    use sha2::{Digest, Sha256};
    let mut hash = Sha256::new_with_prefix(&bytes[..56]);
    for part in [&bytes[56..second], &bytes[second..bytes.len() - 32]] {
        fs::write(&other, part)?;
        let graph = vlean_dag::Dag::open(&other, 1 << 24)?;
        graph.reader().check()?;
        hash.update(graph.checksum());
    }
    assert_eq!(reg.checksum(), <[u8; 32]>::from(hash.finalize()));
    for offset in [0, 8, 16, 24, 56, second - 1, second + 18, bytes.len() - 1] {
        let mut bad = bytes.clone();
        bad[offset] ^= 1;
        fs::write(&other, bad)?;
        assert!(Registry::open(&other, 1 << 24).is_err());
    }
    for end in [0, 56, second, bytes.len() - 32, bytes.len() - 1] {
        fs::write(&other, &bytes[..end])?;
        assert!(Registry::open(&other, 1 << 24).is_err());
    }
    Ok(())
}

#[test]
fn partition_size_is_independent_of_index_storage() -> Result<()> {
    let dir = output("flags")?;
    let run = |name: &str, flags: &[&str]| {
        std::process::Command::new(env!("CARGO_BIN_EXE_vlean-record"))
            .arg(concat!(
                env!("CARGO_MANIFEST_DIR"),
                "/../../tests/lean/InitSelected.ndjson"
            ))
            .arg(dir.0.join(name))
            .arg("2")
            .args(flags)
            .output()
    };
    for bad in [
        &["--partition-size", "0"][..],
        &["--partition-size"],
        &["--partition-size", "3", "--partition-size", "all"],
        &["--bare", "--bare"],
        &["--bare", "--standalone"],
    ] {
        assert!(!run("bad", bad)?.status.success());
    }
    for (name, flags) in [
        ("a", ["--partition-size", "3", "--index-mib", "0"]),
        ("b", ["--index-mib", "128", "--partition-size", "3"]),
    ] {
        let output = run(name, &flags)?;
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
    }
    assert_eq!(fs::read(dir.0.join("a"))?, fs::read(dir.0.join("b"))?);
    assert!(run("one", &["--partition-size", "all", "--bare"])?
        .status
        .success());
    vlean_dag::Dag::open(&dir.0.join("one"), 1 << 24)?;
    Ok(())
}

#[test]
fn selected_units_keep_their_imports_and_get_dense_indices() -> Result<()> {
    let tmp = output("selected")?;
    let (mut recorder, _) = Recorder::load(INPUT)?;
    let n = recorder.declarations().len();
    // Leave gaps, also at the start, and end with the last unit.
    let units: Vec<_> = (0..n).rev().step_by(2).filter(|&i| i > 0).collect();
    let units: Vec<_> = units.into_iter().rev().collect();
    assert!(units.len() > 2 && units.len() < n - 1);
    let list = tmp.0.join("units");
    let lines: Vec<_> = units.iter().map(usize::to_string).collect();
    fs::write(&list, lines.join("\n") + "\n")?;
    for size in [2, usize::MAX] {
        let serial = tmp.0.join("serial.vreg");
        let stats = recorder.export_selected(&serial, &units, 1, size, u64::MAX)?;
        let expected = fs::read(&serial)?;
        let partition_size = if size == 2 { "2" } else { "all" };
        for (workers, pools) in [("1", "1"), ("3", "1"), ("4", "2")] {
            let path = tmp.0.join("cli.vreg");
            let result = std::process::Command::new(env!("CARGO_BIN_EXE_vlean-record"))
                .arg(concat!(
                    env!("CARGO_MANIFEST_DIR"),
                    "/../../tests/lean/InitSelected.ndjson"
                ))
                .arg(&path)
                .args([workers, "--partition-size", partition_size, "--units"])
                .arg(&list)
                .args((workers == "4").then_some("--bare"))
                .env("VLEAN_RECORD_PARTITION_JOBS", pools)
                .output()?;
            let log = String::from_utf8_lossy(&result.stderr);
            assert!(result.status.success(), "{log}");
            assert!(fs::read(&path)? == expected, "{size} {workers} {pools}");
            fs::remove_file(&path)?;
        }
        let mut reg = Registry::open(&serial, 1 << 24)?;
        assert_eq!(reg.input_sha256(), recorder.input_sha256());
        assert_eq!(reg.stats(), &stats);
        assert_eq!(reg.partitions().len(), units.len().div_ceil(size));
        assert_eq!(reg.roots().len(), units.len());
        for graph in reg.partitions() {
            graph.reader().check()?;
        }
        let mut outside = false;
        for (k, &i) in units.iter().enumerate() {
            let names: Vec<_> = vlean_record::members(&recorder.declarations()[i])
                .into_iter()
                .map(|c| recorder.name(c))
                .collect();
            assert_eq!(reg.roots()[k].names, names);
            let term = reg.read(k, 1 << 24)?;
            assert_eq!(term.certificate, recorder.emit(&[i])?);
            compare_with_replay(&term)?;
            let mut reader = reg.partitions()[term.partition].reader();
            for premise in (0..term.premises.len()).flat_map(|row| term.premises.row(row)) {
                if let Provider::Import { symbol, .. } = premise.provider {
                    outside |= reader.symbol_unit(symbol)?.is_none();
                }
            }
        }
        assert!(outside, "no unit imports an unselected declaration");
        fs::remove_file(&serial)?;
    }
    // Selecting everything is the ordinary export.
    let (all, plain) = (tmp.0.join("all.vreg"), tmp.0.join("plain.vreg"));
    let every: Vec<_> = (0..n).collect();
    let stats = recorder.export_selected(&all, &every, 3, 3, u64::MAX)?;
    assert_eq!(recorder.export_partitioned(&plain, 3, 3, u64::MAX)?, stats);
    assert_eq!(fs::read(&all)?, fs::read(&plain)?);
    Ok(())
}

#[test]
fn invalid_selections_are_refused_before_any_output() -> Result<()> {
    let tmp = output("bad-selection")?;
    let (recorder, _) = Recorder::load(INPUT)?;
    let n = recorder.declarations().len();
    let path = tmp.0.join("graph.vreg");
    for units in [&[][..], &[1, 1], &[2, 1], &[0, n]] {
        assert!(recorder
            .export_selected(&path, units, 2, 2, u64::MAX)
            .is_err());
        assert!(!path.exists());
    }
    let list = tmp.0.join("units");
    let run = |flags: &[&std::ffi::OsStr]| {
        std::process::Command::new(env!("CARGO_BIN_EXE_vlean-record"))
            .arg(concat!(
                env!("CARGO_MANIFEST_DIR"),
                "/../../tests/lean/InitSelected.ndjson"
            ))
            .arg(&path)
            .arg("2")
            .args(flags)
            .output()
    };
    let flag = std::ffi::OsStr::new("--units");
    let outside = format!("0\n{n}\n");
    for (text, message) in [
        ("", "at least one index"),
        ("1\n1\n", "strictly increasing"),
        ("2\n1\n", "strictly increasing"),
        ("1\n\n2\n", "expected a unit index"),
        ("-1\n", "expected a unit index"),
        ("1 2\n", "expected a unit index"),
        (&outside, "outside the export"),
    ] {
        fs::write(&list, text)?;
        let result = run(&[flag, list.as_os_str()])?;
        let log = String::from_utf8_lossy(&result.stderr);
        assert!(!result.status.success(), "{text:?}");
        assert!(log.contains(message), "{text:?}: {log}");
        assert!(!path.exists());
    }
    fs::write(&list, "1\n")?;
    let missing = tmp.0.join("missing");
    for flags in [
        &[flag][..],
        &[flag, missing.as_os_str()],
        &[flag, list.as_os_str(), flag, list.as_os_str()],
    ] {
        assert!(!run(flags)?.status.success());
        assert!(!path.exists());
    }
    Ok(())
}
