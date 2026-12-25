use eyre::Result;
use std::{fs, path::PathBuf};
use vlean_record::{Job, Recorder, Registry};

const INPUT: &[u8] = include_bytes!("../../../tests/lean/InitSelected.ndjson");

struct Output(PathBuf);
impl Drop for Output {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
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

#[test]
fn registry_round_trip_and_corruption() -> Result<()> {
    use sha2::{Digest, Sha256};
    let (mut recorder, _) = Recorder::load(INPUT)?;
    let tmp = std::env::temp_dir().join(format!("vlean-record-{}", std::process::id()));
    fs::create_dir(&tmp)?;
    let tmp = Output(tmp);
    let path = tmp.0.join("ok.vreg");
    let stats = recorder.export(&path, 3)?;
    assert!(recorder.export(&path, 2).is_err());
    let serial = tmp.0.join("serial.vreg");
    assert_eq!(recorder.export(&serial, 1)?, stats);
    assert_eq!(fs::read(&path)?, fs::read(&serial)?);
    let mut reg = Registry::open(&path, 1 << 20)?;
    assert_eq!(reg.input_sha256(), <[u8; 32]>::from(Sha256::digest(INPUT)));
    assert_eq!(recorder.input_sha256(), reg.input_sha256());
    let n = recorder.declarations().len();
    assert_eq!(reg.roots().len(), n);
    assert_eq!(reg.stats(), &stats);
    let mut distinct = std::collections::HashSet::new();
    assert!(reg.visit_rule_ids(n, u64::MAX, |_| unreachable!()).is_err());
    for i in 0..n {
        assert!(reg.visit_rule_ids(i, 1, |_| unreachable!()).is_err());
        let mut ids = Vec::new();
        reg.visit_rule_ids(i, 1 << 27, |id| ids.push(id))?;
        assert!(reg.read(i, 1).is_err());
        let d = reg.read(i, 1 << 27)?;
        assert_eq!(ids, d.rules);
        assert_eq!(d.certificate, recorder.emit(&[i]).unwrap());
        assert_eq!(reg.rule_ids(i, 1 << 27)?, d.rules);
        assert_eq!(d.dependencies()?.len(), d.rules.len());
        distinct.extend(d.rules);
    }
    assert_eq!(distinct.len() as u64, stats.unique_rules);
    assert!(stats.occurrences > stats.unique_rules);
    assert!(reg.read(n, u64::MAX).is_err());
    assert!(Registry::open(&path, 1).is_err());
    let mut bytes = fs::read(&path)?;
    let (body, footer) = bytes.split_at(bytes.len() - 32);
    assert_eq!(reg.checksum(), <[u8; 32]>::from(Sha256::digest(body)));
    assert_eq!(reg.checksum(), footer);
    for i in [7, 9, bytes.len() - 1] {
        bytes[i] ^= 1;
        fs::write(&path, &bytes)?;
        assert!(Registry::open(&path, 1 << 20).is_err());
        bytes[i] ^= 1;
    }
    let failed = tmp.0.join("failed.vreg");
    fs::write(&failed, &bytes[..bytes.len() - 40])?;
    assert!(Registry::open(&failed, 1 << 20).is_err());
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
