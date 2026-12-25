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
    let results = recorder.record(&jobs, 3, None, |i, cert| {
        vlean_refcheck::check(cert)?;
        Ok((i, cert.clone()))
    })?;
    assert_eq!(results.len(), jobs.len());
    for (i, result) in results.into_iter().enumerate() {
        let expected = recorder.emit(&jobs[i].indices, None, None).unwrap();
        assert_eq!(result.output, (i, expected));
    }
    Ok(())
}

#[test]
fn invalid_batches_and_limit_failures_do_not_pollute_the_next_call() -> Result<()> {
    let (mut recorder, _) = Recorder::load(INPUT)?;
    let n = recorder.declarations().len();
    assert!(recorder.record(&jobs(n), 0, None, |_, _| Ok(())).is_err());
    for indices in [&[][..], &[n], &[0, 0]] {
        assert!(recorder.emit(indices, None, None).is_err());
    }
    let indices = (0..n).collect::<Vec<_>>();
    let failure = recorder.emit(&indices, Some(0), None).unwrap_err();
    assert!(failure.row_limit_hit);
    assert_eq!(failure.unit_usage, Some((0, 0)));
    let cert = recorder.emit(&indices, None, None).unwrap();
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
    let stats = recorder.export(&path, 3, None)?;
    assert!(recorder.export(&path, 2, None).is_err());
    let serial = tmp.0.join("serial.vreg");
    assert_eq!(recorder.export(&serial, 1, None)?, stats);
    assert_eq!(fs::read(&path)?, fs::read(&serial)?);
    let mut reg = Registry::open(&path, 1 << 20)?;
    assert_eq!(reg.input_sha256(), <[u8; 32]>::from(Sha256::digest(INPUT)));
    let n = recorder.declarations().len();
    assert_eq!(reg.roots().len(), n);
    assert_eq!(reg.stats(), &stats);
    let mut distinct = std::collections::HashSet::new();
    for i in 0..n {
        assert!(reg.read(i, 1).is_err());
        let d = reg.read(i, 1 << 27)?;
        assert_eq!(d.certificate, recorder.emit(&[i], None, None).unwrap());
        assert_eq!(reg.rule_ids(i, 1 << 27)?, d.rules);
        assert_eq!(d.dependencies()?.len(), d.rules.len());
        distinct.extend(d.rules);
    }
    assert_eq!(distinct.len() as u64, stats.unique_rules);
    assert!(stats.occurrences > stats.unique_rules);
    assert!(reg.read(n, u64::MAX).is_err());
    assert!(Registry::open(&path, 1).is_err());
    let mut bytes = fs::read(&path)?;
    for i in [7, 9, bytes.len() - 1] {
        bytes[i] ^= 1;
        fs::write(&path, &bytes)?;
        assert!(Registry::open(&path, 1 << 20).is_err());
        bytes[i] ^= 1;
    }
    let failed = tmp.0.join("failed.vreg");
    assert!(recorder.export(&failed, 3, Some(0)).is_err());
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
    assert!(recorder.emit(&[user, def], None, None).is_err());
    let certs = recorder.record(&groups, 2, None, |_, cert| {
        vlean_refcheck::check(cert)?;
        Ok(cert.clone())
    })?;
    assert_eq!(certs[0].output, certs[2].output);
    assert_eq!(
        certs[1].output,
        recorder.emit(&[def, user], None, None).unwrap()
    );
    Ok(())
}
