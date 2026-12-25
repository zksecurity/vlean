use eyre::Result;
use std::{fs, path::PathBuf};
use vlean_record::{Archive, Job, Recorder};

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
fn archive_round_trip_and_corruption() -> Result<()> {
    use sha2::{Digest, Sha256};
    let (recorder, _) = Recorder::load(INPUT)?;
    let tmp = std::env::temp_dir().join(format!("vlean-record-{}", std::process::id()));
    fs::create_dir(&tmp)?;
    let tmp = Output(tmp);
    let path = tmp.0.join("ok");
    let jobs = jobs(recorder.declarations().len());
    recorder.export(&jobs, 2, None, &path)?;
    assert!(recorder.export(&jobs, 2, None, &path).is_err());
    let archive = Archive::open(&path)?;
    assert_eq!(
        archive.input_sha256(),
        <[u8; 32]>::from(Sha256::digest(INPUT))
    );
    assert_eq!(archive.batches().len(), jobs.len());
    for (i, batch) in archive.batches().iter().enumerate() {
        assert_eq!(batch.indices, jobs[i].indices);
        assert!(archive.read(i, batch.bytes - 1).is_err());
        let cert = archive.read(i, batch.bytes)?;
        vlean_refcheck::check(&cert)?;
    }
    assert!(archive.read(jobs.len(), u64::MAX).is_err());
    let manifest = path.join("manifest.json");
    let mut data: serde_json::Value = serde_json::from_slice(&fs::read(&manifest)?)?;
    data["batches"][0]["sha256"][0] = (archive.batches()[0].sha256[0] ^ 1).into();
    fs::write(&manifest, serde_json::to_vec(&data)?)?;
    assert!(Archive::open(&path)?.read(0, u64::MAX).is_err());
    data["version"] = 2.into();
    fs::write(&manifest, serde_json::to_vec(&data)?)?;
    assert!(Archive::open(&path).is_err());
    fs::write(path.join("0.bin"), b"")?;
    assert!(archive.read(0, u64::MAX).is_err());
    let failed = tmp.0.join("failed");
    assert!(recorder.export(&jobs, 2, Some(0), &failed).is_err());
    assert!(Archive::open(&failed).is_err());
    Ok(())
}

#[test]
fn groups_cover_whole_blocks_and_preserve_dependencies() -> Result<()> {
    let (mut recorder, meta) =
        Recorder::load(&include_bytes!("../../../tests/lean/NestedAdmission.ndjson")[..])?;
    let n = recorder.declarations().len();
    assert!(meta.groups(0).is_err());
    assert_eq!(meta.groups(u64::MAX)?.len(), 1);
    let groups = meta.groups(100)?;
    assert!(groups.len() > 1);
    assert!(groups
        .iter()
        .flat_map(|job| job.indices.iter().copied())
        .eq(0..n));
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
