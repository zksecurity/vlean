//! Exercise the published bytes independently of the current writer.
use sha2::{Digest, Sha256};
use std::path::Path;
use vlean_dag::{Library, Table};

#[test]
fn standalone_recording_binds_the_original_export() -> eyre::Result<()> {
    use std::{fs, io::Read};
    let graph = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/data/PhaseA-3.vreg");
    let input = include_bytes!("../../../tests/lean/PhaseA.ndjson");
    let path = std::env::temp_dir().join(format!("vlean-standalone-{}.vreg", std::process::id()));
    vlean_dag::write_standalone(&path, input, fs::File::open(&graph)?)?;
    let original = Library::open(&graph, 1 << 20)?;
    let packaged = Library::open(&path, 1 << 20)?;
    let error = vlean_dag::FollowingLibrary::open(&path, 1 << 20, std::time::Duration::ZERO)
        .err()
        .unwrap();
    assert!(error.to_string().contains("--bare"), "{error}");
    assert_eq!(original.checksum(), packaged.checksum());
    assert_eq!(original.partitions().len(), packaged.partitions().len());
    for (a, b) in original.partitions().iter().zip(packaged.partitions()) {
        assert_eq!(a.checksum(), b.checksum());
        b.reader().check()?;
    }
    let (mut reader, standalone) = vlean_dag::export_reader(fs::File::open(&path)?)?;
    assert!(standalone);
    let mut source = Vec::new();
    reader.read_to_end(&mut source)?;
    assert_eq!(source, input);
    let bytes = fs::read(&path)?;
    for i in [8, 15, 16, 16 + input.len(), bytes.len() - 1] {
        let mut bad = bytes.clone();
        bad[i] ^= 1;
        fs::write(&path, bad)?;
        let error = Library::open(&path, 1 << 20).err().unwrap();
        if i == 16 {
            assert!(error.to_string().contains("another export"), "{error}");
        }
    }
    for n in [8, 15, 16, input.len(), bytes.len() - 1] {
        fs::write(&path, &bytes[..n])?;
        assert!(Library::open(&path, 1 << 20).is_err());
    }
    fs::remove_file(path)?;
    Ok(())
}

#[test]
fn read_partitioned_phase_a() -> eyre::Result<()> {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/data/PhaseA-3.vreg");
    let library = Library::open(&path, 1 << 20)?;
    let input = include_bytes!("../../../tests/lean/PhaseA.ndjson");
    assert_eq!(
        library.input_sha256(),
        <[u8; 32]>::from(Sha256::digest(input))
    );
    let expected = [
        (56, "baseP", 35, 36, 37),
        (5720, "deltaId", 52, 91, 78),
        (12728, "useAxiom", 21, 27, 20),
        (16920, "throughLet", 16, 16, 15),
    ];
    assert_eq!(library.partitions().len(), expected.len());
    for (graph, (offset, name, nodes, uses, premises)) in library.partitions().iter().zip(expected)
    {
        graph.reader().check()?;
        assert_eq!(graph.file_offset(), offset);
        assert_eq!(graph.reader().unit_names(0)?, [name]);
        assert_eq!(graph.nodes(), nodes);
        assert_eq!(graph.table(Table::Premises).count, premises);
        let packed = graph.load(Table::UnitNodes, 0..uses)?;
        assert_eq!(packed.widths(), [1]);
        let mut reader = graph.reader();
        let mut ids = Vec::new();
        for i in 0..graph.units() {
            ids.extend(reader.unit_nodes(i)?.into_iter().map(|n| n as u8));
        }
        assert_eq!(packed.bytes(), ids);
    }
    let mut second = library.partitions()[1].reader();
    assert_eq!(second.symbol_unit(0)?, Some(0));
    assert_eq!(second.symbol_unit(1)?, None);
    Ok(())
}

#[test]
fn follow_while_recording() -> eyre::Result<()> {
    use std::{fs, io::Write, time::Duration};
    use vlean_dag::FollowingLibrary;
    let bytes = include_bytes!("data/PhaseA-3.vreg");
    let path = std::env::temp_dir().join(format!("vlean-follow-{}.vreg", std::process::id()));
    let mut output = fs::File::create_new(&path)?;
    // The writer initially reserves all table bytes, but not the checksum.
    output.write_all(&bytes[..5720 - 32])?;
    let reader = FollowingLibrary::open(&path, 1 << 20, Duration::ZERO)?;
    assert_eq!((reader.units(), reader.partition_size()), (10, 3));
    assert!(reader.partition(0).is_err());
    output.write_all(&bytes[5720 - 32..5720])?;
    assert_eq!(reader.partition(0)?.reader().unit_names(0)?, ["baseP"]);
    assert!(reader.partition(1).is_err());
    assert!(Library::open(&path, 1 << 20).is_err());
    let last = bytes.len() - 32;
    output.write_all(&bytes[5720..last])?;
    assert_eq!(reader.partition(3)?.reader().unit_names(0)?, ["throughLet"]);
    assert!(reader.partition(4).is_err());
    assert!(reader.finish().is_err());
    output.write_all(&bytes[last..])?;
    let complete = Library::open(&path, 1 << 20)?;
    assert_eq!(reader.finish()?, complete.checksum());
    assert_eq!(reader.input_sha256(), complete.input_sha256());
    for (i, dag) in complete.partitions().iter().enumerate() {
        assert_eq!(reader.partition(i)?.checksum(), dag.checksum());
    }
    output.write_all(&[0])?;
    assert!(reader.finish().is_err());
    for position in [24, 5720 - 1, last] {
        let mut bad = bytes.to_vec();
        bad[position] ^= 1;
        fs::write(&path, bad)?;
        let reader = FollowingLibrary::open(&path, 1 << 20, Duration::ZERO)?;
        if position == last {
            assert!(reader.partition(3).is_ok());
        } else {
            assert!(reader.partition(0).is_err());
        }
        assert!(reader.finish().is_err());
    }
    fs::remove_file(path)?;
    Ok(())
}

#[test]
fn cancel_a_pending_partition_and_resume() -> eyre::Result<()> {
    use std::{
        fs,
        io::Write,
        sync::atomic::{AtomicBool, Ordering},
        time::Duration,
    };
    use vlean_dag::FollowingLibrary;
    let bytes = include_bytes!("data/PhaseA-3.vreg");
    let path = std::env::temp_dir().join(format!("vlean-cancel-{}.vreg", std::process::id()));
    let mut file = fs::File::create_new(&path)?;
    let cancel = AtomicBool::new(true);
    let timeout = Duration::from_secs(5);
    assert!(FollowingLibrary::open_interruptible(&path, 1 << 20, timeout, &cancel).is_err());
    file.write_all(&bytes[..5720])?;
    let reader = FollowingLibrary::open(&path, 1 << 20, timeout)?;
    cancel.store(false, Ordering::Relaxed);
    std::thread::scope(|scope| {
        let second = scope.spawn(|| reader.partition_interruptible(1, &cancel));
        std::thread::sleep(Duration::from_millis(50));
        cancel.store(true, Ordering::Relaxed);
        let err = second.join().unwrap().err().unwrap();
        assert!(err.to_string().contains("cancelled"));
    });
    let last = bytes.len() - 32;
    std::thread::scope(|scope| -> eyre::Result<()> {
        let later = scope.spawn(|| reader.partition(3));
        std::thread::sleep(Duration::from_millis(50));
        file.write_all(&bytes[5720..last])?;
        assert_eq!(later.join().unwrap()?.file_offset(), 16920);
        Ok(())
    })?;
    assert!(reader.finish_interruptible(&cancel).is_err());
    file.write_all(&bytes[last..])?;
    assert_eq!(reader.finish()?, Library::open(&path, 1 << 20)?.checksum());
    fs::remove_file(path)?;
    Ok(())
}
