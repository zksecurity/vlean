use super::*;
use crate::{
    registry::encode::{encode, Shapes},
    Recorder,
};
use rustc_hash::FxHasher;
use std::{collections::HashSet, path::PathBuf};
use vlean_cert::{AxiomSet, Certificate, NameComponent};
use vlean_dag::{Dag, Writer};
use vlean_refcheck::dependencies::{observe_piece, RowDependencies};

struct Output(PathBuf);

impl Drop for Output {
    fn drop(&mut self) {
        let _ = std::fs::remove_file(&self.0);
    }
}

type Observed = (Certificate, Vec<RowDependencies>);

fn certificates(input: &[u8]) -> Result<Vec<Observed>> {
    let (mut recorder, _) = Recorder::load(input)?;
    (0..recorder.declarations().len())
        .map(|i| {
            let cert = recorder.emit(&[i])?;
            let premises = observe_piece(&cert)?;
            Ok((cert, premises))
        })
        .collect()
}

fn encoded(i: usize, (cert, premises): &Observed, shapes: &mut Shapes) -> Result<Unit> {
    let copy = |row: &RowDependencies| RowDependencies {
        premises: row.premises.clone(),
        imports: row.imports.clone(),
        ..Default::default()
    };
    encode(i, cert, premises.iter().map(copy).collect(), shapes)
}

/// The graph as written by one thread for each list of units.
fn graph(certs: &[Observed], order: &[Vec<usize>], piece: usize) -> Result<(Output, Vec<u8>)> {
    static NEXT: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    let id = NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let name = format!("vlean-intern-{}-{id}", std::process::id());
    let output = Output(std::env::temp_dir().join(name));
    let interner = Interner::with_piece(&std::env::temp_dir(), 1 << 20, piece)?;
    // Small pieces also divide units between threads.
    interner.stage.idle.store(3, Relaxed);
    std::thread::scope(|scope| {
        let work = |units| -> Result<()> {
            let mut shapes = Shapes::default();
            let mut worker = interner.worker();
            for &i in units {
                let unit = encoded(i, &certs[i], &mut shapes)?;
                worker.unit(i, &[format!("unit {i}")], &unit)?;
            }
            worker.finish()
        };
        let threads: Vec<_> = order.iter().map(|o| scope.spawn(move || work(o))).collect();
        threads.into_iter().try_for_each(|t| t.join().unwrap())
    })?;
    interner.finish(Writer::create(&output.0)?, [3; 32], order.len())?;
    let bytes = std::fs::read(&output.0)?;
    Ok((output, bytes))
}

/// Pieces of one record or node make each unit span many runs. Runs without
/// new records of some table still have to continue at the right position.
#[test]
fn arrival_threads_and_pieces_do_not_change_the_file() -> Result<()> {
    for input in [
        &include_bytes!("../../../../../tests/lean/InitSelected.ndjson")[..],
        include_bytes!("../../../../../tests/lean/NestedAdmission.ndjson"),
    ] {
        let certs = certificates(input)?;
        let n = certs.len();
        let (_output, expected) = graph(&certs, &[(0..n).collect()], PIECE)?;
        let backwards = vec![(0..n).rev().collect()];
        let split: Vec<Vec<_>> = (0..3)
            .map(|t| (0..n).rev().filter(|i| i * 7 % 3 == t).collect())
            .collect();
        let halves = vec![(n / 2..n).collect(), (0..n / 2).collect()];
        for order in [backwards, split, halves] {
            // Single records are slow, so only with several threads.
            let pieces = if order.len() == 3 {
                [1, PIECE]
            } else {
                [200, PIECE]
            };
            for piece in pieces {
                let (_output, bytes) = graph(&certs, &order, piece)?;
                assert!(bytes == expected, "{order:?} with pieces of {piece}");
            }
        }
    }
    Ok(())
}

/// A name component is the number zero and a text, so a list of the first
/// digest and another one can have the same numbers as a name.
#[test]
fn lists_with_equal_numbers_are_one_list() -> Result<()> {
    const DIGESTS: u32 = 64;
    let input = include_bytes!("../../../../../tests/lean/InitSelected.ndjson");
    let mut certs = certificates(input)?;
    let digest = |i: u32| [i + 1; 8];
    let set = |id: u32, addresses| AxiomSet {
        id: 1000 + u64::from(id),
        digest: digest(id),
        addresses: Some(addresses),
    };
    // The first set gives the digests their IDs.
    let mut sets = vec![set(0, (0..DIGESTS).map(digest).collect())];
    sets.extend((1..DIGESTS).map(|i| set(i, vec![digest(0), digest(i)])));
    let cert = &mut certs[0].0;
    sets.append(&mut cert.stores.axiom_sets);
    cert.stores.axiom_sets = sets;
    let n = certs.len();
    let (output, expected) = graph(&certs, &[(0..n).collect()], PIECE)?;
    let (_output, bytes) = graph(&certs, &[(0..n).rev().collect()], 1)?;
    assert!(bytes == expected);

    let dag = Dag::open(&output.0, 1 << 24)?;
    let mut reader = dag.reader();
    let mut lists = HashSet::new();
    for i in 0..dag.table(Table::Lists).count - 1 {
        assert!(lists.insert(reader.list(i)?), "list {i} is not new");
    }
    let texts: Vec<_> = (0..u64::from(DIGESTS))
        .map(|i| reader.text(i))
        .collect::<Result<_>>()?;
    let names = certs.iter().flat_map(|(cert, _)| &cert.slots.rows);
    let shared = names.filter(|slot| match &slot.node.name_components[..] {
        [NameComponent::Str(name)] => texts[1..].iter().any(|text| *text == name.as_bytes()),
        _ => false,
    });
    assert!(shared.count() > 0);
    reader.check()
}

/// The threads of a divided unit replace its own and those of idle workers.
#[test]
fn helpers_only_replace_idle_workers() -> Result<()> {
    let interner = Interner::with_piece(&std::env::temp_dir(), 1 << 20, 1)?;
    let idle = || interner.stage.idle.load(Relaxed);
    let worker = interner.worker();
    assert!(worker.helpers(100).is_empty());
    for _ in 0..HELPERS + 2 {
        interner.worker().finish()?;
    }
    assert!(worker.helpers(15).is_empty());
    let (first, second) = (worker.helpers(100), worker.helpers(100));
    assert_eq!((first.len(), second.len(), idle()), (HELPERS, 4, 0));
    assert!(worker.helpers(100).is_empty());
    worker.release(first)?;
    worker.release(second)?;
    assert_eq!(idle(), HELPERS + 2);
    Ok(())
}

#[test]
fn incomplete_input_is_an_error() -> Result<()> {
    let certs = certificates(include_bytes!(
        "../../../../../tests/lean/InitSelected.ndjson"
    ))?;
    assert!(graph(&certs, &[vec![0, 2]], PIECE).is_err());
    assert!(graph(&certs, &[vec![0, 1], vec![1]], PIECE).is_err());
    // A worker that is dropped early.
    let dir = std::env::temp_dir();
    let interner = Interner::new(&dir, 1 << 20)?;
    let mut shapes = Shapes::default();
    let unit = encoded(0, &certs[0], &mut shapes)?;
    interner.worker().unit(0, &[], &unit)?;
    let mut worker = interner.worker();
    let unit = encoded(1, &certs[1], &mut Shapes::default())?;
    worker.unit(1, &[], &unit)?;
    worker.finish()?;
    let output = Output(dir.join(format!("vlean-intern-lost-{}", std::process::id())));
    let file = Writer::create(&output.0)?;
    assert!(interner.finish(file, [0; 32], 1).is_err());
    Ok(())
}

/// `INPUT` is an export, `UNIT` a substring of a declaration name and `IDLE`
/// the number of other workers that have finished.
#[test]
#[ignore = "a measurement, run it alone with --nocapture"]
fn large_unit() -> Result<()> {
    let env = |name| std::env::var(name).unwrap();
    let (mut recorder, _) = Recorder::load(std::fs::File::open(env("INPUT"))?)?;
    let find = env("UNIT");
    let i = (0..recorder.declarations().len())
        .rfind(|&i| {
            let members = crate::members(&recorder.declarations()[i]);
            members.iter().any(|c| recorder.name(c).contains(&find))
        })
        .unwrap();
    let cert = recorder.emit(&[i])?;
    let premises = observe_piece(&cert)?;
    drop(recorder);
    println!("{} rows", cert.rules.len());
    let certs = [(cert, premises)];
    for _ in 0..3 {
        let start = std::time::Instant::now();
        let unit = encoded(0, &certs[0], &mut Shapes::default())?;
        let encoded = start.elapsed();
        let interner = Interner::new(&std::env::temp_dir(), u64::MAX)?;
        interner
            .stage
            .idle
            .store(env("IDLE").parse().unwrap(), Relaxed);
        let start = std::time::Instant::now();
        let mut worker = interner.worker();
        worker.unit(0, &["unit".into()], &unit)?;
        worker.finish()?;
        let intern = start.elapsed();
        let output = Output(std::env::temp_dir().join("vlean-intern-large"));
        interner.finish(Writer::create(&output.0)?, [3; 32], 4)?;
        let mut h = FxHasher::default();
        h.write(&std::fs::read(&output.0)?);
        println!(
            "encode {encoded:?}, intern {intern:?}, file {:x}",
            h.finish()
        );
    }
    Ok(())
}
