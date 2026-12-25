//! Exercise the published bytes independently of the current writer.
use sha2::{Digest, Sha256};
use std::path::Path;
use vlean_dag::{Library, Table};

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
