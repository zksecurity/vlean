//! Predict an initial cut from the DAG. No estimate here can admit a batch.
//! Scan the two dominant costs, rule tables and expression stores, then leave
//! headroom for generated tables such as Poseidon2. If a candidate misses,
//! ordinary sizing still finds a prefix that fits.
//! The link hashes depend only on the boundary, so they are counted exactly and
//! need no headroom: only a cut that would miss changes, and with it the layout
//! from there on.
use super::*;
use vlean_dag::{Dag, ExpressionTag, StoreKind};

/// Skip the extra scan on small partitions. Bound the scratch space of a scan,
/// including the expression and boundary bitsets. Fall back to the row target on larger files.
pub(super) fn useful(dag: &Dag, capacity: u64) -> bool {
    if dag.nodes() < capacity / 400 {
        return false;
    }
    let bytes = |t| {
        let table = dag.table(t);
        table.count.saturating_mul(table.stride() as u64)
    };
    let bits = |t| dag.table(t).count.div_ceil(64).saturating_mul(8);
    let scratch = bytes(Table::Nodes)
        .saturating_add(bytes(Table::Expressions))
        .saturating_add(bits(Table::Expressions))
        .saturating_add(bits(Table::Imports))
        .saturating_add(bits(Table::Symbols));
    scratch <= scratch_limit(capacity)
}

fn scratch_limit(capacity: u64) -> u64 {
    // A partition containing thousands of large terms can exceed 768 MiB.
    // These buffers are released before assembly. Stay inside the half
    // planning reservation used by prefetch. Budget two bytes
    // per cell for the scan to leave room for the reader and row counters.
    capacity.saturating_mul(2).clamp(1 << 20, 2 << 30)
}

fn padded_cells(rows: &[u64], kernel: &Kernel) -> u64 {
    rows.iter()
        .zip(&kernel.vk().inner.per_air)
        .filter(|(n, _)| **n != 0)
        .map(|(&n, air)| n.max(2).next_power_of_two() * air.params.width.common_main as u64)
        .sum()
}

fn expression_table(tag: u64) -> Result<usize> {
    use ExpressionTag::*;
    Ok(match ExpressionTag::from_code(tag)? {
        Bvar => 0,
        Sort | Nat | Str => 1,
        Let | Proj => 3,
        _ => 2,
    })
}

/// The declarations that a prefix imports and exports, as assembly counts them.
struct Boundary {
    /// Rows of `Imports` that were read.
    seen: Vec<u64>,
    /// Symbols that the prefix imports or exports.
    symbols: Vec<u64>,
    imports: usize,
    exports: usize,
}

impl Boundary {
    fn new(dag: &Dag) -> Self {
        let set = |table| vec![0; dag.table(table).count.div_ceil(64) as usize];
        Self {
            seen: set(Table::Imports),
            symbols: set(Table::Symbols),
            imports: 0,
            exports: 0,
        }
    }

    fn insert(set: &mut [u64], id: u64) -> Result<bool> {
        let word = set
            .get_mut((id / 64) as usize)
            .ok_or_eyre("invalid boundary id")?;
        let new = *word >> (id % 64) & 1 == 0;
        *word |= 1 << (id % 64);
        Ok(new)
    }

    /// Add the next unit, given by its position in the partition. A declaration that an
    /// earlier unit of the prefix exports is not imported.
    fn add(&mut self, reader: &mut Reader, unit: u64) -> Result<()> {
        let parts = reader.unit(unit)?;
        for import in reader.values(Table::UnitImports, parts.imports)? {
            if Self::insert(&mut self.seen, import)? {
                let symbol = reader.object(Table::Imports, import)?[0];
                self.imports += usize::from(Self::insert(&mut self.symbols, symbol)?);
            }
        }
        for symbol in reader.values(Table::UnitExports, parts.exports)? {
            Self::insert(&mut self.symbols, symbol)?;
            self.exports += 1;
        }
        Ok(())
    }
}

/// The end of the first candidate and its predicted cells. `published` is the number of
/// declarations before the first unit.
pub(super) fn select(
    rows: &mut Rows,
    kernel: &Kernel,
    capacity: u64,
    published: usize,
) -> Result<(usize, u64)> {
    let dag = rows.reader.dag().clone();
    let nodes = dag.load(Table::Nodes, 0..dag.nodes())?;
    let index = vlean_record::assemble::ShapeIndex::new(dag.shapes());
    let expressions = dag.load(Table::Expressions, 0..dag.table(Table::Expressions).count)?;
    let mut seen = vec![0u64; expressions.len().div_ceil(64)];
    let rules = dag
        .shapes()
        .iter()
        .map(|rule| kernel.rule_air(&rule.rule))
        .collect::<Vec<_>>();
    let tags = [
        "expression-0",
        "expression-1",
        "expression-2",
        "expression-3",
    ]
    .map(|name| kernel.rule_air(name).expect("expression table"));
    let mut counts = vec![0u64; kernel.vk().inner.per_air.len()];
    let mut boundary = Boundary::new(&dag);
    let mut last = 0;
    for unit in rows.start..rows.end {
        rows.extend(|id| {
            ensure!(id < nodes.len(), "invalid derivation id");
            let row = nodes.get(id, 0);
            let shape = index.lookup(dag.shapes(), row);
            if let Some(air) = rules.get(shape).ok_or_eyre("invalid rule row")? {
                counts[*air] += 1;
            }
            Ok(())
        })?;
        let i =
            (unit - rows.base) as u64 * StoreKind::ALL.len() as u64 + StoreKind::Expressions.code();
        let [_, _, lo] = rows.reader.record(Table::UnitStores, i)?;
        let [_, _, hi] = rows.reader.record(Table::UnitStores, i + 1)?;
        ensure!(
            lo <= hi && hi <= dag.table(Table::UnitObjects).count,
            "invalid expression range"
        );
        for at in (lo..hi).step_by(NODES) {
            for id in rows
                .reader
                .values(Table::UnitObjects, at..hi.min(at + NODES as u64))?
            {
                ensure!(id < expressions.len() as u64, "invalid expression id");
                let (word, bit) = (&mut seen[(id / 64) as usize], 1u64 << (id % 64));
                if *word & bit == 0 {
                    *word |= bit;
                    let tag = expression_table(expressions.get(id as usize, 0))?;
                    counts[tags[tag]] += 1;
                }
            }
        }
        boundary.add(&mut rows.reader, (unit - rows.base) as u64)?;
        let hashes = kernel.link_hashes(published, boundary.imports, boundary.exports);
        let cells = padded_cells(&counts, kernel);
        // Power-of-two jumps can put the next whole unit well beyond the
        // target. Always let exact measurement try at least one unit.
        if unit > rows.start && (cells > capacity * 9 / 10 || hashes > kernel.link_limit) {
            return Ok((unit, last));
        }
        last = cells;
    }
    Ok((rows.end, last))
}

#[cfg(test)]
mod tests {
    use super::*;
    use vlean_record::Recorder;

    #[test]
    fn scratch_budget_is_bounded_even_for_unusual_device_sizes() {
        assert_eq!(scratch_limit(1), 1 << 20);
        assert_eq!(scratch_limit(100_000_000), 200_000_000);
        assert_eq!(scratch_limit(u64::MAX), 2 << 30);
    }

    #[test]
    fn forecast_keeps_whole_units_and_the_exact_row_counts() -> Result<()> {
        let path = std::env::temp_dir().join(format!("vlean-forecast-{}.vreg", std::process::id()));
        let _ = fs::remove_file(&path);
        let fixture = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/lean/PhaseA.ndjson");
        let (recorder, _) = Recorder::load(fs::File::open(fixture)?)?;
        recorder.export_partitioned(&path, 2, 4, u64::MAX)?;
        let registry = Registry::open(&path, DIRECTORY_LIMIT)?;
        fs::remove_file(path)?;
        let mut kernel = Kernel::new();
        let dag = &registry.partitions()[1];
        assert!(useful(dag, 1));
        assert!(!useful(dag, u64::MAX));
        for start in [0, 1, 4, 5, 8, 9] {
            let mut rows = Rows::new(&registry, start)?;
            let mut plain = Rows::new(&registry, start)?;
            let (end, cells) = select(&mut rows, &kernel, 1, start)?;
            assert_eq!(end, start + 1);
            assert!(cells > 0);
            let last = plain.last_within(u64::MAX)?;
            assert_eq!(rows.last_within(u64::MAX)?, last);
            assert_eq!(rows.totals, plain.totals);
            let mut rows = Rows::new(&registry, start)?;
            let (end, whole) = select(&mut rows, &kernel, 1 << 48, start)?;
            assert_eq!(end, last);
            assert!(whole >= cells);
            assert_eq!(rows.totals, plain.totals);

            // The boundary is the one of the assembled batch, for every prefix.
            let mut boundary = Boundary::new(rows.reader.dag());
            let mut hashes = vec![];
            for end in start + 1..=last {
                boundary.add(&mut plain.reader, (end - 1 - rows.base) as u64)?;
                let batch = assemble(&registry, start..end)?;
                let counts = (batch.imports.len(), batch.exports.len());
                assert_eq!((boundary.imports, boundary.exports), counts);
                hashes.push(kernel.link_hashes(start, counts.0, counts.1));
            }
            // Cut at the last prefix within the limit, or after one unit.
            for limit in hashes.iter().flat_map(|&hashes| [hashes - 1, hashes]) {
                kernel.link_limit = limit;
                let mut rows = Rows::new(&registry, start)?;
                let (end, _) = select(&mut rows, &kernel, 1 << 48, start)?;
                let fitting = hashes.iter().take_while(|&&hashes| hashes <= limit).count();
                assert_eq!(end, start + fitting.max(1));
            }
            kernel.link_limit = u64::MAX;
        }
        Ok(())
    }
}
