# The derivation graph format

A file holds the derivations of one library in one or more partitions. The recorder
writes it once. Planners and witness generators read it, on any device, without
the recorder or its certificate types.

A **node** is one derivation step: an exact rule row and the ordered providers
of its premises. A row that is derived in two ways is stored once and has two
nodes. Nodes, rows and the objects they mention are shared within a partition.
The file knows nothing about proof boundaries, row budgets or where a planner
will repeat a step.

## Device interface

Use `Library::open` for both single and partitioned files. Each `Dag` is an
independent set of tables with the same versioned layout. Process partitions in
export order. All IDs, including unit and shape IDs, start over in each graph.
For a stable key within one file use the pair (partition number, local ID).
Keep the whole file checksum with any plan. A new recording can assign new IDs.

For an append-only partitioned file, `FollowingLibrary::open` reads the header
while the recorder is still running. Request `partition(i)` to wait for its
trailing checksum and verify the graph. The recorder can reserve the table
bytes before filling them, so the presence of those bytes alone says nothing
about readiness. Keep completed partitions immutable. Call `finish()` to
check the final length and ordered digest before committing a result for the
whole file. A missing checksum times out and an incorrect one fails immediately.

```rust
use vlean_dag::{Library, Table};

fn upload(path: &std::path::Path, mut send: impl FnMut(usize, u64, usize, &[u8], &[u8]))
    -> eyre::Result<()>
{
    let library = Library::open(path, 1 << 28)?;
    for (partition, dag) in library.partitions().iter().enumerate() {
        let n = dag.table(Table::UnitNodes).count;
        for start in (0..n).step_by(65536) {
            let data = dag.load(Table::UnitNodes, start..n.min(start.saturating_add(65536)))?;
            send(partition, start, data.len(), data.widths(), data.bytes());
        }
    }
    Ok(())
}
```

Pass the record count with the bytes. A table of all zeros has a stride of
zero and can have records even when the byte slice is empty. The slice has
no trailing padding. A device reader using wide loads at the last record must
supply its own padding or use bounded loads.

A partition can feed many K proofs. Keep every unit and every cyclic group
intact when reading the graph. Handle a public import with no local
`SymbolUnits` entry through its name digest in `Symbols` and its interface
in `Imports`. Match the full interface to the exporting declaration before
discharging the import. Numeric symbol IDs do not link partitions.

### Standalone recordings

By default the `vlean-record` CLI writes a `VLEANEX1` wrapper containing
the complete export and its library. The
eight magic bytes are followed by the export length as a little-endian
`u64`, exactly that many NDJSON bytes, then one unmodified `VLEANDG1` or
`VLEANPT1` library through EOF. All graph offsets remain graph-relative.
`Library::open` checks the embedded bytes against the library's input digest
in addition to the usual graph checks. The library checksum stays the same
when the wrapper is added. A consumer that expects a particular theorem
must still check its statement independently.

Use `vlean-record --bare` for `FollowingLibrary`, which reads a partitioned
library while it grows. Standalone recordings appear at the output path only
when complete.

### Compatibility fixture

[`PhaseA-3.vreg`](tests/data/PhaseA-3.vreg) contains the ten admission units
of `tests/lean/PhaseA.ndjson` in partitions of 3, 3, 3 and 1 units.
[`compatibility.rs`](tests/compatibility.rs) gives the expected byte offsets,
counts and a packed read. Keep these bytes fixed when the recorder learns to
produce shorter derivations. The test exercises the reader independently of
the current choice of witness.

## Read a graph

```rust
use vlean_dag::{Dag, Source, Table};

/// How often each node is a premise, and which units the last unit imports.
fn uses(dag: &Dag) -> eyre::Result<(Vec<u64>, Vec<u64>)> {
    let mut uses = vec![0; usize::try_from(dag.nodes())?];

    // Whole records, still packed: `bytes()` and `widths()` can go to a device.
    let total = dag.table(Table::Premises).count;
    for start in (0..total).step_by(1 << 16) {
        let end = total.min(start.saturating_add(1 << 16));
        let premises = dag.load(Table::Premises, start..end)?;
        for i in 0..premises.len() {
            let [origin, source] = [premises.get(i, 1), premises.get(i, 2)];
            if origin != vlean_dag::Origin::Import.code() {
                let count = uses.get_mut(usize::try_from(source)?)
                    .ok_or_else(|| eyre::eyre!("invalid premise source"))?;
                *count += 1;
            }
        }
    }

    // Checked random access. Each thread takes its own reader.
    let mut reader = dag.reader();
    let mut units = Vec::new();
    let Some(last) = dag.units().checked_sub(1) else { return Ok((uses, units)) };
    for node in reader.unit_nodes(last)? {
        for premise in reader.premises(node)? {
            if let Source::Import(symbol) = premise.source {
                units.extend(reader.symbol_unit(symbol)?);
            }
        }
    }
    Ok((uses, units))
}
```

`Reader::row` gives the operands of a row, and `Dag::shapes` their names and
kinds. `Reader::set_budget` limits how much an untrusted file can make a reader
load. A `Dag` can be shared between threads. It does not map the file, so a file
that changes gives errors or wrong values and never a fault.

## Library layout

All integers are little-endian and unsigned. A single partition uses the
`VLEANDG1` graph directly. A multi-partition file uses this envelope.

| Bytes | Content |
|---|---|
| 8 | Magic `VLEANPT1` |
| 8 | Total count of admission units |
| 8 | Units per partition, positive and smaller than the total |
| 32 | SHA-256 of the entire uncompressed NDJSON input |
| variable | Complete `VLEANDG1` graphs in order, each with the same input digest |
| 32 | SHA-256 of the 56-byte header followed by each graph's 32-byte checksum in order |

Each partition covers the next consecutive units. Only the last may be short.
There is no separator or padding between graphs. The next graph starts at
`dag.file_offset() + dag.directory().file_len()`. All table offsets and
alignment below are relative to that graph's start. Verify both the graph
checksums and the outer checksum.

## Graph layout

| Bytes | Content |
|---|---|
| 8 | Magic `VLEANDG1` |
| 8 | Length of the header, up to the end of the directory |
| 32 | SHA-256 of the NDJSON export |
| 8 | Number of tables |
| | Directory, for each table: offset (8), record count (8), field count `f` (1), field widths (`f`) |
| | Tables in directory order. Each starts at the next multiple of 64, after zeros |
| 32 | SHA-256 of all bytes before it, also at a multiple of 64 |

A table is an array of records with a fixed stride. Field `j` takes `widths[j]`
bytes, from 0 to 8, right after field `j - 1`. Width 0 means that the field is
zero in all records. The writer uses the smallest width for the largest value.
Take the widths from the directory, since they differ between files. IDs are
record positions, and 64 bits wide in the interface.

The first tables are fixed. Their order, fields and codes are in
[`schema.rs`](src/schema.rs). Codes count from zero in the order listed there.
One table for each rule shape follows.

- **Starts.** In `Texts`, `Lists`, `Nodes` and `Units`, entry `i` owns the
  records from its start up to the start of entry `i + 1`. These tables have a
  last record that only marks the end. `UnitStores` works the same way, with six
  records for each unit.
- **Optional values** are stored as one plus the value, or zero.
- **Copies.** `copy` tells apart equal objects that one unit holds under
  several local IDs. It is zero for the first one.
- Objects only refer to earlier objects of their own table.

### Objects and declarations

- `Levels` and `Expressions` store the operands of `LevelTag` and
  `ExpressionTag` in order, with zeros in unused fields. The `loose`, `fvars`
  and `params` columns hold the loose bound variable range, free variable
  bound and universe parameter bound. Array entries extend a prefix by one.
- `AxiomSets.digest` indexes `Digests`. A nonzero opening points to a list
  of digest IDs, including the empty list for the opened empty set.
- Public symbols have `private = 0` and a name digest ID. For private
  symbols, `name` holds the unit ID and `ordinal` distinguishes its slots.
  An opening has an `OpeningKind`, universe parameter count, type expression
  ID, optional value expression ID, name digest ID, component list ID, axiom
  set ID, `OpeningRole` and admission rank (zero for imports). Each component
  uses two list items, a `NameTag` followed by a UTF-8 text ID.
- An import holds the symbol ID and digest IDs of the address, info and
  axioms. The `fields` list contains triples of field name text ID, `Kind`
  and value. The value is a number for `Natural`, a digest ID for `Digest`
  or a list of digest IDs for `Digests`. The `rules` list holds digest IDs
  of recursor rules. The two bind flags are 0 or 1.

### Rows

A *shape* is a rule with a list of fields. Row IDs are contiguous by shape: row
`first_row + i` is record `i` of table `FIXED_TABLES + shape`. A record is one
plus the rank of the row, or zero, and then the operands. `ShapeFields` gives
the name and kind of each operand. Shapes of one rule differ if a field is
absent or if a flag changes what a field means, so a kind always holds for the
whole column.

Ranks are heights in the unit where the row was recorded. A reader that combines
units has to assign new ones. The kinds say which numbers are concerned:

- `PremiseRank` is the rank of the premise with the given index, or zero if it
  is imported.
- `AdmissionRank` is a rank of an admission that a row mentions as an operand.
- `Natural` is any other number and never changes.

### Premises

The premises of a node are sorted: ranked ones by index, then structural ones
in the order in which the checker reads them. A premise that a rule skips is
absent. The origin says what the source is.

- `Node`: a node with a smaller ID.
- `Import`: a symbol whose interface the unit assumes. `SymbolUnits` gives the
  unit that admits it, unless that is outside this partition.
- `Group`: a node of the same group, in any order.

A **group** is a run of consecutive nodes that need each other. The rows that
publish a nested inductive block are the main case. A proof has to take a group
as a whole. All other edges go to smaller IDs, so a scan in ID order visits
providers first.

### Units

A unit is one admission: a declaration or a complete inductive block. Units are
in export order. `UnitNodes` lists the steps as recorded, repetitions included.
It is closed under premises. `UnitRoots` lists the nodes that no other node of
the unit uses, and everything in the unit is reachable from them.

Keep all roots, not only the admission. Some rows, such as the entries of
structural and digest tables, are read by rules without being named as a
premise, and roots are what keeps them.

The stores and runs give the local ID of each object. They are needed only to
rebuild the certificate exactly as recorded.

## What a file guarantees

A file is untrusted. Opening one checks the layout and the checksum, which
detects damage and not forgery. Access by ID then checks that references are in
range and that there are no cycles outside groups. `Reader::check` does this for
one partition and also checks that units are closed and reachable. `Dag::load`
returns unchecked records.

None of this says that a step is valid. Compare the input digest with the
export, and replay every certificate built from the graph.

## Older files

`VLEANRG1` files have no premises and cannot be converted. Record the export
again. Plans pin the checksum of the graph, so they have to be made again too.

A new fixed table, field or code changes the magic.
