//! Check that a unit is dense, closed and ordered, without decoding it.
use super::{table::Tables, Rank, CHUNK, UNIT_LIMIT};
use eyre::{ensure, OptionExt, Result};
use rayon::prelude::*;
use vlean_cert::{Id, Row};
use vlean_dag::{Dag, ExpressionTag, Kind, LevelTag, Origin, Reader, StoreKind, Table};

/// More rows than this are checked by several threads.
const LARGE: usize = 2 * CHUNK;

/// One unit by partition IDs.
pub struct Scan {
    /// By [`Kind`], in local order. Slots are given by symbol.
    pub objects: [Vec<u64>; 6],
    /// Parallel to the symbols.
    pub openings: Vec<u64>,
    pub imports: Vec<u64>,
    /// Symbols.
    pub exports: Vec<u64>,
    pub nodes: Vec<u64>,
    /// Parallel to the nodes.
    pub ranks: Vec<Rank>,
    /// The highest rank of a row.
    pub last: u64,
}

struct Set(Vec<u64>);

impl Set {
    fn new(count: u64) -> Self {
        Self(vec![0; count.div_ceil(64) as usize])
    }
    fn contains(&self, id: u64) -> bool {
        self.0
            .get((id / 64) as usize)
            .is_some_and(|word| word >> (id % 64) & 1 == 1)
    }
    /// Whether the ID, which must be in range, is new.
    fn insert(&mut self, id: u64) -> bool {
        let (word, bit) = (&mut self.0[(id / 64) as usize], 1 << (id % 64));
        let new = *word & bit == 0;
        *word |= bit;
        new
    }
    fn remove_all(&mut self, ids: &[u64]) {
        ids.iter().for_each(|&id| self.0[(id / 64) as usize] = 0);
    }
}

/// The objects and nodes of one unit.
struct Members {
    objects: [Set; 6],
    nodes: Set,
}

impl Members {
    fn check(&self, kind: Kind, id: u64) -> Result<()> {
        ensure!(
            self.objects[kind as usize].contains(id),
            "unresolved {kind:?} id {id}"
        );
        Ok(())
    }

    fn insert(&mut self, kind: Kind, id: u64) -> Result<()> {
        ensure!(
            self.objects[kind as usize].insert(id),
            "duplicate {kind:?} id {id}"
        );
        Ok(())
    }

    fn check_array(&self, r: &[u64], array: Kind, entry: Kind) -> Result<()> {
        if let Some(prefix) = r[0].checked_sub(1) {
            self.check(array, prefix)?;
            self.check(entry, r[1])?;
        }
        Ok(())
    }

    /// The references of an object to others. The reader checked the record itself.
    fn check_object(&self, kind: Kind, r: &[u64]) -> Result<()> {
        use ExpressionTag::*;
        match kind {
            Kind::Level => {
                let used = match LevelTag::from_code(r[0])? {
                    LevelTag::Zero | LevelTag::Param => 0,
                    LevelTag::Succ => 1,
                    LevelTag::Max | LevelTag::Imax => 2,
                };
                r[1..1 + used]
                    .iter()
                    .try_for_each(|&level| self.check(kind, level))
            }
            Kind::LevelArray => self.check_array(r, kind, Kind::Level),
            Kind::ExpressionArray => self.check_array(r, kind, Kind::Expression),
            Kind::Expression => {
                self.check(Kind::AxiomSet, r[7])?;
                match ExpressionTag::from_code(r[0])? {
                    Bvar | Nat | Str => Ok(()),
                    Fvar => self.check(kind, r[2]),
                    Sort => self.check(Kind::Level, r[1]),
                    Const => {
                        self.check(Kind::Slot, r[1])?;
                        self.check(Kind::LevelArray, r[2])
                    }
                    App | Lam | Pi => {
                        self.check(kind, r[1])?;
                        self.check(kind, r[2])
                    }
                    Let => r[1..4].iter().try_for_each(|&e| self.check(kind, e)),
                    Proj => {
                        self.check(Kind::Slot, r[1])?;
                        self.check(kind, r[3])
                    }
                }
            }
            _ => Ok(()),
        }
    }

    /// The operands and providers of a node, and its rank.
    fn check_node(&self, dag: &Dag, tables: &Tables, relative: &[bool], node: u64) -> Result<Rank> {
        let (shape, record) = tables.row_of(dag, node)?;
        let rows = &tables.rows[shape];
        for (i, field) in dag.shapes()[shape].fields.iter().enumerate() {
            if (field.kind as usize) < self.objects.len() {
                self.check(field.kind, rows.get(record, i + 1)?)?;
            }
        }
        for i in tables.premises_of(node)? {
            let [_, origin, source] = tables.premises.record(i)?;
            match Origin::from_code(origin)? {
                Origin::Node | Origin::Group => {
                    ensure!(self.nodes.contains(source), "premise outside its unit")
                }
                Origin::Import => self.check(Kind::Slot, source)?,
            }
        }
        Ok(Rank::new(
            rows.get(record, 0)?.checked_sub(1),
            relative[shape],
        ))
    }
}

/// Scans one unit at a time.
pub struct Scanner<'a> {
    reader: Reader,
    tables: &'a Tables,
    members: Members,
    /// By shape, whether a row names the admission interval of its unit.
    relative: Vec<bool>,
}

impl<'a> Scanner<'a> {
    pub fn new(dag: &Dag, tables: &'a Tables) -> Result<Self> {
        let set = |kind: Kind| -> Result<Set> {
            let table = kind.table().ok_or_eyre("not an object kind")?;
            Ok(Set::new(dag.table(table).count))
        };
        let names_interval =
            |shape: &vlean_dag::Shape| shape.fields.iter().any(|field| field.name == "first");
        Ok(Self {
            reader: dag.reader(),
            tables,
            members: Members {
                objects: [
                    set(Kind::Expression)?,
                    set(Kind::Level)?,
                    set(Kind::ExpressionArray)?,
                    set(Kind::LevelArray)?,
                    set(Kind::Slot)?,
                    set(Kind::AxiomSet)?,
                ],
                nodes: Set::new(dag.nodes()),
            },
            relative: dag.shapes().iter().map(names_interval).collect(),
        })
    }

    /// The objects of a store, whose local IDs must be their positions.
    fn layout(&mut self, unit: u64, kind: StoreKind) -> Result<Vec<u64>> {
        let store = self.reader.store(unit, kind)?;
        let providers = store.providers.try_into()?;
        ensure!(
            kind != StoreKind::AxiomSets || providers == 1,
            "invalid axiom set layout"
        );
        for (i, (seq, tag, node)) in store.rows().enumerate() {
            let tag = tag.try_into()?;
            ensure!(
                Row { seq, tag, node }.id(providers) == Some(i as Id),
                "expected a dense recorded store"
            );
        }
        Ok(store.objects)
    }

    /// Each object may only refer to earlier ones and to those of the kinds before it.
    fn objects(&mut self, unit: u64, store: StoreKind, kind: Kind) -> Result<Vec<u64>> {
        let objects = self.layout(unit, store)?;
        for &object in &objects {
            match kind {
                Kind::Expression => {
                    let record = self.tables.expression(object)?;
                    self.members.check_object(kind, &record)?;
                }
                Kind::ExpressionArray => {
                    let record = self.tables.expression_array(object)?;
                    self.members.check_object(kind, &record)?;
                }
                _ => {
                    let record = self.reader.object(store.table(), object)?;
                    self.members.check_object(kind, &record)?;
                }
            }
            self.members.insert(kind, object)?;
        }
        Ok(objects)
    }

    fn nodes(&mut self, nodes: &[u64]) -> Result<(Vec<Rank>, u64)> {
        let dag = self.reader.dag();
        let count = dag.nodes();
        for &node in nodes {
            ensure!(node < count, "invalid unit node");
            self.members.nodes.insert(node);
        }
        let (members, tables, relative) = (&self.members, self.tables, &self.relative);
        let check = |&node: &u64| members.check_node(dag, tables, relative, node);
        let ranks: Vec<_> = if nodes.len() <= LARGE {
            nodes.iter().map(check).collect::<Result<_>>()?
        } else {
            let ranks = nodes.par_iter().with_min_len(CHUNK).map(check);
            ranks.collect::<Result<_>>()?
        };
        let last = ranks.iter().filter_map(|rank| rank.stored()).max();
        Ok((ranks, last.unwrap_or(0)))
    }

    /// The unit is given by its position in the partition. After an error the scanner must not be
    /// used again.
    pub fn scan(&mut self, unit: u64) -> Result<Scan> {
        self.reader.set_budget(UNIT_LIMIT);
        let sets = self.objects(unit, StoreKind::AxiomSets, Kind::AxiomSet)?;
        let openings = self.layout(unit, StoreKind::Slots)?;
        let mut contents = Vec::with_capacity(openings.len());
        let mut symbols = Vec::with_capacity(openings.len());
        for &opening in &openings {
            let r = self.reader.object(Table::Openings, opening)?;
            self.members.insert(Kind::Slot, r[0])?;
            symbols.push(r[0]);
            contents.push([r[3], r[4], r[7]]);
        }
        let levels = self.objects(unit, StoreKind::Levels, Kind::Level)?;
        let level_arrays = self.objects(unit, StoreKind::LevelArrays, Kind::LevelArray)?;
        let expressions = self.objects(unit, StoreKind::Expressions, Kind::Expression)?;
        let expression_arrays =
            self.objects(unit, StoreKind::ExpressionArrays, Kind::ExpressionArray)?;
        for [ty, value, axioms] in contents {
            self.members.check(Kind::Expression, ty)?;
            if let Some(value) = value.checked_sub(1) {
                self.members.check(Kind::Expression, value)?;
            }
            self.members.check(Kind::AxiomSet, axioms)?;
        }

        let parts = self.reader.unit(unit)?;
        ensure!(!parts.nodes.is_empty(), "unit has no recorded derivation");
        let imports = self.reader.values(Table::UnitImports, parts.imports)?;
        for &import in &imports {
            let r = self.reader.object(Table::Imports, import)?;
            self.members.check(Kind::Slot, r[0])?;
        }
        let exports = self.reader.values(Table::UnitExports, parts.exports)?;
        for &symbol in &exports {
            self.members.check(Kind::Slot, symbol)?;
        }
        let nodes = self.reader.values(Table::UnitNodes, parts.nodes)?;
        let (ranks, last) = self.nodes(&nodes)?;

        let objects = [
            expressions,
            levels,
            expression_arrays,
            level_arrays,
            symbols,
            sets,
        ];
        for (set, objects) in self.members.objects.iter_mut().zip(&objects) {
            set.remove_all(objects);
        }
        self.members.nodes.remove_all(&nodes);
        Ok(Scan {
            objects,
            openings,
            imports,
            exports,
            nodes,
            ranks,
            last,
        })
    }
}
