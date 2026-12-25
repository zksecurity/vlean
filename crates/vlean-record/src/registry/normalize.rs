//! Lossless translation between certificates and rows of the shared registry.
//!
//! Every local id becomes the global id of a structural node. A symbol names a
//! slot in expressions and rules, apart from the slot's opening, so equal public
//! names agree across terms whichever parts of the slot each term opens. Equal
//! rows are equal rule instances, ranks included. That says nothing about the
//! facts available to them: validity is always checked on a decoded certificate.
use eyre::{bail, ensure, ContextCompat, Result};
use rustc_hash::FxHashMap;
use serde::{Deserialize, Serialize};
use vlean_cert::{
    schema::{catalog, FieldType},
    ArrayNode, AxiomSet, Certificate, Digest, ExportEntry, ExprNode, Expression, ExpressionArray,
    Field, Fields, Id, Import, ImportEntry, Judgment, JudgmentKind, Level, LevelArray, LevelNode,
    MixedBoundary, Row, RuleInstance, Slot, Store, Stores,
};

/// A registry row, with global ids for all references. Postcard writes the
/// variant index, so append new variants.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub(crate) enum Node {
    /// An exact rule instance. Values follow the fields of its shape.
    Rule {
        shape: u64,
        values: Vec<u64>,
        rank: Option<u64>,
    },
    Shape {
        rule: String,
        fields: Vec<(String, Kind)>,
    },
    Expression(Expression),
    Level(Level),
    ExpressionArray(ExpressionArray),
    LevelArray(LevelArray),
    AxiomSet {
        digest: Digest,
        addresses: Option<Vec<Digest>>,
    },
    /// A public slot by name digest, stable within one imported export.
    Symbol(Digest),
    /// A private slot by its position among the private slots of one unit.
    Private {
        unit: u64,
        ordinal: u64,
    },
    Slot {
        symbol: u64,
        opening: Slot,
    },
    Import(Import),
    Digest(Digest),
    Digests(Vec<Digest>),
    /// A further local occurrence of an equal node. Its own id keeps references
    /// to either occurrence apart.
    Alias {
        of: u64,
        copy: u64,
    },
}

impl Node {
    pub(crate) fn is_rule(&self) -> bool {
        matches!(self, Self::Rule { .. })
    }
}

/// How to read a rule value. Kinds up to `AxiomSet` have local ids.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub(crate) enum Kind {
    Expression,
    Level,
    ExpressionArray,
    LevelArray,
    Slot,
    AxiomSet,
    Natural,
    Digest,
    Digests,
}

impl From<FieldType> for Kind {
    fn from(ty: FieldType) -> Self {
        match ty {
            FieldType::Expression => Self::Expression,
            FieldType::Level => Self::Level,
            FieldType::ExpressionArray => Self::ExpressionArray,
            FieldType::LevelArray => Self::LevelArray,
            FieldType::Slot => Self::Slot,
            FieldType::AxiomSet => Self::AxiomSet,
            FieldType::Natural => Self::Natural,
            FieldType::Digest => Self::Digest,
            FieldType::Digests => Self::Digests,
        }
    }
}

/// One recorded admission unit.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub(crate) struct Term {
    /// Global rows in derivation order, repetitions included.
    pub(crate) rules: Vec<u64>,
    axiom_sets: Vec<(Id, u64)>,
    levels: Table,
    level_arrays: Table,
    expressions: Table,
    expression_arrays: Table,
    slots: Table,
    imports: Vec<u64>,
    exports: Vec<u64>,
    boundary: Option<MixedBoundary>,
}

/// The local layout of a store and the global id of each row.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
struct Table {
    providers: u32,
    /// First sequence number, tag and length of runs of consecutive rows.
    runs: Vec<(u64, u32, u64)>,
    nodes: Vec<u64>,
}

type PositionedRows<T> = Vec<(Id, usize, T)>;

impl Table {
    /// Record the layout. Return the rows by increasing local id, with their positions.
    fn new<T>(store: Store<T>) -> Result<(Self, PositionedRows<T>)> {
        let mut table = Self {
            providers: store.providers,
            runs: Vec::new(),
            nodes: vec![0; store.rows.len()],
        };
        let mut rows = Vec::with_capacity(store.rows.len());
        for (at, row) in store.rows.into_iter().enumerate() {
            let id = row.id(table.providers).context("invalid local row id")?;
            match table.runs.last_mut() {
                Some((seq, tag, len))
                    if *tag == row.tag && seq.checked_add(*len) == Some(row.seq) =>
                {
                    *len += 1
                }
                _ => table.runs.push((row.seq, row.tag, 1)),
            }
            rows.push((id, at, row.node));
        }
        rows.sort_unstable_by_key(|row| row.0);
        Ok((table, rows))
    }

    /// The local rows, holding global ids as nodes.
    fn rows(&self) -> Result<Vec<Row<u64>>> {
        let mut nodes = self.nodes.iter();
        let mut rows = Vec::with_capacity(self.nodes.len());
        for &(first, tag, len) in &self.runs {
            for i in 0..len {
                rows.push(Row {
                    seq: first.checked_add(i).context("sequence overflow")?,
                    tag,
                    node: *nodes.next().context("missing term node")?,
                });
            }
        }
        ensure!(nodes.next().is_none(), "extra term node");
        Ok(rows)
    }
}

/// Translation of ids of each kind, to global ids when encoding and back when decoding.
#[derive(Default)]
struct Ids([FxHashMap<u64, u64>; 6]);

impl Ids {
    fn insert(&mut self, kind: Kind, from: u64, to: u64) -> Result<()> {
        let old = self.0[kind as usize].insert(from, to);
        ensure!(old.is_none(), "duplicate {kind:?} id {from}");
        Ok(())
    }
    fn get(&self, kind: Kind, id: u64) -> Result<u64> {
        let map = self.0.get(kind as usize);
        map.and_then(|map| map.get(&id).copied())
            .with_context(|| format!("unresolved {kind:?} id {id}"))
    }
    fn set(&self, kind: Kind, id: &mut u64) -> Result<()> {
        *id = self.get(kind, *id)?;
        Ok(())
    }
    fn array(&self, node: &mut ArrayNode, array: Kind, element: Kind) -> Result<()> {
        if let ArrayNode::Snoc { prefix, entry } = node {
            self.set(array, prefix)?;
            self.set(element, entry)?;
        }
        Ok(())
    }
    fn slot(&self, slot: &mut Slot) -> Result<()> {
        self.set(Kind::Expression, &mut slot.ty)?;
        if let Some(value) = &mut slot.value {
            self.set(Kind::Expression, value)?;
        }
        self.set(Kind::AxiomSet, &mut slot.ax)
    }
    fn judgment(&self, judgment: &mut Judgment) -> Result<()> {
        let kind = match judgment.kind {
            JudgmentKind::LvlLeq => Kind::Level,
            _ => Kind::Expression,
        };
        self.set(kind, &mut judgment.left)?;
        self.set(kind, &mut judgment.right)
    }
    fn boundary(&self, boundary: &mut MixedBoundary) -> Result<()> {
        for entry in &mut boundary.imports {
            match entry {
                ImportEntry::Declaration(import) => self.set(Kind::Slot, &mut import.slot)?,
                ImportEntry::Judgment { opening, .. } => self.judgment(opening)?,
            }
        }
        for entry in &mut boundary.exports {
            match entry {
                ExportEntry::Declaration(slot) => self.set(Kind::Slot, slot)?,
                ExportEntry::Judgment { opening, .. } => self.judgment(opening)?,
            }
        }
        Ok(())
    }
}

/// A node of one of the stores, translated in place in both directions.
trait Stored: Sized {
    const KIND: Kind;
    fn translate(&mut self, ids: &Ids) -> Result<()>;
    fn into_node(self) -> Node;
    fn from_node(node: Node) -> Option<Self>;
}

macro_rules! stored {
    ($ty:ident, |$node:ident, $ids:ident| $translate:expr) => {
        impl Stored for $ty {
            const KIND: Kind = Kind::$ty;
            fn translate(&mut self, $ids: &Ids) -> Result<()> {
                let $node = self;
                $translate
            }
            fn into_node(self) -> Node {
                Node::$ty(self)
            }
            fn from_node(node: Node) -> Option<Self> {
                match node {
                    Node::$ty(node) => Some(node),
                    _ => None,
                }
            }
        }
    };
}

stored!(Level, |level, ids| match &mut level.node {
    LevelNode::Zero | LevelNode::Param { .. } => Ok(()),
    LevelNode::Succ { level } => ids.set(Kind::Level, level),
    LevelNode::Max { left, right } | LevelNode::Imax { left, right } => {
        ids.set(Kind::Level, left)?;
        ids.set(Kind::Level, right)
    }
});
stored!(LevelArray, |array, ids| ids.array(
    &mut array.node,
    Kind::LevelArray,
    Kind::Level
));
stored!(ExpressionArray, |array, ids| ids.array(
    &mut array.node,
    Kind::ExpressionArray,
    Kind::Expression
));
stored!(Expression, |expression, ids| {
    let set = |id| ids.set(Kind::Expression, id);
    ids.set(Kind::AxiomSet, &mut expression.ax)?;
    match &mut expression.node {
        ExprNode::Bvar { .. } | ExprNode::Nat { .. } | ExprNode::Str { .. } => Ok(()),
        ExprNode::Fvar { ty, .. } => set(ty),
        ExprNode::Sort { level } => ids.set(Kind::Level, level),
        ExprNode::Const { slot, levels } => {
            ids.set(Kind::Slot, slot)?;
            ids.set(Kind::LevelArray, levels)
        }
        ExprNode::App {
            function: a,
            argument: b,
        }
        | ExprNode::Lam { domain: a, body: b }
        | ExprNode::Pi { domain: a, body: b } => {
            set(a)?;
            set(b)
        }
        ExprNode::Let { ty, value, body } => {
            set(ty)?;
            set(value)?;
            set(body)
        }
        ExprNode::Proj {
            structure, target, ..
        } => {
            ids.set(Kind::Slot, structure)?;
            set(target)
        }
    }
});

type Shape = (u64, Vec<(String, Kind)>);

/// Shape IDs belong to one registry. Member names and types come from the
/// schema, so its entries can outlive a unit's local object bindings.
pub(super) type Shapes = FxHashMap<String, Vec<Shape>>;

struct Encoder<F> {
    ids: Ids,
    intern: F,
    /// Local occurrences of each global node so far.
    copies: FxHashMap<u64, u64>,
}

impl<F: FnMut(&Node) -> Result<u64>> Encoder<F> {
    /// Give a local id a global id that no other local id of this term has.
    fn bind(&mut self, kind: Kind, local: Id, node: &Node) -> Result<u64> {
        let mut id = (self.intern)(node)?;
        let copies = self.copies.entry(id).or_insert(0);
        if *copies > 0 {
            id = (self.intern)(&Node::Alias {
                of: id,
                copy: *copies,
            })?;
        }
        *copies += 1;
        self.ids.insert(kind, local, id)?;
        Ok(id)
    }

    fn store<T: Stored>(&mut self, store: Store<T>) -> Result<Table> {
        let (mut table, rows) = Table::new(store)?;
        // References within a store decrease, so each one is already bound.
        for (local, at, mut node) in rows {
            node.translate(&self.ids)?;
            table.nodes[at] = self.bind(T::KIND, local, &node.into_node())?;
        }
        Ok(table)
    }

    fn shape<'a>(shapes: &'a mut Shapes, intern: &mut F, row: &RuleInstance) -> Result<&'a Shape> {
        if !shapes.contains_key(&row.rule) {
            shapes.insert(row.rule.clone(), Vec::new());
        }
        let known = shapes.get_mut(&row.rule).unwrap();
        let same = |(_, fields): &Shape| row.fields.keys().eq(fields.iter().map(|(name, _)| name));
        let at = match known.iter().position(same) {
            Some(at) => at,
            None => {
                let schema = catalog()
                    .rule(&row.rule)
                    .with_context(|| format!("unknown rule {}", row.rule))?;
                let kind = |name: &String| match schema.fields.get(name) {
                    Some(&ty) => Ok((name.clone(), ty.into())),
                    None if name.starts_with("premise_") => Ok((name.clone(), Kind::Natural)),
                    None => bail!("unknown field {name} of {}", row.rule),
                };
                let fields = row.fields.keys().map(kind).collect::<Result<Vec<_>>>()?;
                let id = intern(&Node::Shape {
                    rule: row.rule.clone(),
                    fields: fields.clone(),
                })?;
                known.push((id, fields));
                known.len() - 1
            }
        };
        Ok(&known[at])
    }

    fn rule(
        &mut self,
        shapes: &mut Shapes,
        mut row: RuleInstance,
        scratch: &mut Vec<u64>,
    ) -> Result<u64> {
        let (shape, fields) = Self::shape(shapes, &mut self.intern, &row)?;
        // Consuming Fields would copy the interned key of every operand.
        // Borrow them instead and move out only the variable-size payloads.
        scratch.clear();
        for ((name, value), &(_, kind)) in row.fields.iter_mut().zip(fields) {
            scratch.push(match (kind, value) {
                (Kind::Natural, Field::Integer(n)) => *n,
                (Kind::Digest, Field::Digest(d)) => (self.intern)(&Node::Digest(*d))?,
                (Kind::Digests, Field::Digests(ds)) => {
                    (self.intern)(&Node::Digests(std::mem::take(ds)))?
                }
                (_, Field::Integer(id)) => self.ids.get(kind, *id)?,
                _ => bail!("wrong type for field {name} of {}", row.rule),
            });
        }
        let node = Node::Rule {
            shape: *shape,
            values: std::mem::take(scratch),
            rank: row.rank,
        };
        let id = (self.intern)(&node)?;
        if let Node::Rule { values, .. } = node {
            *scratch = values;
        }
        Ok(id)
    }
}

/// Encode the certificate of one complete admission unit.
pub(crate) fn encode(
    unit: usize,
    cert: Certificate,
    shapes: &mut Shapes,
    intern: impl FnMut(&Node) -> Result<u64>,
) -> Result<Term> {
    let mut encoder = Encoder {
        ids: Ids::default(),
        intern,
        copies: FxHashMap::default(),
    };
    let mut axiom_sets = Vec::with_capacity(cert.stores.axiom_sets.len());
    for set in cert.stores.axiom_sets {
        let node = Node::AxiomSet {
            digest: set.digest,
            addresses: set.addresses,
        };
        axiom_sets.push((set.id, encoder.bind(Kind::AxiomSet, set.id, &node)?));
    }
    // Name every slot before the expressions that its opening refers to.
    let (mut slots, openings) = Table::new(cert.slots)?;
    let mut private = 0;
    for (local, _, slot) in &openings {
        let symbol = if slot.role.is_private() {
            private += 1;
            Node::Private {
                unit: unit as u64,
                ordinal: private - 1,
            }
        } else {
            Node::Symbol(slot.name)
        };
        encoder.bind(Kind::Slot, *local, &symbol)?;
    }
    let levels = encoder.store(cert.stores.levels)?;
    let level_arrays = encoder.store(cert.stores.level_arrays)?;
    let expressions = encoder.store(cert.stores.expressions)?;
    let expression_arrays = encoder.store(cert.stores.expression_arrays)?;
    for (local, at, mut opening) in openings {
        encoder.ids.slot(&mut opening)?;
        let symbol = encoder.ids.get(Kind::Slot, local)?;
        slots.nodes[at] = (encoder.intern)(&Node::Slot { symbol, opening })?;
    }
    let mut imports = Vec::with_capacity(cert.imports.len());
    for mut import in cert.imports {
        encoder.ids.set(Kind::Slot, &mut import.slot)?;
        imports.push((encoder.intern)(&Node::Import(import))?);
    }
    let mut exports = cert.exports;
    for slot in &mut exports {
        encoder.ids.set(Kind::Slot, slot)?;
    }
    let mut boundary = cert.boundary;
    if let Some(boundary) = &mut boundary {
        encoder.ids.boundary(boundary)?;
    }
    let mut scratch = Vec::new();
    let mut rules = Vec::with_capacity(cert.rules.len());
    for row in cert.rules {
        rules.push(encoder.rule(shapes, row, &mut scratch)?);
    }
    Ok(Term {
        rules,
        axiom_sets,
        levels,
        level_arrays,
        expressions,
        expression_arrays,
        slots,
        imports,
        exports,
        boundary,
    })
}

struct Decoder<F> {
    ids: Ids,
    fetch: F,
    shapes: FxHashMap<u64, (String, Vec<(String, Kind)>)>,
}

impl<F: FnMut(u64) -> Result<Node>> Decoder<F> {
    /// Fetch the node of a local id, which may be a copy.
    fn bound(&mut self, id: u64) -> Result<Node> {
        match (self.fetch)(id)? {
            Node::Alias { of, .. } => (self.fetch)(of),
            node => Ok(node),
        }
    }

    fn store<T: Stored>(&mut self, table: &Table) -> Result<Store<T>> {
        let rows = table.rows()?;
        for row in &rows {
            let local = row.id(table.providers).context("invalid local row id")?;
            self.ids.insert(T::KIND, row.node, local)?;
        }
        let rows = rows.into_iter().map(|row| {
            let mut node = T::from_node(self.bound(row.node)?)
                .with_context(|| format!("expected {:?} at node {}", T::KIND, row.node))?;
            node.translate(&self.ids)?;
            Ok(Row {
                seq: row.seq,
                tag: row.tag,
                node,
            })
        });
        Ok(Store {
            providers: table.providers,
            rows: rows.collect::<Result<_>>()?,
        })
    }

    fn rule(&mut self, id: u64) -> Result<RuleInstance> {
        let Node::Rule {
            shape,
            values,
            rank,
        } = (self.fetch)(id)?
        else {
            bail!("expected a rule at node {id}")
        };
        if !self.shapes.contains_key(&shape) {
            let Node::Shape { rule, fields } = (self.fetch)(shape)? else {
                bail!("expected a rule shape at node {shape}")
            };
            self.shapes.insert(shape, (rule, fields));
        }
        let (rule, names) = &self.shapes[&shape];
        ensure!(names.len() == values.len(), "wrong value count at row {id}");
        let mut integers = Vec::with_capacity(values.len());
        let mut digests = Vec::new();
        for ((name, kind), value) in names.iter().zip(values) {
            match kind {
                Kind::Natural => integers.push((name.as_str(), value)),
                Kind::Digest | Kind::Digests => {
                    let field = match (kind, (self.fetch)(value)?) {
                        (Kind::Digest, Node::Digest(d)) => Field::Digest(d),
                        (Kind::Digests, Node::Digests(ds)) => Field::Digests(ds),
                        _ => bail!("expected {kind:?} at node {value}"),
                    };
                    digests.push((name.clone(), field));
                }
                _ => integers.push((name.as_str(), self.ids.get(*kind, value)?)),
            }
        }
        let mut fields = Fields::from_integers(&integers, &[]);
        fields.extend(digests);
        ensure!(fields.len() == names.len(), "repeated field in {rule}");
        Ok(RuleInstance {
            rule: rule.clone(),
            fields,
            rank,
        })
    }
}

/// Rebuild the exact certificate. This checks references and node types, not the derivation.
pub(crate) fn decode(term: &Term, fetch: impl FnMut(u64) -> Result<Node>) -> Result<Certificate> {
    let mut decoder = Decoder {
        ids: Ids::default(),
        fetch,
        shapes: FxHashMap::default(),
    };
    let mut axiom_sets = Vec::with_capacity(term.axiom_sets.len());
    for &(id, node) in &term.axiom_sets {
        let Node::AxiomSet { digest, addresses } = decoder.bound(node)? else {
            bail!("expected an axiom set at node {node}")
        };
        decoder.ids.insert(Kind::AxiomSet, node, id)?;
        axiom_sets.push(AxiomSet {
            id,
            digest,
            addresses,
        });
    }
    let mut slots = Vec::with_capacity(term.slots.nodes.len());
    for row in term.slots.rows()? {
        let local = row
            .id(term.slots.providers)
            .context("invalid local slot id")?;
        let Node::Slot { symbol, opening } = (decoder.fetch)(row.node)? else {
            bail!("expected a slot at node {}", row.node)
        };
        decoder.ids.insert(Kind::Slot, symbol, local)?;
        slots.push(Row {
            seq: row.seq,
            tag: row.tag,
            node: opening,
        });
    }
    let levels = decoder.store(&term.levels)?;
    let level_arrays = decoder.store(&term.level_arrays)?;
    let expressions = decoder.store(&term.expressions)?;
    let expression_arrays = decoder.store(&term.expression_arrays)?;
    for row in &mut slots {
        decoder.ids.slot(&mut row.node)?;
    }
    let mut imports = Vec::with_capacity(term.imports.len());
    for &id in &term.imports {
        let Node::Import(mut import) = (decoder.fetch)(id)? else {
            bail!("expected an import at node {id}")
        };
        decoder.ids.set(Kind::Slot, &mut import.slot)?;
        imports.push(import);
    }
    let mut exports = term.exports.clone();
    for slot in &mut exports {
        decoder.ids.set(Kind::Slot, slot)?;
    }
    let mut boundary = term.boundary.clone();
    if let Some(boundary) = &mut boundary {
        decoder.ids.boundary(boundary)?;
    }
    let rules = term.rules.iter().map(|&id| decoder.rule(id));
    Ok(Certificate {
        rules: rules.collect::<Result<_>>()?,
        stores: Stores {
            expressions,
            levels,
            expression_arrays,
            level_arrays,
            axiom_sets,
        },
        slots: Store {
            providers: term.slots.providers,
            rows: slots,
        },
        imports,
        exports,
        boundary,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Recorder;
    use std::collections::{HashMap, HashSet};
    use vlean_cert::{Format, SlotKind, SlotRole};

    /// Rows pass through postcard, as on disk.
    #[derive(Default)]
    struct Registry {
        rows: Vec<Vec<u8>>,
        index: HashMap<Vec<u8>, u64>,
        shapes: Shapes,
    }

    impl Registry {
        fn encode(&mut self, unit: usize, cert: &Certificate) -> Result<Term> {
            encode(unit, cert.clone(), &mut self.shapes, |node| {
                let bytes = postcard::to_stdvec(node)?;
                Ok(*self.index.entry(bytes).or_insert_with_key(|bytes| {
                    self.rows.push(bytes.clone());
                    self.rows.len() as u64 - 1
                }))
            })
        }
        fn node(&self, id: u64) -> Result<Node> {
            let bytes = self.rows.get(id as usize).context("unknown node")?;
            Ok(postcard::from_bytes(bytes)?)
        }
        fn round_trip(&mut self, unit: usize, cert: &Certificate) -> Result<Term> {
            let term = self.encode(unit, cert)?;
            let term: Term = postcard::from_bytes(&postcard::to_stdvec(&term)?)?;
            let back = decode(&term, |id| self.node(id))?;
            assert_eq!(&back, cert);
            for format in [Format::Bincode, Format::Json] {
                let [mut a, mut b] = [vec![], vec![]];
                cert.write(&mut a, format)?;
                back.write(&mut b, format)?;
                assert!(a == b);
            }
            Ok(term)
        }
    }

    #[test]
    fn recorded_units_round_trip_and_share_rows() -> Result<()> {
        for input in [
            &include_bytes!("../../../../tests/lean/InitSelected.ndjson")[..],
            include_bytes!("../../../../tests/lean/NestedAdmission.ndjson"),
            include_bytes!("../../../../tests/lean/QuotientCases.ndjson"),
        ] {
            let (mut recorder, _) = Recorder::load(input)?;
            let mut registry = Registry::default();
            let mut terms = Vec::new();
            for unit in 0..recorder.declarations().len() {
                let cert = recorder.emit(&[unit])?;
                let term = registry.round_trip(unit, &cert)?;
                assert_eq!(term.rules.len(), cert.rules.len());
                for &id in &term.rules {
                    assert!(registry.node(id)?.is_rule());
                }
                let size = registry.rows.len();
                assert_eq!(registry.encode(unit, &cert)?, term);
                assert_eq!(registry.rows.len(), size);
                terms.push(term);
            }
            let total: usize = terms.iter().map(|term| term.rules.len()).sum();
            let distinct: HashSet<_> = terms.iter().flat_map(|term| &term.rules).collect();
            assert!(distinct.len() < total);
        }
        Ok(())
    }

    fn store<T>(providers: u32, rows: Vec<(u64, u32, T)>) -> Store<T> {
        let rows = rows.into_iter();
        Store {
            providers,
            rows: rows
                .map(|(seq, tag, node)| Row { seq, tag, node })
                .collect(),
        }
    }

    /// Rows out of global order, equal nodes in every store, two private slots
    /// with one name, and a mixed boundary. Not a valid derivation.
    fn irregular() -> Certificate {
        let level = |node| Level { node, lpb: 0 };
        let expression = |node| Expression {
            node,
            lbr: 0,
            fvb: 0,
            lpb: 0,
            ax: 7,
        };
        let array = |node| ExpressionArray {
            node,
            len: 0,
            lbr: 0,
            fvb: 0,
        };
        let levels = |node| LevelArray {
            node,
            len: 0,
            lpb: 0,
        };
        let slot = |name, role| Slot {
            kind: SlotKind::Axiom,
            u: 0,
            ty: 1,
            value: None,
            name: [name; 8],
            name_components: vec![],
            ax: 3,
            role,
        };
        let constant = |slot| expression(ExprNode::Const { slot, levels: 1 });
        let private = SlotRole::Private { rank: 2 };
        let import = Import {
            slot: 0,
            address: [1; 8],
            info: [2; 8],
            axioms: [3; 8],
            info_fields: Fields::from_integers(&[("u", 0)], &[]),
            recursor_rules: vec![[4; 8]],
            bind_type: true,
            bind_value: false,
        };
        let leq = Judgment {
            kind: JudgmentKind::LvlLeq,
            left: 0,
            right: 1,
            kl: 5,
            kr: 6,
        };
        let row = |a: u64, p, e| RuleInstance {
            rule: "get-last".into(),
            fields: Fields::from_integers(&[("a", a), ("p", p), ("e", e), ("i", 0)], &[]),
            rank: None,
        };
        let set = |id| AxiomSet {
            id,
            digest: [9; 8],
            addresses: Some(vec![]),
        };
        Certificate {
            stores: Stores {
                // Ids 4, 6, 1, 3, 5, 7: the first row refers to a later one.
                expressions: store(
                    2,
                    vec![
                        (
                            2,
                            0,
                            expression(ExprNode::App {
                                function: 1,
                                argument: 3,
                            }),
                        ),
                        (3, 0, constant(2)),
                        (0, 1, expression(ExprNode::Sort { level: 1 })),
                        (1, 1, expression(ExprNode::Sort { level: 1 })),
                        (2, 1, constant(1)),
                        (3, 1, expression(ExprNode::Fvar { level: 0, ty: 3 })),
                    ],
                ),
                levels: store(
                    1,
                    vec![
                        (0, 0, level(LevelNode::Zero)),
                        (1, 0, level(LevelNode::Zero)),
                    ],
                ),
                expression_arrays: store(
                    1,
                    vec![
                        (0, 0, array(ArrayNode::Nil)),
                        (1, 0, array(ArrayNode::Nil)),
                        (
                            9,
                            0,
                            array(ArrayNode::Snoc {
                                prefix: 1,
                                entry: 3,
                            }),
                        ),
                    ],
                ),
                level_arrays: store(
                    1,
                    vec![
                        (0, 0, levels(ArrayNode::Nil)),
                        (1, 0, levels(ArrayNode::Nil)),
                    ],
                ),
                axiom_sets: vec![set(7), set(3)],
            },
            slots: store(
                1,
                vec![
                    (0, 0, slot(1, SlotRole::Imported)),
                    (1, 0, slot(2, private.clone())),
                    (2, 0, slot(2, private)),
                    (3, 0, slot(1, SlotRole::Imported)),
                ],
            ),
            imports: vec![],
            exports: vec![],
            rules: vec![row(9, 1, 3), row(9, 0, 1), row(9, 1, 3)],
            boundary: Some(MixedBoundary {
                imports: vec![
                    ImportEntry::Declaration(import),
                    ImportEntry::Judgment {
                        opening: leq,
                        core: [8; 8],
                    },
                ],
                exports: vec![
                    ExportEntry::Declaration(3),
                    ExportEntry::Judgment {
                        opening: leq,
                        provider_rank: 4,
                    },
                ],
            }),
        }
    }

    #[test]
    fn equal_local_nodes_and_private_slots_stay_apart() -> Result<()> {
        let mut registry = Registry::default();
        let cert = irregular();
        let a = registry.round_trip(0, &cert)?;
        let b = registry.round_trip(1, &cert)?;
        assert_eq!(a.rules[0], a.rules[2]);
        assert_ne!(a.rules[0], a.rules[1]);
        assert_eq!(a.rules, b.rules);
        // Only the constants of private slots depend on the unit.
        let differ: Vec<_> = (0..6)
            .filter(|&i| a.expressions.nodes[i] != b.expressions.nodes[i])
            .collect();
        assert_eq!(differ, [1, 4]);
        Ok(())
    }

    #[test]
    fn ranks_and_shapes_separate_rows() -> Result<()> {
        let mut registry = Registry::default();
        let mut cert = irregular();
        cert.rules[1] = cert.rules[0].clone();
        cert.rules[1].rank = Some(1);
        // A field of another shape.
        let extra = ("premise_0_rank".into(), Field::Integer(1));
        cert.rules[2].fields.extend([extra]);
        let term = registry.round_trip(0, &cert)?;
        assert_eq!(term.rules.iter().collect::<HashSet<_>>().len(), 3);
        Ok(())
    }

    #[test]
    fn malformed_input_is_an_error() -> Result<()> {
        let mut registry = Registry::default();
        let good = irregular();
        let edits: [fn(&mut Certificate); 7] = [
            |c| c.stores.expressions.rows[0].tag = 2,
            |c| c.stores.levels.rows[1].seq = 0,
            |c| c.stores.expressions.rows[5].node.node = ExprNode::Fvar { level: 0, ty: 7 },
            |c| c.slots.rows[0].node.ax = 8,
            |c| c.rules[0].rule = "unknown".into(),
            |c| {
                c.rules[0].fields.insert("e".into(), Field::Digest([0; 8]));
            },
            |c| {
                c.rules[0].fields.insert("extra".into(), Field::Integer(0));
            },
        ];
        for edit in edits {
            let mut cert = good.clone();
            edit(&mut cert);
            assert!(registry.encode(0, &cert).is_err());
        }
        let term = registry.encode(0, &good)?;
        let edits: [fn(&mut Term); 9] = [
            |t| t.rules[0] = t.levels.nodes[0],
            |t| t.rules[0] = u64::MAX,
            |t| t.expressions.nodes[0] = t.levels.nodes[0],
            |t| t.levels.nodes[1] = t.levels.nodes[0],
            |t| t.levels.runs[0] = (u64::MAX, 0, 2),
            |t| t.levels.runs[0].2 = u64::MAX,
            |t| t.levels.runs.clear(),
            |t| t.slots.providers = 0,
            |t| t.exports.push(u64::MAX),
        ];
        for edit in edits {
            let mut bad = term.clone();
            edit(&mut bad);
            assert!(decode(&bad, |id| registry.node(id)).is_err());
        }
        // Whatever a single row is replaced by, decoding returns.
        let nodes: Vec<_> = (0..registry.rows.len() as u64)
            .map(|id| registry.node(id))
            .collect::<Result<_>>()?;
        for at in 0..nodes.len() {
            for other in &nodes {
                let _ = decode(&term, |id| match id as usize {
                    id if id == at => Ok(other.clone()),
                    id => nodes.get(id).cloned().context("unknown node"),
                });
            }
        }
        let bytes = postcard::to_stdvec(&term)?;
        for len in 0..bytes.len() {
            assert!(postcard::from_bytes::<Term>(&bytes[..len]).is_err());
        }
        Ok(())
    }

    /// Imports keep their info fields as they are, which is sound only without local ids.
    #[test]
    fn import_fields_hold_no_references() {
        for schema in &catalog().imports {
            for &ty in schema.fields.values() {
                assert!(matches!(ty, FieldType::Natural | FieldType::Digest));
            }
        }
    }
}
