//! The emission interface ([`Sink`]) and its implementation over a materialized certificate
//! ([`CertSink`]).
//!
//! A sink interns store nodes and takes rule rows. Interning is structural: a node whose kind and
//! child ids equal those of a stored node gets that node's id, so (children first) structurally
//! equal terms get one id. This is the recorder obligation of `docs/nested-public/contract.md` §0
//! decision 1: positive equality in the circuit is id equality.

use std::collections::HashMap;

use vlean_cert::{self as c, Field};
use vlean_hash as h;

/// A store id or a natural, as a rule field holds it.
pub type Id = u64;

/// Where emitted nodes and rows go. Implemented by [`CertSink`] (the recorder's certificate) and by
/// the circuit's kernel test harness (`tests/kernel/tests/nested_public/producer.rs`).
pub trait Sink {
    /// The id of the level node `node`, interned.
    fn level(&mut self, node: c::LevelNode) -> Id;
    /// The id of the expression node `node`, interned; the store attributes (`lbr`, `fvb`, `lpb`,
    /// axiom set) are computed from the children.
    fn expr(&mut self, node: c::ExprNode) -> Id;
    /// Read the bounds of an interned expression without walking the term again.
    fn expression(&self, id: Id) -> &c::Expression;
    /// The id of the expression array `[entries…]` (its last snoc cell), interned cell by cell.
    fn expr_array(&mut self, entries: &[Id]) -> Id;
    /// Intern one more entry given the id of the prefix.
    fn expr_snoc(&mut self, prefix: Id, entry: Id) -> Id;
    /// The id of the level array `[entries…]`, interned cell by cell.
    fn level_array(&mut self, entries: &[Id]) -> Id;
    /// The slot of the con-leche constant name `name` (an export name index).
    fn slot(&mut self, name: u64) -> Id;
    /// Add a rule row: `rank` is `Some` for a ranked row. Every field is an integer.
    fn row(&mut self, rule: &str, fields: &[(&str, u64)], rank: Option<u64>);
    /// Add a rule row with digest fields (`Field::Digest`, `Field::Digests`) besides its integer
    /// fields.
    fn row_with(
        &mut self,
        rule: &str,
        fields: &[(&str, u64)],
        digests: &[(&str, Field)],
        rank: Option<u64>,
    );
    /// The rank of the ranked facts (`ConstType`, `IndData`, `CtorData`, …) of `slot`: its
    /// admission rank, 0 for an import.
    fn rank(&mut self, slot: Id) -> u64;
    /// The kind of `slot`'s record (what `np-view-not-*` rows read).
    fn kind(&mut self, slot: Id) -> c::SlotKind;
    /// The opening of the block of the inductive, constructor or recursor named `name` (an export
    /// name index), as the import addresses it.
    fn source_block(&mut self, name: u64) -> SourceBlock;
    /// The certificate the nodes and rows go to: its stores and slots, read by the seal's digests.
    fn certificate(&self) -> &c::Certificate;
    /// The axiom set of the union of the sets `ids`, interned.
    fn axiom_union(&mut self, ids: &[Id]) -> Id;
    /// The address of the slot `slot`: an import's address, or the address the export gives a
    /// constant this certificate admits.
    fn address(&self, slot: Id) -> c::Digest;
}

/// The opening of an imported inductive block: what `ctor-parent`, `block-spec-prefix` and
/// `np-view-blocktype` rows carry.
#[derive(Clone, Debug)]
pub struct SourceBlock {
    /// The structural root (`hash::block_address` of the member specifications).
    pub address: c::Digest,
    pub interfaces: c::Digest,
    /// The member specifications, in block order.
    pub specs: Vec<c::Digest>,
    pub universes: u64,
    pub params: u64,
}

impl SourceBlock {
    /// The bound root under which the members' addresses lie.
    pub fn bound(&self) -> c::Digest {
        h::to_u32s(&h::inductive::bind_block(
            h::from_u32s(self.address),
            h::from_u32s(self.interfaces),
        ))
    }
}

/// The block opening of every declaration of `import` that lies in an inductive block, by name.
pub fn source_blocks(import: &vlean_import::Import) -> HashMap<u64, SourceBlock> {
    import
        .decls
        .iter()
        .filter_map(|d| {
            let b = &import.blocks[d.block? as usize];
            let block = SourceBlock {
                address: h::to_u32s(&b.address),
                interfaces: h::to_u32s(&b.interfaces),
                specs: b.member_specs.iter().map(h::to_u32s).collect(),
                universes: b.universes,
                params: b.params,
            };
            Some((u64::from(d.name), block))
        })
        .collect()
}

/// Store node to id, and id to row position, for one store.
struct Index<K> {
    ids: HashMap<K, Id>,
    rows: HashMap<Id, usize>,
    /// The sequence number of the next appended row: one above every row of the store. The sink
    /// is the store's only writer while it lives, so it is kept here rather than recomputed.
    next: u64,
}

impl<K: Eq + std::hash::Hash> Index<K> {
    /// The index of `store`, each row keyed by `key` of its node (the key lookups use).
    fn of<T>(store: &c::Store<T>, key: impl Fn(&T) -> K) -> Self {
        let mut index = Self {
            ids: HashMap::new(),
            rows: HashMap::new(),
            next: 0,
        };
        for (i, row) in store.rows.iter().enumerate() {
            let id = row.id(store.providers).expect("a valid store id");
            index.ids.entry(key(&row.node)).or_insert(id);
            index.rows.insert(id, i);
            index.next = index.next.max(row.seq + 1);
        }
        index
    }

    fn get<'s, T>(&self, store: &'s c::Store<T>, id: Id) -> &'s T {
        &store.rows[self.rows[&id]].node
    }

    /// Append `node` with an id above every id of the store, so children precede parents.
    fn push<T>(&mut self, store: &mut c::Store<T>, key: K, node: T) -> Id {
        let seq = self.next;
        self.next += 1;
        let id = seq * u64::from(store.providers);
        self.rows.insert(id, store.rows.len());
        store.rows.push(c::Row { seq, tag: 0, node });
        self.ids.insert(key, id);
        id
    }
}

/// A sink over a materialized certificate: nodes already stored are reused, new ones appended,
/// rows appended to `rules`. The slots of the names the rows mention are given by the caller (the
/// materializer creates them).
pub struct CertSink<'c> {
    cert: &'c mut c::Certificate,
    slots: HashMap<u64, Id>,
    blocks: HashMap<u64, SourceBlock>,
    addresses: HashMap<Id, c::Digest>,
    levels: Index<c::LevelNode>,
    exprs: Index<c::ExprNode>,
    expr_arrays: Index<c::ArrayNode>,
    level_arrays: Index<c::ArrayNode>,
    axioms: HashMap<Vec<c::Digest>, Id>,
}

impl<'c> CertSink<'c> {
    /// `slots` maps each con-leche constant name the rows may mention to its slot id.
    pub fn new(cert: &'c mut c::Certificate, slots: HashMap<u64, Id>) -> CertSink<'c> {
        let s = &cert.stores;
        let axioms = s
            .axiom_sets
            .iter()
            .filter_map(|a| Some((a.addresses.clone()?, a.id)))
            .collect();
        CertSink {
            levels: Index::of(&s.levels, |l| l.node.clone()),
            exprs: Index::of(&s.expressions, |e| e.node.clone()),
            expr_arrays: Index::of(&s.expression_arrays, |a| a.node.clone()),
            level_arrays: Index::of(&s.level_arrays, |a| a.node.clone()),
            axioms,
            slots,
            blocks: HashMap::new(),
            addresses: HashMap::new(),
            cert,
        }
    }

    /// The sink with the openings of the imported blocks the rows read (see [`source_blocks`]).
    pub fn with_blocks(mut self, blocks: HashMap<u64, SourceBlock>) -> CertSink<'c> {
        self.blocks = blocks;
        self
    }

    /// The sink with the addresses of the slots the certificate admits (imports carry theirs).
    pub fn with_addresses(mut self, addresses: HashMap<Id, c::Digest>) -> CertSink<'c> {
        self.addresses = addresses;
        self
    }

    fn level_lpb(&self, id: Id) -> u64 {
        self.levels.get(&self.cert.stores.levels, id).lpb
    }

    /// The axiom set of the union of `ids` (canonical address list), as the materializer forms it.
    fn union(&mut self, ids: &[Id]) -> Id {
        let mut addresses = vec![];
        for &id in ids {
            let set = self
                .cert
                .stores
                .axiom_sets
                .iter()
                .find(|a| a.id == id)
                .expect("a stored axiom set");
            addresses.extend_from_slice(set.addresses.as_ref().expect("an opened axiom set"));
        }
        let hs: Vec<_> = addresses.iter().map(|a| h::from_u32s(*a)).collect();
        let canonical: Vec<_> = h::canonical_axioms(&hs).iter().map(h::to_u32s).collect();
        if let Some(&id) = self.axioms.get(&canonical) {
            return id;
        }
        let id = self
            .cert
            .stores
            .axiom_sets
            .iter()
            .map(|a| a.id + 1)
            .max()
            .unwrap_or(0);
        let digest = h::to_u32s(&h::axiom_set(&hs).expect("an axiom set digest"));
        self.cert.stores.axiom_sets.push(c::AxiomSet {
            id,
            digest,
            addresses: Some(canonical.clone()),
        });
        self.axioms.insert(canonical, id);
        id
    }

    fn array(&mut self, universe: bool, entries: &[Id]) -> Id {
        let mut array = self.array_node(universe, c::ArrayNode::Nil);
        for &entry in entries {
            array = self.array_node(
                universe,
                c::ArrayNode::Snoc {
                    prefix: array,
                    entry,
                },
            );
        }
        array
    }

    fn array_node(&mut self, universe: bool, node: c::ArrayNode) -> Id {
        if universe {
            if let Some(&id) = self.level_arrays.ids.get(&node) {
                return id;
            }
            let (len, lpb) = match node {
                c::ArrayNode::Nil => (0, 0),
                c::ArrayNode::Snoc { prefix, entry } => {
                    let p = self
                        .level_arrays
                        .get(&self.cert.stores.level_arrays, prefix);
                    (p.len + 1, p.lpb.max(self.level_lpb(entry)))
                }
            };
            let array = c::LevelArray {
                node: node.clone(),
                len,
                lpb,
            };
            self.level_arrays
                .push(&mut self.cert.stores.level_arrays, node, array)
        } else {
            if let Some(&id) = self.expr_arrays.ids.get(&node) {
                return id;
            }
            let (len, lbr, fvb) = match node {
                c::ArrayNode::Nil => (0, 0, 0),
                c::ArrayNode::Snoc { prefix, entry } => {
                    let p = self
                        .expr_arrays
                        .get(&self.cert.stores.expression_arrays, prefix);
                    let e = self.expression(entry);
                    (p.len + 1, p.lbr.max(e.lbr), p.fvb.max(e.fvb))
                }
            };
            let array = c::ExpressionArray {
                node: node.clone(),
                len,
                lbr,
                fvb,
            };
            self.expr_arrays
                .push(&mut self.cert.stores.expression_arrays, node, array)
        }
    }
}

impl Sink for CertSink<'_> {
    fn expression(&self, id: Id) -> &c::Expression {
        self.exprs.get(&self.cert.stores.expressions, id)
    }

    fn level(&mut self, node: c::LevelNode) -> Id {
        if let Some(&id) = self.levels.ids.get(&node) {
            return id;
        }
        let lpb = match node {
            c::LevelNode::Zero => 0,
            c::LevelNode::Param { index } => index + 1,
            c::LevelNode::Succ { level } => self.level_lpb(level),
            c::LevelNode::Max { left, right } | c::LevelNode::Imax { left, right } => {
                self.level_lpb(left).max(self.level_lpb(right))
            }
        };
        self.levels.push(
            &mut self.cert.stores.levels,
            node.clone(),
            c::Level { node, lpb },
        )
    }

    fn expr(&mut self, node: c::ExprNode) -> Id {
        if let Some(&id) = self.exprs.ids.get(&node) {
            return id;
        }
        let (mut lbr, mut fvb, mut lpb) = (0, 0, 0);
        let mut axes = vec![];
        let mut child = |s: &Self, id: Id, binder: bool| {
            let e = s.expression(id);
            lbr = lbr.max(e.lbr.saturating_sub(u64::from(binder)));
            fvb = fvb.max(e.fvb);
            lpb = lpb.max(e.lpb);
            axes.push(e.ax);
        };
        match node {
            c::ExprNode::Bvar { index } => lbr = index + 1,
            c::ExprNode::Fvar { level, ty } => {
                child(self, ty, false);
                fvb = fvb.max(level + 1);
            }
            c::ExprNode::Sort { level } => lpb = self.level_lpb(level),
            c::ExprNode::Const { slot, levels } => {
                lpb = self
                    .level_arrays
                    .get(&self.cert.stores.level_arrays, levels)
                    .lpb;
                axes.push(self.cert.slots.rows[slot as usize].node.ax);
            }
            c::ExprNode::App { function, argument } => {
                child(self, function, false);
                child(self, argument, false);
            }
            c::ExprNode::Lam { domain, body } | c::ExprNode::Pi { domain, body } => {
                child(self, domain, false);
                child(self, body, true);
            }
            c::ExprNode::Let { ty, value, body } => {
                child(self, ty, false);
                child(self, value, false);
                child(self, body, true);
            }
            c::ExprNode::Proj { target, .. } => child(self, target, false),
            c::ExprNode::Nat { .. } | c::ExprNode::Str { .. } => (),
        }
        let ax = self.union(&axes);
        let expression = c::Expression {
            node: node.clone(),
            lbr,
            fvb,
            lpb,
            ax,
        };
        self.exprs
            .push(&mut self.cert.stores.expressions, node, expression)
    }

    fn expr_array(&mut self, entries: &[Id]) -> Id {
        self.array(false, entries)
    }

    fn expr_snoc(&mut self, prefix: Id, entry: Id) -> Id {
        self.array_node(false, c::ArrayNode::Snoc { prefix, entry })
    }

    fn level_array(&mut self, entries: &[Id]) -> Id {
        self.array(true, entries)
    }

    fn slot(&mut self, name: u64) -> Id {
        *self
            .slots
            .get(&name)
            .unwrap_or_else(|| panic!("no slot for the constant {name}"))
    }

    fn row(&mut self, rule: &str, fields: &[(&str, u64)], rank: Option<u64>) {
        self.row_with(rule, fields, &[], rank);
    }

    fn row_with(
        &mut self,
        rule: &str,
        fields: &[(&str, u64)],
        digests: &[(&str, Field)],
        rank: Option<u64>,
    ) {
        self.cert.rules.push(c::RuleInstance {
            rule: rule.into(),
            fields: fields
                .iter()
                .map(|&(k, v)| (k.into(), Field::Integer(v)))
                .chain(digests.iter().map(|(k, v)| (k.to_string(), v.clone())))
                .collect(),
            rank,
        });
    }

    fn rank(&mut self, slot: Id) -> u64 {
        let s = &self.cert.slots;
        let row = s
            .rows
            .iter()
            .find(|r| r.id(s.providers) == Some(slot))
            .unwrap_or_else(|| panic!("no slot {slot}"));
        row.node.role.admission_rank().unwrap_or(0)
    }

    fn kind(&mut self, slot: Id) -> c::SlotKind {
        let s = &self.cert.slots;
        let row = s
            .rows
            .iter()
            .find(|r| r.id(s.providers) == Some(slot))
            .unwrap_or_else(|| panic!("no slot {slot}"));
        row.node.kind.clone()
    }

    fn source_block(&mut self, name: u64) -> SourceBlock {
        self.blocks
            .get(&name)
            .cloned()
            .unwrap_or_else(|| panic!("no imported block opening for the constant {name}"))
    }

    fn certificate(&self) -> &c::Certificate {
        self.cert
    }

    fn axiom_union(&mut self, ids: &[Id]) -> Id {
        self.union(ids)
    }

    fn address(&self, slot: Id) -> c::Digest {
        import_address(self.cert, &self.addresses, slot)
    }
}

/// The address of `slot`: from `admitted`, else from the certificate's import of it.
pub fn import_address(
    cert: &c::Certificate,
    admitted: &HashMap<Id, c::Digest>,
    slot: Id,
) -> c::Digest {
    if let Some(a) = admitted.get(&slot) {
        return *a;
    }
    cert.imports
        .iter()
        .find(|i| i.slot == slot)
        .unwrap_or_else(|| panic!("no address for the slot {slot}"))
        .address
}
