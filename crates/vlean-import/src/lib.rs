//! Importer: lean4export NDJSON (format 3.1.0) to addressed declarations.
//!
//! Untrusted. It strips names, binder information, and metadata, drops `unsafe` and `partial`
//! declarations, computes addresses, info digests, and axiom sets with `vlean-hash`, and builds the
//! declaration DAG. Encodings follow `docs/hashing.md`.
//!
//! `Import::add` fills the tables in input order. `Import::finish` then walks every
//! declaration (`resolve`) and hashes them on several threads (`digest`).

use rustc_hash::FxHashMap;
use std::collections::{BTreeMap, HashMap};

use vlean_hash::{self as vh, Digest, NamePart};

mod batch;
mod digest;
pub mod openings;
pub mod parallel;
mod resolve;

pub use vlean_export::RecordError as ImportError;
pub use vlean_export::*;

#[derive(Clone, Copy, Debug)]
enum LevelNode {
    Zero,
    Succ(u32),
    Max(u32, u32),
    IMax(u32, u32),
    Param(u32),
}

#[derive(Clone, Copy, Debug)]
enum ExprNode {
    BVar(u32),
    Sort(u32),
    /// Name, index into `Import::level_lists`.
    Const(u32, u32),
    App(u32, u32),
    Lam(u32, u32),
    Pi(u32, u32),
    Let(u32, u32, u32),
    Proj(u32, u32, u32),
    /// Index into `Import::literals`.
    Nat(u32),
    Str(u32),
    MData(u32),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Kind {
    Axiom,
    Definition,
    Theorem,
    Opaque,
    Quotient,
    Inductive,
    Constructor,
    Recursor,
}

impl Kind {
    pub const ALL: [Kind; 8] = [
        Kind::Axiom,
        Kind::Definition,
        Kind::Theorem,
        Kind::Opaque,
        Kind::Quotient,
        Kind::Inductive,
        Kind::Constructor,
        Kind::Recursor,
    ];
}

#[derive(Clone, Debug)]
pub struct Decl {
    pub name: u32,
    pub kind: Kind,
    pub address: Digest,
    pub info: Digest,
    /// Interned axiom set.
    pub axioms: u32,
    /// Declarations mentioned in the type and value (for blocks: in the whole block).
    pub deps: Vec<u32>,
    pub block: Option<u32>,
    /// Distinct expression nodes reachable from the type and value.
    pub size: u64,
}

#[derive(Clone, Debug)]
pub struct BlockStats {
    /// The structural root used when opening an earlier nested container.
    pub address: Digest,
    pub interfaces: Digest,
    pub member_specs: Vec<Digest>,
    pub specifications: Vec<vh::IndSpec>,
    pub universes: u64,
    pub params: u64,
    pub types: usize,
    pub ctors: usize,
    pub recs: usize,
    pub nested: bool,
    pub size: u64,
}

/// What was dropped or could not be addressed.
#[derive(Clone, Debug, Default)]
pub struct Skipped {
    pub units: Vec<(Vec<u32>, String)>,
    pub unsafe_or_partial: BTreeMap<&'static str, u64>,
    /// Declarations outside the supported fragment (nested inductive blocks).
    pub unsupported: BTreeMap<&'static str, u64>,
    /// Declarations that mention a constant without an address.
    pub unresolved: Vec<(u32, u32)>,
}

/// A declaration of the export that waits for its address.
enum Unit {
    Simple {
        kind: Kind,
        name: u32,
        params: Vec<u32>,
        ty: u32,
        value: Option<u32>,
        /// The axioms of a theorem whose proof is left out, by name.
        axioms: Option<Vec<u32>>,
    },
    /// A theorem without its proof whose axioms are unknown.
    Unproved(u32),
    Quot(QuotDecl),
    /// The recursors are in canonical order.
    Block(InductiveDecl),
    /// An unsafe or partial declaration, with its reason and its counter.
    Dropped(Vec<u32>, String, &'static str),
}

#[derive(Default)]
pub struct Import {
    pub names: Vec<NameNode>,
    /// Declarations with an address, in export order.
    pub decls: Vec<Decl>,
    /// Name index -> declaration index.
    pub by_name: HashMap<u32, u32>,
    pub blocks: Vec<BlockStats>,
    /// Interned axiom sets: sorted declaration indices of axioms.
    pub axiom_sets: Vec<Vec<u32>>,
    pub skipped: Skipped,
    /// Input lines read.
    pub lines: u64,
    /// Blocks whose recursors the export lists in another order than the canonical one.
    pub reordered_recursor_blocks: u64,
    axiom_set_digests: Vec<Option<Digest>>,
    name_digests: FxHashMap<u32, Digest>,
    tables: Tables,
}

/// The export's rows, dropped when the addresses are known.
#[derive(Default)]
struct Tables {
    levels: Vec<LevelNode>,
    level_has_param: Vec<bool>,
    level_lists: Vec<Box<[u32]>>,
    level_list_ids: FxHashMap<Box<[u32]>, u32>,
    list_has_param: Vec<bool>,
    exprs: Vec<ExprNode>,
    expr_has_param: Vec<bool>,
    literals: Vec<Box<str>>,
    units: Vec<Unit>,
}

fn set<T: Clone>(v: &mut Vec<T>, i: u32, x: T, fill: T) {
    let i = i as usize;
    if v.len() <= i {
        v.resize(i + 1, fill);
    }
    v[i] = x;
}

impl Import {
    pub fn new() -> Self {
        Self {
            names: vec![NameNode::Anon],
            axiom_sets: vec![vec![]],
            axiom_set_digests: vec![None],
            tables: Tables {
                levels: vec![LevelNode::Zero],
                level_has_param: vec![false],
                ..Default::default()
            },
            ..Default::default()
        }
    }

    pub fn read(&mut self, reader: impl std::io::Read) -> Result<(), ImportError> {
        stream(
            reader,
            |_| {},
            |batches| {
                for batch in batches {
                    self.add(&batch?);
                }
                self.finish();
                Ok(())
            },
        )
    }

    /// Add the next rows of the stream to the tables.
    pub fn add(&mut self, batch: &Batch) {
        let mut recursors = batch.recursors.iter();
        for record in &batch.records {
            self.record(record, &mut recursors);
        }
        self.lines += batch.lines;
    }

    /// Compute the address, info and axioms of every declaration, after the last row.
    pub fn finish(&mut self) {
        let tables = std::mem::take(&mut self.tables);
        self.resolve(tables, None);
    }

    /// Like `finish`, also return the final address and info hash inputs in
    /// declaration order. The ordinary recorder never retains these inputs.
    pub fn finish_with_openings(&mut self) -> Vec<openings::Opening> {
        let tables = std::mem::take(&mut self.tables);
        let mut found = Vec::new();
        self.resolve(tables, Some(&mut found));
        found.sort_unstable_by_key(|x| x.0);
        assert_eq!(found.len(), self.decls.len());
        found
            .into_iter()
            .enumerate()
            .map(|(i, (key, pair))| {
                assert_eq!(key as usize, i);
                pair
            })
            .collect()
    }

    fn record<'a>(
        &mut self,
        record: &Record,
        recursors: &mut impl Iterator<Item = &'a Vec<usize>>,
    ) {
        let t = &mut self.tables;
        match record {
            Record::Meta(_) => {}
            Record::Name(i, node) => set(&mut self.names, *i, node.clone(), NameNode::Anon),
            Record::Level(i, node) => {
                let (node, has_param) = match *node {
                    LevelRecord::Succ(a) => (LevelNode::Succ(a), t.level_has_param[a as usize]),
                    LevelRecord::Max(a, b) => (
                        LevelNode::Max(a, b),
                        t.level_has_param[a as usize] || t.level_has_param[b as usize],
                    ),
                    LevelRecord::IMax(a, b) => (
                        LevelNode::IMax(a, b),
                        t.level_has_param[a as usize] || t.level_has_param[b as usize],
                    ),
                    LevelRecord::Param(p) => (LevelNode::Param(p), true),
                };
                set(&mut t.levels, *i, node, LevelNode::Zero);
                set(&mut t.level_has_param, *i, has_param, false);
            }
            Record::Expr(i, node) => t.expression(*i, node),
            Record::Decl(decl) => {
                let unit = match &**decl {
                    DeclRecord::Axiom(d) if d.is_unsafe => {
                        Unit::Dropped(vec![d.name], "unsafe axiom".into(), "axiom")
                    }
                    DeclRecord::Axiom(d) => {
                        Unit::simple(Kind::Axiom, d.name, &d.level_params, d.ty, None)
                    }
                    DeclRecord::Def(d) if d.safety != "safe" => Unit::Dropped(
                        vec![d.name],
                        format!("{} definition", d.safety),
                        if d.safety == "partial" {
                            "partial def"
                        } else {
                            "unsafe def"
                        },
                    ),
                    DeclRecord::Def(d) => Unit::simple(
                        Kind::Definition,
                        d.name,
                        &d.level_params,
                        d.ty,
                        Some(d.value),
                    ),
                    DeclRecord::Thm(d) => match (d.value, &d.axioms) {
                        (None, None) => Unit::Unproved(d.name),
                        (value, axioms) => Unit::Simple {
                            kind: Kind::Theorem,
                            name: d.name,
                            params: d.level_params.clone(),
                            ty: d.ty,
                            value,
                            axioms: axioms.clone(),
                        },
                    },
                    DeclRecord::Opaque(d) if d.is_unsafe => {
                        Unit::Dropped(vec![d.name], "unsafe opaque".into(), "opaque")
                    }
                    DeclRecord::Opaque(d) => {
                        Unit::simple(Kind::Opaque, d.name, &d.level_params, d.ty, Some(d.value))
                    }
                    DeclRecord::Quot(d) => Unit::Quot(d.clone()),
                    DeclRecord::Inductive(d) if d.types.iter().any(|t| t.is_unsafe) => {
                        recursors.next();
                        Unit::Dropped(
                            d.member_names().collect(),
                            "unsafe inductive block".into(),
                            "inductive block",
                        )
                    }
                    DeclRecord::Inductive(d) => {
                        let mut d = d.clone();
                        let positions = recursors.next().expect("one entry for each block");
                        if !positions.is_sorted() {
                            self.reordered_recursor_blocks += 1;
                            let mut indexed: Vec<_> = positions.iter().zip(d.recs).collect();
                            indexed.sort_unstable_by_key(|(index, _)| **index);
                            d.recs = indexed.into_iter().map(|(_, r)| r).collect();
                        }
                        Unit::Block(d)
                    }
                };
                t.units.push(unit);
            }
        }
    }

    pub fn name_string(&self, n: u32) -> String {
        name_string(&self.names, n)
    }

    pub fn name_parts(&self, n: u32) -> Vec<NamePart> {
        let mut parts = vec![];
        let mut cur = n;
        loop {
            match &self.names[cur as usize] {
                NameNode::Anon => break,
                NameNode::Str(p, s) => {
                    parts.push(NamePart::Str(s.clone()));
                    cur = *p;
                }
                NameNode::Num(p, s) => {
                    parts.push(NamePart::Num(s.clone()));
                    cur = *p;
                }
            }
        }
        parts.reverse();
        parts
    }

    pub fn name_digest(&mut self, n: u32) -> Digest {
        name_digest(&self.names, &mut self.name_digests, n)
    }

    pub fn axiom_set_digest(&mut self, id: u32) -> Digest {
        let id = id as usize;
        if self.axiom_set_digests.len() < self.axiom_sets.len() {
            self.axiom_set_digests.resize(self.axiom_sets.len(), None);
        }
        *self.axiom_set_digests[id].get_or_insert_with(|| {
            let addrs: Vec<Digest> = self.axiom_sets[id]
                .iter()
                .map(|&d| self.decls[d as usize].address)
                .collect();
            vh::axiom_set(&addrs).unwrap()
        })
    }

    pub fn core(&mut self, d: u32) -> Digest {
        let axioms = self.axiom_set_digest(self.decls[d as usize].axioms);
        let decl = &self.decls[d as usize];
        vh::core(&decl.address, &decl.info, &axioms)
    }

    /// The core of every declaration.
    pub fn cores(&mut self) -> Vec<Digest> {
        let axioms: Vec<_> = (0..self.axiom_sets.len() as u32)
            .map(|id| self.axiom_set_digest(id))
            .collect();
        parallel::map(
            &self.decls,
            || (),
            |_, d| vh::core(&d.address, &d.info, &axioms[d.axioms as usize]),
        )
    }
}

impl Unit {
    fn simple(kind: Kind, name: u32, params: &[u32], ty: u32, value: Option<u32>) -> Self {
        Self::Simple {
            kind,
            name,
            params: params.to_vec(),
            ty,
            value,
            axioms: None,
        }
    }
}

impl Tables {
    fn expression(&mut self, i: u32, node: &ExprRecord) {
        let p = |x: u32| self.expr_has_param[x as usize];
        let (node, has_param) = match *node {
            ExprRecord::BVar(x) => (ExprNode::BVar(x as u32), false),
            ExprRecord::Sort(l) => (ExprNode::Sort(l), self.level_has_param[l as usize]),
            ExprRecord::Const(name, ref us) => {
                let list = self.level_list(us);
                (
                    ExprNode::Const(name, list),
                    self.list_has_param[list as usize],
                )
            }
            ExprRecord::App(a, b) => (ExprNode::App(a, b), p(a) || p(b)),
            ExprRecord::Lam(a, b) => (ExprNode::Lam(a, b), p(a) || p(b)),
            ExprRecord::Pi(a, b) => (ExprNode::Pi(a, b), p(a) || p(b)),
            ExprRecord::Let {
                ty, value, body, ..
            } => (ExprNode::Let(ty, value, body), p(ty) || p(value) || p(body)),
            ExprRecord::Proj(name, index, e) => (ExprNode::Proj(name, index as u32, e), p(e)),
            ExprRecord::Nat(ref n) => (ExprNode::Nat(self.literal(n)), false),
            ExprRecord::Str(ref s) => (ExprNode::Str(self.literal(s)), false),
            ExprRecord::MData(e) => (ExprNode::MData(e), p(e)),
        };
        set(&mut self.exprs, i, node, ExprNode::BVar(0));
        set(&mut self.expr_has_param, i, has_param, false);
    }

    fn level_list(&mut self, us: &[u32]) -> u32 {
        if let Some(&i) = self.level_list_ids.get(us) {
            return i;
        }
        let i = self.level_lists.len() as u32;
        self.level_lists.push(us.into());
        self.list_has_param
            .push(us.iter().any(|&u| self.level_has_param[u as usize]));
        self.level_list_ids.insert(us.into(), i);
        i
    }

    fn literal(&mut self, s: &str) -> u32 {
        self.literals.push(s.into());
        (self.literals.len() - 1) as u32
    }
}

/// The dotted spelling of a name.
pub fn name_string(names: &[NameNode], mut n: u32) -> String {
    let mut parts = Vec::new();
    while let NameNode::Str(p, s) | NameNode::Num(p, s) = &names[n as usize] {
        parts.push(s.as_str());
        n = *p;
    }
    parts.reverse();
    // A prefix that spells the empty string gets no separator.
    let first = parts
        .iter()
        .position(|part| !part.is_empty())
        .unwrap_or(parts.len());
    parts[first..].join(".")
}

/// The digest of a name. `memo` keeps the digests of the name and its prefixes.
fn name_digest(names: &[NameNode], memo: &mut FxHashMap<u32, Digest>, n: u32) -> Digest {
    let mut pending = vec![];
    let mut at = n;
    let mut digest = loop {
        if let Some(d) = memo.get(&at) {
            break *d;
        }
        match &names[at as usize] {
            NameNode::Anon => break vh::name_anon(),
            NameNode::Str(p, _) | NameNode::Num(p, _) => {
                pending.push(at);
                at = *p;
            }
        }
    };
    for id in pending.into_iter().rev() {
        digest = match &names[id as usize] {
            NameNode::Str(_, s) => vh::name_str(&digest, s),
            NameNode::Num(_, s) => vh::name_num(&digest, s),
            NameNode::Anon => unreachable!(),
        }
        .expect("name component too large");
        memo.insert(id, digest);
    }
    digest
}

const _: () = assert!(std::mem::size_of::<ExprNode>() == 16);
