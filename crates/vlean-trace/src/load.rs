//! The environment of an export. One thread validates the rows in order, and addresses them if
//! asked. Another interns the validated rows into the expression store.
use crate::{
    env::{ConstInfo, ConstKind, Declaration, Env, QuotKind, RecRule},
    expr::{ExprNode, Store, E},
    index::{mix, Interner},
    level::{LevelNode, L},
};
use num_bigint::BigUint;
use std::{io::Read, sync::mpsc::sync_channel, thread};
use vlean_export::{stream, Batch, DeclRecord, ExprRecord, LevelRecord, NameNode, Record};
use vlean_import::{Import, ImportError, Validation};

/// Validated batches that wait for the store.
const QUEUE: usize = 4;
/// Expressions hashed before the first of them is interned.
const AHEAD: usize = 64;

/// The returned environment has no constants added yet; the declarations are in export order.
pub fn load(reader: impl Read) -> Result<(Env, Vec<Declaration>), String> {
    let mut validation = Validation::default();
    let mut lines = 0;
    load_inner(
        reader,
        |_| {},
        |batch| match batch {
            Some(batch) => batch.validate(&mut validation, &mut lines, |_, _| {}),
            None => validation
                .finish()
                .map_err(|cause| ImportError::new(lines, cause)),
        },
    )
}

/// Build the addressed import and the recording environment from the same parsed records.
pub fn load_with_import(reader: impl Read) -> Result<(Env, Vec<Declaration>, Import), String> {
    load_observed(reader, |_| {})
}

/// `load_with_import` that also passes the raw input to `observe`, on another thread.
pub fn load_observed(
    reader: impl Read,
    observe: impl FnMut(&[u8]) + Send,
) -> Result<(Env, Vec<Declaration>, Import), String> {
    let mut import = Import::new();
    let (env, decls) = load_inner(reader, observe, |batch| match batch {
        Some(batch) => import.records(batch),
        None => import.finish(),
    })?;
    Ok((env, decls, import))
}

/// `check` receives every batch, then `None` at the end of the stream.
fn load_inner(
    reader: impl Read,
    observe: impl FnMut(&[u8]) + Send,
    mut check: impl FnMut(Option<&Batch>) -> Result<(), ImportError> + Send,
) -> Result<(Env, Vec<Declaration>), String> {
    stream(reader, observe, |batches| {
        thread::scope(|scope| {
            let (send, receive) = sync_channel::<Batch>(QUEUE);
            let tables = scope.spawn(move || {
                let mut loader = Loader::new();
                for batch in receive {
                    loader.records(batch.records);
                }
                loader.finish()
            });
            for batch in batches {
                check(Some(&batch))?;
                if send.send(batch).is_err() {
                    // The other thread panicked. Its panic is raised below.
                    break;
                }
            }
            drop(send);
            let checked = check(None);
            let tables = tables
                .join()
                .unwrap_or_else(|panic| std::panic::resume_unwind(panic));
            checked.map(|()| tables)
        })
    })
    .map_err(|e| e.to_string())
}

/// An export expression.
#[derive(Clone, Copy)]
struct Term {
    /// Structural hash. Equal expressions have equal hashes.
    hash: u32,
    id: E,
    /// Loose bound variable range, times two, plus whether there is a universe parameter.
    props: u32,
}
const MISSING: Term = Term {
    hash: 0,
    id: E::MAX,
    props: 0,
};

/// An expression that is hashed but not interned. Its children are export indices.
enum Pending {
    Node(ExprNode),
    /// Metadata stands for the expression below it.
    Same(u32),
}

/// Builds the store from validated records.
struct Loader {
    /// Everything except the expression nodes.
    store: Store,
    names: Vec<NameNode>,
    decls: Vec<Declaration>,
    /// Export index -> store identifier.
    levels: Vec<L>,
    terms: Vec<Term>,
    pending: Vec<(u32, Pending)>,
    interner: Interner,
    nodes: Vec<ExprNode>,
    lbr: Vec<u32>,
    has_lparam: Vec<bool>,
}

fn set<T: Clone>(v: &mut Vec<T>, i: u32, x: T, fill: T) {
    let i = i as usize;
    if v.len() <= i {
        v.resize(i + 1, fill);
    }
    v[i] = x;
}

impl Loader {
    fn new() -> Self {
        Self {
            store: Store::new(),
            names: vec![NameNode::Anon],
            decls: vec![],
            levels: vec![crate::level::ZERO],
            terms: vec![],
            pending: Vec::with_capacity(AHEAD),
            interner: Interner::new(),
            nodes: vec![],
            lbr: vec![],
            has_lparam: vec![],
        }
    }

    fn records(&mut self, records: Vec<Record>) {
        for record in records {
            match record {
                Record::Meta(_) => {}
                Record::Name(i, node) => set(&mut self.names, i, node, NameNode::Anon),
                Record::Level(i, node) => {
                    let level = |l: u32| self.levels[l as usize];
                    // Export levels are not simplified; hash-cons them as given.
                    let node = match node {
                        LevelRecord::Succ(a) => LevelNode::Succ(level(a)),
                        LevelRecord::Max(a, b) => LevelNode::Max(level(a), level(b)),
                        LevelRecord::IMax(a, b) => LevelNode::IMax(level(a), level(b)),
                        LevelRecord::Param(p) => LevelNode::Param(p),
                    };
                    let id = self.store.levels.mk(node);
                    set(&mut self.levels, i, id, L::MAX);
                }
                Record::Expr(i, node) => {
                    self.hash(i, node);
                    if self.pending.len() == AHEAD {
                        self.intern();
                    }
                }
                Record::Decl(decl) => {
                    self.intern();
                    self.declaration(*decl);
                }
            }
        }
        self.intern();
    }

    /// Compute the hash and properties of an expression, and request its slot of the interner.
    #[inline(always)]
    fn hash(&mut self, i: u32, node: ExprRecord) {
        let term = |x: u32| self.terms[x as usize];
        // The range below a binder of a body with this range.
        let under = |props: u32| (props >> 1).saturating_sub(1) << 1;
        let leaf = |tag: u64, id: u32| mix(u64::from(id), tag);
        let nodes =
            |tag: u64, a: Term, b: Term| mix(u64::from(a.hash) | u64::from(b.hash) << 32, tag);
        let join = |a: u32, b: u32| (a >> 1).max(b >> 1) << 1 | (a | b) & 1;
        let (hash, props, node) = match node {
            ExprRecord::BVar(n) => {
                let n = n as u32;
                (leaf(0, n), (n + 1) << 1, ExprNode::BVar(n))
            }
            ExprRecord::Sort(l) => {
                let l = self.levels[l as usize];
                let props = u32::from(self.store.levels.has_param(l));
                (leaf(1, l), props, ExprNode::Sort(l))
            }
            ExprRecord::Const(name, us) => {
                let us: Vec<L> = us.iter().map(|&u| self.levels[u as usize]).collect();
                let list = self.store.mk_llist(&us);
                let props = us.iter().any(|&l| self.store.levels.has_param(l));
                (
                    mix(u64::from(name) | u64::from(list) << 32, 2),
                    u32::from(props),
                    ExprNode::Const(name, list),
                )
            }
            ExprRecord::App(f, a) => {
                let (x, y) = (term(f), term(a));
                (nodes(3, x, y), join(x.props, y.props), ExprNode::App(f, a))
            }
            ExprRecord::Lam(ty, body) | ExprRecord::Pi(ty, body) => {
                let (x, y) = (term(ty), term(body));
                let props = join(x.props, under(y.props) | y.props & 1);
                if matches!(node, ExprRecord::Lam(..)) {
                    (nodes(4, x, y), props, ExprNode::Lam(ty, body))
                } else {
                    (nodes(5, x, y), props, ExprNode::Pi(ty, body))
                }
            }
            ExprRecord::Let {
                ty, value, body, ..
            } => {
                let (x, y, z) = (term(ty), term(value), term(body));
                let props = join(join(x.props, y.props), under(z.props) | z.props & 1);
                let hash = nodes(6 | u64::from(z.hash) << 32, x, y);
                (hash, props, ExprNode::Let(ty, value, body))
            }
            ExprRecord::Proj(name, index, e) => {
                let (index, x) = (index as u32, term(e));
                (
                    mix(
                        u64::from(name) | u64::from(index) << 32,
                        7 | u64::from(x.hash) << 32,
                    ),
                    x.props,
                    ExprNode::Proj(name, index, e),
                )
            }
            ExprRecord::Nat(n) => {
                let value: BigUint = n.parse().expect("validated Nat literal");
                let id = self.store.nat_index(value);
                (leaf(8, id), 0, ExprNode::NatLit(id))
            }
            ExprRecord::Str(s) => {
                let id = self.store.str_index(s.into());
                (leaf(9, id), 0, ExprNode::StrLit(id))
            }
            ExprRecord::MData(e) => {
                let term = Term {
                    id: E::MAX,
                    ..term(e)
                };
                set(&mut self.terms, i, term, MISSING);
                self.pending.push((i, Pending::Same(e)));
                return;
            }
        };
        let hash = (hash >> 32) as u32;
        self.interner.prefetch(hash);
        let term = Term {
            hash,
            id: E::MAX,
            props,
        };
        set(&mut self.terms, i, term, MISSING);
        self.pending.push((i, Pending::Node(node)));
    }

    /// Assign identifiers to the pending expressions, in input order.
    fn intern(&mut self) {
        for (i, pending) in self.pending.drain(..) {
            let id = |x: u32| self.terms[x as usize].id;
            let node = match pending {
                Pending::Same(e) => {
                    self.terms[i as usize].id = id(e);
                    continue;
                }
                Pending::Node(node) => match node {
                    ExprNode::App(f, a) => ExprNode::App(id(f), id(a)),
                    ExprNode::Lam(t, b) => ExprNode::Lam(id(t), id(b)),
                    ExprNode::Pi(t, b) => ExprNode::Pi(id(t), id(b)),
                    ExprNode::Let(t, v, b) => ExprNode::Let(id(t), id(v), id(b)),
                    ExprNode::Proj(s, n, e) => ExprNode::Proj(s, n, id(e)),
                    leaf => leaf,
                },
            };
            let term = &mut self.terms[i as usize];
            let (id, new) = self
                .interner
                .find_or_insert(term.hash, node, &mut self.nodes);
            term.id = id;
            if new {
                self.lbr.push(term.props >> 1);
                self.has_lparam.push(term.props & 1 == 1);
            }
        }
    }

    fn finish(self) -> (Env, Vec<Declaration>) {
        let Self {
            mut store,
            names,
            decls,
            terms,
            interner,
            nodes,
            lbr,
            has_lparam,
            ..
        } = self;
        drop((terms, interner));
        store.set_input(nodes, lbr, has_lparam);
        (Env::from_tables(store, names), decls)
    }

    fn declaration(&mut self, decl: DeclRecord) {
        let e = |x: u32| self.terms[x as usize].id;
        let simple = |name, lparams, ty, kind| {
            Declaration::Simple(ConstInfo {
                name,
                lparams,
                ty: e(ty),
                kind,
            })
        };
        let decl = match decl {
            DeclRecord::Axiom(d) if d.is_unsafe => return,
            DeclRecord::Def(d) if d.safety != "safe" => return,
            DeclRecord::Opaque(d) if d.is_unsafe => return,
            DeclRecord::Inductive(d) if d.types.iter().any(|t| t.is_unsafe) => return,
            DeclRecord::Axiom(d) => simple(d.name, d.level_params, d.ty, ConstKind::Axiom),
            DeclRecord::Def(d) => {
                let kind = ConstKind::Def {
                    value: e(d.value),
                    hints: d.hints,
                };
                simple(d.name, d.level_params, d.ty, kind)
            }
            DeclRecord::Thm(d) => {
                let kind = ConstKind::Thm { value: e(d.value) };
                simple(d.name, d.level_params, d.ty, kind)
            }
            DeclRecord::Opaque(d) => {
                let kind = ConstKind::Opaque { value: e(d.value) };
                simple(d.name, d.level_params, d.ty, kind)
            }
            DeclRecord::Quot(d) => {
                let kind = match d.kind.as_str() {
                    "type" => QuotKind::Type,
                    "ctor" => QuotKind::Ctor,
                    "lift" => QuotKind::Lift,
                    "ind" => QuotKind::Ind,
                    kind => unreachable!("validated quotient kind {kind}"),
                };
                simple(d.name, d.level_params, d.ty, ConstKind::Quot(kind))
            }
            DeclRecord::Inductive(d) => inductive(d, e),
        };
        self.decls.push(decl);
    }
}

fn inductive(d: vlean_export::InductiveDecl, e: impl Fn(u32) -> E) -> Declaration {
    let count = |n| u32::try_from(n).expect("validated inductive metadata");
    let lparams = d.types[0].level_params.clone();
    let types = d.types.into_iter().map(|t| ConstInfo {
        name: t.name,
        lparams: t.level_params,
        ty: e(t.ty),
        kind: ConstKind::Induct {
            num_params: count(t.num_params),
            num_indices: count(t.num_indices),
            all: t.all,
            ctors: t.ctors,
            is_rec: t.is_rec,
            num_nested: count(t.num_nested),
        },
    });
    let ctors = d.ctors.into_iter().map(|c| ConstInfo {
        name: c.name,
        lparams: lparams.clone(),
        ty: e(c.ty),
        kind: ConstKind::Ctor {
            induct: c.induct,
            cidx: count(c.cidx),
            num_params: count(c.num_params),
            num_fields: count(c.num_fields),
        },
    });
    let recs = d.recs.into_iter().map(|r| ConstInfo {
        name: r.name,
        lparams: r.level_params,
        ty: e(r.ty),
        kind: ConstKind::Rec {
            all: r.all,
            num_params: count(r.num_params),
            num_indices: count(r.num_indices),
            num_motives: count(r.num_motives),
            num_minors: count(r.num_minors),
            rules: r
                .rules
                .into_iter()
                .map(|x| RecRule {
                    ctor: x.ctor,
                    nfields: count(x.nfields),
                    rhs: e(x.rhs),
                })
                .collect(),
            k: r.k,
        },
    });
    Declaration::Inductive {
        types: types.collect(),
        ctors: ctors.collect(),
        recs: recs.collect(),
    }
}

#[cfg(test)]
mod loader_tests {
    use super::*;

    #[test]
    fn reject_forward_and_missing_level_references() {
        for input in [
            r#"{"il":7,"succ":99}
{"unknown":1}"#,
            r#"{"il":7,"succ":0}
{"il":8,"max":[0,3]}"#,
        ] {
            assert!(
                matches!(load_with_import(format!("{{\"meta\":{{\"format\":{{\"version\":\"3.1.0\"}}}}}}\n{input}").as_bytes()), Err(e) if e.contains("level order"))
            );
        }
    }
}
