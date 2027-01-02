//! The environment of an export. A thread collects the validated rows with their structural
//! hashes. At the end of the stream several threads find equal expressions and number the
//! distinct ones in input order.
use crate::{
    env::{ConstInfo, ConstKind, Declaration, Env, QuotKind, RecRule},
    expr::{ExprNode, Store, E},
    index::{mix, repeated, RANGE},
    level::{LevelNode, L},
};
use num_bigint::BigUint;
use std::{io::Read, sync::mpsc::sync_channel, thread};
use vlean_export::{stream, Batch, DeclRecord, ExprRecord, LevelRecord, NameNode, Record};
use vlean_import::{parallel, Import};

/// The returned environment has no constants added yet; the declarations are in export order.
pub fn load(reader: impl Read) -> Result<(Env, Vec<Declaration>), String> {
    stream(
        reader,
        |_| {},
        |batches| {
            let mut loader = Loader::new();
            for batch in batches {
                loader.add(batch.map_err(|e| e.to_string())?);
            }
            Ok(loader.finish())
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
    stream(reader, observe, |batches| {
        thread::scope(|scope| {
            let (send, receive) = sync_channel::<Batch>(4);
            let tables = scope.spawn(move || {
                let mut loader = Loader::new();
                for batch in receive {
                    loader.add(batch);
                }
                loader.finish()
            });
            let mut import = Import::new();
            for batch in batches {
                let batch = batch.map_err(|e| e.to_string())?;
                import.add(&batch);
                if send.send(batch).is_err() {
                    // The other thread panicked. Its panic is raised below.
                    break;
                }
            }
            drop(send);
            import.finish();
            let (env, decls) = tables
                .join()
                .unwrap_or_else(|panic| std::panic::resume_unwind(panic));
            Ok((env, decls, import))
        })
    })
}

/// Marks a row that is no expression of its own: metadata, with the row below it, or an index
/// that the export skips. An export has no free variables.
use ExprNode::FVar as Alias;
const UNUSED: ExprNode = Alias(u32::MAX);

/// Collects validated records.
struct Loader {
    /// Everything except the expression nodes.
    store: Store,
    names: Vec<NameNode>,
    decls: Vec<DeclRecord>,
    /// Export index -> store identifier.
    levels: Vec<L>,
    /// By export index. Children are export indices too.
    nodes: Vec<ExprNode>,
    /// Structural hashes: equal expressions have equal hashes.
    hashes: Vec<u64>,
    /// Loose bound variable range, times two, plus whether there is a universe parameter.
    props: Vec<u32>,
    salt: u64,
}

fn set<T: Clone>(v: &mut Vec<T>, i: u32, x: T, fill: T) {
    let i = i as usize;
    if v.len() == i {
        v.push(x);
        return;
    }
    if v.len() < i {
        v.resize(i + 1, fill);
    }
    v[i] = x;
}

/// The hash of a node from the hashes of its children.
#[inline(always)]
fn structural(node: ExprNode, salt: u64, hashes: &[u64]) -> u64 {
    let h = |x: u32| hashes[x as usize];
    let leaf = |tag: u64, a: u32, b: u32| mix(u64::from(a) | u64::from(b) << 32, salt + tag);
    let pair = |tag: u64, a: u64, b: u64| mix(a.wrapping_add(salt + tag), b);
    match node {
        ExprNode::BVar(i) => leaf(0, i, 0),
        ExprNode::Sort(l) => leaf(1, l, 0),
        ExprNode::Const(n, ls) => leaf(2, n, ls),
        ExprNode::NatLit(i) => leaf(3, i, 0),
        ExprNode::StrLit(i) => leaf(4, i, 0),
        ExprNode::App(f, a) => pair(5, h(f), h(a)),
        ExprNode::Lam(t, b) => pair(6, h(t), h(b)),
        ExprNode::Pi(t, b) => pair(7, h(t), h(b)),
        ExprNode::Let(t, v, b) => pair(8, pair(9, h(t), h(v)), h(b)),
        ExprNode::Proj(s, i, e) => pair(10, leaf(11, s, i), h(e)),
        UNUSED => 0,
        Alias(e) => h(e),
    }
}

/// The node with its children replaced.
#[inline(always)]
fn renumber(node: ExprNode, id: impl Fn(u32) -> E) -> ExprNode {
    match node {
        ExprNode::App(f, a) => ExprNode::App(id(f), id(a)),
        ExprNode::Lam(t, b) => ExprNode::Lam(id(t), id(b)),
        ExprNode::Pi(t, b) => ExprNode::Pi(id(t), id(b)),
        ExprNode::Let(t, v, b) => ExprNode::Let(id(t), id(v), id(b)),
        ExprNode::Proj(s, n, e) => ExprNode::Proj(s, n, id(e)),
        leaf => leaf,
    }
}

/// Remove the elements at `gaps`, which are ascending.
fn remove<T: Copy>(v: &mut Vec<T>, gaps: &[(u32, u32)]) {
    let Some(&(first, _)) = gaps.first() else {
        return;
    };
    let mut to = first as usize;
    for (i, &(gap, _)) in gaps.iter().enumerate() {
        let from = gap as usize + 1;
        let end = gaps.get(i + 1).map_or(v.len(), |&(gap, _)| gap as usize);
        v.copy_within(from..end, to);
        to += end - from;
    }
    v.truncate(to);
}

impl Loader {
    fn new() -> Self {
        Self {
            store: Store::new(),
            names: vec![NameNode::Anon],
            decls: vec![],
            levels: vec![crate::level::ZERO],
            nodes: vec![],
            hashes: vec![],
            props: vec![],
            salt: 0,
        }
    }

    fn add(&mut self, batch: Batch) {
        for record in batch.records {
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
                Record::Expr(i, node) => self.expression(i, node),
                Record::Decl(decl) => self.decls.push(*decl),
            }
        }
    }

    #[inline(always)]
    fn expression(&mut self, i: u32, node: ExprRecord) {
        let props = |x: u32| self.props[x as usize];
        let join = |a: u32, b: u32| (a >> 1).max(b >> 1) << 1 | (a | b) & 1;
        // Below a binder, the range is one smaller.
        let under = |a: u32| (a >> 1).saturating_sub(1) << 1 | a & 1;
        let (node, props) = match node {
            ExprRecord::BVar(n) => (ExprNode::BVar(n as u32), (n as u32 + 1) << 1),
            ExprRecord::Sort(l) => {
                let l = self.levels[l as usize];
                let param = self.store.levels.has_param(l);
                (ExprNode::Sort(l), u32::from(param))
            }
            ExprRecord::Const(name, mut us) => {
                for u in &mut us {
                    *u = self.levels[*u as usize];
                }
                let param = us.iter().any(|&l| self.store.levels.has_param(l));
                let list = self.store.mk_llist(&us);
                (ExprNode::Const(name, list), u32::from(param))
            }
            ExprRecord::App(f, a) => (ExprNode::App(f, a), join(props(f), props(a))),
            ExprRecord::Lam(t, b) => (ExprNode::Lam(t, b), join(props(t), under(props(b)))),
            ExprRecord::Pi(t, b) => (ExprNode::Pi(t, b), join(props(t), under(props(b)))),
            ExprRecord::Let {
                ty, value, body, ..
            } => (
                ExprNode::Let(ty, value, body),
                join(join(props(ty), props(value)), under(props(body))),
            ),
            ExprRecord::Proj(name, index, e) => (ExprNode::Proj(name, index as u32, e), props(e)),
            ExprRecord::Nat(n) => {
                let value: BigUint = n.parse().expect("validated Nat literal");
                (ExprNode::NatLit(self.store.nat_index(value)), 0)
            }
            ExprRecord::Str(s) => (ExprNode::StrLit(self.store.str_index(s.into())), 0),
            ExprRecord::MData(e) => (Alias(e), props(e)),
        };
        let hash = structural(node, self.salt, &self.hashes);
        set(&mut self.nodes, i, node, UNUSED);
        set(&mut self.hashes, i, hash, 0);
        set(&mut self.props, i, props, 0);
    }

    /// The export indices without a store node of their own, ascending, each with an earlier
    /// index for the same expression, and the store identifiers of all export indices.
    fn number(&mut self) -> (Vec<(u32, u32)>, Vec<E>) {
        loop {
            let nodes = &self.nodes;
            let mut gaps = repeated(nodes.len(), |i| {
                (!matches!(nodes[i], Alias(_))).then_some(self.hashes[i])
            });
            let equal = gaps.len();
            // The default export has neither metadata nor unused indices.
            gaps.extend(nodes.iter().enumerate().filter_map(|(i, node)| match node {
                Alias(e) => Some((i as u32, *e)),
                _ => None,
            }));
            if gaps.len() > equal {
                gaps.sort_unstable();
            }
            let mut ids = vec![0; nodes.len()];
            let ranges = ids.chunks_mut(RANGE).enumerate().collect();
            parallel::each(ranges, |(i, ids): (usize, &mut [E])| {
                let start = (i * RANGE) as u32;
                let mut before = gaps.partition_point(|&(gap, _)| gap < start);
                for (x, id) in (start..).zip(ids) {
                    if gaps.get(before).is_some_and(|&(gap, _)| gap == x) {
                        before += 1;
                    } else {
                        *id = x - before as u32;
                    }
                }
            });
            for &(x, same) in &gaps {
                if same != u32::MAX {
                    ids[x as usize] = ids[same as usize];
                }
            }
            // Equal hashes suggest equal nodes. Children come first, so if the claim holds for
            // every pair with these identifiers then the pairs are equal expressions.
            let id = |x: u32| ids[x as usize];
            let holds = |&(x, same): &(u32, u32)| match nodes[x as usize] {
                Alias(_) => true,
                node => renumber(node, id) == renumber(nodes[same as usize], id),
            };
            if parallel::map(&gaps, || (), |_, gap| holds(gap))
                .into_iter()
                .all(|holds| holds)
            {
                return (gaps, ids);
            }
            self.salt = mix(self.salt, self.salt) >> 1;
            for i in 0..self.nodes.len() {
                self.hashes[i] = structural(self.nodes[i], self.salt, &self.hashes);
            }
        }
    }

    fn finish(mut self) -> (Env, Vec<Declaration>) {
        let (gaps, ids) = self.number();
        let Self {
            mut store,
            names,
            decls,
            mut nodes,
            hashes,
            mut props,
            ..
        } = self;
        drop(hashes);
        if !gaps.is_empty() {
            parallel::each(nodes.chunks_mut(RANGE).collect(), |nodes| {
                for node in nodes {
                    *node = renumber(*node, |x| ids[x as usize]);
                }
            });
            remove(&mut nodes, &gaps);
            remove(&mut props, &gaps);
        }
        let mut has_lparam = vec![false; props.len()];
        let ranges = props.chunks_mut(RANGE).zip(has_lparam.chunks_mut(RANGE));
        parallel::each(ranges.collect(), |(props, has_lparam)| {
            for (props, has_lparam) in props.iter_mut().zip(has_lparam) {
                *has_lparam = *props & 1 == 1;
                *props >>= 1;
            }
        });
        store.set_input(nodes, props, has_lparam);
        let decls = decls
            .into_iter()
            .filter_map(|d| declaration(d, |x| ids[x as usize]))
            .collect();
        (Env::from_tables(store, names), decls)
    }
}

/// A declaration to check, or `None` for an unsafe or partial one. `e` maps export indices.
fn declaration(decl: DeclRecord, e: impl Fn(u32) -> E) -> Option<Declaration> {
    let simple = |name, lparams, ty, kind| {
        Declaration::Simple(ConstInfo {
            name,
            lparams,
            ty: e(ty),
            kind,
        })
    };
    Some(match decl {
        DeclRecord::Axiom(d) if d.is_unsafe => return None,
        DeclRecord::Def(d) if d.safety != "safe" => return None,
        DeclRecord::Opaque(d) if d.is_unsafe => return None,
        DeclRecord::Inductive(d) if d.types.iter().any(|t| t.is_unsafe) => return None,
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
    })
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
    fn colliding_hashes_do_not_merge_expressions() {
        let source = include_str!("../../../tests/lean/InductiveAdmission.ndjson");
        let load = |damage: &dyn Fn(&mut Loader)| {
            let batches = stream(
                source.as_bytes(),
                |_| {},
                |b| b.collect::<Result<Vec<_>, _>>(),
            );
            let mut loader = Loader::new();
            batches.unwrap().into_iter().for_each(|b| loader.add(b));
            damage(&mut loader);
            let (env, _) = loader.finish();
            let nodes = (0..env.store.len() as E).map(|e| env.store.node(e));
            nodes.collect::<Vec<_>>()
        };
        let expected = load(&|_| {});
        assert!(expected.len() > 100);
        assert_eq!(load(&|loader| loader.hashes.fill(7)), expected);
        assert_eq!(
            load(&|loader| loader.hashes[90] = loader.hashes[40]),
            expected
        );
    }

    #[test]
    fn metadata_and_repeated_expressions_share_a_node() {
        let source = r#"{"meta":{"format":{"version":"3.1.0"},"lean":{"version":"4.36.0","githash":"611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"}}}
{"in":1,"str":{"pre":0,"str":"x"}}
{"ie":2,"sort":0}
{"ie":3,"mdata":{"expr":2,"data":{}}}
{"ie":5,"mdata":{"expr":3,"data":{}}}
{"ie":6,"forallE":{"binderInfo":"default","name":0,"type":5,"body":2}}
{"ie":7,"forallE":{"binderInfo":"implicit","name":1,"type":2,"body":3}}
{"ie":9,"lam":{"binderInfo":"default","name":1,"type":7,"body":6}}"#;
        let (env, _) = load(source.as_bytes()).unwrap();
        let nodes: Vec<_> = (0..env.store.len() as E)
            .map(|e| env.store.node(e))
            .collect();
        assert_eq!(
            nodes,
            [ExprNode::Sort(0), ExprNode::Pi(0, 0), ExprNode::Lam(1, 1)]
        );
    }

    #[test]
    fn reject_forward_and_missing_level_references() {
        for input in [
            r#"{"il":7,"succ":99}
{"unknown":1}"#,
            r#"{"il":7,"succ":0}
{"il":8,"max":[0,3]}"#,
        ] {
            assert!(
                matches!(load_with_import(format!("{{\"meta\":{{\"format\":{{\"version\":\"3.1.0\"}},\"lean\":{{\"version\":\"4.36.0\",\"githash\":\"611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9\"}}}}}}\n{input}").as_bytes()), Err(e) if e.contains("level order"))
            );
        }
    }
}
