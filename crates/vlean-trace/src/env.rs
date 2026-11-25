//! Port of the parts of `kernel/declaration.cpp` and `environment.cpp` that the type checker reads,
//! and a loader from lean4export NDJSON (via `vlean-import`'s parser).

use std::collections::HashMap;

use num_bigint::BigUint;
use vlean_import::{parse_line, Import, InductiveDecl, NameNode};

use crate::{
    expr::{ExprNode, Store, E, N},
    level::{LevelNode, L},
};

/// `reducibility_hints`
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Hints {
    Opaque,
    Abbrev,
    Regular(u32),
}

/// `compare(reducibility_hints, reducibility_hints)`: negative means unfold the first.
pub fn compare_hints(h1: Hints, h2: Hints) -> i32 {
    match (h1, h2) {
        (Hints::Regular(a), Hints::Regular(b)) => {
            if a == b {
                0
            } else if a > b {
                -1
            } else {
                1
            }
        }
        (Hints::Opaque, Hints::Opaque) | (Hints::Abbrev, Hints::Abbrev) => 0,
        (Hints::Opaque, _) => 1,
        (_, Hints::Opaque) => -1,
        (Hints::Abbrev, _) => -1,
        (_, Hints::Abbrev) => 1,
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum QuotKind {
    Type,
    Ctor,
    Lift,
    Ind,
}

impl QuotKind {
    pub fn slot_kind(self) -> vlean_cert::SlotKind {
        use vlean_cert::SlotKind;
        match self {
            Self::Type => SlotKind::Quot,
            Self::Ctor => SlotKind::QuotMk,
            Self::Lift => SlotKind::QuotLift,
            Self::Ind => SlotKind::QuotInd,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RecRule {
    pub ctor: N,
    pub nfields: u32,
    pub rhs: E,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ConstKind {
    Axiom,
    Def {
        value: E,
        hints: Hints,
    },
    Thm {
        value: E,
    },
    Opaque {
        value: E,
    },
    Quot(QuotKind),
    Induct {
        num_params: u32,
        num_indices: u32,
        all: Vec<N>,
        ctors: Vec<N>,
        is_rec: bool,
        num_nested: u32,
    },
    Ctor {
        induct: N,
        cidx: u32,
        num_params: u32,
        num_fields: u32,
    },
    Rec {
        all: Vec<N>,
        num_params: u32,
        num_indices: u32,
        num_motives: u32,
        num_minors: u32,
        rules: Vec<RecRule>,
        k: bool,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConstInfo {
    pub name: N,
    pub lparams: Vec<N>,
    pub ty: E,
    pub kind: ConstKind,
}

impl ConstInfo {
    /// `get_hints`: definitions carry hints, everything else is opaque.
    pub fn hints(&self) -> Hints {
        match self.kind {
            ConstKind::Def { hints, .. } => hints,
            _ => Hints::Opaque,
        }
    }
    /// `has_value()` as `is_delta` uses it: definitions and theorems.
    pub fn value(&self) -> Option<E> {
        match self.kind {
            ConstKind::Def { value, .. } | ConstKind::Thm { value } => Some(value),
            _ => None,
        }
    }
    /// `recursor_val::get_major_idx`
    pub fn major_idx(&self) -> Option<u32> {
        match &self.kind {
            ConstKind::Rec {
                num_params,
                num_indices,
                num_motives,
                num_minors,
                ..
            } => Some(num_params + num_motives + num_minors + num_indices),
            _ => None,
        }
    }
}

/// A declaration as it appears in the export, to be checked and added in order.
#[derive(Clone, Debug)]
pub enum Declaration {
    /// Axioms, definitions, theorems, opaque constants, quotient constants.
    Simple(ConstInfo),
    /// An inductive block with its generated constructors and recursors.
    Inductive {
        types: Vec<ConstInfo>,
        ctors: Vec<ConstInfo>,
        recs: Vec<ConstInfo>,
    },
}

/// Names the kernel hardcodes.
#[derive(Clone, Debug, Default)]
pub struct Prims {
    pub nat: Option<N>,
    pub nat_zero: Option<N>,
    pub nat_succ: Option<N>,
    /// add, sub, mul, pow, gcd, mod, div, beq, ble, land, lor, xor, shiftLeft, shiftRight
    pub nat_ops: HashMap<N, &'static str>,
    pub bool_true: Option<N>,
    pub bool_false: Option<N>,
    pub string: Option<N>,
    pub string_of_list: Option<N>,
    pub list_cons: Option<N>,
    pub list_nil: Option<N>,
    pub char: Option<N>,
    pub char_of_nat: Option<N>,
    pub eager_reduce: Option<N>,
    pub eq: Option<N>,
    pub quot: Option<N>,
    pub quot_mk: Option<N>,
    pub quot_lift: Option<N>,
    pub quot_ind: Option<N>,
    /// Type annotation gadgets removed by `consume_type_annotations`.
    pub opt_param: Option<N>,
    pub auto_param: Option<N>,
    pub out_param: Option<N>,
    pub semi_out_param: Option<N>,
}

pub struct Env {
    pub store: Store,
    pub consts: HashMap<N, ConstInfo>,
    pub names: Vec<NameNode>,
    pub prims: Prims,
    /// Whether the four quotient constants are installed (`is_quot_initialized`).
    pub quot_initialized: bool,
    /// Constants whose exported type contains `mdata`, which the store erases. The kernel's
    /// expression equality does not, so fixed-type comparisons reject these.
    pub types_with_mdata: std::collections::HashSet<N>,
}

impl Env {
    pub fn get(&self, n: N) -> Option<&ConstInfo> {
        self.consts.get(&n)
    }
    pub(crate) fn type_annotation(&self, expr: E) -> Option<E> {
        let store = &self.store;
        let ExprNode::Const(name, _) = store.node(store.app_fn(expr)) else {
            return None;
        };
        let count = store.app_num_args(expr);
        let prims = &self.prims;
        let one = count == 1 && [prims.out_param, prims.semi_out_param].contains(&Some(name));
        let two = count == 2 && [prims.opt_param, prims.auto_param].contains(&Some(name));
        if one || two {
            Some(store.app_args(expr)[0])
        } else {
            None
        }
    }
    pub fn add(&mut self, c: ConstInfo) {
        let p = &self.prims;
        let quot_name = [p.quot, p.quot_mk, p.quot_lift, p.quot_ind].contains(&Some(c.name));
        self.consts.insert(c.name, c);
        if quot_name {
            self.quot_initialized = self.quot_package_present();
        }
    }

    /// `add_quot` installs `Quot`, `Quot.mk`, `Quot.lift` and `Quot.ind` together. Quotient
    /// reduction is enabled only when all four are present as quotient constants of their kinds.
    pub fn quot_package_present(&self) -> bool {
        let p = &self.prims;
        [
            (p.quot, QuotKind::Type),
            (p.quot_mk, QuotKind::Ctor),
            (p.quot_lift, QuotKind::Lift),
            (p.quot_ind, QuotKind::Ind),
        ]
        .into_iter()
        .all(|(n, k)| {
            n.and_then(|n| self.get(n))
                .is_some_and(|c| c.kind == ConstKind::Quot(k))
        })
    }

    /// Whether `n` is the one-component string name `s`.
    pub fn is_atomic_name(&self, n: N, s: &str) -> bool {
        matches!(&self.names[n as usize], NameNode::Str(0, x) if x == s)
    }

    pub fn name_string(&self, n: N) -> String {
        name_string(&self.names, n)
    }
}

/// Reads an export and returns the environment tables (with no constants added) and the
/// declarations in export order.
pub fn load(reader: impl std::io::BufRead) -> Result<(Env, Vec<Declaration>), String> {
    load_inner(reader, None)
}

/// Build the addressed import and the recording environment from the same parsed records.
pub fn load_with_import(
    reader: impl std::io::BufRead,
) -> Result<(Env, Vec<Declaration>, Import), String> {
    let mut import = Import::new();
    let (env, decls) = load_inner(reader, Some(&mut import))?;
    Ok((env, decls, import))
}

fn load_inner(
    reader: impl std::io::BufRead,
    mut import: Option<&mut Import>,
) -> Result<(Env, Vec<Declaration>), String> {
    let mut store = Store::new();
    let mut names: Vec<NameNode> = vec![NameNode::Anon];
    // export index -> arena id
    let mut lv: Vec<L> = vec![crate::level::ZERO];
    let mut ex: Vec<E> = vec![];
    // export index -> whether the expression contains `mdata`
    let mut md: Vec<u32> = vec![];
    let mut types_with_mdata = std::collections::HashSet::new();
    let mut decls = vec![];
    let set = |v: &mut Vec<u32>, i: u32, x: u32| {
        let i = i as usize;
        if v.len() <= i {
            v.resize(i + 1, u32::MAX);
        }
        v[i] = x;
    };
    for (lineno, line) in reader.lines().enumerate() {
        let line = line.map_err(|e| e.to_string())?;
        if let Some(import) = import.as_deref_mut() {
            import.lines += 1;
        }
        if line.trim().is_empty() {
            continue;
        }
        let l = parse_line(&line).map_err(|e| format!("line {lineno}: {e}"))?;
        if let Some(import) = import.as_deref_mut() {
            import
                .parsed_line(l.clone(), &line)
                .map_err(|e| e.to_string())?;
        }
        let level = |i: u32| {
            lv.get(i as usize)
                .copied()
                .filter(|&id| id != u32::MAX)
                .ok_or_else(|| format!("line {lineno}: unknown level {i}"))
        };
        if l.meta.is_some() {
            continue;
        } else if let Some(i) = l.in_ {
            let node = if let Some(s) = l.str {
                NameNode::Str(
                    s["pre"].as_u64().unwrap() as u32,
                    s["str"].as_str().unwrap().to_string(),
                )
            } else {
                let n = l.num.unwrap();
                NameNode::Num(n.pre, n.i.to_string())
            };
            let i = i as usize;
            if names.len() <= i {
                names.resize(i + 1, NameNode::Anon);
            }
            names[i] = node;
        } else if let Some(i) = l.il {
            let node = if let Some(x) = l.succ {
                LevelNode::Succ(level(x)?)
            } else if let Some([a, b]) = l.max {
                LevelNode::Max(level(a)?, level(b)?)
            } else if let Some([a, b]) = l.imax {
                LevelNode::IMax(level(a)?, level(b)?)
            } else {
                LevelNode::Param(l.param.unwrap())
            };
            // Export levels are not simplified; hash-cons them as given.
            let id = store.levels.mk(node);
            set(&mut lv, i, id);
        } else if let Some(i) = l.ie {
            let children = if let Some(a) = &l.app {
                vec![a.f, a.arg]
            } else if let Some(b) = &l.lam {
                vec![b.ty, b.body]
            } else if let Some(b) = &l.forall_e {
                vec![b.ty, b.body]
            } else if let Some(b) = &l.let_e {
                vec![b.ty, b.value, b.body]
            } else if let Some(p) = &l.proj {
                vec![p.e]
            } else {
                vec![]
            };
            let has = l.mdata.is_some() || children.iter().any(|&c| md[c as usize] == 1);
            set(&mut md, i, u32::from(has));
            let e = |x: u32| ex[x as usize];
            let node = if let Some(x) = l.bvar {
                ExprNode::BVar(x as u32)
            } else if let Some(x) = l.sort {
                ExprNode::Sort(level(x)?)
            } else if let Some(c) = l.const_ {
                let us: Vec<L> = c.us.iter().map(|&u| level(u)).collect::<Result<_, _>>()?;
                let ll = store.mk_llist(&us);
                ExprNode::Const(c.name, ll)
            } else if let Some(a) = l.app {
                ExprNode::App(e(a.f), e(a.arg))
            } else if let Some(b) = l.lam {
                ExprNode::Lam(e(b.ty), e(b.body))
            } else if let Some(b) = l.forall_e {
                ExprNode::Pi(e(b.ty), e(b.body))
            } else if let Some(b) = l.let_e {
                ExprNode::Let(e(b.ty), e(b.value), e(b.body))
            } else if let Some(p) = l.proj {
                ExprNode::Proj(p.type_name, p.idx as u32, e(p.e))
            } else if let Some(n) = l.nat_val {
                let v: BigUint = n.parse().map_err(|_| format!("bad Nat literal {n}"))?;
                let id = store.nat_lit(v);
                set(&mut ex, i, id);
                continue;
            } else if let Some(s) = l.str_val {
                let id = store.str_lit(s);
                set(&mut ex, i, id);
                continue;
            } else if let Some(m) = l.mdata {
                let inner = e(m.expr);
                set(&mut ex, i, inner);
                continue;
            } else {
                return Err(format!("line {lineno}: bad expression"));
            };
            let id = store.mk(node);
            set(&mut ex, i, id);
        } else {
            let e = |x: u32| ex[x as usize];
            let mut note = |name: N, ty: u32| {
                if md[ty as usize] == 1 {
                    types_with_mdata.insert(name);
                }
            };
            for (name, ty) in [
                l.axiom.as_ref().map(|d| (d.name, d.ty)),
                l.def.as_ref().map(|d| (d.name, d.ty)),
                l.thm.as_ref().map(|d| (d.name, d.ty)),
                l.opaque.as_ref().map(|d| (d.name, d.ty)),
                l.quot.as_ref().map(|d| (d.name, d.ty)),
            ]
            .into_iter()
            .flatten()
            {
                note(name, ty);
            }
            if let Some(d) = &l.inductive {
                for t in &d.types {
                    note(t.name, t.ty);
                }
                for c in &d.ctors {
                    note(c.name, c.ty);
                }
                for r in &d.recs {
                    note(r.name, r.ty);
                }
            }
            if let Some(d) = l.axiom {
                decls.push(Declaration::Simple(ConstInfo {
                    name: d.name,
                    lparams: d.level_params,
                    ty: e(d.ty),
                    kind: ConstKind::Axiom,
                }));
            } else if let Some(d) = l.def {
                if d.safety != "safe" {
                    continue;
                }
                let hints = match &d.hints {
                    serde_json::Value::String(s) if s == "opaque" => Hints::Opaque,
                    serde_json::Value::String(s) if s == "abbrev" => Hints::Abbrev,
                    v => Hints::Regular(v["regular"].as_u64().unwrap_or(0) as u32),
                };
                decls.push(Declaration::Simple(ConstInfo {
                    name: d.name,
                    lparams: d.level_params,
                    ty: e(d.ty),
                    kind: ConstKind::Def {
                        value: e(d.value),
                        hints,
                    },
                }));
            } else if let Some(d) = l.thm {
                decls.push(Declaration::Simple(ConstInfo {
                    name: d.name,
                    lparams: d.level_params,
                    ty: e(d.ty),
                    kind: ConstKind::Thm { value: e(d.value) },
                }));
            } else if let Some(d) = l.opaque {
                decls.push(Declaration::Simple(ConstInfo {
                    name: d.name,
                    lparams: d.level_params,
                    ty: e(d.ty),
                    kind: ConstKind::Opaque { value: e(d.value) },
                }));
            } else if let Some(d) = l.quot {
                let k = match d.kind.as_str() {
                    "type" => QuotKind::Type,
                    "ctor" => QuotKind::Ctor,
                    "lift" => QuotKind::Lift,
                    "ind" => QuotKind::Ind,
                    k => return Err(format!("line {lineno}: unknown quotient kind {k}")),
                };
                decls.push(Declaration::Simple(ConstInfo {
                    name: d.name,
                    lparams: d.level_params,
                    ty: e(d.ty),
                    kind: ConstKind::Quot(k),
                }));
            } else if let Some(d) = l.inductive {
                decls.push(inductive(d, &ex)?);
            }
        }
    }
    let mut env = Env {
        store,
        consts: HashMap::new(),
        names,
        prims: Prims::default(),
        quot_initialized: false,
        types_with_mdata,
    };
    env.prims = prims(&env);
    Ok((env, decls))
}

fn inductive(d: InductiveDecl, ex: &[E]) -> Result<Declaration, String> {
    if d.types.is_empty() {
        return Err("empty inductive block".into());
    }
    let e = |x: u32| ex[x as usize];
    let count = |n| u32::try_from(n).map_err(|_| "inductive metadata exceeds u32".to_owned());
    let types = d
        .types
        .into_iter()
        .map(|t| {
            Ok(ConstInfo {
                name: t.name,
                lparams: t.level_params,
                ty: e(t.ty),
                kind: ConstKind::Induct {
                    num_params: count(t.num_params)?,
                    num_indices: count(t.num_indices)?,
                    all: t.all,
                    ctors: t.ctors,
                    is_rec: t.is_rec,
                    num_nested: count(t.num_nested)?,
                },
            })
        })
        .collect::<Result<Vec<_>, String>>()?;
    let lparams = types[0].lparams.clone();
    let ctors = d
        .ctors
        .into_iter()
        .map(|c| {
            Ok(ConstInfo {
                name: c.name,
                lparams: lparams.clone(),
                ty: e(c.ty),
                kind: ConstKind::Ctor {
                    induct: c.induct,
                    cidx: count(c.cidx)?,
                    num_params: count(c.num_params)?,
                    num_fields: count(c.num_fields)?,
                },
            })
        })
        .collect::<Result<_, String>>()?;
    let recs = d
        .recs
        .into_iter()
        .map(|r| {
            Ok(ConstInfo {
                name: r.name,
                lparams: r.level_params,
                ty: e(r.ty),
                kind: ConstKind::Rec {
                    all: r.all,
                    num_params: count(r.num_params)?,
                    num_indices: count(r.num_indices)?,
                    num_motives: count(r.num_motives)?,
                    num_minors: count(r.num_minors)?,
                    rules: r
                        .rules
                        .into_iter()
                        .map(|x| {
                            Ok(RecRule {
                                ctor: x.ctor,
                                nfields: count(x.nfields)?,
                                rhs: e(x.rhs),
                            })
                        })
                        .collect::<Result<_, String>>()?,
                    k: r.k,
                },
            })
        })
        .collect::<Result<_, String>>()?;
    Ok(Declaration::Inductive { types, ctors, recs })
}

fn prims(env: &Env) -> Prims {
    // Look names up structurally: `«Quot.lift»` (one component) is not `Quot.lift`.
    let mut children: HashMap<(N, &str), N> = HashMap::new();
    for (i, n) in env.names.iter().enumerate() {
        if let NameNode::Str(p, s) = n {
            children.entry((*p, s.as_str())).or_insert(i as N);
        }
    }
    let g = |s: &str| {
        s.split('.')
            .try_fold(0, |p, c| children.get(&(p, c)).copied())
    };
    let mut p = Prims {
        nat: g("Nat"),
        nat_zero: g("Nat.zero"),
        nat_succ: g("Nat.succ"),
        bool_true: g("Bool.true"),
        bool_false: g("Bool.false"),
        string: g("String"),
        string_of_list: g("String.ofList"),
        list_cons: g("List.cons"),
        list_nil: g("List.nil"),
        char: g("Char"),
        char_of_nat: g("Char.ofNat"),
        eager_reduce: g("eagerReduce"),
        eq: g("Eq"),
        quot: g("Quot"),
        quot_mk: g("Quot.mk"),
        quot_lift: g("Quot.lift"),
        quot_ind: g("Quot.ind"),
        opt_param: g("optParam"),
        auto_param: g("autoParam"),
        out_param: g("outParam"),
        semi_out_param: g("semiOutParam"),
        ..Default::default()
    };
    for op in [
        "add",
        "sub",
        "mul",
        "pow",
        "gcd",
        "mod",
        "div",
        "beq",
        "ble",
        "land",
        "lor",
        "xor",
        "shiftLeft",
        "shiftRight",
    ] {
        if let Some(n) = g(&format!("Nat.{op}")) {
            p.nat_ops.insert(n, op);
        }
    }
    p
}

pub(crate) fn name_string(names: &[NameNode], n: N) -> String {
    match &names[n as usize] {
        NameNode::Anon => String::new(),
        NameNode::Str(p, s) | NameNode::Num(p, s) => {
            let pre = name_string(names, *p);
            if pre.is_empty() {
                s.clone()
            } else {
                format!("{pre}.{s}")
            }
        }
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
                matches!(load_with_import(input.as_bytes()), Err(e) if e.contains("unknown level"))
            );
        }
    }
}
