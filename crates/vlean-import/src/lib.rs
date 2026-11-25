//! Importer: lean4export NDJSON (format 3.1.0) to addressed declarations.
//!
//! Untrusted. It strips names, binder information, and metadata, drops `unsafe` and `partial`
//! declarations, computes addresses, info digests, and axiom sets with `vlean-hash`, and builds the
//! declaration DAG. Encodings follow `docs/hashing.md`.
//!
//! Universe parameters are positional in vlean but named in the export, so the digest of an
//! expression depends on the parameter list of the declaration it occurs in. Digests are memoised
//! per (expression, parameter list); expressions without universe parameters share one entry.

use std::collections::{BTreeMap, HashMap};

use serde::Deserialize;
use vlean_hash::{self as vh, role, Digest, NamePart};

#[derive(Clone, Deserialize, Default)]
#[serde(default)]
pub struct Line {
    #[serde(rename = "in")]
    pub in_: Option<u32>,
    pub str: Option<serde_json::Value>,
    pub num: Option<NumPart>,
    pub il: Option<u32>,
    pub succ: Option<u32>,
    pub max: Option<[u32; 2]>,
    pub imax: Option<[u32; 2]>,
    pub param: Option<u32>,
    pub ie: Option<u32>,
    pub bvar: Option<u64>,
    pub sort: Option<u32>,
    #[serde(rename = "const")]
    pub const_: Option<ConstPart>,
    pub app: Option<AppPart>,
    pub lam: Option<BinderPart>,
    #[serde(rename = "forallE")]
    pub forall_e: Option<BinderPart>,
    #[serde(rename = "letE")]
    pub let_e: Option<LetPart>,
    pub proj: Option<ProjPart>,
    #[serde(rename = "natVal")]
    pub nat_val: Option<String>,
    #[serde(rename = "strVal")]
    pub str_val: Option<String>,
    pub mdata: Option<MDataPart>,
    pub axiom: Option<AxiomDecl>,
    pub def: Option<DefDecl>,
    pub thm: Option<ThmDecl>,
    pub opaque: Option<OpaqueDecl>,
    pub quot: Option<QuotDecl>,
    pub inductive: Option<InductiveDecl>,
    pub meta: Option<serde_json::Value>,
}

#[derive(Clone, Deserialize)]
pub struct StrPart {
    pub pre: u32,
    pub str: String,
}
#[derive(Clone, Deserialize)]
pub struct NumPart {
    pub pre: u32,
    pub i: serde_json::Number,
}
#[derive(Clone, Deserialize)]
pub struct ConstPart {
    pub name: u32,
    pub us: Vec<u32>,
}
#[derive(Clone, Deserialize)]
pub struct AppPart {
    #[serde(rename = "fn")]
    pub f: u32,
    pub arg: u32,
}
#[derive(Clone, Deserialize)]
pub struct BinderPart {
    #[serde(rename = "type")]
    pub ty: u32,
    pub body: u32,
}
#[derive(Clone, Deserialize)]
pub struct LetPart {
    #[serde(rename = "type")]
    pub ty: u32,
    pub value: u32,
    pub body: u32,
}
#[derive(Clone, Deserialize)]
pub struct ProjPart {
    #[serde(rename = "typeName")]
    pub type_name: u32,
    pub idx: u64,
    #[serde(rename = "struct")]
    pub e: u32,
}
#[derive(Clone, Deserialize)]
pub struct MDataPart {
    pub expr: u32,
}
#[derive(Clone, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct AxiomDecl {
    pub name: u32,
    pub level_params: Vec<u32>,
    #[serde(rename = "type")]
    pub ty: u32,
    pub is_unsafe: bool,
}
#[derive(Clone, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct DefDecl {
    pub name: u32,
    pub level_params: Vec<u32>,
    #[serde(rename = "type")]
    pub ty: u32,
    pub value: u32,
    pub safety: String,
    pub hints: serde_json::Value,
}
#[derive(Clone, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct ThmDecl {
    pub name: u32,
    pub level_params: Vec<u32>,
    #[serde(rename = "type")]
    pub ty: u32,
    pub value: u32,
}
#[derive(Clone, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct OpaqueDecl {
    pub name: u32,
    pub level_params: Vec<u32>,
    #[serde(rename = "type")]
    pub ty: u32,
    pub value: u32,
    pub is_unsafe: bool,
}
#[derive(Clone, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct QuotDecl {
    pub name: u32,
    pub level_params: Vec<u32>,
    #[serde(rename = "type")]
    pub ty: u32,
    pub kind: String,
}
#[derive(Clone, Deserialize)]
pub struct InductiveDecl {
    pub types: Vec<IndVal>,
    pub ctors: Vec<CtorVal>,
    pub recs: Vec<RecVal>,
}
impl InductiveDecl {
    fn names(&self) -> Vec<u32> {
        self.types
            .iter()
            .map(|t| t.name)
            .chain(self.ctors.iter().map(|t| t.name))
            .chain(self.recs.iter().map(|t| t.name))
            .collect()
    }
}
#[derive(Clone, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct IndVal {
    pub name: u32,
    pub level_params: Vec<u32>,
    #[serde(rename = "type")]
    pub ty: u32,
    pub num_params: u64,
    pub num_indices: u64,
    pub all: Vec<u32>,
    pub ctors: Vec<u32>,
    pub num_nested: u64,
    pub is_rec: bool,
    pub is_unsafe: bool,
}
#[derive(Clone, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct CtorVal {
    pub name: u32,
    #[serde(rename = "type")]
    pub ty: u32,
    pub induct: u32,
    pub cidx: u64,
    pub num_params: u64,
    pub num_fields: u64,
}
#[derive(Clone, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct RecVal {
    pub name: u32,
    pub level_params: Vec<u32>,
    #[serde(rename = "type")]
    pub ty: u32,
    pub num_params: u64,
    pub num_indices: u64,
    pub num_motives: u64,
    pub num_minors: u64,
    pub rules: Vec<RuleVal>,
    pub k: bool,
    pub all: Vec<u32>,
}
#[derive(Clone, Deserialize)]
pub struct RuleVal {
    pub ctor: u32,
    pub nfields: u64,
    pub rhs: u32,
}

pub fn parse_line(text: &str) -> Result<Line, serde_json::Error> {
    serde_json::from_str(text)
}

#[derive(Clone, Debug)]
pub enum NameNode {
    Anon,
    Str(u32, String),
    Num(u32, String),
}

#[derive(Clone, Copy, Debug)]
pub enum LevelNode {
    Zero,
    Succ(u32),
    Max(u32, u32),
    IMax(u32, u32),
    Param(u32),
}

#[derive(Clone, Debug)]
pub enum ExprNode {
    BVar(u64),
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
    pub address: Digest,
    pub member_specs: Vec<Digest>,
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

#[derive(Default)]
pub struct Import {
    pub meta: Option<serde_json::Value>,
    pub names: Vec<NameNode>,
    pub levels: Vec<LevelNode>,
    pub exprs: Vec<ExprNode>,
    pub level_lists: Vec<Box<[u32]>>,
    level_list_ids: HashMap<Vec<u32>, u32>,
    pub literals: Vec<Box<str>>,
    expr_has_param: Vec<bool>,
    expr_has_const: Vec<bool>,
    /// Interned axiom set of each expression (0 = empty), or u32::MAX if not yet computed.
    expr_axioms: Vec<u32>,
    /// Digests of expressions without universe parameters.
    plain_digest: HashMap<u32, Digest>,
    /// Digests of expressions with universe parameters, per parameter context.
    ctx_digest: HashMap<(u32, u32), Digest>,
    contexts: HashMap<Vec<u32>, u32>,
    pub decls: Vec<Decl>,
    /// Name index -> declaration index.
    pub by_name: HashMap<u32, u32>,
    pub blocks: Vec<BlockStats>,
    /// Interned axiom sets: sorted declaration indices of axioms.
    pub axiom_sets: Vec<Vec<u32>>,
    axiom_set_ids: HashMap<Vec<u32>, u32>,
    union_memo: HashMap<(u32, u32), u32>,
    axiom_set_digests: Vec<Option<Digest>>,
    pub skipped: Skipped,
    /// Scratch for DAG traversals.
    visit_stamp: Vec<u32>,
    stamp: u32,
    pub lines: u64,
    name_digests: Vec<Option<Digest>>,
    /// Blocks whose recursors the export lists in another order than the canonical one.
    pub reordered_recursor_blocks: u64,
    /// Blocks with a recursor whose name fits neither `I.rec` nor `I.rec_k`.
    pub unrecognised_recursors: u64,
    /// Blocks whose `types` are not in the order of their `all` list.
    pub type_order_mismatches: u64,
}

#[derive(Debug)]
pub enum ImportError {
    Json(u64, String),
    Format(u64, String),
}
impl std::fmt::Display for ImportError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Json(line, cause) | Self::Format(line, cause) => {
                write!(f, "line {line}: {cause}")
            }
        }
    }
}
impl std::error::Error for ImportError {}

/// Block-relative resolution: name index -> inductive position, for the block being hashed.
type SelfMap = HashMap<u32, u64>;

struct Unresolved(u32);

impl Import {
    pub fn new() -> Self {
        let mut s = Self {
            names: vec![NameNode::Anon],
            levels: vec![LevelNode::Zero],
            axiom_sets: vec![vec![]],
            axiom_set_digests: vec![None],
            ..Default::default()
        };
        s.axiom_set_ids.insert(vec![], 0);
        s
    }

    pub fn read(&mut self, reader: impl std::io::BufRead) -> Result<(), ImportError> {
        for line in reader.lines() {
            let line = line.map_err(|e| ImportError::Json(self.lines + 1, e.to_string()))?;
            self.line(&line)?;
        }
        Ok(())
    }

    fn set<T: Clone>(v: &mut Vec<T>, i: u32, x: T, fill: T) {
        let i = i as usize;
        if v.len() <= i {
            v.resize(i + 1, fill);
        }
        v[i] = x;
    }

    pub fn line(&mut self, text: &str) -> Result<(), ImportError> {
        if let Some(record) = self.decode_next(text)? {
            self.parsed_line(record, text)?;
        }
        Ok(())
    }

    /// Count this input line and decode its record for consumers sharing the import pass.
    pub fn decode_next(&mut self, text: &str) -> Result<Option<Line>, ImportError> {
        self.lines += 1;
        let line = self.lines;
        if text.trim().is_empty() {
            return Ok(None);
        }
        parse_line(text).map(Some).map_err(|e| {
            let detail = e.to_string();
            let reason = detail
                .rsplit_once(" at line ")
                .map_or(detail.as_str(), |(msg, _)| msg);
            ImportError::Json(line, format!("{reason} (column {})", e.column()))
        })
    }

    /// Apply an already decoded export record. The original text supplies error context.
    pub fn parsed_line(&mut self, l: Line, text: &str) -> Result<(), ImportError> {
        let line = self.lines;
        let fmt = |m: &str| ImportError::Format(line, m.to_string());
        if let Some(m) = l.meta {
            let v = m["format"]["version"].as_str().unwrap_or("");
            if v != "3.1.0" {
                return Err(fmt(&format!("unsupported export format {v}")));
            }
            self.meta = Some(m);
        } else if let Some(i) = l.in_ {
            let node = if let Some(s) = l.str {
                let s: StrPart = serde_json::from_value(s).map_err(|e| fmt(&e.to_string()))?;
                NameNode::Str(s.pre, s.str)
            } else if let Some(n) = l.num {
                NameNode::Num(n.pre, n.i.to_string())
            } else {
                return Err(fmt("bad name"));
            };
            Self::set(&mut self.names, i, node, NameNode::Anon);
        } else if let Some(i) = l.il {
            let node = if let Some(x) = l.succ {
                LevelNode::Succ(x)
            } else if let Some([a, b]) = l.max {
                LevelNode::Max(a, b)
            } else if let Some([a, b]) = l.imax {
                LevelNode::IMax(a, b)
            } else if let Some(p) = l.param {
                LevelNode::Param(p)
            } else {
                return Err(fmt("bad level"));
            };
            Self::set(&mut self.levels, i, node, LevelNode::Zero);
        } else if let Some(i) = l.ie {
            let node = if let Some(x) = l.bvar {
                ExprNode::BVar(x)
            } else if let Some(x) = l.sort {
                ExprNode::Sort(x)
            } else if let Some(c) = l.const_ {
                ExprNode::Const(c.name, self.intern_levels(c.us))
            } else if let Some(a) = l.app {
                ExprNode::App(a.f, a.arg)
            } else if let Some(b) = l.lam {
                ExprNode::Lam(b.ty, b.body)
            } else if let Some(b) = l.forall_e {
                ExprNode::Pi(b.ty, b.body)
            } else if let Some(b) = l.let_e {
                ExprNode::Let(b.ty, b.value, b.body)
            } else if let Some(p) = l.proj {
                ExprNode::Proj(
                    p.type_name,
                    u32::try_from(p.idx).expect("projection index"),
                    p.e,
                )
            } else if let Some(n) = l.nat_val {
                ExprNode::Nat(self.push_literal(n))
            } else if let Some(s) = l.str_val {
                ExprNode::Str(self.push_literal(s))
            } else if let Some(m) = l.mdata {
                ExprNode::MData(m.expr)
            } else {
                return Err(fmt("bad expression"));
            };
            self.add_expr(i, node);
        } else if let Some(d) = l.axiom {
            if d.is_unsafe {
                self.skipped
                    .units
                    .push((vec![d.name], "unsafe axiom".into()));
                *self.skipped.unsafe_or_partial.entry("axiom").or_default() += 1;
            } else {
                self.simple(Kind::Axiom, d.name, &d.level_params, d.ty, None);
            }
        } else if let Some(d) = l.def {
            if d.safety != "safe" {
                self.skipped
                    .units
                    .push((vec![d.name], format!("{} definition", d.safety)));
                *self
                    .skipped
                    .unsafe_or_partial
                    .entry(if d.safety == "partial" {
                        "partial def"
                    } else {
                        "unsafe def"
                    })
                    .or_default() += 1;
            } else {
                self.simple(
                    Kind::Definition,
                    d.name,
                    &d.level_params,
                    d.ty,
                    Some(d.value),
                );
            }
        } else if let Some(d) = l.thm {
            self.simple(Kind::Theorem, d.name, &d.level_params, d.ty, Some(d.value));
        } else if let Some(d) = l.opaque {
            if d.is_unsafe {
                self.skipped
                    .units
                    .push((vec![d.name], "unsafe opaque".into()));
                *self.skipped.unsafe_or_partial.entry("opaque").or_default() += 1;
            } else {
                self.simple(Kind::Opaque, d.name, &d.level_params, d.ty, Some(d.value));
            }
        } else if let Some(d) = l.quot {
            self.quot(d);
        } else if let Some(d) = l.inductive {
            if d.types.iter().any(|t| t.is_unsafe) {
                self.skipped
                    .units
                    .push((d.names(), "unsafe inductive block".into()));
                *self
                    .skipped
                    .unsafe_or_partial
                    .entry("inductive block")
                    .or_default() += 1;
            } else {
                self.block(d);
            }
        } else {
            return Err(fmt(&format!(
                "unknown line: {}",
                text.chars().take(80).collect::<String>()
            )));
        }
        Ok(())
    }

    fn add_expr(&mut self, i: u32, node: ExprNode) {
        let (has_param, has_const) = match &node {
            ExprNode::Sort(l) => (self.level_has_param(*l), false),
            ExprNode::Const(_, us) => (
                self.level_lists[*us as usize]
                    .iter()
                    .any(|&u| self.level_has_param(u)),
                true,
            ),
            ExprNode::App(a, b) | ExprNode::Lam(a, b) | ExprNode::Pi(a, b) => (
                self.expr_has_param[*a as usize] || self.expr_has_param[*b as usize],
                self.expr_has_const[*a as usize] || self.expr_has_const[*b as usize],
            ),
            ExprNode::Let(a, b, c) => {
                let p = |x: &u32| self.expr_has_param[*x as usize];
                let k = |x: &u32| self.expr_has_const[*x as usize];
                (p(a) || p(b) || p(c), k(a) || k(b) || k(c))
            }
            ExprNode::Proj(_, _, e) | ExprNode::MData(e) => (
                self.expr_has_param[*e as usize],
                self.expr_has_const[*e as usize],
            ),
            _ => (false, false),
        };
        Self::set(&mut self.exprs, i, node, ExprNode::BVar(0));
        Self::set(&mut self.expr_has_param, i, has_param, false);
        Self::set(&mut self.expr_has_const, i, has_const, false);
        Self::set(&mut self.expr_axioms, i, u32::MAX, u32::MAX);
    }

    fn intern_levels(&mut self, us: Vec<u32>) -> u32 {
        if let Some(&i) = self.level_list_ids.get(&us) {
            return i;
        }
        let i = self.level_lists.len() as u32;
        self.level_lists.push(us.clone().into());
        self.level_list_ids.insert(us, i);
        i
    }

    fn push_literal(&mut self, s: String) -> u32 {
        self.literals.push(s.into());
        (self.literals.len() - 1) as u32
    }

    fn level_has_param(&self, l: u32) -> bool {
        match self.levels[l as usize] {
            LevelNode::Zero => false,
            LevelNode::Succ(a) => self.level_has_param(a),
            LevelNode::Max(a, b) | LevelNode::IMax(a, b) => {
                self.level_has_param(a) || self.level_has_param(b)
            }
            LevelNode::Param(_) => true,
        }
    }

    pub fn name_string(&self, n: u32) -> String {
        match &self.names[n as usize] {
            NameNode::Anon => String::new(),
            NameNode::Str(p, s) | NameNode::Num(p, s) => {
                let pre = self.name_string(*p);
                if pre.is_empty() {
                    s.clone()
                } else {
                    format!("{pre}.{s}")
                }
            }
        }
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
        if let Some(Some(d)) = self.name_digests.get(n as usize) {
            return *d;
        }
        let d = match self.names[n as usize].clone() {
            NameNode::Anon => vh::name_anon(),
            NameNode::Str(p, s) => {
                let pd = self.name_digest(p);
                vh::name_str(&pd, &s).expect("name component too large")
            }
            NameNode::Num(p, s) => {
                let pd = self.name_digest(p);
                vh::name_num(&pd, &s).expect("name component too large")
            }
        };
        if self.name_digests.len() <= n as usize {
            self.name_digests.resize(n as usize + 1, None);
        }
        self.name_digests[n as usize] = Some(d);
        d
    }

    fn level_digest(&self, l: u32, params: &[u32]) -> Digest {
        match self.levels[l as usize] {
            LevelNode::Zero => vh::level_zero(),
            LevelNode::Succ(a) => vh::level_succ(&self.level_digest(a, params)),
            LevelNode::Max(a, b) => {
                vh::level_max(&self.level_digest(a, params), &self.level_digest(b, params))
            }
            LevelNode::IMax(a, b) => {
                vh::level_imax(&self.level_digest(a, params), &self.level_digest(b, params))
            }
            LevelNode::Param(name) => {
                let pos = params
                    .iter()
                    .position(|&p| p == name)
                    .expect("undeclared universe parameter");
                vh::level_param(pos as u64).unwrap()
            }
        }
    }

    fn levels_digest(&self, us: &[u32], params: &[u32]) -> Digest {
        let ds: Vec<Digest> = us.iter().map(|&u| self.level_digest(u, params)).collect();
        vh::level_list(&ds).unwrap()
    }

    fn context(&mut self, params: &[u32]) -> u32 {
        let n = self.contexts.len() as u32;
        *self.contexts.entry(params.to_vec()).or_insert(n)
    }

    /// Digest of expression `e` in normal mode, or in block-relative mode when `selfmap` is given.
    fn expr_digest(
        &mut self,
        e: u32,
        params: &[u32],
        ctx: u32,
        selfmap: Option<&SelfMap>,
        rel_memo: &mut HashMap<u32, Digest>,
    ) -> Result<Digest, Unresolved> {
        // Iterative post-order to avoid deep recursion on long spines.
        let mut stack: Vec<(u32, bool)> = vec![(e, false)];
        while let Some((x, expanded)) = stack.pop() {
            if self.cached(x, ctx, selfmap.is_some(), rel_memo).is_some() {
                continue;
            }
            let children = self.children(x);
            if !expanded {
                stack.push((x, true));
                for c in children {
                    if self.cached(c, ctx, selfmap.is_some(), rel_memo).is_none() {
                        stack.push((c, false));
                    }
                }
                continue;
            }
            let get = |s: &Self, c: u32, rel: &HashMap<u32, Digest>| {
                s.cached(c, ctx, selfmap.is_some(), rel).unwrap()
            };
            let d = match &self.exprs[x as usize] {
                ExprNode::BVar(i) => vh::expr_bvar(*i).expect("bvar index too large"),
                ExprNode::Sort(l) => vh::expr_sort(&self.level_digest(*l, params)),
                ExprNode::Const(n, us) => {
                    let lv = self.levels_digest(&self.level_lists[*us as usize], params);
                    if let Some(i) = selfmap.and_then(|m| m.get(n)) {
                        vh::expr_self(*i, &lv).unwrap()
                    } else {
                        let Some(&di) = self.by_name.get(n) else {
                            return Err(Unresolved(*n));
                        };
                        vh::expr_const(&self.decls[di as usize].address, &lv)
                    }
                }
                ExprNode::App(a, b) => {
                    vh::expr_app(&get(self, *a, rel_memo), &get(self, *b, rel_memo))
                }
                ExprNode::Lam(a, b) => {
                    vh::expr_lam(&get(self, *a, rel_memo), &get(self, *b, rel_memo))
                }
                ExprNode::Pi(a, b) => {
                    vh::expr_pi(&get(self, *a, rel_memo), &get(self, *b, rel_memo))
                }
                ExprNode::Let(a, b, c) => vh::expr_let(
                    &get(self, *a, rel_memo),
                    &get(self, *b, rel_memo),
                    &get(self, *c, rel_memo),
                ),
                ExprNode::Proj(n, idx, a) => {
                    let Some(&di) = self.by_name.get(n) else {
                        return Err(Unresolved(*n));
                    };
                    vh::expr_proj(
                        &self.decls[di as usize].address,
                        *idx as u64,
                        &get(self, *a, rel_memo),
                    )
                    .unwrap()
                }
                ExprNode::Nat(s) => {
                    vh::expr_nat(&self.literals[*s as usize]).expect("bad Nat literal")
                }
                ExprNode::Str(s) => vh::expr_str(&self.literals[*s as usize]).unwrap(),
                ExprNode::MData(a) => get(self, *a, rel_memo),
            };
            if selfmap.is_some() {
                rel_memo.insert(x, d);
            } else if self.expr_has_param[x as usize] {
                self.ctx_digest.insert((x, ctx), d);
            } else {
                self.plain_digest.insert(x, d);
            }
        }
        Ok(self.cached(e, ctx, selfmap.is_some(), rel_memo).unwrap())
    }

    fn cached(
        &self,
        x: u32,
        ctx: u32,
        relative: bool,
        rel_memo: &HashMap<u32, Digest>,
    ) -> Option<Digest> {
        if relative {
            return rel_memo.get(&x).copied();
        }
        if self.expr_has_param[x as usize] {
            self.ctx_digest.get(&(x, ctx)).copied()
        } else {
            self.plain_digest.get(&x).copied()
        }
    }

    fn children(&self, x: u32) -> Vec<u32> {
        match &self.exprs[x as usize] {
            ExprNode::App(a, b) | ExprNode::Lam(a, b) | ExprNode::Pi(a, b) => vec![*a, *b],
            ExprNode::Let(a, b, c) => vec![*a, *b, *c],
            ExprNode::Proj(_, _, a) | ExprNode::MData(a) => vec![*a],
            _ => vec![],
        }
    }

    /// Digest in normal mode for a declaration with these universe parameters.
    fn digest(&mut self, e: u32, params: &[u32]) -> Result<Digest, Unresolved> {
        let ctx = self.context(params);
        self.expr_digest(e, params, ctx, None, &mut HashMap::new())
    }

    fn intern_axioms(&mut self, set: Vec<u32>) -> u32 {
        if let Some(&id) = self.axiom_set_ids.get(&set) {
            return id;
        }
        let id = self.axiom_sets.len() as u32;
        self.axiom_sets.push(set.clone());
        self.axiom_set_digests.push(None);
        self.axiom_set_ids.insert(set, id);
        id
    }

    fn union(&mut self, a: u32, b: u32) -> u32 {
        if a == b || b == 0 {
            return a;
        }
        if a == 0 {
            return b;
        }
        let key = (a.min(b), a.max(b));
        if let Some(&c) = self.union_memo.get(&key) {
            return c;
        }
        let mut v = self.axiom_sets[a as usize].clone();
        v.extend(&self.axiom_sets[b as usize]);
        v.sort_unstable();
        v.dedup();
        let c = self.intern_axioms(v);
        self.union_memo.insert(key, c);
        c
    }

    /// Axiom set of an expression: the union of the axiom sets of the constants in it. Constants
    /// of the block being admitted (`own`) count as empty.
    fn expr_axioms(&mut self, e: u32, own: &SelfMap) -> u32 {
        let mut stack = vec![(e, false)];
        let mut local: HashMap<u32, u32> = HashMap::new();
        let get = |s: &Self, local: &HashMap<u32, u32>, x: u32| {
            let v = s.expr_axioms[x as usize];
            if v != u32::MAX {
                Some(v)
            } else {
                local.get(&x).copied()
            }
        };
        while let Some((x, expanded)) = stack.pop() {
            if get(self, &local, x).is_some() {
                continue;
            }
            if !self.expr_has_const[x as usize] {
                self.expr_axioms[x as usize] = 0;
                continue;
            }
            let cs = self.children(x);
            if !expanded {
                stack.push((x, true));
                for c in cs {
                    if get(self, &local, c).is_none() {
                        stack.push((c, false));
                    }
                }
                continue;
            }
            let mut acc = 0;
            let mut mentions_own = false;
            if let ExprNode::Const(n, _) = &self.exprs[x as usize] {
                if own.contains_key(n) {
                    mentions_own = true;
                } else if let Some(&di) = self.by_name.get(n) {
                    acc = self.decls[di as usize].axioms;
                }
            }
            for c in cs {
                let v = get(self, &local, c).unwrap();
                acc = self.union(acc, v);
                if local.contains_key(&c) {
                    mentions_own = true;
                }
            }
            // A node that mentions the block being admitted is memoised only locally, because the
            // block's own constants are not counted.
            if mentions_own {
                local.insert(x, acc);
            } else {
                self.expr_axioms[x as usize] = acc;
            }
        }
        get(self, &local, e).unwrap()
    }

    pub fn axiom_set_digest(&mut self, id: u32) -> Digest {
        if let Some(d) = self.axiom_set_digests[id as usize] {
            return d;
        }
        let addrs: Vec<Digest> = self.axiom_sets[id as usize]
            .iter()
            .map(|&d| self.decls[d as usize].address)
            .collect();
        let d = vh::axiom_set(&addrs).unwrap();
        self.axiom_set_digests[id as usize] = Some(d);
        d
    }

    /// Declarations mentioned in the given roots, and the number of distinct nodes.
    fn deps_and_size(&mut self, roots: &[u32]) -> (Vec<u32>, u64) {
        self.stamp += 1;
        if self.visit_stamp.len() < self.exprs.len() {
            self.visit_stamp.resize(self.exprs.len(), 0);
        }
        let mut deps = vec![];
        let mut size = 0;
        let mut stack: Vec<u32> = roots.to_vec();
        while let Some(x) = stack.pop() {
            if self.visit_stamp[x as usize] == self.stamp {
                continue;
            }
            self.visit_stamp[x as usize] = self.stamp;
            size += 1;
            match &self.exprs[x as usize] {
                ExprNode::Const(n, _) | ExprNode::Proj(n, _, _) => {
                    if let Some(&d) = self.by_name.get(n) {
                        deps.push(d);
                    }
                }
                _ => {}
            }
            stack.extend(self.children(x));
        }
        deps.sort_unstable();
        deps.dedup();
        (deps, size)
    }

    fn push(&mut self, d: Decl) -> u32 {
        let i = self.decls.len() as u32;
        self.by_name.insert(d.name, i);
        self.decls.push(d);
        i
    }

    fn simple(&mut self, kind: Kind, name: u32, params: &[u32], ty: u32, value: Option<u32>) {
        let u = params.len() as u64;
        let nd = self.name_digest(name);
        let r = (|| -> Result<(Digest, Digest), Unresolved> {
            let t = self.digest(ty, params)?;
            let v = match value {
                Some(v) if kind != Kind::Theorem => Some(self.digest(v, params)?),
                _ => None,
            };
            let ai = match kind {
                Kind::Axiom => vh::axiom(u, &nd, &t),
                Kind::Theorem => vh::theorem(u, &nd, &t),
                Kind::Definition => vh::definition(u, &nd, &t, &v.unwrap()),
                Kind::Opaque => vh::opaque(u, &nd, &t, &v.unwrap()),
                _ => unreachable!(),
            }
            .unwrap();
            Ok((ai.address, ai.info))
        })();
        let (address, info) = match r {
            Ok(x) => x,
            Err(Unresolved(n)) => {
                self.skipped.units.push((
                    vec![name],
                    format!("unaddressable dependency {}", self.name_string(n)),
                ));
                self.skipped.unresolved.push((name, n));
                return;
            }
        };
        let none = SelfMap::new();
        let mut ax = self.expr_axioms(ty, &none);
        if let Some(v) = value {
            let av = self.expr_axioms(v, &none);
            ax = self.union(ax, av);
        }
        let mut roots = vec![ty];
        roots.extend(value);
        let (deps, size) = self.deps_and_size(&roots);
        let i = self.decls.len() as u32;
        if kind == Kind::Axiom {
            // An axiom's set contains itself.
            let own = self.intern_axioms(vec![i]);
            ax = self.union(ax, own);
        }
        self.push(Decl {
            name,
            kind,
            address,
            info,
            axioms: ax,
            deps,
            block: None,
            size,
        });
    }

    fn quot(&mut self, d: QuotDecl) {
        let kind = match d.kind.as_str() {
            "type" => vh::quot_kind::QUOT,
            "ctor" => vh::quot_kind::MK,
            "lift" => vh::quot_kind::LIFT,
            _ => vh::quot_kind::IND,
        };
        let eq = self
            .by_name
            .iter()
            .find(|(n, _)| self.name_string(**n) == "Eq")
            .map(|(_, &i)| self.decls[i as usize].address)
            .expect("Eq must precede the quotient declarations");
        let r = self.digest(d.ty, &d.level_params);
        let Ok(t) = r else {
            self.skipped
                .units
                .push((vec![d.name], "unaddressable quotient".into()));
            self.skipped.unresolved.push((d.name, 0));
            return;
        };
        let pkg = vh::quot_package(&eq);
        let ai = vh::quot_member(&pkg, kind, d.level_params.len() as u64, &t).unwrap();
        let none = SelfMap::new();
        let ax = self.expr_axioms(d.ty, &none);
        let (deps, size) = self.deps_and_size(&[d.ty]);
        self.push(Decl {
            name: d.name,
            kind: Kind::Quotient,
            address: ai.address,
            info: ai.info,
            axioms: ax,
            deps,
            block: None,
            size,
        });
    }

    /// Puts the recursors in canonical order (`docs/hashing.md` section 5.2): `I_i.rec` at
    /// position i, then the auxiliary recursors `I_0.rec_k` of nested blocks in order of k. The
    /// export lists the recursors of mutual blocks in no particular order.
    fn order_recursors(&mut self, d: &mut InductiveDecl) {
        let types: Vec<String> = d.types.iter().map(|t| self.name_string(t.name)).collect();
        let m = types.len() as u64;
        let key = |s: &Self, r: &RecVal| -> u64 {
            let n = s.name_string(r.name);
            if let Some(i) = types.iter().position(|t| n == format!("{t}.rec")) {
                return i as u64;
            }
            if let Some(k) = n
                .strip_prefix(&format!("{}.rec_", types[0]))
                .and_then(|k| k.parse::<u64>().ok())
            {
                return m + k - 1;
            }
            u64::MAX
        };
        let keys: Vec<u64> = d.recs.iter().map(|r| key(self, r)).collect();
        if keys.contains(&u64::MAX) {
            self.unrecognised_recursors += 1;
        }
        let mut idx: Vec<usize> = (0..d.recs.len()).collect();
        idx.sort_by_key(|&i| keys[i]);
        if idx.iter().enumerate().any(|(p, &i)| p != i) {
            self.reordered_recursor_blocks += 1;
        }
        let mut recs: Vec<Option<RecVal>> =
            std::mem::take(&mut d.recs).into_iter().map(Some).collect();
        d.recs = idx.into_iter().map(|i| recs[i].take().unwrap()).collect();
        if d.types.iter().map(|t| t.name).collect::<Vec<_>>() != d.types[0].all {
            self.type_order_mismatches += 1;
        }
    }

    fn block(&mut self, mut d: InductiveDecl) {
        self.order_recursors(&mut d);
        let params = d.types[0].level_params.clone();
        let u = params.len() as u64;
        let num_params = d.types[0].num_params;
        let nested = d.types.iter().any(|t| t.num_nested > 0);
        if nested {
            // Nested blocks get provisional addresses by the non-nested rules (docs/hashing.md
            // section 8).
            *self
                .skipped
                .unsupported
                .entry("nested inductive block (provisional address)")
                .or_default() += 1;
        }
        let selfmap: SelfMap = d
            .types
            .iter()
            .enumerate()
            .map(|(i, t)| (t.name, i as u64))
            .collect();
        let ctx = self.context(&params);
        let ctor_of: HashMap<u32, &CtorVal> = d.ctors.iter().map(|c| (c.name, c)).collect();
        let mut rel = HashMap::new();
        let specs = (|| -> Result<Vec<vh::IndSpec>, Unresolved> {
            let mut specs = vec![];
            for t in &d.types {
                let ty = self.expr_digest(t.ty, &params, ctx, Some(&selfmap), &mut rel)?;
                let mut ctors = vec![];
                for c in &t.ctors {
                    let cv = ctor_of[c];
                    let ct = self.expr_digest(cv.ty, &params, ctx, Some(&selfmap), &mut rel)?;
                    ctors.push((self.name_digest(*c), ct));
                }
                let name = self.name_digest(t.name);
                specs.push(vh::IndSpec { name, ty, ctors });
            }
            Ok(specs)
        })();
        let specs = match specs {
            Ok(s) => s,
            Err(Unresolved(n)) => {
                self.skipped.units.push((
                    d.names(),
                    format!("unaddressable dependency {}", self.name_string(n)),
                ));
                self.skipped.unresolved.push((d.types[0].name, n));
                return;
            }
        };
        let member_specs: Vec<_> = specs.iter().map(|s| vh::ind_spec(s).unwrap()).collect();
        let block = vh::block_address_from_specs(u, num_params, &member_specs).unwrap();

        // Axiom set of the whole block: types and constructor types, own constants excluded.
        let mut ax = 0;
        for t in &d.types {
            let a = self.expr_axioms(t.ty, &selfmap);
            ax = self.union(ax, a);
            for c in &t.ctors {
                let a = self.expr_axioms(ctor_of[c].ty, &selfmap);
                ax = self.union(ax, a);
            }
        }
        let mut roots: Vec<u32> = d.types.iter().map(|t| t.ty).collect();
        roots.extend(d.ctors.iter().map(|c| c.ty));
        let (mut block_deps, size) = self.deps_and_size(&roots);
        let block_idx = self.blocks.len() as u32;
        self.blocks.push(BlockStats {
            address: block,
            member_specs,
            universes: u,
            params: num_params,
            types: d.types.len(),
            ctors: d.ctors.len(),
            recs: d.recs.len(),
            nested,
            size,
        });

        // Register member addresses first: infos refer to members as ordinary constants.
        let first = self.decls.len() as u32;
        let mut members: Vec<(u32, Kind, Digest)> = vec![];
        for (i, t) in d.types.iter().enumerate() {
            let a = vh::member_address(&block, role::INDUCTIVE, i as u64, 0).unwrap();
            members.push((t.name, Kind::Inductive, a));
        }
        for (i, t) in d.types.iter().enumerate() {
            for (j, c) in t.ctors.iter().enumerate() {
                let cv = ctor_of[c];
                debug_assert_eq!(cv.cidx as usize, j);
                debug_assert_eq!(cv.induct, t.name);
                let a = vh::member_address(&block, role::CONSTRUCTOR, i as u64, j as u64).unwrap();
                members.push((*c, Kind::Constructor, a));
            }
        }
        for (i, r) in d.recs.iter().enumerate() {
            let a = vh::member_address(&block, role::RECURSOR, i as u64, 0).unwrap();
            members.push((r.name, Kind::Recursor, a));
        }
        for (name, kind, address) in &members {
            self.push(Decl {
                name: *name,
                kind: *kind,
                address: *address,
                info: vh::ZERO,
                axioms: ax,
                deps: vec![],
                block: Some(block_idx),
                size: 0,
            });
        }
        block_deps.retain(|&x| x < first);

        let r = (|| -> Result<Vec<Digest>, Unresolved> {
            let mut infos = vec![];
            for t in &d.types {
                let ty = self.digest(t.ty, &params)?;
                infos.push(
                    vh::inductive_info(
                        u,
                        num_params,
                        t.num_indices,
                        t.ctors.len() as u64,
                        t.is_rec,
                        &ty,
                    )
                    .unwrap(),
                );
            }
            for t in &d.types {
                for c in &t.ctors {
                    let cv = ctor_of[c];
                    let ty = self.digest(cv.ty, &params)?;
                    infos.push(vh::constructor_info(u, cv.num_params, cv.num_fields, &ty).unwrap());
                }
            }
            for r in &d.recs {
                let ty = self.digest(r.ty, &r.level_params)?;
                let mut rules = vec![];
                for rule in &r.rules {
                    let Some(&ci) = self.by_name.get(&rule.ctor) else {
                        return Err(Unresolved(rule.ctor));
                    };
                    rules.push(vh::RecRule {
                        ctor: self.decls[ci as usize].address,
                        nfields: rule.nfields,
                        rhs: self.digest(rule.rhs, &r.level_params)?,
                    });
                }
                infos.push(
                    vh::recursor_info(&vh::RecursorInfo {
                        u: r.level_params.len() as u64,
                        num_params: r.num_params,
                        num_indices: r.num_indices,
                        num_motives: r.num_motives,
                        num_minors: r.num_minors,
                        k: r.k,
                        ty,
                        rules,
                    })
                    .unwrap(),
                );
            }
            Ok(infos)
        })();
        match r {
            Ok(infos) => {
                for (k, info) in infos.into_iter().enumerate() {
                    let di = first as usize + k;
                    self.decls[di].info = info;
                    self.decls[di].deps = block_deps.clone();
                    self.decls[di].size = size;
                }
            }
            Err(Unresolved(n)) => {
                for member in self.decls.drain(first as usize..) {
                    self.by_name.remove(&member.name);
                }
                self.blocks.pop();
                // Digests computed while these temporary addresses were visible
                // must not resolve a later reference to the refused block.
                self.plain_digest.clear();
                self.ctx_digest.clear();
                self.expr_axioms.fill(u32::MAX);
                self.skipped.units.push((
                    d.names(),
                    format!("unaddressable dependency {}", self.name_string(n)),
                ));
                self.skipped.unresolved.push((d.types[0].name, n));
            }
        }
    }

    pub fn core(&mut self, d: u32) -> Digest {
        let (a, i, ax) = {
            let x = &self.decls[d as usize];
            (x.address, x.info, x.axioms)
        };
        let axd = self.axiom_set_digest(ax);
        vh::core(&a, &i, &axd)
    }
}

const _: () = assert!(std::mem::size_of::<ExprNode>() == 16);
