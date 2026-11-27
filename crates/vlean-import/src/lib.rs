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

use vlean_hash::{self as vh, inductive, role, Digest, NamePart};

pub use vlean_export::*;

fn block_names(block: &InductiveDecl) -> Vec<u32> {
    block
        .types
        .iter()
        .map(|t| t.name)
        .chain(block.ctors.iter().map(|t| t.name))
        .chain(block.recs.iter().map(|t| t.name))
        .collect()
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

#[derive(Default)]
pub struct Import {
    validation: Validation,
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

#[derive(Clone, Copy)]
enum Relative<'a> {
    Structure(&'a SelfMap),
    Interface(&'a HashMap<u32, Digest>),
}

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
        self.finish()
    }

    /// Check the end of a stream supplied through `parsed_line`.
    pub fn finish(&self) -> Result<(), ImportError> {
        self.validation
            .finish()
            .map_err(|e| ImportError::Format(self.lines, e.into()))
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
            let Some(json) = e.downcast_ref::<serde_json::Error>() else {
                return ImportError::Json(line, format!("{e:#}"));
            };
            // Nested export objects are decoded from their own text, so a cause can
            // carry an inner position; the column is the one in this line.
            let detail = json.to_string();
            let reason = detail
                .split_once(" at line ")
                .map_or(detail.as_str(), |(msg, _)| msg);
            if json.line() == 0 {
                ImportError::Json(line, reason.to_owned())
            } else {
                ImportError::Json(line, format!("{reason} (column {})", json.column()))
            }
        })
    }

    /// Apply an already decoded export record. The original text supplies error context.
    pub fn parsed_line(&mut self, l: Line, text: &str) -> Result<(), ImportError> {
        let line = self.lines;
        let fmt = |m: &str| ImportError::Format(line, m.to_string());
        let recursor_indices = self.validation.observe(&l).map_err(fmt)?;
        if let Some(m) = l.meta {
            let v = m["format"]["version"].as_str().unwrap_or("");
            if v != "3.1.0" {
                return Err(fmt(&format!("unsupported export format {v}")));
            }
            self.meta = Some(m);
        } else if let Some(i) = l.in_ {
            let node = if let Some(s) = l.str {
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
                    .push((block_names(&d), "unsafe inductive block".into()));
                *self
                    .skipped
                    .unsafe_or_partial
                    .entry("inductive block")
                    .or_default() += 1;
            } else {
                self.block(d, recursor_indices);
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

    fn level_digest(&self, l: u32, params: &[u32]) -> Result<Digest, Unresolved> {
        Ok(match self.levels[l as usize] {
            LevelNode::Zero => vh::level_zero(),
            LevelNode::Succ(a) => vh::level_succ(&self.level_digest(a, params)?),
            LevelNode::Max(a, b) => vh::level_max(
                &self.level_digest(a, params)?,
                &self.level_digest(b, params)?,
            ),
            LevelNode::IMax(a, b) => vh::level_imax(
                &self.level_digest(a, params)?,
                &self.level_digest(b, params)?,
            ),
            LevelNode::Param(name) => {
                let pos = params
                    .iter()
                    .position(|&p| p == name)
                    .ok_or(Unresolved(name))?;
                vh::level_param(pos as u64).unwrap()
            }
        })
    }

    fn levels_digest(&self, us: &[u32], params: &[u32]) -> Result<Digest, Unresolved> {
        let ds = us
            .iter()
            .map(|&u| self.level_digest(u, params))
            .collect::<Result<Vec<_>, _>>()?;
        Ok(vh::level_list(&ds).unwrap())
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
        relative: Option<Relative<'_>>,
        rel_memo: &mut HashMap<u32, Digest>,
    ) -> Result<Digest, Unresolved> {
        // Iterative post-order to avoid deep recursion on long spines.
        let mut stack: Vec<(u32, bool)> = vec![(e, false)];
        while let Some((x, expanded)) = stack.pop() {
            if self.cached(x, ctx, relative.is_some(), rel_memo).is_some() {
                continue;
            }
            let children = self.children(x);
            if !expanded {
                stack.push((x, true));
                for c in children {
                    if self.cached(c, ctx, relative.is_some(), rel_memo).is_none() {
                        stack.push((c, false));
                    }
                }
                continue;
            }
            let get = |s: &Self, c: u32, rel: &HashMap<u32, Digest>| {
                s.cached(c, ctx, relative.is_some(), rel).unwrap()
            };
            let d = match &self.exprs[x as usize] {
                ExprNode::BVar(i) => vh::expr_bvar(*i).expect("bvar index too large"),
                ExprNode::Sort(l) => vh::expr_sort(&self.level_digest(*l, params)?),
                ExprNode::Const(n, us) => {
                    let lv = self.levels_digest(&self.level_lists[*us as usize], params)?;
                    let index = match relative {
                        Some(Relative::Structure(m)) => m.get(n),
                        _ => None,
                    };
                    if let Some(i) = index {
                        vh::expr_self(*i, &lv).unwrap()
                    } else {
                        vh::expr_const(&self.reference(*n, relative)?, &lv)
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
                ExprNode::Proj(n, idx, a) => vh::expr_proj(
                    &self.reference(*n, relative)?,
                    *idx as u64,
                    &get(self, *a, rel_memo),
                )
                .unwrap(),
                ExprNode::Nat(s) => {
                    vh::expr_nat(&self.literals[*s as usize]).expect("bad Nat literal")
                }
                ExprNode::Str(s) => vh::expr_str(&self.literals[*s as usize]).unwrap(),
                ExprNode::MData(a) => get(self, *a, rel_memo),
            };
            if relative.is_some() {
                rel_memo.insert(x, d);
            } else if self.expr_has_param[x as usize] {
                self.ctx_digest.insert((x, ctx), d);
            } else {
                self.plain_digest.insert(x, d);
            }
        }
        Ok(self.cached(e, ctx, relative.is_some(), rel_memo).unwrap())
    }

    fn reference(&self, name: u32, relative: Option<Relative<'_>>) -> Result<Digest, Unresolved> {
        let reference = match relative {
            Some(Relative::Interface(m)) => m.get(&name),
            _ => None,
        };
        if let Some(&address) = reference {
            return Ok(address);
        }
        let &id = self.by_name.get(&name).ok_or(Unresolved(name))?;
        Ok(self.decls[id as usize].address)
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
        let Some(eq) = self
            .by_name
            .iter()
            .find(|(n, _)| self.name_string(**n) == "Eq")
            .map(|(_, &i)| self.decls[i as usize].address)
        else {
            self.skipped.unresolved.push((d.name, 0));
            return;
        };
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

    fn block(&mut self, mut d: InductiveDecl, recursor_indices: Vec<usize>) {
        if !recursor_indices.is_sorted() {
            self.reordered_recursor_blocks += 1;
            let mut indexed: Vec<_> = recursor_indices.into_iter().zip(d.recs).collect();
            indexed.sort_unstable_by_key(|(index, _)| *index);
            d.recs = indexed.into_iter().map(|(_, r)| r).collect();
        }
        let params = d.types[0].level_params.clone();
        let u = params.len() as u64;
        let num_params = d.types[0].num_params;
        let nested = d.types.iter().any(|t| t.num_nested > 0);
        if nested {
            // Keep the coverage bucket for exports requiring nested admission.
            *self
                .skipped
                .unsupported
                .entry("nested inductive block")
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
                let ty = self.expr_digest(
                    t.ty,
                    &params,
                    ctx,
                    Some(Relative::Structure(&selfmap)),
                    &mut rel,
                )?;
                let mut ctors = vec![];
                for c in &t.ctors {
                    let cv = ctor_of[c];
                    let ct = self.expr_digest(
                        cv.ty,
                        &params,
                        ctx,
                        Some(Relative::Structure(&selfmap)),
                        &mut rel,
                    )?;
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
                    block_names(&d),
                    format!("unaddressable dependency {}", self.name_string(n)),
                ));
                self.skipped.unresolved.push((d.types[0].name, n));
                return;
            }
        };
        let member_specs: Vec<_> = specs.iter().map(|s| vh::ind_spec(s).unwrap()).collect();
        let block = vh::block_address_from_specs(u, num_params, &member_specs).unwrap();

        // The export's terms can name any of these declarations before their addresses exist.
        let mut members = Vec::new();
        let member = |role, i: usize, j: usize| inductive::Member {
            role,
            i: i as u64,
            j: j as u64,
        };
        for (i, t) in d.types.iter().enumerate() {
            members.push((t.name, Kind::Inductive, member(role::INDUCTIVE, i, 0)));
        }
        for (i, t) in d.types.iter().enumerate() {
            for (j, c) in t.ctors.iter().enumerate() {
                members.push((*c, Kind::Constructor, member(role::CONSTRUCTOR, i, j)));
            }
        }
        for (i, r) in d.recs.iter().enumerate() {
            members.push((r.name, Kind::Recursor, member(role::RECURSOR, i, 0)));
        }
        let references = members
            .iter()
            .map(|&(name, _, pos)| (name, pos.reference().unwrap()))
            .collect();
        let infos = match self.block_infos(&d, &ctor_of, Some(Relative::Interface(&references))) {
            Ok(infos) => infos,
            Err(Unresolved(n)) => {
                self.skipped.units.push((
                    block_names(&d),
                    format!("unaddressable dependency {}", self.name_string(n)),
                ));
                self.skipped.unresolved.push((d.types[0].name, n));
                return;
            }
        };
        let items = members
            .iter()
            .zip(infos)
            .map(|(&(_, _, pos), info)| pos.interface(info).unwrap())
            .collect::<Vec<_>>();
        let interfaces = inductive::interface_root(&items).unwrap();
        let bound = inductive::bind_block(block, interfaces);
        let first = self.decls.len() as u32;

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
        roots.extend(
            d.recs
                .iter()
                .flat_map(|r| std::iter::once(r.ty).chain(r.rules.iter().map(|rule| rule.rhs))),
        );
        let (mut block_deps, size) = self.deps_and_size(&roots);
        block_deps.extend(
            d.recs
                .iter()
                .flat_map(|r| &r.rules)
                .filter_map(|rule| self.by_name.get(&rule.ctor).copied()),
        );
        block_deps.sort_unstable();
        block_deps.dedup();
        let block_idx = self.blocks.len() as u32;
        self.blocks.push(BlockStats {
            address: block,
            interfaces,
            member_specs,
            specifications: specs,
            universes: u,
            params: num_params,
            types: d.types.len(),
            ctors: d.ctors.len(),
            recs: d.recs.len(),
            nested,
            size,
        });

        for (name, kind, pos) in &members {
            self.push(Decl {
                name: *name,
                kind: *kind,
                address: vh::member_address(&bound, pos.role, pos.i, pos.j).unwrap(),
                info: vh::ZERO,
                axioms: ax,
                deps: vec![],
                block: Some(block_idx),
                size: 0,
            });
        }
        block_deps.retain(|&x| x < first);

        let r = self.block_infos(&d, &ctor_of, None);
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
                    block_names(&d),
                    format!("unaddressable dependency {}", self.name_string(n)),
                ));
                self.skipped.unresolved.push((d.types[0].name, n));
            }
        }
    }

    fn block_term(
        &mut self,
        expression: u32,
        params: &[u32],
        relative: Option<Relative<'_>>,
    ) -> Result<Digest, Unresolved> {
        let ctx = self.context(params);
        self.expr_digest(expression, params, ctx, relative, &mut HashMap::new())
    }

    fn block_infos(
        &mut self,
        d: &InductiveDecl,
        ctor_of: &HashMap<u32, &CtorVal>,
        relative: Option<Relative<'_>>,
    ) -> Result<Vec<Digest>, Unresolved> {
        let params = &d.types[0].level_params;
        let u = params.len() as u64;
        let num_params = d.types[0].num_params;
        let mut infos = vec![];
        for t in &d.types {
            let ty = self.block_term(t.ty, params, relative)?;
            infos.push(
                vh::inductive_info(
                    &self.name_digest(t.name),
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
                let ty = self.block_term(cv.ty, params, relative)?;
                infos.push(
                    vh::constructor_info(
                        &self.name_digest(cv.name),
                        u,
                        cv.num_params,
                        cv.num_fields,
                        &ty,
                    )
                    .unwrap(),
                );
            }
        }
        for r in &d.recs {
            let ty = self.block_term(r.ty, &r.level_params, relative)?;
            let mut rules = vec![];
            for rule in &r.rules {
                rules.push(vh::RecRule {
                    ctor: self.reference(rule.ctor, relative)?,
                    nfields: rule.nfields,
                    rhs: self.block_term(rule.rhs, &r.level_params, relative)?,
                });
            }
            infos.push(
                vh::recursor_info(&vh::RecursorInfo {
                    name: self.name_digest(r.name),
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
