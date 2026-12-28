//! Untrusted materialization of scoped recorder events into certificate v1.
use crate::{
    emission::{
        identity::{Identities, Inputs, Sort},
        RecordedRule, Recording,
    },
    env::{ConstInfo, ConstKind, Declaration, Env},
    expr::{ExprNode as KExpr, E, N},
    level::{LevelNode as KLevel, L},
    tc::{KernelError, Options, R},
};
use std::collections::{BTreeMap, HashMap, HashSet};
use vlean_cert::{self as c, schema::FieldType, Field};
use vlean_hash as h;
impl From<h::HashError> for KernelError {
    fn from(e: h::HashError) -> Self {
        Self::operational(e.to_string())
    }
}
fn error<T>(message: impl Into<String>) -> R<T> {
    Err(KernelError::operational(message.into()))
}
fn store<T>() -> c::Store<T> {
    c::Store {
        providers: 1,
        rows: vec![],
    }
}
fn append<T>(s: &mut c::Store<T>, node: T) -> u64 {
    let seq = s.rows.len() as u64;
    s.rows.push(c::Row { seq, tag: 0, node });
    seq
}
#[derive(Clone)]
struct Addressed {
    interface: ConstInfo,
    address: c::Digest,
    block: Option<BlockOpening>,
    info: Option<c::Digest>,
    name: c::Digest,
    axioms: Vec<c::Digest>,
}
#[derive(Clone)]
pub(crate) struct BlockOpening {
    pub address: c::Digest,
    pub interfaces: Option<c::Digest>,
    /// The member specifications in block order, and the block's universe and parameter counts:
    /// what a nested certificate's rows open an imported block with (`block-spec-prefix`).
    pub specs: std::sync::Arc<[c::Digest]>,
    pub universes: u64,
    pub params: u64,
}
/// Frozen export interfaces. Later Env mutations cannot silently change an import.
#[derive(Default)]
pub struct Boundary {
    entries: BTreeMap<N, Addressed>,
}
impl Boundary {
    pub fn from_export(
        env: &Env,
        decls: &[Declaration],
        source: &mut vlean_import::Import,
    ) -> R<Self> {
        let mut interfaces = env.consts.clone();
        for d in decls {
            match d {
                Declaration::Simple(c) => {
                    interfaces.insert(c.name, c.clone());
                }
                Declaration::Inductive { types, ctors, recs } => {
                    for c in types.iter().chain(ctors).chain(recs) {
                        interfaces.insert(c.name, c.clone());
                    }
                }
            }
        }
        let openings: Vec<_> = source
            .blocks
            .iter()
            .map(|block| BlockOpening {
                address: h::to_u32s(&block.address),
                interfaces: Some(h::to_u32s(&block.interfaces)),
                specs: block.member_specs.iter().map(h::to_u32s).collect(),
                universes: block.universes,
                params: block.params,
            })
            .collect();
        let mut entries = BTreeMap::new();
        for d in source.decls.clone() {
            let Some(interface) = interfaces.remove(&d.name) else {
                continue;
            };
            let name = h::to_u32s(&source.name_digest(d.name));
            let axioms = source.axiom_sets[d.axioms as usize]
                .iter()
                .map(|&i| h::to_u32s(&source.decls[i as usize].address))
                .collect();
            entries.insert(
                d.name,
                Addressed {
                    interface,
                    address: h::to_u32s(&d.address),
                    block: d.block.map(|i| openings[i as usize].clone()),
                    info: Some(h::to_u32s(&d.info)),
                    name,
                    axioms,
                },
            );
        }
        Ok(Self { entries })
    }
    fn get(&self, n: N) -> R<&Addressed> {
        let entry = self.entries.get(&n).ok_or_else(|| {
            KernelError::operational(format!("no addressed interface for constant {n}"))
        })?;
        if h::reserved::reserved_address(&h::from_u32s(entry.name))
            .is_some_and(|address| h::to_u32s(&address) != entry.address)
        {
            return error(format!(
                "reserved kernel name at another address for constant {n}"
            ));
        }
        Ok(entry)
    }
}
/// A nested block the Lean nested rule certifies (`crate::nested_public`), admitted from rank
/// `first` to rank `q`: its rows are emitted from the certificate at materialization.
pub(crate) struct NestedAdmission {
    x: crate::nested_public::Produced,
    first: u64,
    q: u64,
}

/// Imports are the explicitly unselected dependencies.
pub struct Batch {
    recording: Recording,
    boundary: Boundary,
    nested: Vec<NestedAdmission>,
    exports: Vec<N>,
    referenced_slots: std::collections::BTreeSet<N>,
    indexed_rules: usize,
}
impl Batch {
    pub fn new(boundary: Boundary) -> Self {
        Self {
            recording: Recording::for_certificate(),
            boundary,
            nested: vec![],
            exports: vec![],
            referenced_slots: Default::default(),
            indexed_rules: 0,
        }
    }
    fn check_frozen(&mut self, env: &Env) -> R<()> {
        for event in &self.recording.rules()[self.indexed_rules..] {
            let schema = c::schema::catalog().rule(&event.instance.rule).unwrap();
            for (field, ty) in &schema.fields {
                if *ty == FieldType::Slot {
                    let Field::Integer(n) = event.instance.fields[field] else {
                        unreachable!()
                    };
                    self.referenced_slots.insert(n as N);
                }
            }
        }
        self.indexed_rules = self.recording.rules().len();
        for &n in &self.referenced_slots {
            if env.get(n) != Some(&self.boundary.get(n)?.interface) {
                return error("frozen interface changed");
            }
        }
        Ok(())
    }
    pub fn admit(&mut self, env: &mut Env, c: ConstInfo) -> R<u64> {
        self.check_frozen(env)?;
        if self.boundary.get(c.name)?.interface != c {
            return error("declaration differs from frozen interface");
        }
        // Raw axiom-set handles are translated per slot at materialization.
        let rank = self.recording.admit_declaration(
            env,
            c.clone(),
            u64::from(c.name),
            Options {
                unfold_theorems: false,
            },
        )?;
        self.exports.push(c.name);
        Ok(rank)
    }
    fn record_block(
        &mut self,
        env: &mut Env,
        types: &[ConstInfo],
        ctors: &[ConstInfo],
        recs: &[ConstInfo],
    ) -> R<()> {
        self.check_frozen(env)?;
        let nested = record_inductive(
            &mut self.recording,
            env,
            &mut self.boundary,
            types,
            ctors,
            recs,
        )?;
        self.nested.extend(nested);
        Ok(())
    }
    /// Record an entire public admission unit in the current rank sequence.
    pub fn admit_unit(&mut self, env: &mut Env, decl: &Declaration) -> R<()> {
        match decl {
            Declaration::Simple(c) => {
                self.admit(env, c.clone())?;
            }
            Declaration::Inductive { types, ctors, recs } => {
                self.record_block(env, types, ctors, recs)?;
                self.exports
                    .extend(types.iter().chain(ctors).chain(recs).map(|c| c.name));
            }
        }
        Ok(())
    }
    pub fn materialize(&self, env: &Env) -> R<c::Certificate> {
        Materializer::new(env, &self.recording, &self.boundary)
            .with_nested(&self.nested)
            .finish(&self.exports)
    }
}
/// Rules that unfold the constant in their field `c`, so its import binds its value.
pub(crate) fn unfolds(rule: &str) -> bool {
    rule.starts_with("red-delta") || rule == "defeq-delta-nat"
}

pub(crate) fn parent_field(rule: &str) -> Option<&'static str> {
    match rule {
        "red-iota" | "red-iota-succ" | "red-iota-string" | "red-iota-eta" | "red-iota-k" => {
            Some("family_slot")
        }
        "stuck-rec-one" => Some("I"),
        "defeq-unit" | "check-proj" | "infer-proj" | "red-proj" | "red-proj-string"
        | "defeq-struct" | "eta-major" => Some("c"),
        _ => None,
    }
}

pub struct CountedAdmission {
    pub rule_counts: BTreeMap<String, usize>,
    /// High-water mark before materialization, including speculative witnesses.
    pub peak_live_emission_rows: usize,
}

/// Count the witnesses for one simple admission, including the materializer's
/// unique constructor-parent and digest openings. The environment is consumed:
/// search caches and the arena need only survive this one diagnostic.
pub fn count_simple(mut env: Env, boundary: &Boundary, c: ConstInfo) -> R<CountedAdmission> {
    if boundary.get(c.name)?.interface != c {
        return error("declaration differs from frozen interface");
    }
    let name = c.name;
    let mut r = Recording::for_certificate();
    r.counts = Some(Default::default());
    r.admit_declaration(
        &mut env,
        c,
        u64::from(name),
        Options {
            unfold_theorems: false,
        },
    )?;
    let counts = r.counts.take().unwrap();
    let mut histogram = counts.histogram();
    let mut m = Materializer::new(&env, &r, boundary);
    m.unfolded
        .extend(counts.unfolded.iter().map(|&n| u64::from(n)));
    m.slot(name)?;
    for &n in &counts.slots {
        m.slot(n)?;
    }
    for &(sort, id, scope) in &counts.fields {
        match sort {
            Sort::Expr => {
                m.expr(id as E, &counts.scopes[scope])?;
            }
            Sort::ExprArray => {
                m.array(id, &counts.scopes[scope], false)?;
            }
            _ => (),
        }
    }
    let mut roots = HashSet::new();
    for &(e, scope) in &counts.rhs {
        roots.insert(m.expr(e, &counts.scopes[scope])?);
    }
    for slot in &m.cert.slots.rows {
        roots.insert(slot.node.ty);
        roots.extend(slot.node.value);
    }
    if !counts.parents.is_empty() {
        histogram.insert("ctor-parent".into(), counts.parents.len());
    }
    histogram.insert("digest".into(), roots.len());
    Ok(CountedAdmission {
        rule_counts: histogram,
        peak_live_emission_rows: counts.peak_live_rows,
    })
}

struct Materializer<'a> {
    env: &'a Env,
    r: &'a Recording,
    b: &'a Boundary,
    cert: c::Certificate,
    identities: Identities,
    canonical_exprs: HashMap<u64, u64>,
    canonical_levels: HashMap<u64, u64>,
    exprs: HashMap<(E, Vec<N>), u64>,
    levels: HashMap<(L, Vec<N>), u64>,
    ea: HashMap<(u64, Vec<N>), u64>,
    la: HashMap<(u64, Vec<N>), u64>,
    eanodes: HashMap<Option<(u64, u64)>, u64>,
    lanodes: HashMap<Option<(u64, u64)>, u64>,
    slots: HashMap<N, u64>,
    unfolded: HashSet<u64>,
    ax: HashMap<Vec<c::Digest>, u64>,
    digests: HashMap<(E, Vec<N>), h::Digest>,
    relative: HashMap<N, u64>,
    active: HashSet<(E, Vec<N>)>,
    nested: &'a [NestedAdmission],
}
fn integer_field(row: &c::RuleInstance, name: &str) -> u64 {
    let Field::Integer(n) = row.fields[name] else {
        unreachable!("checked slot field")
    };
    n
}

impl<'a> Materializer<'a> {
    /// The materializer that also emits the rows of the certified nested blocks `nested`.
    fn with_nested(mut self, nested: &'a [NestedAdmission]) -> Self {
        self.nested = nested;
        // The source view's definition and alias entries read the definitions' values
        // (`np-view-src-defn`), so their imports bind them.
        for n in nested {
            for name in crate::nested_public::emit::constants(&n.x) {
                if matches!(
                    self.env.get(name as N).map(|c| &c.kind),
                    Some(ConstKind::Def { .. })
                ) {
                    self.unfolded.insert(name);
                }
            }
        }
        self
    }

    fn new(env: &'a Env, r: &'a Recording, b: &'a Boundary) -> Self {
        Self::from_events(env, r, b, r.rules())
    }

    fn from_events(
        env: &'a Env,
        r: &'a Recording,
        b: &'a Boundary,
        events: &[RecordedRule],
    ) -> Self {
        #[cfg(feature = "recorder-metrics")]
        let scan_start = std::time::Instant::now();
        let unfolded = events
            .iter()
            .filter(|row| unfolds(&row.instance.rule))
            .filter_map(|row| match row.instance.fields.get("c") {
                Some(Field::Integer(name)) => Some(*name),
                _ => None,
            })
            .collect();
        #[cfg(feature = "recorder-metrics")]
        crate::emission::metrics::update(|m| {
            m.slot_scan_ns += scan_start.elapsed().as_nanos() as u64
        });
        Self {
            env,
            r,
            unfolded,
            b,
            cert: c::Certificate {
                boundary: None,
                stores: c::Stores {
                    expressions: store(),
                    levels: store(),
                    expression_arrays: store(),
                    level_arrays: store(),
                    axiom_sets: vec![],
                },
                slots: store(),
                imports: vec![],
                exports: vec![],
                rules: vec![],
            },
            identities: Default::default(),
            canonical_exprs: Default::default(),
            canonical_levels: Default::default(),
            exprs: HashMap::new(),
            levels: HashMap::new(),
            ea: HashMap::new(),
            la: HashMap::new(),
            eanodes: HashMap::new(),
            lanodes: HashMap::new(),
            slots: HashMap::new(),
            ax: HashMap::new(),
            digests: HashMap::new(),
            relative: HashMap::new(),
            active: HashSet::new(),
            nested: &[],
        }
    }
    fn axiom_set(&mut self, addresses: Vec<c::Digest>) -> R<u64> {
        let hs: Vec<_> = addresses.iter().map(|a| h::from_u32s(*a)).collect();
        let canonical: Vec<_> = h::canonical_axioms(&hs).iter().map(h::to_u32s).collect();
        if let Some(&id) = self.ax.get(&canonical) {
            return Ok(id);
        }
        let id = self.cert.stores.axiom_sets.len() as u64;
        let digest = h::to_u32s(&h::axiom_set(&hs)?);
        self.cert.stores.axiom_sets.push(c::AxiomSet {
            id,
            digest,
            addresses: Some(canonical.clone()),
        });
        self.ax.insert(canonical, id);
        Ok(id)
    }
    fn union(&mut self, ids: &[u64]) -> R<u64> {
        let mut addresses = vec![];
        for &id in ids {
            addresses.extend_from_slice(
                self.cert.stores.axiom_sets[id as usize]
                    .addresses
                    .as_ref()
                    .unwrap(),
            );
        }
        self.axiom_set(addresses)
    }
    fn identity(&mut self, sort: Sort, raw: u64, scope: &[N]) -> R<u64> {
        self.identities.id(
            sort,
            raw,
            scope,
            &Inputs {
                store: &self.env.store,
                locals: self.r.free_variables(),
                openings: &self.r.opening_witnesses,
                expressions: self.r.expression_arrays(),
                levels: self.r.level_arrays(),
            },
        )
    }
    fn level(&mut self, l: L, scope: &[N]) -> R<u64> {
        let scope = if self.env.store.levels.has_param(l) {
            scope
        } else {
            &[]
        };
        let key = (l, scope.to_vec());
        if let Some(&id) = self.levels.get(&key) {
            return Ok(id);
        }
        let identity = self.identity(Sort::Level, l.into(), scope)?;
        if let Some(&id) = self.canonical_levels.get(&identity) {
            self.levels.insert(key, id);
            return Ok(id);
        }
        let (node, lpb) = match self.env.store.levels.node(l) {
            KLevel::Zero => (c::LevelNode::Zero, 0),
            KLevel::Param(n) => {
                let i =
                    scope.iter().position(|x| *x == n).ok_or_else(|| {
                        KernelError::operational("unbound universe parameter".into())
                    })? as u64;
                (c::LevelNode::Param { index: i }, i + 1)
            }
            KLevel::Succ(a) => {
                let a = self.level(a, scope)?;
                (
                    c::LevelNode::Succ { level: a },
                    self.cert.stores.levels.rows[a as usize].node.lpb,
                )
            }
            KLevel::Max(a, b) | KLevel::IMax(a, b) => {
                let x = self.level(a, scope)?;
                let y = self.level(b, scope)?;
                let bound = self.cert.stores.levels.rows[x as usize]
                    .node
                    .lpb
                    .max(self.cert.stores.levels.rows[y as usize].node.lpb);
                (
                    if matches!(self.env.store.levels.node(l), KLevel::Max(..)) {
                        c::LevelNode::Max { left: x, right: y }
                    } else {
                        c::LevelNode::Imax { left: x, right: y }
                    },
                    bound,
                )
            }
        };
        let id = append(&mut self.cert.stores.levels, c::Level { node, lpb });
        self.canonical_levels.insert(identity, id);
        self.levels.insert(key, id);
        Ok(id)
    }
    fn level_cell(&mut self, cell: Option<(u64, u64)>) -> u64 {
        if let Some(&id) = self.lanodes.get(&cell) {
            return id;
        }
        let (node, len, lpb) = if let Some((p, e)) = cell {
            let old = &self.cert.stores.level_arrays.rows[p as usize].node;
            (
                c::ArrayNode::Snoc {
                    prefix: p,
                    entry: e,
                },
                old.len + 1,
                old.lpb
                    .max(self.cert.stores.levels.rows[e as usize].node.lpb),
            )
        } else {
            (c::ArrayNode::Nil, 0, 0)
        };
        let id = append(
            &mut self.cert.stores.level_arrays,
            c::LevelArray { node, len, lpb },
        );
        self.lanodes.insert(cell, id);
        id
    }
    fn expression_cell(&mut self, cell: Option<(u64, u64)>) -> u64 {
        if let Some(&id) = self.eanodes.get(&cell) {
            return id;
        }
        let (node, len, lbr, fvb) = if let Some((p, e)) = cell {
            let old = &self.cert.stores.expression_arrays.rows[p as usize].node;
            let v = &self.cert.stores.expressions.rows[e as usize].node;
            (
                c::ArrayNode::Snoc {
                    prefix: p,
                    entry: e,
                },
                old.len + 1,
                old.lbr.max(v.lbr),
                old.fvb.max(v.fvb),
            )
        } else {
            (c::ArrayNode::Nil, 0, 0, 0)
        };
        let id = append(
            &mut self.cert.stores.expression_arrays,
            c::ExpressionArray {
                node,
                len,
                lbr,
                fvb,
            },
        );
        self.eanodes.insert(cell, id);
        id
    }
    fn levels_array(&mut self, ls: &[L], scope: &[N]) -> R<u64> {
        let mut p = self.level_cell(None);
        for &l in ls {
            let id = self.level(l, scope)?;
            p = self.level_cell(Some((p, id)));
        }
        Ok(p)
    }
    fn expr(&mut self, e: E, scope: &[N]) -> R<u64> {
        let scope = if self.env.store.has_lparam(e) || self.env.store.has_fvar(e) {
            scope
        } else {
            &[]
        };
        let key = (e, scope.to_vec());
        if let Some(&id) = self.exprs.get(&key) {
            return Ok(id);
        }
        let identity = self.identity(Sort::Expr, e.into(), scope)?;
        if let Some(&id) = self.canonical_exprs.get(&identity) {
            self.exprs.insert(key, id);
            return Ok(id);
        }
        if !self.active.insert(key.clone()) {
            return error("cyclic expression/carried type");
        }
        let mut children = vec![];
        let mut level_bound = 0;
        let mut own_ax = None;
        let node = match self.env.store.node(e) {
            KExpr::BVar(i) => c::ExprNode::Bvar {
                index: u64::from(i),
            },
            KExpr::FVar(_) => {
                let f = self
                    .r
                    .free_variables()
                    .get(&e)
                    .ok_or_else(|| KernelError::operational("unmapped free variable".into()))?;
                let ty = self.expr(f.ty, scope)?;
                children.push(ty);
                c::ExprNode::Fvar { level: f.level, ty }
            }
            KExpr::Sort(l) => {
                let id = self.level(l, scope)?;
                level_bound = self.cert.stores.levels.rows[id as usize].node.lpb;
                c::ExprNode::Sort { level: id }
            }
            KExpr::Const(n, ll) => {
                let slot = self.slot(n)?;
                let ls = self.env.store.llist(ll).to_vec();
                let levels = self.levels_array(&ls, scope)?;
                level_bound = self.cert.stores.level_arrays.rows[levels as usize].node.lpb;
                own_ax = Some(self.axiom_set(self.b.get(n)?.axioms.clone())?);
                c::ExprNode::Const { slot, levels }
            }
            KExpr::App(a, b) | KExpr::Lam(a, b) | KExpr::Pi(a, b) => {
                let x = self.expr(a, scope)?;
                let y = self.expr(b, scope)?;
                children.extend([x, y]);
                match self.env.store.node(e) {
                    KExpr::App(..) => c::ExprNode::App {
                        function: x,
                        argument: y,
                    },
                    KExpr::Lam(..) => c::ExprNode::Lam { domain: x, body: y },
                    _ => c::ExprNode::Pi { domain: x, body: y },
                }
            }
            KExpr::Let(a, b, d) => {
                let ty = self.expr(a, scope)?;
                let value = self.expr(b, scope)?;
                let body = self.expr(d, scope)?;
                children.extend([ty, value, body]);
                c::ExprNode::Let { ty, value, body }
            }
            KExpr::Proj(n, index, value) => {
                let structure = self.slot(n)?;
                let target = self.expr(value, scope)?;
                children.push(target);
                c::ExprNode::Proj {
                    structure,
                    index: index.into(),
                    target,
                }
            }
            KExpr::NatLit(i) => c::ExprNode::Nat {
                digits: self.env.store.nat_digits(i),
            },
            KExpr::StrLit(i) => c::ExprNode::Str {
                value: self.env.store.strs[i as usize].clone(),
            },
        };
        let mut fvb = 0;
        let mut lpb = level_bound;
        let mut axes = vec![];
        for &child in &children {
            let n = &self.cert.stores.expressions.rows[child as usize].node;
            fvb = fvb.max(n.fvb);
            lpb = lpb.max(n.lpb);
            axes.push(n.ax);
        }
        if let c::ExprNode::Fvar { level, .. } = node {
            fvb = fvb.max(
                level
                    .checked_add(1)
                    .ok_or_else(|| KernelError::operational("fvb overflow".into()))?,
            );
        }
        if let Some(ax) = own_ax {
            axes.push(ax)
        }
        let ax = self.union(&axes)?;
        let id = append(
            &mut self.cert.stores.expressions,
            c::Expression {
                node,
                lbr: u64::from(self.env.store.lbr(e)),
                fvb,
                lpb,
                ax,
            },
        );
        self.active.remove(&key);
        self.canonical_exprs.insert(identity, id);
        self.exprs.insert(key, id);
        Ok(id)
    }
    fn level_hash(&mut self, l: L, scope: &[N]) -> R<h::Digest> {
        Ok(match self.env.store.levels.node(l) {
            KLevel::Zero => h::level_zero(),
            KLevel::Param(n) => h::level_param(
                scope
                    .iter()
                    .position(|x| *x == n)
                    .ok_or_else(|| KernelError::operational("unbound parameter".into()))?
                    as u64,
            )?,
            KLevel::Succ(a) => h::level_succ(&self.level_hash(a, scope)?),
            KLevel::Max(a, b) => {
                h::level_max(&self.level_hash(a, scope)?, &self.level_hash(b, scope)?)
            }
            KLevel::IMax(a, b) => {
                h::level_imax(&self.level_hash(a, scope)?, &self.level_hash(b, scope)?)
            }
        })
    }
    fn digest(&mut self, e: E, scope: &[N]) -> R<h::Digest> {
        let key = (e, scope.to_vec());
        if let Some(d) = self.digests.get(&key) {
            return Ok(*d);
        }
        let d = match self.env.store.node(e) {
            KExpr::BVar(i) => h::expr_bvar(u64::from(i))?,
            KExpr::FVar(_) => return error("cannot hash open free-variable expression"),
            KExpr::Sort(l) => h::expr_sort(&self.level_hash(l, scope)?),
            KExpr::Const(n, ll) => {
                let mut ds = vec![];
                for l in self.env.store.llist(ll).to_vec() {
                    ds.push(self.level_hash(l, scope)?)
                }
                let levels = h::level_list(&ds)?;
                if let Some(&i) = self.relative.get(&n) {
                    h::expr_self(i, &levels)?
                } else {
                    h::expr_const(&h::from_u32s(self.b.get(n)?.address), &levels)
                }
            }
            KExpr::App(a, b) => h::expr_app(&self.digest(a, scope)?, &self.digest(b, scope)?),
            KExpr::Lam(a, b) => h::expr_lam(&self.digest(a, scope)?, &self.digest(b, scope)?),
            KExpr::Pi(a, b) => h::expr_pi(&self.digest(a, scope)?, &self.digest(b, scope)?),
            KExpr::Let(a, b, d) => h::expr_let(
                &self.digest(a, scope)?,
                &self.digest(b, scope)?,
                &self.digest(d, scope)?,
            ),
            KExpr::Proj(n, i, e) => h::expr_proj(
                &h::from_u32s(self.b.get(n)?.address),
                u64::from(i),
                &self.digest(e, scope)?,
            )?,
            KExpr::NatLit(i) => h::expr_nat_digits(&self.env.store.nat_digits(i))?,
            KExpr::StrLit(i) => h::expr_str(&self.env.store.strs[i as usize])?,
        };
        self.digests.insert(key, d);
        Ok(d)
    }
    fn slot(&mut self, n: N) -> R<u64> {
        if let Some(&id) = self.slots.get(&n) {
            return Ok(id);
        }
        let frozen = self.b.get(n)?.clone();
        let c = frozen.interface;
        if self.env.get(n) != Some(&c) {
            return error(format!("frozen dependency missing/changed for {n}"));
        }
        let kind = match c.kind {
            ConstKind::Axiom => c::SlotKind::Axiom,
            ConstKind::Def { .. } => c::SlotKind::Definition,
            ConstKind::Thm { .. } => c::SlotKind::Theorem,
            ConstKind::Opaque { .. } => c::SlotKind::Opaque,
            ConstKind::Induct { .. } => c::SlotKind::Inductive,
            ConstKind::Ctor { .. } => c::SlotKind::Constructor,
            ConstKind::Rec { .. } => c::SlotKind::Recursor,
            ConstKind::Quot(k) => k.slot_kind(),
        };
        let admitted = self.r.admissions().get(&n).cloned();
        let bind_value = admitted.is_some() || self.unfolded.contains(&u64::from(n));
        let ax = self.axiom_set(frozen.axioms.clone())?;
        let mut name_components = Vec::new();
        if admitted.is_some() || kind == c::SlotKind::Constructor {
            let mut cursor = n;
            loop {
                use vlean_import::NameNode;
                let (parent, component) = match &self.env.names[cursor as usize] {
                    NameNode::Anon => break,
                    NameNode::Str(p, s) => (*p, c::NameComponent::Str(s.clone())),
                    NameNode::Num(p, s) => (*p, c::NameComponent::Num(s.clone())),
                };
                name_components.push(component);
                cursor = parent;
            }
            name_components.reverse();
            if admitted.is_some() && kind == c::SlotKind::Inductive && name_components.is_empty() {
                return error("anonymous inductive name");
            }
            if admitted.is_some()
                && kind == c::SlotKind::Inductive
                && c::name_has_macro_scopes(&name_components)
                && !matches!(self.env.store.node(c.ty), KExpr::Sort(_))
            {
                return error("macro-scoped inductive name");
            }
            if admitted.is_some()
                && matches!(name_components.first(), Some(c::NameComponent::Str(s)) if s == "_nested")
            {
                return error("admitted declaration uses the reserved _nested prefix");
            }
        }
        let id = append(
            &mut self.cert.slots,
            c::Slot {
                kind: kind.clone(),
                u: c.lparams.len() as u64,
                ty: 0,
                value: None,
                name: frozen.name,
                name_components,
                ax,
                role: admitted.as_ref().map_or(c::SlotRole::Imported, |a| {
                    if a.private {
                        c::SlotRole::Private { rank: a.rank }
                    } else {
                        c::SlotRole::Admitted { rank: a.rank }
                    }
                }),
            },
        );
        self.slots.insert(n, id);
        let ty = self.expr(c.ty, &c.lparams)?;
        let ty_hash = self.digest(c.ty, &c.lparams)?;
        let raw_value = match c.kind {
            ConstKind::Def { value, .. }
            | ConstKind::Thm { value }
            | ConstKind::Opaque { value } => Some(value),
            _ => None,
        };
        let value = if bind_value {
            raw_value.map(|e| self.expr(e, &c.lparams)).transpose()?
        } else {
            None
        };
        let value_hash = raw_value.map(|e| self.digest(e, &c.lparams)).transpose()?;
        let u = c.lparams.len() as u64;
        let mut fields = c::Fields::from([
            ("u".into(), Field::Integer(u)),
            ("type".into(), Field::Digest(h::to_u32s(&ty_hash))),
        ]);
        let mut recursor_rules = vec![];
        let name = h::from_u32s(frozen.name);
        let (info, address) = match &c.kind {
            ConstKind::Axiom => {
                let x = h::axiom(u, &name, &ty_hash)?;
                (x.info, Some(x.address))
            }
            ConstKind::Def { .. } => {
                let value = value_hash.unwrap();
                fields.insert("value".into(), Field::Digest(h::to_u32s(&value)));
                let x = h::definition(u, &name, &ty_hash, &value)?;
                (x.info, Some(x.address))
            }
            ConstKind::Thm { .. } => {
                let x = h::theorem(u, &name, &ty_hash)?;
                (x.info, Some(x.address))
            }
            ConstKind::Opaque { .. } => {
                let x = h::opaque(u, &name, &ty_hash, &value_hash.unwrap())?;
                (x.info, Some(x.address))
            }
            ConstKind::Induct {
                num_params,
                num_indices,
                ctors,
                is_rec,
                ..
            } => {
                for (k, v) in [
                    ("num_params", u64::from(*num_params)),
                    ("num_indices", u64::from(*num_indices)),
                    ("num_ctors", ctors.len() as u64),
                    ("is_rec", u64::from(*is_rec)),
                ] {
                    fields.insert(k.into(), Field::Integer(v));
                }
                (
                    h::inductive_info(
                        &name,
                        u,
                        u64::from(*num_params),
                        u64::from(*num_indices),
                        ctors.len() as u64,
                        *is_rec,
                        &ty_hash,
                    )?,
                    None,
                )
            }
            ConstKind::Ctor {
                num_params,
                num_fields,
                ..
            } => {
                fields.insert("num_params".into(), Field::Integer(u64::from(*num_params)));
                fields.insert("num_fields".into(), Field::Integer(u64::from(*num_fields)));
                (
                    h::constructor_info(
                        &name,
                        u,
                        u64::from(*num_params),
                        u64::from(*num_fields),
                        &ty_hash,
                    )?,
                    None,
                )
            }
            ConstKind::Rec {
                num_params,
                num_indices,
                num_motives,
                num_minors,
                k,
                rules,
                ..
            } => {
                let mut rs = vec![];
                for r in rules {
                    let rh = h::RecRule {
                        ctor: h::from_u32s(self.b.get(r.ctor)?.address),
                        nfields: u64::from(r.nfields),
                        rhs: self.digest(r.rhs, &c.lparams)?,
                    };
                    recursor_rules.push(h::to_u32s(&h::rec_rule(&rh)?));
                    rs.push(rh);
                }
                for (key, v) in [
                    ("num_params", u64::from(*num_params)),
                    ("num_indices", u64::from(*num_indices)),
                    ("num_motives", u64::from(*num_motives)),
                    ("num_minors", u64::from(*num_minors)),
                    ("k", u64::from(*k)),
                    ("num_rules", rules.len() as u64),
                ] {
                    fields.insert(key.into(), Field::Integer(v));
                }
                (
                    h::recursor_info(&h::RecursorInfo {
                        name,
                        u,
                        num_params: u64::from(*num_params),
                        num_indices: u64::from(*num_indices),
                        num_motives: u64::from(*num_motives),
                        num_minors: u64::from(*num_minors),
                        k: *k,
                        ty: ty_hash,
                        rules: rs,
                    })?,
                    None,
                )
            }
            ConstKind::Quot(k) => {
                let m = &h::quotient::package().members[k.slot_kind().quotient_index().unwrap()];
                let computed = h::quot_member(
                    &h::quot_package(&h::quotient::package().eq),
                    k.slot_kind().quotient_index().unwrap() as u64,
                    u,
                    &ty_hash,
                )?;
                if computed != m.hashes {
                    return error("quotient member type mismatch");
                }
                (computed.info, Some(computed.address))
            }
        };
        if frozen
            .info
            .is_some_and(|digest| h::to_u32s(&info) != digest)
            || address.is_some_and(|a| h::to_u32s(&a) != frozen.address)
        {
            return error(format!("boundary hash mismatch for {n}"));
        }
        if admitted.is_some() {
            if !matches!(
                kind,
                c::SlotKind::Inductive | c::SlotKind::Constructor | c::SlotKind::Recursor
            ) {
                let mut axes = vec![self.cert.stores.expressions.rows[ty as usize].node.ax];
                if let Some(v) = value {
                    axes.push(self.cert.stores.expressions.rows[v as usize].node.ax)
                }
                let expected = if kind == c::SlotKind::Axiom {
                    {
                        let mut addresses = self.cert.stores.axiom_sets
                            [self.cert.stores.expressions.rows[ty as usize].node.ax as usize]
                            .addresses
                            .clone()
                            .unwrap();
                        addresses.push(frozen.address);
                        self.axiom_set(addresses)?
                    }
                } else {
                    self.union(&axes)?
                };
                if self.cert.stores.axiom_sets[expected as usize].digest
                    != self.cert.stores.axiom_sets[ax as usize].digest
                {
                    return error(format!(
                        "admission axiom-set mismatch for {n}: expected {:?}, found {:?}",
                        self.cert.stores.axiom_sets[expected as usize].addresses,
                        self.cert.stores.axiom_sets[ax as usize].addresses
                    ));
                }
            }
        } else {
            let import = c::Import {
                slot: id,
                address: frozen.address,
                info: frozen.info.ok_or_else(|| {
                    KernelError::operational(
                        "temporary inductive member lacks a checked admission".into(),
                    )
                })?,
                axioms: self.cert.stores.axiom_sets[ax as usize].digest,
                info_fields: fields,
                recursor_rules,
                bind_type: true,
                bind_value,
            };
            c::schema::catalog()
                .validate_import_shape(&kind, &import)
                .map_err(|e| KernelError::operational(e.to_string()))?;
            self.cert.imports.push(import);
        }
        self.cert.slots.rows[id as usize].node.ty = ty;
        self.cert.slots.rows[id as usize].node.value = value;
        Ok(id)
    }
    fn array(&mut self, id: u64, scope: &[N], level: bool) -> R<u64> {
        let key = (id, scope.to_vec());
        if let Some(&x) = if level {
            self.la.get(&key)
        } else {
            self.ea.get(&key)
        } {
            return Ok(x);
        }
        let out = if level {
            let raw = *self
                .r
                .level_arrays()
                .get(id as usize)
                .ok_or_else(|| KernelError::operational("bad level-array handle".into()))?;
            let cell = if let Some((p, l)) = raw {
                let p = self.array(p, scope, true)?;
                let l = self.level(l, scope)?;
                Some((p, l))
            } else {
                None
            };
            self.level_cell(cell)
        } else {
            let raw =
                *self.r.expression_arrays().get(id as usize).ok_or_else(|| {
                    KernelError::operational("bad expression-array handle".into())
                })?;
            let cell = if let Some((p, e)) = raw {
                let p = self.array(p, scope, false)?;
                let e = self.expr(e, scope)?;
                Some((p, e))
            } else {
                None
            };
            self.expression_cell(cell)
        };
        if level {
            self.la.insert(key, out);
        } else {
            self.ea.insert(key, out);
        }
        Ok(out)
    }
    fn ctor_parent(&self, ind: N, ctor: N, ind_slot: u64, ctor_slot: u64) -> R<c::RuleInstance> {
        let parent = self.b.get(ind)?;
        let constructor = self.b.get(ctor)?;
        let ConstKind::Induct { all, .. } = &parent.interface.kind else {
            return error("constructor parent has a non-inductive interface");
        };
        let ConstKind::Ctor { induct, cidx, .. } = constructor.interface.kind else {
            return error("constructor parent requested for a non-constructor");
        };
        let Some(root) = parent
            .block
            .as_ref()
            .map(|b| b.address)
            .filter(|&d| constructor.block.as_ref().is_some_and(|b| b.address == d))
        else {
            return error("constructor does not belong to the parent's block");
        };
        let Some(i) = all.iter().position(|&n| n == ind) else {
            return error("inductive is missing from its block");
        };
        if induct != ind {
            return error("constructor belongs to a different parent");
        }
        let b = parent.block.as_ref().unwrap();
        let root = b.interfaces.map_or(root, |interfaces| {
            h::to_u32s(&h::inductive::bind_block(
                h::from_u32s(root),
                h::from_u32s(interfaces),
            ))
        });
        Ok(c::RuleInstance {
            rule: "ctor-parent".into(),
            fields: c::Fields::from([
                ("c".into(), Field::Integer(ind_slot)),
                ("k".into(), Field::Integer(ctor_slot)),
                ("i".into(), Field::Integer(i as u64)),
                ("j".into(), Field::Integer(cidx.into())),
                ("root".into(), Field::Digest(root)),
            ]),
            rank: None,
        })
    }

    fn finish(self, exports: &[N]) -> R<c::Certificate> {
        let events = self.r.rules().iter().cloned();
        self.finish_events(exports, events)
    }

    fn finish_events(
        mut self,
        exports: &[N],
        events: impl ExactSizeIterator<Item = RecordedRule>,
    ) -> R<c::Certificate> {
        self.cert.rules.reserve(events.len());
        self.r.validate_retained_arena(self.env)?;
        self.axiom_set(vec![])?;
        self.array(0, &[], false)?;
        self.array(0, &[], true)?;
        for &n in exports {
            let id = self.slot(n)?;
            self.cert.exports.push(id);
        }
        let mut parents = HashSet::new();
        for mut event in events {
            // Preserve the arena slot numbers for constructor openings before
            // replacing them with certificate slot numbers in place.
            let parent = parent_field(&event.instance.rule).map(|name| {
                (
                    name,
                    integer_field(&event.instance, name),
                    integer_field(&event.instance, "k"),
                )
            });
            let schema = c::schema::catalog().rule(&event.instance.rule).unwrap();
            for (name, ty) in &schema.fields {
                let scope = event.field_scope(name)?;
                if let Field::Integer(x) = event.instance.fields[name] {
                    let id = match ty {
                        FieldType::Expression => self.expr(x as E, scope)?,
                        FieldType::Level => self.level(x as L, scope)?,
                        FieldType::ExpressionArray => self.array(x, scope, false)?,
                        FieldType::LevelArray => self.array(x, scope, true)?,
                        FieldType::Slot => self.slot(x as N)?,
                        FieldType::AxiomSet => {
                            self.axiom_set(self.b.get(x as N)?.axioms.clone())?
                        }
                        _ => continue,
                    };
                    *event.instance.fields.get_mut(name).unwrap() = Field::Integer(id);
                }
            }
            let row = event.instance;
            c::schema::catalog()
                .validate_rule_shape(&row)
                .map_err(|e| KernelError::operational(e.to_string()))?;
            if let Some((parent, ind, ctor)) = parent {
                let c = integer_field(&row, parent);
                let k = integer_field(&row, "k");
                if parents.insert((c, k)) {
                    let opening = self.ctor_parent(ind as N, ctor as N, c, k)?;
                    self.cert.rules.push(opening);
                }
            }
            self.cert.rules.push(row);
        }
        // The slots a nested block's rows mention: its own members, admitted at its rank, and the
        // constants its certificate's views resolve.
        let nested_slots = self
            .nested
            .iter()
            .map(|n| {
                crate::nested_public::emit::constants(&n.x)
                    .into_iter()
                    .map(|name| Ok((name, self.slot(name as N)?)))
                    .collect::<R<HashMap<u64, u64>>>()
            })
            .collect::<R<Vec<_>>>()?;
        let mut interfaces = BTreeMap::new();
        for (&name, &id) in &self.slots {
            let member = &self.cert.slots.rows[id as usize].node;
            if let c::SlotRole::Admitted { rank } = member.role {
                if let Some(root) = self.b.get(name)?.block.as_ref().and_then(|b| b.interfaces) {
                    if interfaces
                        .insert(rank, root)
                        .is_some_and(|previous| previous != root)
                    {
                        return error("inductive members disagree on their interface commitment");
                    }
                }
            }
        }
        self.cert
            .rules
            .extend(interfaces.into_iter().map(|(admission, interfaces)| {
                c::RuleInstance {
                    rule: "inductive-interfaces".into(),
                    rank: None,
                    fields: [
                        ("admission".into(), Field::Integer(admission)),
                        ("interfaces".into(), Field::Digest(interfaces)),
                    ]
                    .into(),
                }
            }));
        let mut roots = vec![];
        for slot in &self.cert.slots.rows {
            roots.push(slot.node.ty);
            if let Some(v) = slot.node.value {
                roots.push(v)
            }
        }
        for rule in &self.cert.rules {
            if matches!(
                rule.rule.as_str(),
                "red-iota" | "red-iota-succ" | "red-iota-k" | "red-iota-eta" | "red-iota-string"
            ) {
                let Field::Integer(rhs) = rule.fields["rhs"] else {
                    unreachable!("checked rule shape");
                };
                roots.push(rhs);
            }
        }
        roots.sort_unstable();
        roots.dedup();
        let wanted: HashSet<_> = roots.iter().copied().collect();
        // Multiple kernel representatives can denote the same positional wire node.
        // Pick a deterministic one for opening each requested digest.
        let mut root_keys = HashMap::new();
        for (key, &id) in &self.exprs {
            if wanted.contains(&id) {
                let chosen = root_keys.entry(id).or_insert(key);
                *chosen = (*chosen).min(key);
            }
        }
        let openings: Vec<_> = roots
            .into_iter()
            .map(|id| (id, root_keys[&id].clone()))
            .collect();
        for (id, (e, scope)) in openings {
            let digest = h::to_u32s(&self.digest(e, &scope)?);
            self.cert.rules.push(c::RuleInstance {
                rule: "digest".into(),
                fields: c::Fields::from([
                    ("e".into(), Field::Integer(id)),
                    ("D".into(), Field::Digest(digest)),
                ]),
                rank: None,
            });
        }
        for (n, slots) in self.nested.iter().zip(nested_slots) {
            self.emit_nested(n, slots)?;
        }
        self.cert.imports.sort_by_key(|i| i.slot);
        Ok(self.cert)
    }

    /// The rows of the nested public rules for the certified block `n` (every family, from the
    /// certificate), interned into the certificate's stores; `slots` maps the constants they
    /// mention to their slots.
    fn emit_nested(&mut self, n: &NestedAdmission, slots: HashMap<u64, u64>) -> R<()> {
        use crate::nested_public::emit::{self, CertSink, SourceBlock};
        let mut blocks = HashMap::new();
        let mut addresses = HashMap::new();
        for (&name, &id) in &slots {
            let entry = self.b.get(name as N)?;
            if self.r.admissions().contains_key(&(name as N)) {
                addresses.insert(id, entry.address);
            }
            if let Some(b) = &entry.block {
                let interfaces = b.interfaces.ok_or_else(|| {
                    KernelError::operational("a nested block reads an uncommitted block".into())
                })?;
                blocks.insert(
                    name,
                    SourceBlock {
                        address: b.address,
                        interfaces,
                        specs: b.specs.to_vec(),
                        universes: b.universes,
                        params: b.params,
                    },
                );
            }
        }
        let families: Vec<&str> = emit::FAMILIES.iter().map(|f| f.name).collect();
        let mut sink = CertSink::new(&mut self.cert, slots)
            .with_blocks(blocks)
            .with_addresses(addresses);
        let assumed = emit::emit(&mut sink, &n.x, n.first, n.q, &families)
            .map_err(|e| KernelError::operational(format!("nested rows: {e}")))?;
        if !assumed.is_empty() {
            let mut buses: Vec<_> = assumed.iter().map(|(bus, _)| *bus).collect();
            buses.sort_unstable();
            buses.dedup();
            return error(format!(
                "nested rows: no emitted row derives the facts of {}",
                buses.join(", ")
            ));
        }
        Ok(())
    }
}

/// Check exactly the named declarations; all other addressed declarations are explicit imports.
/// No fallback silently converts a requested export to an import.
pub fn emit_selected(
    env: Env,
    decls: Vec<Declaration>,
    boundary: Boundary,
    names: &[String],
) -> R<c::Certificate> {
    emit_selected_with_iota_choice(env, decls, boundary, names, false)
}

/// Test support for regenerating the literal iota certificate-alternative fixtures.
/// The normal entry point never sets this option, even when the feature is enabled.
#[cfg(feature = "certificate-test-support")]
pub fn emit_selected_preferring_literal_iota_certificates(
    env: Env,
    decls: Vec<Declaration>,
    boundary: Boundary,
    names: &[String],
) -> R<c::Certificate> {
    emit_selected_with_iota_choice(env, decls, boundary, names, true)
}

fn emit_selected_with_iota_choice(
    mut env: Env,
    decls: Vec<Declaration>,
    boundary: Boundary,
    names: &[String],
    prefer_literal_certificates: bool,
) -> R<c::Certificate> {
    if names.is_empty() {
        return error("at least one export must be selected");
    }
    let requested: HashSet<_> = names.iter().cloned().collect();
    if requested.len() != names.len() {
        return error("duplicate requested export");
    }
    let mut found = HashSet::new();
    let mut batch = Batch::new(boundary);
    #[cfg(feature = "certificate-test-support")]
    {
        batch.recording.prefer_literal_iota_certificates = prefer_literal_certificates;
    }
    #[cfg(not(feature = "certificate-test-support"))]
    assert!(!prefer_literal_certificates);
    for d in decls {
        match d {
            Declaration::Simple(c) => {
                let name = env.name_string(c.name);
                if requested.contains(&name) {
                    batch
                        .admit(&mut env, c)
                        .map_err(|e| KernelError::operational(format!("{name}: {e}")))?;
                    found.insert(name);
                } else {
                    env.add(c);
                }
            }
            Declaration::Inductive { types, ctors, recs } => {
                let members = || types.iter().chain(&ctors).chain(&recs);
                let selected: Vec<_> = members()
                    .filter_map(|c| {
                        let name = env.name_string(c.name);
                        requested.contains(&name).then_some((name, c.name))
                    })
                    .collect();
                if selected.is_empty() {
                    for c in types.into_iter().chain(ctors).chain(recs) {
                        env.add(c);
                    }
                } else {
                    batch
                        .record_block(&mut env, &types, &ctors, &recs)
                        .map_err(|e| KernelError::operational(format!("{}: {e}", selected[0].0)))?;
                    for (name, id) in selected {
                        found.insert(name);
                        batch.exports.push(id);
                    }
                }
            }
        }
    }
    if found.len() != requested.len() {
        return error(format!(
            "unknown exports: {:?}",
            requested.difference(&found).collect::<Vec<_>>()
        ));
    }
    batch.materialize(&env)
}

/// Test support for the nested public emitter: a certificate that admits nothing and imports the
/// constants `names` (with the constants their types reach), and the slot of each name. The
/// definitions among `names` are imported with their values (`ConstValue`), which the source
/// view's definition and alias entries read.
#[cfg(feature = "certificate-test-support")]
pub fn import_only(
    env: &Env,
    boundary: &Boundary,
    names: &[N],
) -> R<(c::Certificate, HashMap<N, u64>)> {
    let r = Recording::for_certificate();
    let mut m = Materializer::new(env, &r, boundary);
    m.unfolded.extend(
        names
            .iter()
            .filter(|&&n| matches!(env.get(n).map(|c| &c.kind), Some(ConstKind::Def { .. })))
            .map(|&n| u64::from(n)),
    );
    for &n in names {
        m.slot(n)?;
    }
    let slots = m.slots.clone();
    Ok((m.finish(&[])?, slots))
}

/// The diagnostic of a declined nested inductive block: the Lean nested rule's certificate
/// (`crate::nested_public::produce`) does not exist for it; the premise or step follows.
pub const NESTED_DECLINED: &str =
    "nested inductive block declined: no certificate of the Lean nested rule";

fn record_inductive(
    r: &mut Recording,
    env: &mut Env,
    boundary: &mut Boundary,
    types: &[ConstInfo],
    ctors: &[ConstInfo],
    recs: &[ConstInfo],
) -> R<Option<NestedAdmission>> {
    let mut axioms = None;
    for c in types.iter().chain(ctors).chain(recs) {
        let frozen = boundary.get(c.name)?;
        if frozen.interface != *c {
            return error("inductive block differs from frozen interface");
        }
        let first = axioms.get_or_insert(&frozen.axioms);
        if *first != &frozen.axioms {
            return error("inductive members have different frozen axiom sets");
        }
    }
    let opts = Options {
        unfold_theorems: false,
    };
    if types
        .iter()
        .any(|ty| matches!(ty.kind, ConstKind::Induct { num_nested, .. } if num_nested > 0))
    {
        // The Lean nested rule's certificate; its rows are emitted at materialization.
        r.validate_retained_arena(env)?;
        let x = crate::nested_public::produce(env, types, ctors, recs)
            .map_err(|e| KernelError::not_applicable(format!("{NESTED_DECLINED}: {e}")))?;
        crate::inductive::add_inductive(env, opts, types.to_vec(), ctors.to_vec(), recs.to_vec())?;
        let members: Vec<_> = types
            .iter()
            .map(|c| (c, c::SlotKind::Inductive))
            .chain(ctors.iter().map(|c| (c, c::SlotKind::Constructor)))
            .chain(recs.iter().map(|c| (c, c::SlotKind::Recursor)))
            .collect();
        let (first, q) = r.admit_nested_members(env, &members)?;
        return Ok(Some(NestedAdmission { x, first, q }));
    }
    if let ([ind], [rec]) = (types, recs) {
        let direct = axioms.is_some_and(Vec::is_empty)
            && matches!(
                ind.kind,
                ConstKind::Induct {
                    num_params: 0,
                    num_indices: 0,
                    num_nested: 0,
                    ..
                }
            )
            && matches!(env.store.node(ind.ty), KExpr::Sort(_));
        if direct {
            if ctors.is_empty() {
                return r
                    .admit_empty_inductive(env, ind.clone(), rec.clone(), opts)
                    .map(|()| None);
            }
            match r.admit_direct_inductive(env, ind, ctors, rec, opts) {
                Err(error) if error.is_not_applicable() => (),
                result => return result.map(|()| None),
            }
        }
    }
    r.admit_inductive_family(env, types, ctors, recs, opts, false)
        .map(|()| None)
}

// Check the syntax needed by the scan's target predicate independently of recording.
fn base_nodes(env: &Env, roots: &[E], constants: &mut HashSet<N>) -> bool {
    let mut pending = roots.to_vec();
    let mut seen = HashSet::new();
    while let Some(e) = pending.pop() {
        if !seen.insert(e) {
            continue;
        }
        match env.store.node(e) {
            KExpr::Const(c, _) => {
                constants.insert(c);
            }
            KExpr::App(a, b) | KExpr::Pi(a, b) | KExpr::Lam(a, b) => pending.extend([a, b]),
            KExpr::Let(a, v, b) => pending.extend([a, v, b]),
            KExpr::Proj(structure, _, target) => {
                constants.insert(structure);
                pending.push(target);
            }
            KExpr::NatLit(_) => {
                if let Some(nat) = env.prims.nat {
                    constants.insert(nat);
                }
            }
            KExpr::StrLit(_) => {
                if let Some(string) = env.prims.string {
                    constants.insert(string);
                }
            }
            _ => (),
        }
    }
    true
}

#[derive(Debug, serde::Serialize)]
pub struct TargetEvidence {
    pub candidate: bool,
    pub target: bool,
    pub failed_clause: Option<String>,
    pub failed_subject: Option<String>,
    pub unfolded_constants: Vec<String>,
}
fn target_evidence(env: &mut Env, c: &ConstInfo) -> TargetEvidence {
    let mut tc = crate::tc::TypeChecker::new(
        env,
        Options {
            unfold_theorems: false,
        },
    );
    let accepted = tc.check_simple(c).is_ok();
    let candidate = accepted
        && tc.stats.unsupported_steps().is_empty()
        && !matches!(c.kind, ConstKind::Quot(_));
    let unfolded: Vec<_> = tc.stats.unfolded_constants.iter().copied().collect();
    let env = &*tc.env;
    let mut evidence = TargetEvidence {
        candidate,
        target: false,
        failed_clause: None,
        failed_subject: None,
        unfolded_constants: unfolded.iter().map(|&n| env.name_string(n)).collect(),
    };
    if !candidate {
        evidence.failed_clause = Some("a_kernel_fragment".into());
        return evidence;
    }
    let mut imports = HashSet::new();
    let mut roots = vec![c.ty];
    roots.extend(c.value());
    if !base_nodes(env, &roots, &mut imports) {
        evidence.failed_subject = Some(env.name_string(c.name));
        evidence.failed_clause = Some("b_own_nodes".into());
        return evidence;
    }
    for n in unfolded {
        if let Some(v) = env.get(n).and_then(|c| c.value()) {
            if !base_nodes(env, &[v], &mut imports) {
                evidence.failed_subject = Some(env.name_string(n));
                evidence.failed_clause = Some("c_unfolded_body".into());
                return evidence;
            }
        }
    }
    let mut checked = HashSet::new();
    while let Some(&n) = imports.iter().filter(|n| !checked.contains(*n)).min() {
        checked.insert(n);
        let Some(info) = env.get(n) else {
            evidence.failed_clause = Some("d_missing_import".into());
            return evidence;
        };
        if matches!(info.kind, ConstKind::Quot(_)) || !base_nodes(env, &[info.ty], &mut imports) {
            evidence.failed_subject = Some(env.name_string(n));
            evidence.failed_clause = Some("d_import_interface".into());
            return evidence;
        }
    }
    evidence.target = true;
    evidence
}

#[derive(Debug, serde::Serialize)]
pub struct ScanEntry {
    pub index: usize,
    pub name: String,
    pub file: Option<String>,
    pub error: Option<String>,
    pub imports: usize,
    pub rules: usize,
    pub target_evidence: Option<TargetEvidence>,
    pub classification: String,
    pub reason: Option<String>,
    pub row_budget: Option<usize>,
}
/// Stream an independent conditional certificate for each supported declaration
/// or inductive member. Checking an inductive member admits its complete block
/// within that certificate.
pub fn emit_supported_each(
    env: Env,
    decls: Vec<Declaration>,
    boundary: Boundary,
    output: impl FnMut(usize, &c::Certificate) -> R<String>,
) -> R<Vec<ScanEntry>> {
    emit_supported_limited(env, decls, boundary, None, None, output)
}
pub fn emit_supported_limited(
    env: Env,
    decls: Vec<Declaration>,
    boundary: Boundary,
    max_rows: Option<usize>,
    shard: Option<(usize, usize)>,
    output: impl FnMut(usize, &c::Certificate) -> R<String>,
) -> R<Vec<ScanEntry>> {
    emit_supported_filtered(env, decls, boundary, max_rows, (shard, None), output)
}
pub fn emit_supported_filtered(
    mut env: Env,
    decls: Vec<Declaration>,
    mut boundary: Boundary,
    max_rows: Option<usize>,
    (shard, selected): (Option<(usize, usize)>, Option<&HashSet<usize>>),
    mut output: impl FnMut(usize, &c::Certificate) -> R<String>,
) -> R<Vec<ScanEntry>> {
    if max_rows == Some(0) || shard.is_some_and(|(i, n)| n == 0 || i >= n) {
        return error("invalid scan resource limit or shard");
    }
    let mut index = 0;
    let mut report = vec![];
    for d in decls {
        match d {
            Declaration::Simple(c) => {
                let i = index;
                index += 1;
                if shard.is_some_and(|(part, total)| i % total != part)
                    || selected.is_some_and(|s| !s.contains(&i))
                {
                    env.add(c);
                    continue;
                }
                let name = env.name_string(c.name);
                let cp = env.store.checkpoint();
                let evidence = target_evidence(&mut env, &c);
                let mut r = Recording::for_certificate();
                r.set_row_limit(max_rows);
                let result = (|| -> R<c::Certificate> {
                    if boundary.get(c.name)?.interface != c {
                        return error("declaration changed from manifest");
                    }
                    r.admit_declaration(
                        &mut env,
                        c.clone(),
                        u64::from(c.name),
                        Options {
                            unfold_theorems: false,
                        },
                    )?;
                    Materializer::new(&env, &r, &boundary).finish(&[c.name])
                })();
                let mut entry = match result {
                    Ok(cert) => {
                        let file = output(i, &cert)?;
                        ScanEntry {
                            index: i,
                            name,
                            file: Some(file),
                            error: None,
                            imports: cert.imports.len(),
                            rules: cert.rules.len(),
                            target_evidence: None,
                            classification: "certificate_emitted".into(),
                            reason: None,
                            row_budget: max_rows,
                        }
                    }
                    Err(e) => {
                        let (classification, reason) = recording_failure(&r, &e);
                        ScanEntry {
                            index: i,
                            name,
                            file: None,
                            classification: classification.into(),
                            reason: Some(reason),
                            error: Some(e.0),
                            imports: 0,
                            rules: 0,
                            target_evidence: None,
                            row_budget: max_rows,
                        }
                    }
                };
                if !evidence.target && entry.file.is_none() && !r.row_limit_hit() {
                    entry.classification = "outside_target_by_predicate".into();
                    entry.reason = evidence.failed_clause.clone();
                }
                entry.target_evidence = Some(evidence);
                // The certificate owns only wire ids. Recorder and kernel scratch may now be discarded.
                env.store.rollback(cp);
                env.add(c);
                report.push(entry);
            }
            Declaration::Inductive { types, ctors, recs } => {
                let members = || types.iter().chain(&ctors).chain(&recs);
                let exports: Vec<_> = members()
                    .enumerate()
                    .map(|(offset, c)| (index + offset, c))
                    .filter(|(i, _)| {
                        shard.is_none_or(|(part, total)| i % total == part)
                            && selected.is_none_or(|s| s.contains(i))
                    })
                    .collect();
                index += members().count();
                if !exports.is_empty() {
                    let cp = env.store.checkpoint();
                    let names = env.names.len();
                    let mut r = Recording::for_certificate();
                    r.set_row_limit(max_rows);
                    let admitted =
                        record_inductive(&mut r, &mut env, &mut boundary, &types, &ctors, &recs);
                    for (i, member) in exports {
                        let name = env.name_string(member.name);
                        let certificate = match &admitted {
                            Ok(nested) => Materializer::new(&env, &r, &boundary)
                                .with_nested(nested.as_slice())
                                .finish(&[member.name]),
                            Err(e) => Err(e.clone()),
                        };
                        let entry = match certificate {
                            Ok(cert) => ScanEntry {
                                index: i,
                                name,
                                file: Some(output(i, &cert)?),
                                error: None,
                                imports: cert.imports.len(),
                                rules: cert.rules.len(),
                                target_evidence: None,
                                classification: "certificate_emitted".into(),
                                reason: None,
                                row_budget: max_rows,
                            },
                            Err(e) => {
                                let (classification, reason) = if !r.row_limit_hit()
                                    && e.is_not_applicable()
                                {
                                    ("outside_target_by_predicate", "inductive_admission".into())
                                } else {
                                    recording_failure(&r, &e)
                                };
                                ScanEntry {
                                    index: i,
                                    name,
                                    file: None,
                                    error: Some(e.0),
                                    imports: 0,
                                    rules: 0,
                                    target_evidence: None,
                                    classification: classification.into(),
                                    reason: Some(reason),
                                    row_budget: max_rows,
                                }
                            }
                        };
                        report.push(entry);
                    }
                    if env.names.len() != names {
                        env.consts.retain(|&name, _| (name as usize) < names);
                        boundary.entries.retain(|&name, _| (name as usize) < names);
                        env.names.truncate(names);
                    }
                    env.store.rollback(cp);
                }
                for c in types.into_iter().chain(ctors).chain(recs) {
                    env.add(c);
                }
            }
        }
    }
    Ok(report)
}

pub(crate) fn recording_failure(
    recording: &Recording,
    error: &KernelError,
) -> (&'static str, String) {
    let class = if recording.row_limit_hit() {
        "resource_limit"
    } else {
        "recorder_defect"
    };
    (class, error.0.clone())
}

/// Attempt a fresh conditional batch, publishing every member of a selected block.
pub fn emit_unit(
    env: &mut Env,
    boundary: &mut Boundary,
    d: &Declaration,
    max_rows: usize,
) -> Result<c::Certificate, (KernelError, bool)> {
    emit_batch(env, boundary, std::iter::once(d), Some(max_rows), None)
}

/// Materialize the selected units in admission order. The caller supplies the
/// external environment and owns the public constants. Private shadow members
/// and scratch arena handles live until the last unit has been materialized.
pub fn emit_batch<'a>(
    env: &mut Env,
    boundary: &mut Boundary,
    units: impl IntoIterator<Item = &'a Declaration>,
    max_rows: Option<usize>,
    progress: Option<&std::sync::atomic::AtomicUsize>,
) -> Result<c::Certificate, (KernelError, bool)> {
    emit_batch_with_usage(env, boundary, units, max_rows, progress)
        .map_err(|failure| (failure.error, failure.row_limit_hit))
}

#[derive(Debug)]
pub struct BatchEmissionFailure {
    pub error: KernelError,
    pub row_limit_hit: bool,
    /// The per-admission limit was tighter than the batch limit.
    pub unit_limit_hit: bool,
    /// Admission position and peak live rows above its starting row count.
    /// Available when the failing admission itself reached the row limit.
    pub unit_usage: Option<(usize, usize)>,
}

/// Emit a batch and attribute a capped admission failure to its unit.
pub fn emit_batch_with_usage<'a>(
    env: &mut Env,
    boundary: &mut Boundary,
    units: impl IntoIterator<Item = &'a Declaration>,
    max_rows: Option<usize>,
    progress: Option<&std::sync::atomic::AtomicUsize>,
) -> Result<c::Certificate, BatchEmissionFailure> {
    emit_batch_with_unit_limit(env, boundary, units, max_rows, None, progress)
}

/// Bound the additional live rows retained during any one admission.
/// The batch limit still applies, including when both limits coincide.
pub fn emit_batch_with_unit_limit<'a>(
    env: &mut Env,
    boundary: &mut Boundary,
    units: impl IntoIterator<Item = &'a Declaration>,
    max_rows: Option<usize>,
    unit_rows: Option<usize>,
    progress: Option<&std::sync::atomic::AtomicUsize>,
) -> Result<c::Certificate, BatchEmissionFailure> {
    let _progress = crate::emission::observe_live_rows(progress);
    let cp = env.store.checkpoint();
    let names = env.names.len();
    let mut batch = Batch::new(std::mem::take(boundary));
    let mut row_limit_hit = false;
    let mut unit_limit_hit = false;
    let mut unit_usage = None;
    let result = (|| {
        for (position, d) in units.into_iter().enumerate() {
            let start = batch.recording.rules().len();
            let unit_limit = unit_rows
                .map(|rows| start.saturating_add(rows))
                .filter(|&limit| max_rows.is_none_or(|max| limit < max));
            let limit = unit_limit.or(max_rows);
            batch.recording.set_row_limit(limit);
            let result = batch.admit_unit(env, d);
            if batch.recording.row_limit_hit() {
                row_limit_hit = true;
                unit_limit_hit = unit_limit.is_some();
                if result.is_err() || unit_limit_hit {
                    // A rejected push observes exactly the cap. A later rollback
                    // can shrink the live rule buffer before admission returns.
                    let peak = limit.expect("row limit was hit");
                    unit_usage = Some((position, peak - start));
                }
                if unit_limit_hit {
                    result?;
                    return error("admission live row limit exceeded");
                }
            }
            result?;
        }
        #[cfg(feature = "recorder-metrics")]
        let start = std::time::Instant::now();
        // The recorder is done. Transfer its fields directly into the certificate.
        let events = batch.recording.take_events_for_materialization();
        let result = Materializer::from_events(env, &batch.recording, &batch.boundary, &events)
            .with_nested(&batch.nested)
            .finish_events(&batch.exports, events.into_iter());
        #[cfg(feature = "recorder-metrics")]
        crate::emission::metrics::update(|m| m.materialize_ns += start.elapsed().as_nanos() as u64);
        result
    })();
    *boundary = batch.boundary;
    for name in names..env.names.len() {
        env.consts.remove(&(name as N));
        boundary.entries.remove(&(name as N));
    }
    env.names.truncate(names);
    env.store.rollback(cp);
    result.map_err(|error| BatchEmissionFailure {
        error,
        row_limit_hit,
        unit_limit_hit,
        unit_usage,
    })
}

#[cfg(test)]
mod recording_failure_tests {
    use super::*;
    #[test]
    fn diagnostic_text_does_not_imply_resource_limit() {
        let r = Recording::new();
        let error =
            KernelError::operational("unrelated failure containing row limit exceeded".into());
        let (class, reason) = recording_failure(&r, &error);
        assert_eq!(class, "recorder_defect");
        assert_eq!(reason, error.0);
    }
}

#[cfg(test)]
mod validation_cache_tests {
    use super::*;
    use std::io::Cursor;

    fn witness(input: &str, names: &[&str], cached: bool) -> c::Certificate {
        let (mut env, declarations, mut source) =
            crate::env::load_with_import(Cursor::new(input)).unwrap();
        let boundary = Boundary::from_export(&env, &declarations, &mut source).unwrap();
        let mut batch = Batch::new(boundary);
        batch.recording.cache_validation = cached;
        for declaration in declarations {
            let name = match &declaration {
                Declaration::Simple(c) => c.name,
                Declaration::Inductive { types, .. } => types[0].name,
            };
            if names.contains(&env.name_string(name).as_str()) {
                batch.admit_unit(&mut env, &declaration).unwrap();
                continue;
            }
            match declaration {
                Declaration::Simple(c) => env.add(c),
                Declaration::Inductive { types, ctors, recs } => {
                    for c in types.into_iter().chain(ctors).chain(recs) {
                        env.add(c);
                    }
                }
            }
        }
        let cert = batch.materialize(&env).unwrap();
        assert_eq!(cert.exports.len(), names.len());
        vlean_refcheck::check(&cert).unwrap();
        cert
    }

    #[test]
    fn validation_cache_preserves_witness_bytes() {
        for (input, names) in [
            (
                include_str!("../../../tests/lean/InductiveAdmission.ndjson"),
                &["Nat", "Nat.zero", "Nat.succ", "Nat.rec"][..],
            ),
            (
                include_str!("../../../tests/lean/PhaseA.ndjson"),
                &["polyId", "deltaId", "letId", "throughDelta", "throughLet"][..],
            ),
            (
                include_str!("../../../tests/lean/InitSelected.ndjson"),
                &[
                    "id",
                    "Function.comp",
                    "Function.const",
                    "Eq.symm",
                    "Eq.trans",
                ],
            ),
            (
                include_str!("../tests/inputs/conversions.ndjson"),
                &["lambdaConversion", "etaConversion", "quotientConversion"],
            ),
        ] {
            let uncached = witness(input, names, false);
            let cached = witness(input, names, true);
            for format in [c::Format::Bincode, c::Format::Json] {
                let mut expected = Vec::new();
                uncached.write(&mut expected, format).unwrap();
                let mut actual = Vec::new();
                cached.write(&mut actual, format).unwrap();
                assert!(
                    expected == actual,
                    "different {format:?} bytes for {names:?}"
                );
            }
        }
    }
}

// Only the explicitly invoked certificate test entry point can fabricate absence rows.
#[cfg(feature = "certificate-test-support")]
thread_local! {
    static FORGE_SEPARATION: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

#[cfg(feature = "certificate-test-support")]
pub(crate) fn test_support_forge_separation() -> bool {
    FORGE_SEPARATION.with(std::cell::Cell::get)
}

/// Attempt an invalid declaration's certificate, retaining false local-absence rows
/// so the production circuit, rather than the recorder, decides the premise.
#[cfg(feature = "certificate-test-support")]
pub fn with_forged_separation_for_test<T>(f: impl FnOnce() -> T) -> T {
    struct Reset(bool);
    impl Drop for Reset {
        fn drop(&mut self) {
            FORGE_SEPARATION.with(|s| s.set(self.0));
        }
    }
    let _reset = Reset(FORGE_SEPARATION.with(|s| s.replace(true)));
    f()
}
