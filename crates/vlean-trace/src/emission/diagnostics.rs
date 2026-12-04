//! Set `VLEAN_PREMISE_STATS=1` to print a JSON report for each materialized certificate.
//! Use [`collect`] to aggregate multiple admissions. Each probe starts with the providers
//! available just before its row, then rolls back both witness and arena allocations.
//! Iota's regular variant changes only its three sets of optional expression comparisons.
use super::*;
use crate::env::{ConstInfo, ConstKind};
use serde::Serialize;
use std::cell::{Cell, RefCell};
use std::collections::BTreeMap;

thread_local! {
    static ENABLED: Cell<bool> = Cell::new(std::env::var_os("VLEAN_PREMISE_STATS").is_some());
    static DECLARATION: Cell<Option<N>> = const { Cell::new(None) };
    static TOTAL: RefCell<Option<Report>> = const { RefCell::new(None) };
}

pub(crate) fn declaration(name: Option<N>) -> impl Drop {
    struct Restore(Option<N>);
    impl Drop for Restore {
        fn drop(&mut self) {
            DECLARATION.set(self.0);
        }
    }
    Restore(DECLARATION.replace(name))
}

/// Collect one report for all certificates materialized on the calling thread.
pub fn collect<T>(enabled: bool, f: impl FnOnce() -> T) -> (T, Report) {
    struct Restore(bool, Option<Report>);
    impl Drop for Restore {
        fn drop(&mut self) {
            ENABLED.set(self.0);
            TOTAL.replace(self.1.take());
        }
    }
    let _restore = Restore(
        ENABLED.replace(enabled),
        TOTAL.replace(Some(Report::default())),
    );
    let value = f();
    (value, TOTAL.take().unwrap())
}

#[derive(Default, Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Work {
    pub infer: usize,
    pub check: usize,
    pub defeq: usize,
    /// Every actual append, including speculative branches.
    pub rows: usize,
    /// Rows still in the transaction when this probe returns.
    pub retained_rows: usize,
}

#[derive(Default, Debug, Clone, PartialEq, Eq)]
pub(crate) struct Diagnostics {
    pub(super) work: Option<Work>,
    pub(super) samples: Vec<Sample>,
    enabled: bool,
}
impl Diagnostics {
    pub(super) fn new() -> Self {
        Self {
            enabled: ENABLED.get(),
            ..Default::default()
        }
    }
    pub(crate) fn publish(&self, rows: usize) {
        if !self.enabled {
            return;
        }
        TOTAL.with_borrow_mut(|aggregate| {
            let mut local = Report::default();
            let report = aggregate.as_mut().unwrap_or(&mut local);
            report.emitted += rows;
            for sample in &self.samples {
                report.add(sample);
            }
            if aggregate.is_none() {
                eprintln!("{}", serde_json::to_string(&local).unwrap());
            }
        })
    }
}
#[derive(Default, Serialize)]
pub struct Report {
    pub emitted: usize,
    pub rules: BTreeMap<String, Counts>,
}
#[derive(Default, Serialize)]
pub struct Counts {
    pub firings: usize,
    pub established: usize,
    pub work: Work,
    pub failures: BTreeMap<String, usize>,
    pub examples: Vec<String>,
    pub routes: BTreeMap<String, usize>,
    pub equal_domains: usize,
    pub different_types: usize,
    pub differing_indices: usize,
}
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub(super) struct Sample {
    key: String,
    work: Work,
    route: String,
    stage: &'static str,
    error: Option<String>,
    equal_domains: bool,
    different_types: bool,
    differing_indices: usize,
    operational: bool,
}
impl Report {
    fn add(&mut self, s: &Sample) {
        let c = self.rules.entry(s.key.clone()).or_default();
        c.firings += 1;
        if let Some(error) = &s.error {
            let kind = if s.operational {
                format!("{} (operational)", s.stage)
            } else {
                s.stage.into()
            };
            *c.failures.entry(kind).or_default() += 1;
            if c.examples.len() < 20 {
                c.examples.push(error.clone());
            }
        } else {
            c.established += 1;
        }
        if !s.route.is_empty() {
            *c.routes.entry(s.route.clone()).or_default() += 1;
        }
        c.equal_domains += s.equal_domains as usize;
        c.different_types += s.different_types as usize;
        c.work.infer += s.work.infer;
        c.work.check += s.work.check;
        c.work.defeq += s.work.defeq;
        c.work.rows += s.work.rows;
        c.work.retained_rows += s.work.retained_rows;
        c.differing_indices += s.differing_indices;
    }
}

struct Row<'a>(&'a [(&'a str, u64)]);
impl Row<'_> {
    fn get(&self, key: &str) -> u64 {
        self.0.iter().find(|f| f.0 == key).unwrap().1
    }
    fn slot(&self, key: &str) -> N {
        self.get(key) as N
    }
    fn expr(&self, key: &str) -> E {
        self.get(key) as E
    }
}
fn require(ok: bool, what: &str) -> R<()> {
    if ok {
        Ok(())
    } else {
        Err(KernelError::not_applicable(what.to_owned()))
    }
}
fn info(tc: &TypeChecker<'_>, n: N) -> R<ConstInfo> {
    tc.env
        .get(n)
        .cloned()
        .ok_or_else(|| KernelError::not_applicable("missing constant"))
}
fn pi(tc: &TypeChecker<'_>, e: E) -> R<(E, E)> {
    match tc.env.store.node(e) {
        ExprNode::Pi(a, b) => Ok((a, b)),
        _ => Recording::unsupported("expected exposed Pi"),
    }
}
fn levels(tc: &TypeChecker<'_>, head: E) -> R<(N, Vec<L>)> {
    match tc.env.store.node(head) {
        ExprNode::Const(c, us) => Ok((c, tc.env.store.llist(us).to_vec())),
        _ => Recording::unsupported("expected constant head"),
    }
}

impl Recording {
    pub(super) fn probe_and_push(
        &mut self,
        tc: &mut TypeChecker<'_>,
        name: &str,
        fields: &[(&str, u64)],
        ps: &[(usize, u64)],
        source: Option<&[N]>,
    ) -> R<u64> {
        let measured = self.diagnostics.enabled
            && self.diagnostics.work.is_none()
            && matches!(
                name,
                "defeq-lam"
                    | "defeq-eta"
                    | "defeq-unit"
                    | "defeq-struct"
                    | "eta-major"
                    | "red-iota"
                    | "red-iota-k"
                    | "red-iota-succ"
                    | "red-iota-eta"
                    | "red-iota-string"
                    | "infer-proj"
                    | "check-proj"
                    | "red-proj"
                    | "red-proj-string"
                    | "red-quot-lift"
            );
        let row_count = |r: &Recording| r.counts.as_ref().map_or(r.rules.len(), |c| c.len());
        let before = row_count(self);
        let mark = self.diagnostics.samples.len();
        if measured {
            let iota = name.starts_with("red-iota") && name != "red-iota-k";
            for &eager in if iota {
                &[true, false][..]
            } else {
                &[false][..]
            } {
                let key = if iota {
                    format!("{name}/{}", if eager { "eager" } else { "regular" })
                } else {
                    name.to_string()
                };
                let mut sample = Sample {
                    key,
                    stage: "metadata",
                    ..Default::default()
                };
                let row = Row(fields);
                let peak = self.counts.as_ref().map(|c| c.peak_live_rows);
                let cp = self.checkpoint();
                let arena = tc.env.store.checkpoint();
                let limit = self.row_limit.take();
                let _live = observe_live_rows(None);
                self.diagnostics.work = Some(Work::default());
                let result = tc.oracle(|tc| {
                    tc.set_eager(false);
                    self.probe(tc, name, &row, eager, &mut sample)
                });
                sample.work = self.diagnostics.work.take().unwrap();
                sample.work.retained_rows = row_count(self) - before;
                if let Err(error) = result {
                    sample.operational = !error.is_not_applicable();
                    let decl = DECLARATION
                        .get()
                        .map(|n| tc.env.name_string(n))
                        .unwrap_or_default();
                    let subject = fields.iter().find(|f| matches!(f.0, "e" | "a")).unwrap().1 as E;
                    sample.error = Some(format!(
                        "{} {} {}: {}",
                        decl,
                        sample.stage,
                        head_text(tc, subject),
                        error.0
                    ));
                }
                self.row_limit = limit;
                self.rollback(cp);
                if let (Some(c), Some(peak)) = (&mut self.counts, peak) {
                    c.peak_live_rows = peak;
                }
                tc.env.store.discard_scratch(arena);
                self.diagnostics.samples.push(sample);
            }
        }
        let rank = self.push_in_scope(name, fields, ps, true, 0, (Some(tc), source));
        if measured && before == row_count(self) {
            self.diagnostics.samples.truncate(mark);
        }
        rank
    }
    fn array_items(&self, mut id: u64) -> Vec<E> {
        let mut xs = vec![];
        while let Some((p, x)) = self.expression_arrays[id as usize] {
            xs.push(x);
            id = p;
        }
        xs.reverse();
        xs
    }
    fn compare(&mut self, tc: &mut TypeChecker<'_>, a: E, b: E, eager: bool) -> R<()> {
        if a != b {
            let rank = if eager {
                self.strict_defeq(tc, a, b)
            } else {
                self.defeq(tc, a, b)
            };
            rank.map_err(|mut err| {
                err.0 = format!("{} ~ {}: {}", head_text(tc, a), head_text(tc, b), err.0);
                err
            })?;
        }
        Ok(())
    }
    fn pairs(&mut self, tc: &mut TypeChecker<'_>, xs: &[E], ys: &[E], eager: bool) -> R<()> {
        require(xs.len() == ys.len(), "comparison arity")?;
        for (&x, &y) in xs.iter().zip(ys) {
            self.compare(tc, x, y, eager)?;
        }
        Ok(())
    }
    fn checked(&mut self, tc: &mut TypeChecker<'_>, e: E) -> R<E> {
        Ok(self.infer(tc, e, false)?.0)
    }
    fn zero_sort(&mut self, tc: &mut TypeChecker<'_>, e: E) -> R<()> {
        let (ty, _) = self.infer(tc, e, true)?;
        let sort = if matches!(tc.env.store.node(ty), ExprNode::Sort(_)) {
            ty
        } else {
            self.reduce(tc, ty, true)?.0
        };
        require(
            matches!(tc.env.store.node(sort),ExprNode::Sort(l) if tc.normalizes_to_zero(l)),
            "expected sort with zero flag set",
        )
    }
    fn probe(
        &mut self,
        tc: &mut TypeChecker<'_>,
        name: &str,
        w: &Row<'_>,
        eager: bool,
        s: &mut Sample,
    ) -> R<()> {
        match name {
            "defeq-lam" => self.lambda(tc, w, s),
            "defeq-eta" => self.eta_body(tc, w, s),
            "defeq-struct" => self.structure_type(tc, w, s),
            "defeq-unit" => self.unit_type(tc, w, s),
            "eta-major" => self.eta_arity(tc, w),
            "red-proj" | "red-proj-string" => self.projection_reduction(tc, w, s),
            "infer-proj" | "check-proj" => self.projection_fields(tc, w, s),
            "red-quot-lift" => self.quotient_representative(tc, w, s),
            _ => self.iota_premises(tc, w, name, eager, s),
        }
    }
    fn unit_type(&mut self, tc: &mut TypeChecker<'_>, w: &Row<'_>, s: &mut Sample) -> R<()> {
        s.route = "guard off".into();
        if matches!(tc.env.store.node(w.expr("b")), ExprNode::Lam(..))
            && matches!(tc.env.store.node(w.expr("B")), ExprNode::Pi(..))
        {
            s.route = "guard on".into();
            s.stage = "Check(b,B)";
            require(
                self.checked(tc, w.expr("b"))? == w.expr("B"),
                "check inferred a different type",
            )?;
        }
        Ok(())
    }
    fn eta_arity(&self, tc: &TypeChecker<'_>, w: &Row<'_>) -> R<()> {
        let (c, us) = levels(tc, w.expr("family_head"))?;
        require(
            us.len() == info(tc, c)?.lparams.len(),
            "family universe arity",
        )
    }
    fn quotient_representative(
        &mut self,
        tc: &mut TypeChecker<'_>,
        w: &Row<'_>,
        s: &mut Sample,
    ) -> R<()> {
        let (_, us) = levels(tc, w.expr("head"))?;
        s.route = "positive".into();
        if !self.sign(tc, us[0], true)? {
            s.route = "representative".into();
            s.stage = "Check(x,T)";
            let t = self.checked(tc, w.expr("x"))?;
            s.stage = "DefEq(T,alpha)";
            self.compare(tc, t, w.expr("alpha"), true)?;
        }
        Ok(())
    }
    fn lambda(&mut self, tc: &mut TypeChecker<'_>, w: &Row<'_>, s: &mut Sample) -> R<()> {
        s.equal_domains = w.expr("A") == w.expr("A_prime");
        if w.expr("s_prime") != w.expr("t_prime") {
            s.route = "body checks".into();
            s.stage = "Check(s',U)";
            let u = self.checked(tc, w.expr("s_prime"))?;
            s.stage = "Check(t',V)";
            let v = self.checked(tc, w.expr("t_prime"))?;
            s.different_types = u != v;
            s.stage = "DefEq(U,V)";
            self.compare(tc, u, v, w.get("strict") == 1)?;
        } else {
            s.route = "identical bodies".into();
        }
        Ok(())
    }
    fn eta_body(&mut self, tc: &mut TypeChecker<'_>, w: &Row<'_>, s: &mut Sample) -> R<()> {
        s.stage = "Check(s',U)";
        let u = self.checked(tc, w.expr("s_prime"))?;
        s.stage = "Inst(B,z)";
        let v = self.instantiate(tc, w.expr("B"), &[w.expr("z")], 0)?;
        s.stage = "DefEq(U,V)";
        self.compare(tc, u, v, w.get("strict") == 1)
    }
    fn structure_type(&mut self, tc: &mut TypeChecker<'_>, w: &Row<'_>, s: &mut Sample) -> R<()> {
        s.stage = "family spine";
        let (family, _) = self.reduce(tc, w.expr("A"), true)?;
        let (head, _) = self.record_spine(tc, family)?;
        let (c, vs) = levels(tc, head)?;
        require(
            c == w.slot("c") && vs.len() == info(tc, c)?.lparams.len(),
            "structure family or arity",
        )?;
        let (_, us) = levels(tc, w.expr("head"))?;
        s.stage = "LevelEqArray";
        if us != vs {
            self.level_eq_array(tc, &us, &vs)?;
        }
        s.stage = "parameter DefEq";
        self.pairs(
            tc,
            &self.array_items(w.get("params")),
            &tc.env.store.app_args(family),
            w.get("strict") == 1,
        )
    }
    fn projection_reduction(&self, tc: &TypeChecker<'_>, w: &Row<'_>, s: &mut Sample) -> R<()> {
        let family = info(tc, w.slot("c"))?;
        let (_, us) = levels(tc, w.expr("head"))?;
        self.constant_fact_rank(&family)?;
        let ConstKind::Induct {
            num_params,
            num_indices,
            ctors,
            ..
        } = family.kind
        else {
            return Self::unsupported("expected inductive");
        };
        s.stage = "zero indices";
        require(num_indices == 0, "indexed projection family")?;
        s.stage = "constructor metadata";
        require(
            num_params as u64 == w.get("np")
                && ctors.as_slice() == [w.slot("k")]
                && w.get("j") == 0,
            "projection constructor ordinal or parameter arity",
        )?;
        require(
            us.len() == family.lparams.len(),
            "projection universe count",
        )?;
        require(
            self.array_items(w.get("args")).len() as u64 == w.get("np") + w.get("nf"),
            "projection argument count",
        )
    }
    fn former_level(&mut self, tc: &TypeChecker<'_>, c: &ConstInfo, pos: bool) -> R<bool> {
        self.constant_fact_rank(c)?;
        let mut tail = c.ty;
        let mut n = 0;
        while let ExprNode::Pi(_, body) = tc.env.store.node(tail) {
            tail = body;
            n += 1;
        }
        let ExprNode::Sort(l) = tc.env.store.node(tail) else {
            return Ok(false);
        };
        // The raw constant type and level are interpreted in the provider's scope.
        let scope = std::mem::replace(&mut self.scope, c.lparams.clone());
        let result = (|| {
            let available = if pos {
                self.sign(tc, l, true)?
            } else {
                !tc.normalizes_to_zero(l)
            };
            if available {
                self.binder_tail(tc, c.ty, n, true)?;
                return Ok(true);
            }
            Ok(false)
        })();
        self.scope = scope;
        result
    }
    fn projection_fields(
        &mut self,
        tc: &mut TypeChecker<'_>,
        w: &Row<'_>,
        s: &mut Sample,
    ) -> R<()> {
        let c = info(tc, w.slot("c"))?;
        let k = info(tc, w.slot("k"))?;
        let (_, us) = levels(tc, w.expr("head"))?;
        s.stage = "zero indices";
        require(w.get("indices") == 0, "indexed projection family")?;
        s.stage = "former type";
        require(us.len() == c.lparams.len(), "former universe arity")?;
        if self.former_level(tc, &c, false)? {
            s.route = "former".into();
            return Ok(());
        }
        s.route = "fields".into();
        s.stage = "LInst(ctor)";
        let mut cursor = self.instantiate_lparams(tc, k.ty, &k.lparams, &us)?;
        let np = self.array_items(w.get("params")).len();
        let last = np + w.get("i") as usize;
        for j in 0..=last {
            s.stage = "field telescope";
            let (dom, body) = pi(tc, cursor)?;
            if j == last || (j >= np && tc.env.store.lbr(body) != 0) {
                s.stage = "field sort";
                self.zero_sort(tc, dom)?;
            }
            if j < last {
                let x = self.fresh(tc, dom, j as u64)?;
                cursor = self.instantiate(tc, body, &[x], 0)?;
            }
        }
        Ok(())
    }
    fn iota_premises(
        &mut self,
        tc: &mut TypeChecker<'_>,
        w: &Row<'_>,
        name: &str,
        eager: bool,
        s: &mut Sample,
    ) -> R<()> {
        let r = info(tc, w.slot("r"))?;
        let k = info(tc, w.slot("k"))?;
        let before = self.array_items(w.get("before_major"));
        let prefix = self.array_items(w.get("ctor_prefix"));
        let fields = self.array_items(w.get("fields"));
        let ConstKind::Ctor {
            induct,
            num_params,
            num_fields,
            cidx,
        } = k.kind
        else {
            return Self::unsupported("constructor metadata");
        };
        let c = info(tc, induct)?;
        self.constant_fact_rank(&k)?;
        require(
            matches!(&c.kind,ConstKind::Induct{ctors,..} if ctors.get(cidx as usize)==Some(&k.name)),
            "constructor parent or ordinal",
        )?;
        let (_, us) = levels(tc, w.expr("head"))?;
        require(
            prefix.len() == num_params as usize
                && fields.len() == num_fields as usize
                && us.len() == r.lparams.len(),
            "constructor or recursor arity",
        )?;
        s.stage = "PiTail(rec)";
        let scope = std::mem::replace(&mut self.scope, r.lparams.clone());
        let tail = self.binder_tail(tc, r.ty, before.len() + 1, true);
        self.scope = scope;
        tail?;
        if name == "red-iota-k" {
            s.stage = "major type sort";
            return self.zero_sort(tc, w.expr("major_type"));
        }
        if self.former_level(tc, &c, true)? {
            s.route = "positive".into();
            return Ok(());
        }
        s.route = format!("certificate/{}", tc.env.name_string(induct));
        s.stage = "recursor telescope";
        let mut cursor = self.instantiate_lparams(tc, r.ty, &r.lparams, &us)?;
        for x in before {
            let (_, b) = pi(tc, cursor)?;
            cursor = self.instantiate(tc, b, &[x], 0)?;
        }
        let (dom, _) = pi(tc, cursor)?;
        let (head, _) = self.record_spine(tc, dom)?;
        let (owner, vs) = levels(tc, head)?;
        let params = tc.env.store.app_args(dom);
        require(
            owner == induct && params.len() >= prefix.len(),
            "major domain family spine",
        )?;
        let (_, ctor_us) = levels(tc, w.expr("ctor_head"))?;
        s.stage = "LevelEqArray";
        if ctor_us != vs {
            self.level_eq_array(tc, &ctor_us, &vs)?;
        }
        s.stage = "parameter DefEq";
        self.pairs(tc, &prefix, &params[..prefix.len()], eager)?;
        s.stage = "constructor telescope";
        require(vs.len() == k.lparams.len(), "constructor universes")?;
        cursor = self.instantiate_lparams(tc, k.ty, &k.lparams, &vs)?;
        for x in prefix.iter().chain(&fields) {
            s.stage = "constructor telescope";
            let (dom, b) = pi(tc, cursor)?;
            s.stage = "constructor Check";
            let t = self.checked(tc, *x)?;
            s.stage = "domain DefEq";
            self.compare(tc, t, dom, eager)?;
            s.stage = "constructor Inst";
            cursor = self.instantiate(tc, b, &[*x], 0)?;
        }
        let indices = self.array_items(w.get("indices"));
        if !indices.is_empty() {
            s.stage = "index DefEq";
            self.record_spine(tc, cursor)?;
            let args = tc.env.store.app_args(cursor);
            require(args.len() >= prefix.len(), "residual parameter arity")?;
            let residual = &args[prefix.len()..];
            s.differing_indices = residual
                .iter()
                .zip(&indices)
                .filter(|(a, b)| a != b)
                .count();
            self.pairs(tc, residual, &indices, eager)?;
        }
        Ok(())
    }
}
fn head_text(tc: &TypeChecker<'_>, e: E) -> String {
    let store = &tc.env.store;
    let label = |expr| match store.node(store.app_fn(expr)) {
        ExprNode::Const(c, _) => tc.env.name_string(c),
        ExprNode::Proj(c, j, _) => format!("{}.proj[{j}]", tc.env.name_string(c)),
        ExprNode::Lam(..) => "fun".into(),
        ExprNode::Pi(..) => "Pi".into(),
        ExprNode::Let(..) => "let".into(),
        ExprNode::NatLit(..) => "numeral".into(),
        ExprNode::StrLit(..) => "string".into(),
        node => format!("{node:?}"),
    };
    let mut text = label(e);
    let args = store.app_args(e);
    for arg in args.iter().take(3) {
        text.push(' ');
        text.push_str(&label(*arg));
    }
    if args.len() > 3 {
        text.push_str(" …");
    }
    text
}
