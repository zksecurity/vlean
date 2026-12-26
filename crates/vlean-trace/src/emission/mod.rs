//! Catalogue-sized witness recording for the ported kernel.
//!
//! These are scoped events, accumulated for one or more declarations, not serialized certificates. Expression and level
//! references are kernel arena handles, array references index the recorder's snoc tables,
//! and slots are export name handles. `scope` gives parameter-name order; `source_scope`
//! overrides the source of LInst/LInstL/LInstA and the declaration type/value in
//! check-const/infer-const/red-delta. Materialization must translate handles
//! (including parameter scopes) before using these rows in a `vlean-cert` certificate.
use crate::{
    expr::{ExprNode, E, N},
    level::{LevelNode, L},
    tc::{KernelError, Refusal, TypeChecker, R},
};
use std::collections::HashMap;
use vlean_cert::{Field, RuleInstance};
mod admission;
mod annotations;
mod construction;
mod constructor;
#[cfg(feature = "recorder-metrics")]
pub mod metrics;
pub use admission::AdmittedDeclaration;
mod count;
mod equality;
mod family;
mod fvars;
mod guard;
pub(crate) mod identity;
mod inductive;
mod iota;
#[cfg(test)]
mod kernel_order_tests;
pub use fvars::FreeVariable;
/// The equality search first avoids delta on projection subjects, then allows
/// it on subjects only. Full WHNF may also unfold the resulting head.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum Reduction {
    Core { cheap_rec: bool, cheap_proj: bool },
    Whnf,
}

impl Reduction {
    pub(crate) const CHEAP_PROJ: Self = Self::Core {
        cheap_rec: false,
        cheap_proj: true,
    };
    pub(crate) const FULL_PROJ: Self = Self::Core {
        cheap_rec: false,
        cheap_proj: false,
    };
}

impl From<bool> for Reduction {
    fn from(delta: bool) -> Self {
        if delta {
            Self::Whnf
        } else {
            Self::CHEAP_PROJ
        }
    }
}

mod judgments;
use judgments::{Judgments, Query};
mod levels;
mod natural;
mod occurrence;
mod order;
mod product;
mod projection;
mod projection_key;
mod providers;
mod recursor;
mod rollback;
mod scopes;
mod shift;
mod simplify;
mod string;
mod structural;
mod structure;
mod typing;

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct MemoKey {
    relation: &'static str,
    scope: Vec<N>,
    source_scope: Vec<N>,
    args: Vec<u64>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RecordedRule {
    pub instance: RuleInstance,
    pub scope: Vec<N>,
    pub source_scope: Option<Vec<N>>,
}
impl RecordedRule {
    /// Universe context for one schema field, shared with wire translation.
    pub(crate) fn field_scope(&self, name: &str) -> R<&[N]> {
        let source = match self.instance.rule.as_str() {
            "check-const" | "infer-const" => name == "t",
            "adm-direct" | "adm-direct-prop" => name == "levels",
            "family-ctor" => matches!(name, "S" | "sort"),
            "red-delta" | "red-delta-nat-left" | "red-delta-nat-right" | "defeq-delta-nat" => {
                matches!(name, "t" | "v")
            }
            "red-iota" | "red-iota-succ" | "red-iota-k" | "red-iota-eta" | "red-iota-string" => {
                matches!(name, "rhs" | "rec_tail")
            }
            "projection-guard-former" => matches!(name, "tail" | "l"),
            "check-proj" | "infer-proj" => name == "ctor_ty",
            r if r.starts_with("linsta-") || r.starts_with("linstas-") => {
                matches!(name, "vs" | "p" | "u")
            }
            r if r.starts_with("linstl-") || r.starts_with("linstls-") => {
                matches!(name, "l" | "a" | "b")
            }
            r if r.starts_with("linst-") || r.starts_with("linsts-") => {
                matches!(name, "e" | "f" | "a" | "A" | "b" | "v" | "l" | "vs" | "x")
            }
            _ => false,
        };
        if source {
            self.source_scope
                .as_deref()
                .ok_or_else(|| KernelError::operational("missing source parameter scope".into()))
        } else {
            Ok(&self.scope)
        }
    }
}

thread_local! {
    static LIVE_ROWS: std::cell::Cell<Option<std::ptr::NonNull<std::sync::atomic::AtomicUsize>>> =
        const { std::cell::Cell::new(None) };
}

pub(crate) fn observe_live_rows(
    counter: Option<&std::sync::atomic::AtomicUsize>,
) -> impl Drop + '_ {
    struct Restore<'a> {
        prior: Option<std::ptr::NonNull<std::sync::atomic::AtomicUsize>>,
        _borrow: Option<&'a std::sync::atomic::AtomicUsize>,
    }
    impl Drop for Restore<'_> {
        fn drop(&mut self) {
            LIVE_ROWS.set(self.prior);
        }
    }
    Restore {
        prior: LIVE_ROWS.replace(counter.map(std::ptr::NonNull::from)),
        _borrow: counter,
    }
}

/// A scoped witness buffer. Set `VLEAN_TRACE_VALIDATION_CACHE=1` before
/// creating a recording to share successful checks within each validation pass.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Recording {
    rules: Vec<RecordedRule>,
    pub(crate) counts: Option<Box<count::Counts>>,
    row_limit: Option<usize>,
    row_limit_hit: bool,
    /// Row zero is nil; each subsequent row is snoc(prefix, entry).
    expression_arrays: Vec<Option<(u64, E)>>,
    level_arrays: Vec<Option<(u64, L)>>,
    scope: Vec<N>,
    free_variables: HashMap<E, FreeVariable>,
    pub(crate) opening_witnesses: indexmap::IndexSet<E, rustc_hash::FxBuildHasher>,
    /// Constant-fact ranks. Absent entries refer to imports at rank zero.
    constant_ranks: HashMap<N, u64>,
    admissions: HashMap<N, AdmittedDeclaration>,
    last_admission_rank: u64,
    arena_retention: Option<crate::expr::ArenaRetention>,
    certificate: bool,
    // Sample the opt-in once per recording, outside the validation hot path.
    pub(crate) cache_validation: bool,
    #[cfg(feature = "certificate-test-support")]
    pub(crate) prefer_literal_iota_certificates: bool,
    providers: providers::Providers,
    judgments: Option<Judgments>,
    memo: HashMap<MemoKey, u64>,
    memo_arrays: HashMap<MemoKey, Vec<L>>,
    expression_array_index: HashMap<(u64, E), u64>,
    level_array_index: HashMap<(u64, L), u64>,
    undo: Vec<rollback::Undo>,
    transaction_depth: usize,
}
impl Recording {
    pub fn new() -> Self {
        Self::default()
    }
    pub(crate) fn for_certificate() -> Self {
        Self {
            certificate: true,
            ..Self::default()
        }
    }
    /// Read-only witness access keeps append-only buffers and rollback indexes coherent.
    pub fn rules(&self) -> &[RecordedRule] {
        &self.rules
    }
    /// Separate the events for one-shot materialization. The remaining
    /// recording supplies the arena, arrays, local variables and admissions.
    /// No more admissions or rollbacks may follow this call.
    pub(crate) fn take_events_for_materialization(&mut self) -> Vec<RecordedRule> {
        std::mem::take(&mut self.rules)
    }
    pub fn expression_arrays(&self) -> &[Option<(u64, E)>] {
        &self.expression_arrays
    }
    pub fn level_arrays(&self) -> &[Option<(u64, L)>] {
        &self.level_arrays
    }
    pub fn scope(&self) -> &[N] {
        &self.scope
    }
    pub fn free_variables(&self) -> &HashMap<E, FreeVariable> {
        &self.free_variables
    }
    pub fn constant_ranks(&self) -> &HashMap<N, u64> {
        &self.constant_ranks
    }

    /// Set the target parameter order for low-level operations. A failed
    /// transaction restores its previous scope; a successful one keeps this scope.
    /// TypeChecker resolves its own scope independently at every recording hook.
    pub fn set_scope(&mut self, scope: Vec<N>) {
        self.scope = scope;
    }

    fn key(&self, relation: &'static str, source_scope: &[N], args: Vec<u64>) -> MemoKey {
        MemoKey {
            relation,
            scope: self.scope.clone(),
            source_scope: source_scope.to_vec(),
            args,
        }
    }
    fn push(
        &mut self,
        tc: &TypeChecker<'_>,
        name: &str,
        fields: &[(&str, u64)],
        premises: &[(usize, u64)],
        ranked: bool,
    ) -> R<u64> {
        self.push_in_scope(name, fields, premises, ranked, 0, (Some(tc), None))
    }
    /// Optional diagnostic resource cap; default recording remains unbounded.
    pub fn set_row_limit(&mut self, limit: Option<usize>) {
        self.row_limit = limit;
        self.row_limit_hit = false;
    }
    /// Diagnostic state survives witness rollback; setting a new limit resets it.
    pub fn row_limit_hit(&self) -> bool {
        self.row_limit_hit
    }
    fn push_with_floor(
        &mut self,
        name: &str,
        fields: &[(&str, u64)],
        premises: &[(usize, u64)],
        ranked: bool,
        floor: u64,
    ) -> R<u64> {
        self.push_in_scope(name, fields, premises, ranked, floor, (None, None))
    }
    fn push_in_scope(
        &mut self,
        name: &str,
        fields: &[(&str, u64)],
        premises: &[(usize, u64)],
        ranked: bool,
        floor: u64,
        context: (Option<&TypeChecker<'_>>, Option<&[N]>),
    ) -> R<u64> {
        self.push_fields(
            name,
            fields
                .iter()
                .map(|(key, value)| (key.to_string(), Field::Integer(*value)))
                .collect(),
            premises,
            ranked,
            floor,
            context,
        )
    }

    fn push_fields(
        &mut self,
        name: &str,
        mut fields: vlean_cert::Fields,
        premises: &[(usize, u64)],
        ranked: bool,
        floor: u64,
        context: (Option<&TypeChecker<'_>>, Option<&[N]>),
    ) -> R<u64> {
        #[cfg(feature = "recorder-metrics")]
        metrics::update(|m| m.row_attempts += 1);
        let rank = if ranked {
            Some(
                premises
                    .iter()
                    .map(|(_, r)| *r)
                    .max()
                    .unwrap_or(0)
                    .max(floor)
                    .checked_add(1)
                    .ok_or_else(|| KernelError::operational("emission rank overflow".into()))?,
            )
        } else {
            None
        };
        for &(i, r) in premises {
            fields.insert(format!("premise_{i}_rank"), Field::Integer(r));
        }
        let instance = RuleInstance {
            rule: name.into(),
            fields,
            rank,
        };
        vlean_cert::schema::catalog()
            .validate_rule_shape(&instance)
            .map_err(|e| KernelError::operational(e.to_string()))?;
        let event = RecordedRule {
            instance,
            scope: self.scope.clone(),
            source_scope: context.1.map(<[_]>::to_vec),
        };
        let mut fact = None;
        if let Some(tc) = context.0.filter(|_| self.certificate) {
            let data = identity::Inputs {
                store: &tc.env.store,
                locals: &self.free_variables,
                openings: &self.opening_witnesses,
                expressions: &self.expression_arrays,
                levels: &self.level_arrays,
            };
            fact = self.providers.fact(&event, &data)?;
            if let Some(previous) = fact.as_ref().and_then(|f| self.providers.rank(f)) {
                self.validate_events(tc, std::slice::from_ref(&event))?;
                return Ok(previous);
            }
        }
        if self
            .row_limit
            .is_some_and(|limit| self.rules.len() >= limit)
        {
            self.row_limit_hit = true;
            return Err(KernelError::operational(format!(
                "recording row limit exceeded: {}",
                self.row_limit.unwrap()
            )));
        }
        if let Some(counts) = &mut self.counts {
            counts.push(&event)?;
        } else {
            self.rules.push(event);
            let live = self.rules.len();
            if live == 1 || live.is_multiple_of(4096) {
                if let Some(counter) = LIVE_ROWS.get() {
                    // The emitting thread borrows the counter for the entire recording.
                    unsafe { counter.as_ref() }
                        .fetch_max(live, std::sync::atomic::Ordering::Relaxed);
                }
            }
        }
        if let Some(fact) = fact {
            self.providers.insert(fact, rank.unwrap_or(0));
        }
        Ok(rank.unwrap_or(0))
    }
    #[cfg(test)]
    fn structural(&mut self, name: &str, fields: &[(&str, u64)]) -> R<()> {
        self.push_with_floor(name, fields, &[], false, 0)
            .map(|_| ())
    }
    fn provide_structural(
        &mut self,
        tc: &TypeChecker<'_>,
        name: &str,
        fields: &[(&str, u64)],
    ) -> R<()> {
        self.push(tc, name, fields, &[], false).map(|_| ())
    }
    fn structural_scoped(
        &mut self,
        tc: &TypeChecker<'_>,
        source: &[N],
        name: &str,
        fields: &[(&str, u64)],
    ) -> R<()> {
        self.push_in_scope(name, fields, &[], false, 0, (Some(tc), Some(source)))
            .map(|_| ())
    }
    /// Each of these deterministic structural rows provides an ordinary lookup fact.
    /// Include all fields and the universe scope in the transaction's memo key.
    fn structural_once(
        &mut self,
        tc: Option<&TypeChecker<'_>>,
        name: &'static str,
        fields: &[(&str, u64)],
    ) -> R<()> {
        let key = self.key(name, &[], fields.iter().map(|(_, value)| *value).collect());
        if !self.memo.contains_key(&key) {
            self.push_in_scope(name, fields, &[], false, 0, (tc, None))?;
            self.memo_insert(key, 0);
        }
        Ok(())
    }
    pub fn expression_array(&mut self, xs: &[E]) -> u64 {
        xs.iter().fold(0, |p, &x| self.expression_snoc(p, x))
    }
    fn expression_snoc(&mut self, prefix: u64, entry: E) -> u64 {
        let cell = (prefix, entry);
        *self.expression_array_index.entry(cell).or_insert_with(|| {
            let id = self.expression_arrays.len() as u64;
            self.expression_arrays.push(Some(cell));
            id
        })
    }
    pub fn level_array(&mut self, xs: &[L]) -> u64 {
        let mut p = 0;
        for &x in xs {
            let cell = (p, x);
            p = *self.level_array_index.entry(cell).or_insert_with(|| {
                let id = self.level_arrays.len() as u64;
                self.level_arrays.push(Some(cell));
                id
            });
        }
        p
    }
    fn unsupported<T>(what: &str) -> R<T> {
        Err(KernelError::not_applicable(format!(
            "unsupported certificate step: {what}"
        )))
    }
    pub fn check(&mut self, tc: &mut TypeChecker<'_>, e: E, scope: &[N]) -> R<(E, u64)> {
        self.attempt(|s| {
            s.scope = scope.to_vec();
            s.infer(tc, e, false)
        })
    }
    fn optional_eq(
        &mut self,
        tc: &mut TypeChecker<'_>,
        a: E,
        b: E,
        index: usize,
        ps: &mut Vec<(usize, u64)>,
    ) -> R<()> {
        if a != b {
            let rank = if crate::lenient::skip(crate::lenient::Check::ForgeDefEq) {
                self.attempt(|s| s.defeq(tc, a, b)).unwrap_or(1)
            } else {
                self.defeq(tc, a, b)?
            };
            ps.push((index, rank));
        }
        Ok(())
    }
    fn optional_red(
        &mut self,
        from: E,
        to: E,
        rank: Option<u64>,
        index: usize,
        ps: &mut Vec<(usize, u64)>,
    ) -> R<()> {
        if from != to {
            ps.push((
                index,
                rank.ok_or_else(|| {
                    KernelError::operational("missing reduction derivation".into())
                })?,
            ));
        }
        Ok(())
    }
}

impl Default for Recording {
    fn default() -> Self {
        Self {
            rules: Vec::new(),
            counts: None,
            row_limit: None,
            row_limit_hit: false,
            expression_arrays: vec![None],
            level_arrays: vec![None],
            scope: Vec::new(),
            free_variables: HashMap::new(),
            opening_witnesses: Default::default(),
            constant_ranks: HashMap::new(),
            admissions: HashMap::new(),
            last_admission_rank: 0,
            arena_retention: None,
            certificate: false,
            cache_validation: std::env::var_os("VLEAN_TRACE_VALIDATION_CACHE").as_deref()
                == Some(std::ffi::OsStr::new("1")),
            #[cfg(feature = "certificate-test-support")]
            prefer_literal_iota_certificates: false,
            providers: Default::default(),
            judgments: None,
            memo: HashMap::new(),
            memo_arrays: HashMap::new(),
            expression_array_index: HashMap::new(),
            level_array_index: HashMap::new(),
            undo: Vec::new(),
            transaction_depth: 0,
        }
    }
}
