use super::identity::{Identities, Inputs, Sort};
use super::*;
use indexmap::IndexMap;
use rustc_hash::{FxBuildHasher, FxHashMap, FxHasher};
use std::hash::{Hash, Hasher};
use std::sync::OnceLock;
use vlean_cert::schema::FieldType;

/// A lookup bus, numbered once for all rules.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
struct Bus(u16);

impl Bus {
    const CHECK: Self = Self(0);
    const INFER: Self = Self(1);
    const DEF_EQ: Self = Self(2);
    /// Names of the buses above, in order.
    const NAMED: [&'static str; 3] = ["Check", "Infer", "DefEq"];
}

const INLINE: usize = 5;

/// Bus arguments. Most facts have few, so only a longer list has its own allocation.
#[derive(Debug, Clone)]
pub(super) enum Args {
    Inline(u8, [u64; INLINE]),
    Heap(Vec<u64>),
}

impl Args {
    fn new() -> Self {
        Self::Inline(0, [0; INLINE])
    }

    fn push(&mut self, value: u64) {
        match self {
            Self::Inline(len, values) => {
                if let Some(slot) = values.get_mut(usize::from(*len)) {
                    *slot = value;
                    *len += 1;
                } else {
                    let mut heap = Vec::with_capacity(4 * INLINE);
                    heap.extend_from_slice(values);
                    heap.push(value);
                    *self = Self::Heap(heap);
                }
            }
            Self::Heap(values) => values.push(value),
        }
    }

    fn as_slice(&self) -> &[u64] {
        match self {
            Self::Inline(len, values) => &values[..usize::from(*len)],
            Self::Heap(values) => values,
        }
    }
}

impl FromIterator<u64> for Args {
    fn from_iter<T: IntoIterator<Item = u64>>(values: T) -> Self {
        let mut args = Self::new();
        values.into_iter().for_each(|value| args.push(value));
        args
    }
}
impl PartialEq for Args {
    fn eq(&self, other: &Self) -> bool {
        self.as_slice() == other.as_slice()
    }
}
impl Eq for Args {}
impl Hash for Args {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.as_slice().iter().for_each(|&arg| state.write_u64(arg));
    }
}

/// A bus and its arguments, hashed once for both the lookup and the insertion.
#[derive(Debug, Clone)]
pub(crate) struct Fact {
    hash: u64,
    bus: Bus,
    args: Args,
}

impl Fact {
    fn new(bus: Bus, args: Args) -> Self {
        let mut hasher = FxHasher::default();
        bus.hash(&mut hasher);
        args.hash(&mut hasher);
        let hash = hasher.finish();
        Self { hash, bus, args }
    }

    fn of(bus: Bus, values: &[u64]) -> Self {
        Self::new(bus, values.iter().copied().collect())
    }
}

impl PartialEq for Fact {
    fn eq(&self, other: &Self) -> bool {
        self.hash == other.hash && self.bus == other.bus && self.args == other.args
    }
}
impl Eq for Fact {}
impl Hash for Fact {
    fn hash<H: Hasher>(&self, state: &mut H) {
        state.write_u64(self.hash);
    }
}

/// A projected field that refers to a kernel object.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Object {
    pub name: &'static str,
    pub sort: Sort,
    /// Whether the field is read in the source universe scope of its rule.
    pub source: bool,
}

impl Object {
    /// The field `name` of a rule, if it refers to a kernel object.
    fn of(schema: &vlean_cert::schema::RuleSchema, name: &'static str) -> Option<Self> {
        let sort = match schema.fields.get(name)? {
            FieldType::Expression => Sort::Expr,
            FieldType::Level => Sort::Level,
            FieldType::ExpressionArray => Sort::ExprArray,
            FieldType::LevelArray => Sort::LevelArray,
            _ => return None,
        };
        // Only a field in the source scope needs that scope to be present.
        let probe = RecordedRule {
            instance: RuleInstance {
                rule: schema.rule.clone(),
                fields: Default::default(),
                rank: None,
            },
            scope: Default::default(),
            source_scope: None,
        };
        let source = probe.field_scope(name).is_err();
        Some(Self { name, sort, source })
    }

    /// All such fields of a rule in the catalog, in name order.
    pub fn all(rule: &str) -> &'static [Self] {
        static ALL: OnceLock<FxHashMap<&str, Box<[Object]>>> = OnceLock::new();
        let all = ALL.get_or_init(|| {
            let rules = vlean_cert::schema::catalog().rules.iter();
            rules
                .map(|schema| {
                    let names = schema.fields.keys();
                    let objects = names.filter_map(|name| Self::of(schema, name)).collect();
                    (schema.rule.as_str(), objects)
                })
                .collect()
        });
        &all[rule]
    }
}

#[derive(Clone, Copy, Debug)]
enum Term {
    Field(&'static str),
    Literal(u64),
}

impl Term {
    fn new(term: &'static str) -> Self {
        // No field name is a number, so a term that parses is a literal.
        term.parse().map_or(Self::Field(term), Self::Literal)
    }

    fn value(self, fields: &vlean_cert::Fields) -> u64 {
        match self {
            Self::Literal(n) => n,
            Self::Field(name) => match fields.get(name) {
                Some(Field::Integer(n)) => *n,
                _ => panic!("integer in fact projection: {name}"),
            },
        }
    }
}

#[derive(Clone, Copy, Debug)]
enum Arg {
    Object(Object),
    Plain(&'static str),
    Literal(u64),
    Sum(Term, Term),
}

/// How the rows of one rule state their conclusion.
#[derive(Debug)]
struct Plan {
    bus: Bus,
    args: Box<[Arg]>,
}

impl Plan {
    fn all() -> FxHashMap<&'static str, Option<Self>> {
        let mut buses = Bus::NAMED.to_vec();
        let rules = vlean_cert::schema::catalog().rules.iter();
        rules
            .map(|schema| {
                let rule = schema.rule.as_str();
                let plan = super::projection_key::projection(rule).map(|(name, terms)| {
                    let bus = buses.iter().position(|&b| b == name).unwrap_or_else(|| {
                        buses.push(name);
                        buses.len() - 1
                    });
                    Self {
                        bus: Bus(bus.try_into().expect("few buses")),
                        args: terms.iter().map(|&term| Self::arg(schema, term)).collect(),
                    }
                });
                (rule, plan)
            })
            .collect()
    }

    fn arg(schema: &vlean_cert::schema::RuleSchema, name: &'static str) -> Arg {
        if let Some(object) = Object::of(schema, name) {
            return Arg::Object(object);
        }
        if schema.fields.contains_key(name) {
            return Arg::Plain(name);
        }
        match (name.split_once('+'), Term::new(name)) {
            (Some((a, b)), _) => Arg::Sum(Term::new(a), Term::new(b)),
            (None, Term::Literal(n)) => Arg::Literal(n),
            (None, Term::Field(name)) => Arg::Plain(name),
        }
    }

    fn of(rule: &str) -> Option<&'static Self> {
        static PLANS: OnceLock<FxHashMap<&str, Option<Plan>>> = OnceLock::new();
        match PLANS.get_or_init(Self::all).get(rule) {
            Some(plan) => plan.as_ref(),
            None => {
                let projection = super::projection_key::projection(rule);
                assert!(projection.is_none(), "{rule} is not in the catalog");
                None
            }
        }
    }
}

/// Resolve each field into the caller's identifier space. Tests also use
/// this projection with the certificate's already materialized identifiers.
pub(crate) fn conclusion(
    row: &RuleInstance,
    mut id: impl FnMut(&Object, u64) -> R<u64>,
) -> R<Option<Fact>> {
    let Some(plan) = Plan::of(&row.rule) else {
        return Ok(None);
    };
    let mut args = Args::new();
    for arg in &plan.args {
        let (name, object) = match arg {
            Arg::Object(object) => (object.name, Some(object)),
            Arg::Plain(name) => (*name, None),
            Arg::Literal(n) => {
                args.push(*n);
                continue;
            }
            Arg::Sum(a, b) => {
                let sum = a.value(&row.fields).checked_add(b.value(&row.fields));
                args.push(
                    sum.ok_or_else(|| KernelError::operational("fact index overflow".into()))?,
                );
                continue;
            }
        };
        match row.fields.get(name) {
            Some(Field::Integer(n)) => args.push(match object {
                Some(object) => id(object, *n)?,
                None => *n,
            }),
            Some(Field::Digest(d)) => d.iter().for_each(|&x| args.push(x.into())),
            Some(Field::Digests(ds)) => ds.iter().flatten().for_each(|&x| args.push(x.into())),
            None => panic!("integer in fact projection: {name}"),
        }
    }
    Ok(Some(Fact::new(plan.bus, args)))
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(super) struct Providers {
    pub(super) ids: Identities,
    typed: indexmap::IndexSet<(Bus, u64), FxBuildHasher>,
    facts: IndexMap<Fact, u64, FxBuildHasher>,
}

impl Providers {
    pub(super) fn mark(&self) -> ([usize; 3], usize, usize) {
        (self.ids.mark(), self.facts.len(), self.typed.len())
    }
    pub(super) fn rollback(&mut self, mark: ([usize; 3], usize, usize)) {
        self.ids.rollback(mark.0);
        self.facts.truncate(mark.1);
        self.typed.truncate(mark.2);
    }
    pub(super) fn fact(&mut self, event: &RecordedRule, data: &Inputs<'_>) -> R<Option<Fact>> {
        conclusion(&event.instance, |object, raw| {
            let scope = if object.source {
                event.field_scope(object.name)?
            } else {
                &event.scope
            };
            self.ids.id(object.sort, raw, scope, data)
        })
    }

    pub(super) fn rank(&self, fact: &Fact) -> Option<u64> {
        self.facts.get(fact).copied()
    }

    pub(super) fn insert(&mut self, fact: Fact, rank: u64) {
        if matches!(fact.bus, Bus::CHECK | Bus::INFER) {
            self.typed.insert((fact.bus, fact.args.as_slice()[0]));
        }
        self.facts.insert(fact, rank);
    }
}

impl Recording {
    fn expression_id(&mut self, tc: &TypeChecker<'_>, e: E) -> R<u64> {
        self.providers.ids.id(
            Sort::Expr,
            e.into(),
            &self.scope,
            &Inputs {
                store: &tc.env.store,
                locals: &self.free_variables,
                openings: &self.opening_witnesses,
                expressions: &self.expression_arrays,
                levels: &self.level_arrays,
            },
        )
    }

    /// Reuse a direct provider first. A proof in the other direction
    /// needs just one symmetry row, even if the original comparison took
    /// many reductions. Never weaken the requested evaluation mode.
    pub(super) fn prior_equality(
        &mut self,
        tc: &mut TypeChecker<'_>,
        a: E,
        b: E,
        eager: bool,
    ) -> R<Option<(u64, bool)>> {
        if !self.certificate {
            return Ok(None);
        }
        let (x, y) = (self.expression_id(tc, a)?, self.expression_id(tc, b)?);
        for (lhs, rhs, i, j) in [(a, b, x, y), (b, a, y, x)] {
            for mode in [1, 0] {
                if mode == 0 && eager {
                    break;
                }
                let Some(rank) = self.providers.rank(&Fact::of(Bus::DEF_EQ, &[i, j, mode])) else {
                    continue;
                };
                self.fvb(tc, a)?;
                self.fvb(tc, b)?;
                Self::operation_scope(tc, &[a, b], &[], Some(&self.scope))?;
                let strict = mode == 1;
                if strict {
                    self.mark_strict(lhs, rhs, rank);
                }
                let rank = if lhs == a {
                    rank
                } else {
                    self.push_symm(tc, a, b, rank)?
                };
                return Ok(Some((rank, strict)));
            }
        }
        Ok(None)
    }

    pub(super) fn prior_typing(
        &mut self,
        tc: &mut TypeChecker<'_>,
        e: E,
        infer_only: bool,
    ) -> R<Option<(E, u64)>> {
        if !self.certificate
            || !matches!(
                tc.env.store.node(e),
                ExprNode::App(..)
                    | ExprNode::Lam(..)
                    | ExprNode::Pi(..)
                    | ExprNode::Let(..)
                    | ExprNode::Proj(..)
            )
        {
            return Ok(None);
        }
        let bus = if infer_only { Bus::INFER } else { Bus::CHECK };
        let subject = self.expression_id(tc, e)?;
        if !self.providers.typed.contains(&(bus, subject)) {
            return Ok(None);
        }
        // A temporary family environment or reduction option can change the raw
        // answer. Ask the deciding port for its answer in this operation's context.
        let Ok(ty) = tc.oracle(|tc| tc.infer_type_core(e, infer_only)) else {
            return Ok(None);
        };
        let result = self.expression_id(tc, ty)?;
        let provider = self.providers.rank(&Fact::of(bus, &[subject, result]));
        if provider.is_some() {
            self.fvb(tc, ty)?;
            Self::operation_scope(tc, &[e, ty], &[], Some(&self.scope))?;
        }
        Ok(provider.map(|rank| (ty, rank)))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::certificate::{emit_selected, Boundary};
    use std::{collections::HashSet, io::Cursor};
    use vlean_cert::Certificate;

    fn emit(source: &str, names: &[&str]) -> Certificate {
        let mut imported = vlean_import::Import::new();
        imported.read(Cursor::new(source)).unwrap();
        let (env, units) = crate::env::load(Cursor::new(source)).unwrap();
        let boundary = Boundary::from_export(&env, &units, &mut imported).unwrap();
        let names = names
            .iter()
            .map(|name| (*name).to_owned())
            .collect::<Vec<_>>();
        emit_selected(env, units, boundary, &names).unwrap()
    }

    #[test]
    fn the_objects_of_a_rule_are_its_typed_fields_in_their_own_scopes() {
        for schema in &vlean_cert::schema::catalog().rules {
            let row = RecordedRule {
                instance: RuleInstance {
                    rule: schema.rule.clone(),
                    fields: Default::default(),
                    rank: None,
                },
                scope: vec![1],
                source_scope: Some(vec![2]),
            };
            let mut objects = Object::all(&schema.rule).iter();
            for (name, ty) in &schema.fields {
                let sort = match ty {
                    FieldType::Expression => Sort::Expr,
                    FieldType::Level => Sort::Level,
                    FieldType::ExpressionArray => Sort::ExprArray,
                    FieldType::LevelArray => Sort::LevelArray,
                    _ => continue,
                };
                let object = objects.next().unwrap();
                assert_eq!((object.name, object.sort), (name.as_str(), sort));
                let scope = if object.source { [2] } else { [1] };
                assert_eq!(row.field_scope(name).unwrap(), scope);
            }
            assert!(objects.next().is_none(), "{}", schema.rule);
        }
    }

    #[test]
    fn diagnostic_counts_match_a_replayed_string_iota_certificate() {
        use crate::env::Declaration;
        let source = include_str!("../../../../tests/lean/Step6String.ndjson");
        let target = "stringIota";
        let certificate = emit(source, &[target]);
        vlean_refcheck::check(&certificate).unwrap();
        let mut expected = std::collections::BTreeMap::new();
        for row in certificate.rules {
            *expected.entry(row.rule).or_insert(0) += 1;
        }
        assert!(expected.contains_key("red-iota-string"));
        assert!(expected.contains_key("digest"));

        let (mut env, units) = crate::env::load(Cursor::new(source)).unwrap();
        let mut imported = vlean_import::Import::new();
        imported.read(Cursor::new(source)).unwrap();
        let boundary = Boundary::from_export(&env, &units, &mut imported).unwrap();
        for unit in units {
            match unit {
                Declaration::Simple(c) if env.name_string(c.name) == target => {
                    let counts = crate::certificate::count_simple(env, &boundary, c).unwrap();
                    assert_eq!(counts.rule_counts, expected);
                    return;
                }
                Declaration::Simple(c) => env.add(c),
                Declaration::Inductive { types, ctors, recs } => {
                    for c in types.into_iter().chain(ctors).chain(recs) {
                        env.add(c);
                    }
                }
            }
        }
        panic!("missing stringIota fixture");
    }

    fn assert_unique(cert: &Certificate) {
        let mut facts = HashSet::new();
        for row in &cert.rules {
            if let Some(fact) = conclusion(row, |_, id| Ok(id)).unwrap() {
                assert!(facts.insert(fact), "repeated conclusion on {}", row.rule);
            }
        }
        vlean_refcheck::check(cert).unwrap();
    }

    #[test]
    fn changed_family_interface_misses_the_prior_check() {
        use crate::env::{ConstInfo, ConstKind};

        let mut env = crate::env::Env::default();
        let prop = env.store.sort(0);
        let one = env.store.levels.one();
        let two = env.store.levels.succ(one);
        let type_one = env.store.sort(one);
        let type_two = env.store.sort(two);
        let axiom = |name, ty| ConstInfo {
            name,
            ty,
            lparams: vec![],
            kind: ConstKind::Axiom,
        };
        let family = env.store.cnst(1, &[]);
        let subject = env.store.app(family, prop);
        let interface = env.store.pi(type_one, type_one);
        env.add(axiom(1, interface));
        let opts = crate::tc::Options {
            unfold_theorems: false,
        };
        let mut r = Recording::for_certificate();
        r.admit_declaration(&mut env, axiom(2, subject), 2, opts)
            .unwrap();
        let mut tc = TypeChecker::new(&mut env, opts);
        let first = r.prior_typing(&mut tc, subject, false).unwrap().unwrap();
        assert_eq!(first.0, type_one);

        // A new checker sees the replacement interface of the temporary family.
        let interface = env.store.pi(type_one, type_two);
        env.add(axiom(1, interface));
        let mut tc = TypeChecker::new(&mut env, opts);
        assert_eq!(tc.infer_type_core(subject, false).unwrap(), type_two);
        assert_eq!(r.prior_typing(&mut tc, subject, false).unwrap(), None);
        let start = r.rules.len();
        r.admit_declaration(&mut env, axiom(3, subject), 3, opts)
            .unwrap();
        let row = r.rules[start..]
            .iter()
            .find(|r| r.instance.rule == "check-app")
            .unwrap();
        assert_eq!(row.instance.fields["e"], Field::Integer(subject.into()));
        assert_eq!(row.instance.fields["R"], Field::Integer(type_two.into()));
        assert_eq!(
            r.rules.last().unwrap().instance.fields["premise_0_rank"],
            Field::Integer(row.instance.rank.unwrap())
        );
    }

    #[test]
    fn reversed_equality_needs_one_row_and_preserves_the_mode() {
        let mut env = crate::env::Env::default();
        let a = env.store.sort(0);
        let one = env.store.levels.one();
        let ty = env.store.sort(one);
        let var = env.store.bvar(0);
        let id = env.store.lam(ty, var);
        let b = env.store.app(id, a);
        let mut tc = TypeChecker::new(&mut env, Default::default());
        let mut r = Recording::for_certificate();
        let first = r.defeq(&mut tc, b, a).unwrap();
        let mark = r.checkpoint();
        let n = r.rules.len();
        let reversed = r.strict_defeq(&mut tc, a, b).unwrap();
        assert_eq!(r.rules.len(), n + 1);
        let row = &r.rules[n].instance;
        assert_eq!(row.rule, "defeq-symm");
        assert_eq!(row.fields["premise_0_rank"], Field::Integer(first));
        assert_eq!(row.fields["strict"], Field::Integer(1));
        assert_eq!(r.defeq(&mut tc, a, b).unwrap(), reversed);
        assert_eq!(r.rules.len(), n + 1);
        r.rollback(mark);
        assert_eq!(r.strict_defeq(&mut tc, a, b).unwrap(), reversed);
        assert_eq!(r.rules.len(), n + 1);

        // Model a provider that is usable only in non-eager comparisons.
        let mut r = Recording::for_certificate();
        let x = r.expression_id(&tc, a).unwrap();
        let y = r.expression_id(&tc, b).unwrap();
        r.providers.insert(Fact::of(Bus::DEF_EQ, &[y, x, 0]), first);
        assert_eq!(r.prior_equality(&mut tc, a, b, true).unwrap(), None);
        let (_, strict) = r.prior_equality(&mut tc, a, b, false).unwrap().unwrap();
        assert!(!strict);
        assert_eq!(r.rules[0].instance.fields["strict"], Field::Integer(0));
    }

    #[test]
    fn committed_child_provider_is_removed_with_its_parent() {
        let mut env = crate::env::Env::default();
        let e = env.store.sort(0);
        let mut tc = TypeChecker::new(
            &mut env,
            crate::tc::Options {
                unfold_theorems: false,
            },
        );
        let mut r = Recording::for_certificate();
        let parent = r.checkpoint();
        // infer commits its own child transaction.
        let inferred = r.infer(&mut tc, e, false).unwrap();
        let original = r.rules.clone();
        r.set_row_limit(Some(original.len()));
        assert_eq!(r.infer(&mut tc, e, false).unwrap(), inferred);
        assert_eq!(r.rules, original);
        assert!(!r.row_limit_hit());
        assert!(r.infer(&mut tc, e, true).is_err());
        assert!(r.row_limit_hit());
        r.rollback(parent);
        assert!(r.rules.is_empty());
        r.set_row_limit(None);
        assert_eq!(r.infer(&mut tc, e, false).unwrap(), inferred);
        assert_eq!(r.rules, original);
        r.infer(&mut tc, e, true).unwrap();
        assert_eq!(r.rules.len(), original.len() + 1);
    }

    #[test]
    fn source_and_target_translate_parameters_independently() {
        let mut env = crate::env::Env::default();
        let u = env.store.levels.mk(LevelNode::Param(17));
        let v = env.store.levels.mk(LevelNode::Param(19));
        let mut ids = Identities::default();
        let data = Inputs {
            store: &env.store,
            locals: &Default::default(),
            openings: &Default::default(),
            expressions: &[None],
            levels: &[None],
        };
        let row = RecordedRule {
            instance: RuleInstance {
                rule: "linstl-succ".into(),
                fields: Default::default(),
                rank: None,
            },
            scope: vec![17, 19],
            source_scope: Some(vec![19, 17]),
        };
        let mut translate = |field, level: L| {
            ids.id(
                Sort::Level,
                level.into(),
                row.field_scope(field).unwrap(),
                &data,
            )
            .unwrap()
        };
        assert_ne!(translate("l", u), translate("l_prime", u));
        assert_eq!(translate("l", v), translate("l_prime", u));
        assert_eq!(translate("l", 0), translate("l_prime", 0));
    }

    #[test]
    fn invalid_intervening_declaration_leaves_the_batch_usable() {
        use crate::env::Declaration;

        // Empty.rec claims the type Sort 1. Empty admission records LevelParams([], 1)
        // before the kernel compares the exported recursor with the generated one.
        let source = include_str!("../../../../tests/lean/InductiveAdmission.ndjson")
            .replace(r#""rules":[],"type":128}"#, r#""rules":[],"type":0}"#);
        let mut imported = vlean_import::Import::new();
        imported.read(Cursor::new(&source)).unwrap();
        let (mut env, units) = crate::env::load(Cursor::new(&source)).unwrap();
        let mut boundary = Boundary::from_export(&env, &units, &mut imported).unwrap();
        let unit = |name| {
            units
                .iter()
                .find(|d| {
                    let head = match d {
                        Declaration::Simple(c) => c,
                        Declaration::Inductive { types, .. } => &types[0],
                    };
                    env.name_string(head.name) == name
                })
                .unwrap()
        };
        let (first, invalid, following) = (unit("LeftDependency"), unit("Empty"), unit("False"));
        let provider_count = |cert: &Certificate| {
            cert.rules
                .iter()
                .filter(|r| r.rule == "lparams-nil" && r.fields["start"] == Field::Integer(1))
                .count()
        };
        // One new row fits. The next push hits the cap before the native rejection,
        // so this fixture also detects admission moving its native check ahead of recording.
        let (error, hit_cap) = crate::certificate::emit_unit(&mut env, &mut boundary, invalid, 1)
            .expect_err("the invalid block must reach a second row");
        assert!(hit_cap, "{error}");

        let mut batch = crate::certificate::Batch::new(boundary);
        batch.admit_unit(&mut env, first).unwrap();
        let before = batch.materialize(&env).unwrap();
        assert_eq!(provider_count(&before), 0);
        let error = batch.admit_unit(&mut env, invalid).unwrap_err();
        assert!(
            error.0.contains("exported member 'Empty.rec' differs"),
            "{error}"
        );
        assert_eq!(batch.materialize(&env).unwrap(), before);
        batch.admit_unit(&mut env, following).unwrap();
        let cert = batch.materialize(&env).unwrap();
        assert_eq!(provider_count(&cert), 1);
        assert_unique(&cert);
    }

    #[test]
    fn positional_local_identity_preserves_ambient_variables_and_carried_types() {
        let mut env = crate::env::Env::default();
        let u = env.store.levels.mk(LevelNode::Param(17));
        let ty = env.store.sort(u);
        let a = env.store.mk_fvar(ty, None);
        let b = env.store.mk_fvar(ty, None);
        let tc = TypeChecker::new(
            &mut env,
            crate::tc::Options {
                unfold_theorems: false,
            },
        );
        let mut r = Recording::for_certificate();
        r.set_scope(vec![17, 19]);
        r.register_fvar(&tc, a, 0).unwrap();
        r.register_fvar(&tc, b, 0).unwrap();
        let first = r.expression_id(&tc, a).unwrap();
        assert_ne!(r.expression_id(&tc, b).unwrap(), first);
        r.set_scope(vec![19, 17]);
        assert_ne!(r.expression_id(&tc, a).unwrap(), first);
        r.set_scope(vec![17]);
        assert_eq!(r.expression_id(&tc, a).unwrap(), first);
    }

    #[test]
    fn a_refused_push_at_depth_zero_never_installs_a_provider() {
        let mut env = crate::env::Env::default();
        let tc = TypeChecker::new(
            &mut env,
            crate::tc::Options {
                unfold_theorems: false,
            },
        );
        let mut r = Recording::for_certificate();
        r.set_row_limit(Some(0));
        let fields = &[("xs", 0), ("d", 0)];
        assert!(r
            .provide_structural(&tc, "locals-after-nil", fields)
            .is_err());
        assert!(r.providers.facts.is_empty());
        r.set_row_limit(None);
        r.provide_structural(&tc, "locals-after-nil", fields)
            .unwrap();
        assert_eq!(r.rules.len(), 1);
    }

    #[test]
    fn a_private_witness_for_the_same_raw_domain_preserves_optional_premise_guards() {
        let mut env = crate::env::Env::default();
        let ty = env.store.sort(0);
        let mut tc = TypeChecker::new(
            &mut env,
            crate::tc::Options {
                unfold_theorems: false,
            },
        );
        let mut r = Recording::for_certificate();
        r.set_scope(vec![17]);
        let (a, _) = r.proof_binder(&mut tc, ty, &[ty]).unwrap();
        r.set_scope(vec![19]);
        let (b, _) = r.proof_binder(&mut tc, ty, &[ty]).unwrap();
        assert_eq!(a, b);
        let mut premises = Vec::new();
        r.optional_eq(&mut tc, a, b, 0, &mut premises).unwrap();
        r.optional_red(a, b, None, 1, &mut premises).unwrap();
        assert!(premises.is_empty());
    }

    #[test]
    fn choosing_a_binder_level_does_not_expand_a_shared_universe_tree() {
        let mut env = crate::env::Env::default();
        let mut level = 0;
        for _ in 0..64 {
            level = env
                .store
                .levels
                .mk(crate::level::LevelNode::Max(level, level));
        }
        let ty = env.store.sort(level);
        let mut tc = TypeChecker::new(
            &mut env,
            crate::tc::Options {
                unfold_theorems: false,
            },
        );
        let mut r = Recording::for_certificate();
        let first = r.proof_binder(&mut tc, ty, &[ty]).unwrap();
        assert_eq!(r.proof_binder(&mut tc, ty, &[ty]).unwrap(), first);
    }

    #[test]
    fn certificate_binders_reuse_exact_fresh_levels() {
        let mut env = crate::env::Env::default();
        let prop = env.store.sort(0);
        let mut tc = TypeChecker::new(
            &mut env,
            crate::tc::Options {
                unfold_theorems: false,
            },
        );
        let mut r = Recording::for_certificate();
        let (x, level) = r.proof_binder(&mut tc, prop, &[prop]).unwrap();
        assert_eq!(level, 0);
        let (y, above) = r.proof_binder(&mut tc, prop, &[x]).unwrap();
        assert_eq!(above, 1);
        assert_ne!(x, y);
        let other = r.fresh(&mut tc, prop, level).unwrap();
        assert_eq!(r.proof_binder(&mut tc, prop, &[other]).unwrap(), (y, above));
    }

    /// Bus arguments read directly from the projection and the schema, with the objects met.
    fn direct(event: &RecordedRule) -> R<Option<(&'static str, Vec<u64>)>> {
        let row = &event.instance;
        let Some((bus, names)) = super::super::projection_key::projection(&row.rule) else {
            return Ok(None);
        };
        let schema = vlean_cert::schema::catalog().rule(&row.rule).unwrap();
        let mut args = Vec::new();
        for &name in names {
            let value = |term: &str| match row.fields.get(term) {
                Some(Field::Integer(n)) => *n,
                _ => term.parse().unwrap(),
            };
            match row.fields.get(name) {
                Some(Field::Integer(n)) => {
                    let sort = match schema.fields.get(name) {
                        Some(FieldType::Expression) => Sort::Expr,
                        Some(FieldType::Level) => Sort::Level,
                        Some(FieldType::ExpressionArray) => Sort::ExprArray,
                        Some(FieldType::LevelArray) => Sort::LevelArray,
                        _ => {
                            args.push(*n);
                            continue;
                        }
                    };
                    args.push(tagged(sort, event.field_scope(name)?, *n));
                }
                Some(Field::Digest(d)) => args.extend(d.iter().map(|&x| u64::from(x))),
                Some(Field::Digests(ds)) => args.extend(ds.iter().flatten().map(|&x| u64::from(x))),
                None => args.push(match name.split_once('+') {
                    Some((a, b)) => value(a)
                        .checked_add(value(b))
                        .ok_or_else(|| KernelError::operational("fact index overflow".into()))?,
                    None => value(name),
                }),
            }
        }
        Ok(Some((bus, args)))
    }

    fn tagged(sort: Sort, scope: &[N], raw: u64) -> u64 {
        raw ^ (sort as u64 + 1) << 60 ^ u64::from(scope[0]) << 50
    }

    #[test]
    fn planned_conclusions_agree_with_the_projections_on_every_rule() {
        let mut buses = std::collections::HashMap::new();
        let (mut sources, mut overflows, mut digests) = (0, 0, 0);
        for schema in &vlean_cert::schema::catalog().rules {
            for last in [false, true] {
                let mut event = RecordedRule {
                    instance: RuleInstance {
                        rule: schema.rule.clone(),
                        fields: Default::default(),
                        rank: None,
                    },
                    scope: vec![1],
                    source_scope: Some(vec![2]),
                };
                let fields = &mut event.instance.fields;
                for (i, (name, ty)) in schema.fields.iter().enumerate() {
                    let i = i as u32;
                    let value = match ty {
                        FieldType::Digest => Field::Digest([i; 8]),
                        FieldType::Digests => Field::Digests(vec![[i; 8], [i + 1; 8]]),
                        _ if last => Field::Integer(u64::MAX),
                        _ => Field::Integer(100 + u64::from(i)),
                    };
                    fields.insert(name.clone(), value);
                }
                for i in 0..schema.premises.len() {
                    fields.insert(format!("premise_{i}_rank"), Field::Integer(7 + i as u64));
                }
                let mut planned = |event: &RecordedRule| {
                    conclusion(&event.instance, |object, raw| {
                        let scope = event.field_scope(object.name)?;
                        assert_eq!(object.source, scope == [2]);
                        sources += usize::from(object.source);
                        Ok(tagged(object.sort, scope, raw))
                    })
                };
                match (planned(&event), direct(&event)) {
                    (Ok(None), Ok(None)) => (),
                    (Ok(Some(fact)), Ok(Some((bus, args)))) => {
                        assert_eq!(fact.args.as_slice(), args, "{}", schema.rule);
                        assert_eq!(fact, Fact::of(fact.bus, &args));
                        assert_eq!(*buses.entry(bus).or_insert(fact.bus), fact.bus);
                        digests += usize::from(args.len() >= 8);
                    }
                    (Err(a), Err(b)) => {
                        assert_eq!(a.0, b.0, "{}", schema.rule);
                        overflows += 1;
                    }
                    (a, b) => panic!("{}: {a:?} differs from {b:?}", schema.rule),
                }
            }
        }
        assert!(sources > 0 && overflows > 0 && digests > 0);
        let numbers: HashSet<_> = buses.values().copied().collect();
        assert_eq!(numbers.len(), buses.len(), "two buses share a number");
        for (i, name) in Bus::NAMED.iter().enumerate() {
            assert_eq!(buses[name], Bus(i as u16));
        }
    }

    #[test]
    fn facts_are_distinct_across_lengths_buses_and_the_inline_limit() {
        let values: Vec<u64> = vec![0; 2 * INLINE];
        let mut facts = HashSet::new();
        for bus in [Bus::CHECK, Bus::INFER] {
            for len in 0..=values.len() {
                let fact = Fact::of(bus, &values[..len]);
                assert_eq!(matches!(fact.args, Args::Inline(..)), len <= INLINE);
                assert_eq!(fact.args.as_slice(), &values[..len]);
                assert!(facts.insert(fact.clone()));
                assert!(facts.contains(&fact));
            }
        }
        // Equal hashes alone never identify two facts.
        let mut forged = Fact::of(Bus::CHECK, &[1, 2]);
        let other = Fact::of(Bus::CHECK, &[1, 3]);
        forged.hash = other.hash;
        assert_ne!(forged, other);
    }

    #[test]
    fn a_missing_source_scope_is_an_error_and_not_the_target_scope() {
        let mut env = crate::env::Env::default();
        let u = env.store.levels.param(17);
        let data = Inputs {
            store: &env.store,
            locals: &Default::default(),
            openings: &Default::default(),
            expressions: &[None],
            levels: &[None],
        };
        let mut event = RecordedRule {
            instance: RuleInstance {
                rule: "linstl-zero".into(),
                fields: [("l", u.into()), ("us", 0)]
                    .into_iter()
                    .map(|(name, id)| (name.to_string(), Field::Integer(id)))
                    .collect(),
                rank: None,
            },
            scope: vec![17],
            source_scope: None,
        };
        let mut providers = Providers::default();
        let error = providers.fact(&event, &data).unwrap_err();
        assert_eq!(error.0, "missing source parameter scope");
        event.source_scope = Some(vec![17]);
        assert!(providers.fact(&event, &data).unwrap().is_some());
    }

    #[test]
    fn every_catalogue_rule_has_a_provider_policy() {
        for schema in &vlean_cert::schema::catalog().rules {
            let name = schema.rule.as_str();
            let published = matches!(
                name,
                "digest"
                    | "ldigest"
                    | "ladigest"
                    | "adm-axiom"
                    | "adm-def"
                    | "adm-thm"
                    | "adm-opaque"
                    | "adm-empty"
                    | "adm-direct"
                    | "adm-direct-prop"
                    | "recursor-rule"
                    | "recursor-direct-rule"
                    | "ctor-parent"
                    | "block-spec-prefix"
                    | "nested-stage"
                    | "admission-span"
                    | "inductive-interfaces"
                    | "adm-family-type"
                    | "adm-family"
                    | "family-ctor"
                    | "adm-family-block"
                    | "adm-quot-type"
                    | "adm-quot-mk"
                    | "adm-quot-lift"
                    | "adm-quot-ind"
            ) || name.starts_with("np-");
            assert_eq!(
                super::super::projection_key::projection(name).is_none(),
                published,
                "{name}"
            );
        }
    }
}
