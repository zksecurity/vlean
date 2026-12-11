//! Rows emitted from real certificates (`vlean_trace::nested_public::emit`), checked here: for
//! nested blocks of `tests/lean/NestedAdmission.lean` the producer's certificate is emitted through
//! [`Driven`] into [`Rows`] over a certificate that imports the block's constants, the facts of
//! families that do not emit yet are stated by hand, and the rows replay in `vlean-refcheck` and
//! pass the AIR debugger.
use std::collections::{BTreeSet, HashMap};

use vlean_circuit::rule::nested_public::contract::DECLS;
use vlean_trace::env::{ConstKind, Declaration};
use vlean_trace::nested_public::emit::{self, Id, Sink};
use vlean_trace::nested_public::{produce, Produced};

use super::*;

const NESTED_ADMISSION: &str = include_str!("../../../../../../tests/lean/NestedAdmission.ndjson");

/// The emission interface over the harness's rows: nodes are interned by [`Rows`], constants are
/// the slots of the imported certificate.
pub(crate) struct Driven<'r> {
    pub(crate) rows: &'r mut Rows,
    pub(crate) slots: HashMap<u64, Id>,
}

impl Sink for Driven<'_> {
    fn level(&mut self, node: LevelNode) -> Id {
        match node {
            LevelNode::Zero => self.rows.zero(),
            LevelNode::Param { index } => self.rows.param(index),
            LevelNode::Succ { level } => self.rows.succ(level),
            LevelNode::Max { left, right } => self.rows.max(left, right),
            LevelNode::Imax { left, right } => self.rows.imax(left, right),
        }
    }

    fn expr(&mut self, node: ExprNode) -> Id {
        self.rows.node(node)
    }

    fn expr_array(&mut self, entries: &[Id]) -> Id {
        self.rows.exprs(entries)
    }

    fn level_array(&mut self, entries: &[Id]) -> Id {
        self.rows.levels(entries)
    }

    fn slot(&mut self, name: u64) -> Id {
        self.slots[&name]
    }

    fn row(&mut self, rule: &str, fields: &[(&str, u64)], rank: Option<u64>) {
        match rank {
            Some(rank) => self.rows.ranked(rule, rank, fields),
            None => self.rows.row(rule, fields),
        };
    }
}

/// The producer's certificate of the nested block named `block` in the export `source`, and the
/// rows of a certificate that imports every constant its views resolve, with their slots.
pub(crate) fn certified(source: &str, block: &str) -> (Produced, Rows, HashMap<u64, Id>) {
    let mut importer = vlean_import::Import::new();
    importer.read(Cursor::new(source)).unwrap();
    let (mut env, decls) = env::load(Cursor::new(source)).unwrap();
    let boundary = Boundary::from_export(&env, &decls, &mut importer).unwrap();
    let mut produced = None;
    for d in decls {
        match d {
            Declaration::Simple(c) => env.add(c),
            Declaration::Inductive { types, ctors, recs } => {
                let nested = types.iter().any(
                    |t| matches!(t.kind, ConstKind::Induct { num_nested, .. } if num_nested > 0),
                );
                if nested && env.name_string(types[0].name) == block {
                    produced = Some(produce(&env, &types, &ctors, &recs).unwrap());
                }
                for c in types.into_iter().chain(ctors).chain(recs) {
                    env.add(c);
                }
            }
        }
    }
    let x = produced.unwrap_or_else(|| panic!("no nested block {block}"));
    let names: Vec<_> = emit::constants(&x).into_iter().map(|n| n as _).collect();
    let (cert, slots) = vlean_trace::certificate::import_only(&env, &boundary, &names).unwrap();
    let slots = slots
        .into_iter()
        .map(|(n, id)| (u64::from(n), id))
        .collect();
    (x, Rows::from_certificate(cert), slots)
}

/// Emit the rows of `families` for `block` into `rows`, state the facts of the families that do
/// not emit yet by hand, and return their buses.
pub(crate) fn emitted(
    x: &Produced,
    rows: &mut Rows,
    slots: HashMap<u64, Id>,
    families: &[&str],
) -> BTreeSet<&'static str> {
    // The block is the next admission after the imports.
    let mut driven = Driven {
        rows: &mut *rows,
        slots,
    };
    let assumed = emit::emit(&mut driven, x, 1, 1, families).unwrap();
    let mut buses = BTreeSet::new();
    for (bus, values) in assumed {
        let decl = DECLS.iter().find(|d| d.name == bus).unwrap();
        rows.assume(decl.bus, &values);
        buses.insert(bus);
    }
    buses
}

/// The repository counterparts of the Lean nested examples.
const BLOCKS: [&str; 6] = [
    "Rose",
    "ArrayRose",
    "Layers",
    "RankedRose",
    "LeftNested",
    "ReflexiveRose",
];

/// The other nested blocks of `NestedAdmission` (`NestedAxiom` is left out: the harness does not
/// merge axiom sets; `LetRose` and `SpecialRose` until `compare` has `scalar-head`'s right arm,
/// N2 v2.6: their comparisons take it, with a proof head on the left).
const MORE_BLOCKS: [&str; 11] = [
    "NestedProp",
    "TwoParameters",
    "LevelZero",
    "LevelSame",
    "LevelUnit",
    "LevelAbsorb",
    "LevelOffset",
    "LevelZeroMax",
    "LevelZeroRight",
    "SiteRose",
    "Repeated",
];

/// The nested blocks of the repository's other inputs.
const OTHER_INPUTS: [(&str, &str); 9] = [
    (
        include_str!("../../../../../../tests/lean/NestedConstructorNames.ndjson"),
        "T",
    ),
    (
        include_str!("../../../../../../tests/lean/NestedShadowCapture.ndjson"),
        "CapT",
    ),
    (
        include_str!("../../../../../../tests/lean/NestedShadowCapture.ndjson"),
        "CapT2",
    ),
    (
        include_str!("../../../../../../tests/lean/NestedSharedFamily.ndjson"),
        "ShT1",
    ),
    (
        include_str!("../../../../../../tests/lean/NestedSharedFamily.ndjson"),
        "ShT2",
    ),
    (
        include_str!("../../../../../../tests/lean/NestedTwins.ndjson"),
        "TwinA",
    ),
    (
        include_str!("../../../../../../tests/lean/NestedTwins.ndjson"),
        "TwinB",
    ),
    (
        include_str!("../../../../../../tests/lean/NestedTwins.ndjson"),
        "Outer",
    ),
    (
        include_str!("../../../../../../tests/lean/NestedTwins.ndjson"),
        "UsesRose",
    ),
];

/// The facts of the families that do not emit yet, stated by hand: `shift` (`NpInst1`, `NpAbs1`,
/// `NpLInst`), `occur` (`NpLpIn`), `view` (`NpViewAny`, `NpStage`) and `header` (`NpHdr`).
const STATED: [&str; 7] = [
    "NpAbs1",
    "NpHdr",
    "NpInst1",
    "NpLInst",
    "NpLpIn",
    "NpStage",
    "NpViewAny",
];

/// The `compare`, `infer` and `level` rules the repository's nested blocks reach. The others need
/// derivations no input has: `∀` telescopes, stream comparisons (a stored recursor type or rule
/// that differs from the generated one), wrappers, aliases, definition paths, β, and literals; the
/// rigid and `let` rules only `LetRose` and `SpecialRose` reach. Their level comparisons are
/// equal after `simplify`; [`level_rows_of_generated_calls_are_accepted`] reaches the rest of
/// `level`.
const REACHED: [&str; 27] = [
    "np-compare-at",
    "np-compare-cmp-scalar",
    "np-compare-ls-pi",
    "np-compare-ls-refl",
    "np-compare-ls-sort",
    "np-compare-scalar-levels",
    "np-infer-app",
    "np-infer-const",
    "np-infer-fvar",
    "np-infer-hn",
    "np-infer-hr-refl",
    "np-infer-inert-family",
    "np-infer-inert-fvar",
    "np-infer-inert-pi",
    "np-infer-inert-sort",
    "np-infer-lam",
    "np-infer-norm-hn",
    "np-infer-pi",
    "np-infer-sort",
    "np-infer-spine-cons",
    "np-infer-spine-nil",
    "np-level-comb-succ",
    "np-level-comb-zl",
    "np-level-eq-simp",
    "np-level-simp-max",
    "np-level-simp-succ",
    "np-level-simp-zero",
];

/// The `compare`, `infer` and `level` rows of every nested block of the repository's inputs (but
/// `NestedAxiom` and `Lean.Syntax`) replay in `vlean-refcheck` and pass the AIR debugger, with the
/// facts of the families that do not emit yet stated by hand.
#[test]
fn compare_infer_and_level_rows_of_the_nested_examples_are_accepted() {
    let m = Mutations::new();
    let blocks = BLOCKS
        .into_iter()
        .chain(MORE_BLOCKS)
        .map(|b| (NESTED_ADMISSION, b))
        .chain(OTHER_INPUTS);
    let (mut reached, mut stated) = (BTreeSet::new(), BTreeSet::new());
    for (source, block) in blocks {
        let (x, mut rows, slots) = certified(source, block);
        let before = rows.certificate().rules.len();
        stated.extend(emitted(
            &x,
            &mut rows,
            slots,
            &["compare", "infer", "level"],
        ));
        reached.extend(
            rows.certificate().rules[before..]
                .iter()
                .filter(|r| r.rule.starts_with("np-"))
                .map(|r| r.rule.clone()),
        );
        rows.accept(&m);
    }
    assert_eq!(stated, BTreeSet::from(STATED));
    assert_eq!(reached, REACHED.map(String::from).into());
}

/// A deterministic generator of small judged levels over the universe names `ns`.
struct Levels(u64);

impl Levels {
    fn next(&mut self, n: u64) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0 % n
    }

    fn level(&mut self, ns: &[u64], depth: u32) -> Level {
        use vlean_conleche::level::{imax, max, param, succ, Level as L};
        let pick = if depth == 0 {
            self.next(2)
        } else {
            self.next(7)
        };
        match pick {
            0 => L::Zero,
            1 => param(ns[self.next(ns.len() as u64) as usize]),
            2 => succ(self.level(ns, depth - 1)),
            3 => max(self.level(ns, depth - 1), self.level(ns, depth - 1)),
            4 => {
                // `imax _ (param p)`: `imaxRules`' `byCases` arms.
                let p = param(ns[self.next(ns.len() as u64) as usize]);
                imax(self.level(ns, depth - 1), p)
            }
            _ => imax(self.level(ns, depth - 1), self.level(ns, depth - 1)),
        }
    }
}

type Level = vlean_conleche::level::Level;

/// The number of `level` rules: the generated calls reach each.
const LEVEL_RULES: usize = 85;

/// The `level` rows of generated calls (`isEquiv`, `leqCore` at small fuel, structural
/// disequality, substitution, `isEquivList`, `lvlEq`) over the universe names of `TwoParameters`
/// replay in `vlean-refcheck` and pass the AIR debugger with no fact stated by hand, and reach
/// every `level` rule.
#[test]
fn level_rows_of_generated_calls_are_accepted() {
    use emit::level as lv;
    use vlean_conleche::expr as ce;
    let m = Mutations::new();
    let (x, mut rows, slots) = certified(NESTED_ADMISSION, "TwoParameters");
    let before = rows.certificate().rules.len();
    let c = x.p.original.members[0].former.index;
    {
        let mut driven = Driven {
            rows: &mut rows,
            slots,
        };
        let mut cx = emit::Cx::new(&mut driven, &x, 1, 1);
        let ns = cx.a2().to_vec();
        let mut g = Levels(0x9e37_79b9_7f4a_7c15);
        for _ in 0..200 {
            let (a, b) = (g.level(&ns, 3), g.level(&ns, 3));
            lv::cl_eq(&mut cx, &a, &b);
            lv::cl_eq(&mut cx, &a, &a);
            for f in 0..4 {
                for d in -1..=1 {
                    lv::cl_leq(&mut cx, f, &a, &b, d);
                    lv::cl_leq(&mut cx, f, &a, &a, d);
                }
            }
            if a != b {
                use vlean_conleche::level::max;
                lv::cl_neq(&mut cx, &a, &b);
                lv::cl_neq(
                    &mut cx,
                    &max(a.clone(), a.clone()),
                    &max(a.clone(), b.clone()),
                );
                lv::lv_neq_a(&mut cx, &[a.clone(), b.clone()], &[a.clone(), a.clone()]);
                lv::lv_neq_a(&mut cx, std::slice::from_ref(&a), &[b.clone(), a.clone()]);
            }
            lv::lv_neq_a(&mut cx, &[], std::slice::from_ref(&a));
            lv::lv_neq_a(&mut cx, std::slice::from_ref(&a), &[]);
            lv::cl_eq_l(&mut cx, &[a.clone(), b.clone()], &[b.clone(), a.clone()]);
            lv::cl_eq_l(&mut cx, std::slice::from_ref(&a), &[a.clone(), b.clone()]);
            lv::cl_eq_l(&mut cx, &[a.clone(), b.clone()], std::slice::from_ref(&a));
            lv::cl_never(&mut cx, &a);
            // Positional substitution of a level over the names `ns` by fewer images than names.
            let us: Vec<Id> = [&b, &a].map(|u| cx.l(u)).to_vec();
            lv::l_subst_a(&mut cx, &ns, &[a.clone(), b.clone()], &us);
            // `lvlEq` on terms whose levels are equivalent.
            let s = vlean_conleche::level::simplify(&a);
            let (sa, ss) = (ce::sort(a.clone()), ce::sort(s.clone()));
            let pairs = [
                (sa.clone(), ss.clone()),
                (ce::cnst(c, vec![a.clone()]), ce::cnst(c, vec![s.clone()])),
                (
                    ce::app(sa.clone(), sa.clone()),
                    ce::app(ss.clone(), ss.clone()),
                ),
                (
                    ce::lam(sa.clone(), sa.clone()),
                    ce::lam(ss.clone(), ss.clone()),
                ),
                (
                    ce::pi(sa.clone(), sa.clone()),
                    ce::pi(ss.clone(), ss.clone()),
                ),
                (
                    ce::let_e(sa.clone(), sa.clone(), sa.clone()),
                    ce::let_e(ss.clone(), ss.clone(), ss.clone()),
                ),
                (ce::proj(c, 0, sa.clone()), ce::proj(c, 0, ss.clone())),
            ];
            for (y, z) in pairs {
                if ce::lvl_eq(&y, &z) {
                    lv::lvl_eq(&mut cx, &y, &z);
                }
            }
        }
        assert!(cx.assumed().is_empty());
    }
    let reached: BTreeSet<String> = rows.certificate().rules[before..]
        .iter()
        .filter(|r| r.rule.starts_with("np-level-"))
        .map(|r| r.rule.clone())
        .collect();
    rows.accept(&m);
    assert_eq!(reached.len(), LEVEL_RULES, "{reached:?}");
}
