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
/// merge axiom sets; `LetRose` and `SpecialRose` too, until `np-compare-scalar-head` has the arm
/// `false || b` of its `nonProofHead` disjunction, which their derivations take: contract issue
/// `infer-compare | NpNonProof / np-compare-scalar-head`).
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

/// The facts of the families that do not emit yet, stated by hand: `level` (`ClEq`, `NpLSubst`,
/// `NpLSubstA`), `occur` (`NpLpIn`), `view` (`NpViewAny`, `NpStage`) and `header` (`NpHdr`).
const STATED: [&str; 7] = [
    "ClEq",
    "NpHdr",
    "NpLSubst",
    "NpLSubstA",
    "NpLpIn",
    "NpStage",
    "NpViewAny",
];

/// The rules the repository's nested blocks reach. The others need derivations no input has
/// (`compare`/`infer`: `∀` telescopes, stream comparisons, wrappers, aliases, definition paths, β,
/// literals; `shift`: `instantiateList`, which only `∀` telescopes read, and `.bvar` above the
/// cutoff).
const REACHED: [&str; 43] = [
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
    "np-shift-abs1-app",
    "np-shift-abs1-bvar",
    "np-shift-abs1-const",
    "np-shift-abs1-hit",
    "np-shift-abs1-keep",
    "np-shift-abs1-lam",
    "np-shift-abs1-pi",
    "np-shift-abs1-sort",
    "np-shift-inst1-app",
    "np-shift-inst1-below",
    "np-shift-inst1-const",
    "np-shift-inst1-eq",
    "np-shift-inst1-fvar",
    "np-shift-inst1-lam",
    "np-shift-inst1-pi",
    "np-shift-inst1-sort",
    "np-shift-linst-app",
    "np-shift-linst-bvar",
    "np-shift-linst-const",
    "np-shift-linst-lam",
    "np-shift-linst-pi",
    "np-shift-linst-sort",
];

/// The `compare` and `infer` rows of every nested block of the repository's inputs (but
/// `NestedAxiom` and `Lean.Syntax`) replay in `vlean-refcheck` and pass the AIR debugger, with the
/// facts of the families that do not emit yet stated by hand.
#[test]
fn compare_and_infer_rows_of_the_nested_examples_are_accepted() {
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
            &["shift", "apps", "tele", "infer", "compare"],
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
