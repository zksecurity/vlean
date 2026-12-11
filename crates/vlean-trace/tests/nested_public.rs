//! The nested public producer on every nested block of the repository's inputs: each block either
//! yields a certificate that `check_relaxed` accepts, or is declined at the pinned step or premise.

use vlean_conleche::check::check_relaxed;
use vlean_conleche::context;
use vlean_conleche::level::Level;
use vlean_trace::env::{load, ConstKind, Declaration, Env};
use vlean_trace::nested_public::{produce, Produced};

const INPUTS: [(&str, &[u8]); 10] = [
    (
        "NestedAdmission",
        include_bytes!("../../../tests/lean/NestedAdmission.ndjson"),
    ),
    (
        "NestedConstructorNames",
        include_bytes!("../../../tests/lean/NestedConstructorNames.ndjson"),
    ),
    (
        "NestedNames",
        include_bytes!("../../../tests/lean/NestedNames.ndjson"),
    ),
    (
        "NestedShadowCapture",
        include_bytes!("../../../tests/lean/NestedShadowCapture.ndjson"),
    ),
    (
        "NestedSharedFamily",
        include_bytes!("../../../tests/lean/NestedSharedFamily.ndjson"),
    ),
    (
        "NestedTwins",
        include_bytes!("../../../tests/lean/NestedTwins.ndjson"),
    ),
    (
        "KernelNames",
        include_bytes!("../../../tests/lean/KernelNames.ndjson"),
    ),
    (
        "InitSelected",
        include_bytes!("../../../tests/lean/InitSelected.ndjson"),
    ),
    (
        "NestedProducerShapes",
        include_bytes!("../../../tests/lean/NestedProducerShapes.ndjson"),
    ),
    (
        "NestedCoverage",
        include_bytes!("../../../tests/lean/NestedCoverage.ndjson"),
    ),
];

/// Per input, its nested blocks and the producer's verdict ("accepted" or the declining step or
/// premise with the reason). `NestedNames` nests only through an opaque constant and
/// `InitSelected` selects no nested block, so neither has a nested block.
const EXPECTED: &[(&str, &str, &str)] = &[
    ("NestedAdmission", "Rose", "accepted"),
    ("NestedAdmission", "ArrayRose", "accepted"),
    ("NestedAdmission", "Layers", "accepted"),
    ("NestedAdmission", "Repeated", "accepted"),
    ("NestedAdmission", "RankedRose", "accepted"),
    ("NestedAdmission", "LeftNested", "accepted"),
    ("NestedAdmission", "ReflexiveRose", "accepted"),
    ("NestedAdmission", "NestedProp", "accepted"),
    ("NestedAdmission", "TwoParameters", "accepted"),
    ("NestedAdmission", "NestedAxiom", "accepted"),
    ("NestedAdmission", "LevelZero", "accepted"),
    ("NestedAdmission", "LevelSame", "accepted"),
    ("NestedAdmission", "LevelUnit", "accepted"),
    ("NestedAdmission", "LevelAbsorb", "accepted"),
    ("NestedAdmission", "LevelOffset", "accepted"),
    ("NestedAdmission", "LevelZeroMax", "accepted"),
    ("NestedAdmission", "LevelZeroRight", "accepted"),
    ("NestedAdmission", "SiteRose", "accepted"),
    ("NestedAdmission", "LetRose", "accepted"),
    ("NestedAdmission", "SpecialRose", "accepted"),
    ("NestedConstructorNames", "T", "accepted"),
    ("NestedShadowCapture", "CapT", "accepted"),
    ("NestedShadowCapture", "CapT2", "accepted"),
    ("NestedSharedFamily", "ShT1", "accepted"),
    ("NestedSharedFamily", "ShT2", "accepted"),
    ("NestedTwins", "Rose", "accepted"),
    ("NestedTwins", "TwinA", "accepted"),
    ("NestedTwins", "TwinB", "accepted"),
    ("NestedTwins", "Outer", "accepted"),
    ("NestedTwins", "UsesRose", "accepted"),
    ("KernelNames", "Lean.Syntax", "accepted"),
    ("NestedProducerShapes", "IdxRose", "accepted"),
    (
        "NestedProducerShapes",
        "OptRose",
        r#"premise C("streamTyped", [0], Some(J("InferAt", "sort", "conclusion")))"#,
    ),
    ("NestedProducerShapes", "DepRose", "accepted"),
    ("NestedProducerShapes", "ParRose", "accepted"),
    ("NestedProducerShapes", "DirRose", "accepted"),
    ("NestedProducerShapes", "VoidRose", "accepted"),
    ("NestedCoverage", "DeepRose", "accepted"),
    ("NestedCoverage", "StrRose", "accepted"),
    ("NestedCoverage", "NatRose", "accepted"),
];

/// Calls `f` on every nested block of `input` with the producer's result, in export order.
pub fn each_nested_block(
    input: &[u8],
    mut f: impl FnMut(&Env, String, Result<Produced, vlean_trace::nested_public::Declined>),
) {
    let (mut env, decls): (Env, _) = load(input).unwrap();
    for d in decls {
        match d {
            Declaration::Simple(c) => env.add(c),
            Declaration::Inductive { types, ctors, recs } => {
                let nested = types.iter().any(
                    |t| matches!(t.kind, ConstKind::Induct { num_nested, .. } if num_nested > 0),
                );
                if nested {
                    let name = env.name_string(types[0].name);
                    let r = produce(&env, &types, &ctors, &recs);
                    f(&env, name, r);
                }
                for c in types.into_iter().chain(ctors).chain(recs) {
                    env.add(c);
                }
            }
        }
    }
}

/// The accepted certificate publishes the block, and the checker rejects it once its witness's
/// sort or its root walk is changed, so the acceptance is not vacuous.
fn controls(name: &str, x: &Produced) {
    assert_eq!(
        x.after,
        x.p.published(&x.before, &context::no_roles),
        "{name}"
    );
    let mut w = x.w.clone();
    w.sort = Level::Succ(Box::new(w.sort));
    assert!(
        check_relaxed(&x.h, &x.before, &x.p, &x.src, &w, &x.t).is_err(),
        "{name}: a changed sort"
    );
    let mut t = x.t.clone();
    t.root.walks.clear();
    assert!(
        check_relaxed(&x.h, &x.before, &x.p, &x.src, &x.w, &t).is_err(),
        "{name}: an empty root walk"
    );
}

#[test]
fn every_repository_nested_block_is_certified_or_declined_at_its_pinned_premise() {
    let mut table = vec![];
    for (file, bytes) in INPUTS {
        each_nested_block(bytes, |_, name, r| {
            let v = match r {
                Ok(x) => {
                    controls(&name, &x);
                    "accepted".to_string()
                }
                Err(e) => e.to_string(),
            };
            table.push((file.to_string(), name, v));
        });
    }
    let expected: Vec<(String, String, String)> = EXPECTED
        .iter()
        .map(|(a, b, c)| (a.to_string(), b.to_string(), c.to_string()))
        .collect();
    assert_eq!(table, expected);
}
