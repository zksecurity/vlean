//! Inductive declarations the kernel rejects, built on honest fixtures (`DESIGN.md` section 11.10).
//! Each case names the port check that rejects it and the lenient switches that let the port
//! carry on past that check.

use super::{
    export::{Block, Export},
    Check::{self, *},
};
use crate::env::{ConstInfo, ConstKind, Env};

pub const INDUCTIVES: &str = include_str!("../../../../tests/lean/InductiveAdmission.ndjson");

/// A bad declaration and how the port rejects it.
pub struct Case {
    pub name: &'static str,
    /// The declaration, in Lean-like syntax, on one line.
    pub declaration: &'static str,
    /// The kernel check it violates, with its C++ function in `kernel/inductive.cpp`.
    pub violates: &'static str,
    /// A substring of the ordinary port's error, or `None` for a positive control that the
    /// kernel accepts.
    pub control: Option<&'static str>,
    /// The lenient switches under which the tracer attempts a certificate.
    pub skip: &'static [Check],
    /// The export: an honest fixture with the bad block appended last.
    pub build: fn(&[Check]) -> Built,
}

/// An export with a block appended last, and whether the lenient port generated its recursors
/// (otherwise the block has placeholder recursors, enough for the control).
pub struct Built {
    pub text: String,
    pub generation: Result<(), String>,
}

fn appended(defs: &[(&str, &[&str], &str, &str)], block: Block, skip: &[Check]) -> Built {
    let fresh = || {
        let mut x = Export::new(INDUCTIVES);
        for (name, universes, ty, value) in defs {
            x.def(name, universes, ty, value);
        }
        x
    };
    let mut x = fresh();
    match x.block(&block, skip, |_, _| ()) {
        Ok(_) => Built {
            text: x.text(),
            generation: Ok(()),
        },
        Err(error) => {
            let mut x = fresh();
            x.draft(&block);
            Built {
                text: x.text(),
                generation: Err(error),
            }
        }
    }
}

fn single<'a>(
    universes: &'a [&'a str],
    params: u64,
    name: &'a str,
    ty: &'a str,
    ctors: Vec<(&'a str, &'a str)>,
) -> Block<'a> {
    Block {
        universes,
        params,
        types: vec![(name, ty, ctors)],
        nested: 0,
    }
}

fn build(block: Block, skip: &[Check]) -> Built {
    appended(&[], block, skip)
}

fn with_defs(defs: &[(&str, &[&str], &str, &str)], block: Block, skip: &[Check]) -> Built {
    appended(defs, block, skip)
}

/// An honest block whose generated recursor is edited before export.
fn edited(block: Block, edit: impl FnOnce(&mut Env, &mut Vec<ConstInfo>)) -> Built {
    let mut x = Export::new(INDUCTIVES);
    let generation = x.block(&block, &[], edit).map(drop);
    Built {
        text: x.text(),
        generation,
    }
}

fn rec_counts(recs: &mut [ConstInfo], f: impl Fn(&mut u32, &mut u32, &mut u32, &mut bool)) {
    for rec in recs {
        if let ConstKind::Rec {
            num_indices,
            num_motives,
            num_minors,
            k,
            ..
        } = &mut rec.kind
        {
            f(num_indices, num_motives, num_minors, k);
        }
    }
}

/// `inductive Tree | node : List Tree → Tree`, which the kernel accepts.
fn honest_tree() -> Block<'static> {
    Block {
        universes: &[],
        params: 0,
        types: vec![("Tree", "Type", vec![("Tree.node", "List.{0} Tree → Tree")])],
        nested: 1,
    }
}

fn honest_pair() -> Block<'static> {
    single(
        &[],
        0,
        "Good",
        "Type",
        vec![("Good.base", "Good"), ("Good.next", "Good → Good")],
    )
}

pub fn cases() -> Vec<Case> {
    vec![
        Case {
            name: "negative_occurrence",
            declaration: "inductive Bad : Type | mk : (Bad → Nat) → Bad",
            violates: "strict positivity (`check_positivity`)",
            control: Some("non positive occurrence"),
            skip: &[Positivity],
            build: |skip| {
                build(
                    single(&[], 0, "Bad", "Type", vec![("Bad.mk", "(Bad → Nat) → Bad")]),
                    skip,
                )
            },
        },
        Case {
            name: "negative_occurrence_two_arrows_deep",
            declaration: "inductive Bad : Type | mk : ((Bad → Nat) → Nat) → Bad",
            violates: "strict positivity (`check_positivity`)",
            control: Some("non positive occurrence"),
            skip: &[Positivity],
            build: |skip| {
                build(
                    single(
                        &[],
                        0,
                        "Bad",
                        "Type",
                        vec![("Bad.mk", "((Bad → Nat) → Nat) → Bad")],
                    ),
                    skip,
                )
            },
        },
        Case {
            name: "negative_occurrence_under_definition",
            declaration: "def Neg (A : Type) := A → Nat; inductive Bad : Type | mk : Neg Bad → Bad",
            violates: "strict positivity after head reduction (`check_positivity`, `whnf`)",
            control: Some("non positive occurrence"),
            skip: &[Positivity],
            build: |skip| {
                with_defs(
                    &[("Neg", &[], "Type → Type", "fun (A : Type) => A → Nat")],
                    single(&[], 0, "Bad", "Type", vec![("Bad.mk", "Neg Bad → Bad")]),
                    skip,
                )
            },
        },
        Case {
            name: "positive_occurrence_under_definition",
            declaration: "def Pos (A : Type) := Nat → A; inductive Good : Type | mk : Pos Good → Good",
            violates: "none: positive after head reduction (positive control)",
            control: None,
            skip: &[],
            build: |_| {
                with_defs(
                    &[("Pos", &[], "Type → Type", "fun (A : Type) => Nat → A")],
                    single(&[], 0, "Good", "Type", vec![("Good.mk", "Pos Good → Good")]),
                    &[],
                )
            },
        },
        Case {
            name: "occurrence_in_result_index",
            declaration: "inductive Bad : Type → Type | mk : Bad (Bad Nat)",
            violates: "constructor result `is_valid_ind_app` (block-free indices, `check_constructors`)",
            control: Some("invalid constructor return type"),
            skip: &[ConstructorResult],
            build: |skip| {
                build(
                    single(&[], 0, "Bad", "Type → Type", vec![("Bad.mk", "Bad (Bad Nat)")]),
                    skip,
                )
            },
        },
        Case {
            name: "occurrence_in_recursive_field_index",
            declaration: "inductive Bad : Type → Type | mk : Bad (Bad Nat) → Bad Nat",
            violates: "valid recursive occurrence (`check_positivity`, `is_valid_ind_app`)",
            control: Some("non valid occurrence"),
            skip: &[Positivity],
            build: |skip| {
                build(
                    single(
                        &[],
                        0,
                        "Bad",
                        "Type → Type",
                        vec![("Bad.mk", "Bad (Bad Nat) → Bad Nat")],
                    ),
                    skip,
                )
            },
        },
        Case {
            name: "non_uniform_parameter",
            declaration: "inductive Bad (A : Type) : Type | mk : Bad Nat → Bad A",
            violates: "uniform parameters (`check_uniform_ind_occs`, `check_positivity`)",
            control: Some("invalid occurrence of datatype being declared"),
            skip: &[UniformOccurrences, Positivity],
            build: |skip| {
                build(
                    single(
                        &[],
                        1,
                        "Bad",
                        "Type → Type",
                        vec![("Bad.mk", "(A : Type) → Bad Nat → Bad A")],
                    ),
                    skip,
                )
            },
        },
        Case {
            name: "constructor_returns_another_type",
            declaration: "inductive Bad : Type | mk : Nat",
            violates: "constructor result (`check_constructors`, `is_valid_ind_app`)",
            control: Some("invalid constructor return type"),
            skip: &[ConstructorResult],
            build: |skip| {
                build(
                    single(&[], 0, "Bad", "Type", vec![("Bad.mk", "Nat")]),
                    skip,
                )
            },
        },
        Case {
            name: "constructor_result_wrong_parameter",
            declaration: "inductive Bad (A : Type) : Type | mk : Bad Nat",
            violates: "uniform parameters and constructor result (`check_uniform_ind_occs`, `is_valid_ind_app`)",
            control: Some("invalid occurrence of datatype being declared"),
            skip: &[ConstructorResult, UniformOccurrences, RecursorRules],
            build: |skip| {
                build(
                    single(
                        &[],
                        1,
                        "Bad",
                        "Type → Type",
                        vec![("Bad.mk", "(A : Type) → Bad Nat")],
                    ),
                    skip,
                )
            },
        },
        Case {
            name: "constructor_result_too_few_arguments",
            declaration: "inductive Bad (A : Type) : Type | mk : Bad",
            violates: "constructor formation and result (`check_constructors`)",
            control: Some("invalid occurrence of datatype being declared"),
            skip: &[ConstructorFormation, ConstructorResult, UniformOccurrences, RecursorRules],
            build: |skip| {
                build(
                    single(&[], 1, "Bad", "Type → Type", vec![("Bad.mk", "(A : Type) → Bad")]),
                    skip,
                )
            },
        },
        Case {
            name: "field_universe_too_big",
            declaration: "inductive Bad : Type | mk : Type → Bad",
            violates: "field universe (`check_constructors`, `is_geq`)",
            control: Some("universe level too big"),
            skip: &[FieldUniverse],
            build: |skip| {
                build(
                    single(&[], 0, "Bad", "Type", vec![("Bad.mk", "Type → Bad")]),
                    skip,
                )
            },
        },
        Case {
            name: "field_universe_too_big_polymorphic",
            declaration: "inductive Bad.{u} : Type u | mk : Type u → Bad",
            violates: "field universe (`check_constructors`, `is_geq`)",
            control: Some("universe level too big"),
            skip: &[FieldUniverse],
            build: |skip| {
                build(
                    single(
                        &["u"],
                        0,
                        "Bad",
                        "Type u",
                        vec![("Bad.mk", "Type u → Bad.{u}")],
                    ),
                    skip,
                )
            },
        },
        // `imax (u+1) v` and `imax u v` are ordered for every assignment, but the kernel's
        // `is_geq` on normal forms does not derive it (Lean 4.36.0 rejects the block).
        Case {
            name: "field_universe_imax_parameter",
            declaration: "inductive I.{u,v} (α : Sort u) (β : Sort v) : Sort (imax (u+1) v) | mk : (α → β) → I α β",
            violates: "field universe (`check_constructors`, `is_geq` on normal forms)",
            control: Some("universe level too big"),
            skip: &[FieldUniverse],
            build: |skip| {
                build(
                    single(
                        &["u", "v"],
                        2,
                        "I",
                        "(α : Sort u) → (β : Sort v) → Sort (imax (u+1) v)",
                        vec![("I.mk", "(α : Sort u) → (β : Sort v) → (α → β) → I.{u,v} α β")],
                    ),
                    skip,
                )
            },
        },
        // Control: the same field in `Sort (max 1 u v)`, which the kernel accepts.
        Case {
            name: "field_universe_imax_parameter_control",
            declaration: "inductive I2.{u,v} (α : Sort u) (β : Sort v) : Sort (max 1 u v) | mk : (α → β) → I2 α β",
            violates: "nothing (positive control)",
            control: None,
            skip: &[],
            build: |skip| {
                build(
                    single(
                        &["u", "v"],
                        2,
                        "I2",
                        "(α : Sort u) → (β : Sort v) → Sort (max 1 (max u v))",
                        vec![("I2.mk", "(α : Sort u) → (β : Sort v) → (α → β) → I2.{u,v} α β")],
                    ),
                    skip,
                )
            },
        },
        Case {
            name: "mutual_field_universe_in_larger_sort",
            declaration: "mutual inductive A : Type | a : A; inductive B : Type 1 | b : Type → B end",
            violates: "same result universe and field universe (`check_inductive_types`, `check_constructors`)",
            control: Some("mutually inductive types must live in the same universe"),
            skip: &[MutualUniverse, FieldUniverse],
            build: |skip| {
                build(
                    Block {
                        universes: &[],
                        params: 0,
                        types: vec![
                            ("A", "Type", vec![("A.a", "A")]),
                            ("B", "Type 1", vec![("B.b", "Type → B")]),
                        ],
                        nested: 0,
                    },
                    skip,
                )
            },
        },
        Case {
            name: "mutual_different_sorts",
            declaration: "mutual inductive A : Type | a : B → A; inductive B : Prop | b : B end",
            violates: "same result universe (`check_inductive_types`)",
            control: Some("mutually inductive types must live in the same universe"),
            skip: &[MutualUniverse],
            build: |skip| {
                build(
                    Block {
                        universes: &[],
                        params: 0,
                        types: vec![
                            ("A", "Type", vec![("A.a", "B → A")]),
                            ("B", "Prop", vec![("B.b", "B")]),
                        ],
                        nested: 0,
                    },
                    skip,
                )
            },
        },
        Case {
            name: "type_not_a_sort",
            declaration: "inductive Bad : Nat (no constructors)",
            violates: "type formation ends in a sort (`check_inductive_types`, `ensure_sort`)",
            control: Some("type expected"),
            skip: &[TypeFormation, RecursorRules],
            build: |skip| build(single(&[], 0, "Bad", "Nat", vec![]), skip),
        },
        Case {
            name: "type_reduces_to_non_sort",
            declaration: "def NotSort := Nat → Nat; inductive Bad : NotSort | mk : Bad Nat.zero",
            violates: "type formation ends in a sort (`check_inductive_types`, `ensure_sort`)",
            control: Some("type expected"),
            skip: &[TypeFormation, RecursorRules],
            build: |skip| {
                with_defs(
                    &[("NotSort", &[], "Type", "Nat → Nat")],
                    single(&[], 0, "Bad", "NotSort", vec![]),
                    skip,
                )
            },
        },
        Case {
            name: "mutual_parameters_disagree",
            declaration: "mutual inductive A (n : Nat) : Type | a : A n; inductive B (b : Bool) : Type | b : B b end",
            violates: "parameter telescopes agree (`check_inductive_types`)",
            control: Some("parameters of all inductive datatypes must match"),
            skip: &[TypeParameters, ConstructorParameters, RecursorRules],
            build: |skip| {
                build(
                    Block {
                        universes: &[],
                        params: 1,
                        types: vec![
                            ("A", "Nat → Type", vec![("A.a", "(n : Nat) → A n")]),
                            ("B", "Bool → Type", vec![("B.b", "(b : Bool) → B b")]),
                        ],
                        nested: 0,
                    },
                    skip,
                )
            },
        },
        Case {
            name: "constructor_parameters_disagree",
            declaration: "inductive Bad (n : Nat) : Type | mk : (b : Bool) → Bad b",
            violates: "constructor formation and parameters (`check_constructors`); the type check fails first",
            control: Some("application type mismatch"),
            skip: &[ConstructorParameters, ConstructorFormation, RecursorRules],
            build: |skip| {
                build(
                    single(
                        &[],
                        1,
                        "Bad",
                        "Nat → Type",
                        vec![("Bad.mk", "(b : Bool) → Bad b")],
                    ),
                    skip,
                )
            },
        },
        Case {
            name: "duplicate_constructor_names",
            declaration: "inductive Bad : Type | mk : Bad | mk : Bad → Bad",
            violates: "fresh member names (`add_inductive`, `environment::check_name`)",
            control: Some("duplicate declaration name"),
            skip: &[FreshNames],
            build: |skip| {
                build(
                    single(
                        &[],
                        0,
                        "Bad",
                        "Type",
                        vec![("Bad.mk", "Bad"), ("Bad.mk", "Bad → Bad")],
                    ),
                    skip,
                )
            },
        },
        Case {
            name: "prop_two_constructors_large_elimination",
            declaration: "inductive Bad : Prop | a | b, with a large-eliminating recursor",
            violates: "elimination universe (`elim_only_at_universe_zero`)",
            control: Some("differs from the generated one"),
            skip: &[ElimOnlyAtZero],
            build: |skip| prop_large(vec![("Bad.a", "Bad"), ("Bad.b", "Bad")], skip),
        },
        Case {
            name: "prop_data_field_large_elimination",
            declaration: "inductive Bad : Prop | mk : Nat → Bad, with a large-eliminating recursor",
            violates: "elimination universe (`elim_only_at_universe_zero`)",
            control: Some("differs from the generated one"),
            skip: &[ElimOnlyAtZero],
            build: |skip| prop_large(vec![("Bad.mk", "Nat → Bad")], skip),
        },
        Case {
            name: "prop_k_with_field",
            declaration: "inductive Bad : Prop | mk : True → Bad, with k = true",
            violates: "K target (`init_K_target`)",
            control: Some("differs from the generated one"),
            skip: &[KTarget],
            build: |skip| {
                build(
                    single(&[], 0, "Bad", "Prop", vec![("Bad.mk", "True → Bad")]),
                    skip,
                )
            },
        },
        Case {
            name: "mutual_prop_k",
            declaration: "mutual inductive A : Prop | a : A; inductive B : Prop | b : B end, with k = true",
            violates: "K target (`init_K_target`)",
            control: Some("differs from the generated one"),
            skip: &[KTarget],
            build: |skip| {
                build(
                    Block {
                        universes: &[],
                        params: 0,
                        types: vec![
                            ("A", "Prop", vec![("A.a", "A")]),
                            ("B", "Prop", vec![("B.b", "B")]),
                        ],
                        nested: 0,
                    },
                    skip,
                )
            },
        },
        Case {
            name: "recursor_rule_differs",
            declaration: "inductive Good | base | next : Good → Good, rule rhs of `next` replaced by that of `base`",
            violates: "exported recursor equals the generated one (`add_inductive` / `check_rec_rules`)",
            control: Some("differs from the generated one"),
            skip: &[ExportedMembers],
            build: |_| {
                edited(honest_pair(), |_, recs| {
                    if let ConstKind::Rec { rules, .. } = &mut recs[0].kind {
                        let base = rules[0].rhs;
                        rules[1].rhs = base;
                    }
                })
            },
        },
        Case {
            name: "recursor_num_motives_differs",
            declaration: "inductive Good | base | next : Good → Good, numMotives = 2",
            violates: "exported recursor equals the generated one",
            control: Some("differs from the generated one"),
            skip: &[ExportedMembers],
            build: |_| edited(honest_pair(), |_, recs| rec_counts(recs, |_, m, _, _| *m = 2)),
        },
        Case {
            name: "recursor_num_minors_differs",
            declaration: "inductive Good | base | next : Good → Good, numMinors = 1",
            violates: "exported recursor equals the generated one",
            control: Some("differs from the generated one"),
            skip: &[ExportedMembers],
            build: |_| edited(honest_pair(), |_, recs| rec_counts(recs, |_, _, n, _| *n = 1)),
        },
        Case {
            name: "recursor_num_indices_differs",
            declaration: "inductive Good | base | next : Good → Good, numIndices = 1",
            violates: "exported recursor equals the generated one",
            control: Some("differs from the generated one"),
            skip: &[ExportedMembers],
            build: |_| edited(honest_pair(), |_, recs| rec_counts(recs, |i, _, _, _| *i = 1)),
        },
        Case {
            name: "recursor_k_differs",
            declaration: "inductive Good | base | next : Good → Good, k = true",
            violates: "exported recursor equals the generated one (`init_K_target`)",
            control: Some("differs from the generated one"),
            skip: &[ExportedMembers],
            build: |_| edited(honest_pair(), |_, recs| rec_counts(recs, |_, _, _, k| *k = true)),
        },
        Case {
            name: "type_mentions_its_block",
            declaration: "inductive Bad : Bad → Type",
            violates: "type formation (`check_inductive_types`, `check_constant_val`)",
            control: Some("unknown constant"),
            skip: &[TypeFormation, RecursorRules],
            build: |skip| build(single(&[], 0, "Bad", "Bad → Type", vec![]), skip),
        },
        Case {
            name: "nested_loose_bound_variable",
            declaration: "inductive Bad : Type 1 | mk : (A : Type) → List.{1} (A → Bad) → Bad",
            violates: "nested parameters closed (`elim_nested_inductive_fn::replace_if_nested`)",
            control: Some("nested inductive parameters cannot contain local variables"),
            skip: &[NestedLooseBound],
            build: |skip| {
                // The control needs only a placeholder recursor: the port rejects the block before
                // it reads the recursors. With the closedness check skipped the expansion does not
                // terminate (every specialized `List.cons` field is a new site, because its loose
                // variable is shifted), so the lenient port cannot generate the block.
                let mut b = single(
                    &[],
                    0,
                    "Bad",
                    "Type 1",
                    vec![("Bad.mk", "(A : Type) → List.{1} (A → Bad) → Bad")],
                );
                b.nested = 1;
                let mut x = Export::new(INDUCTIVES);
                x.draft(&b);
                Built {
                    text: x.text(),
                    generation: if skip.is_empty() {
                        Ok(())
                    } else {
                        Err("the lenient port cannot generate the block: the nested \
                            expansion does not terminate"
                            .into())
                    },
                }
            },
        },
        Case {
            name: "nested_occurrence_in_container_index",
            declaration: "inductive Bad : Type | mk : @Eq Type Nat Bad → Bad",
            violates: "strict positivity: an index is not a nested site (`check_positivity`)",
            control: Some("non valid occurrence"),
            skip: &[Positivity],
            build: |skip| {
                build(
                    single(
                        &[],
                        0,
                        "Bad",
                        "Type",
                        vec![("Bad.mk", "Eq.{2} Type Nat Bad → Bad")],
                    ),
                    skip,
                )
            },
        },
        Case {
            name: "nested_container_is_a_definition",
            declaration: "def MyList := List; inductive Bad : Type | mk : MyList Bad → Bad",
            violates: "nested container is an inductive (`is_nested_inductive_app`, then `check_positivity`)",
            control: Some("non valid occurrence"),
            skip: &[Positivity],
            build: |skip| {
                with_defs(
                    &[("MyList", &["u"], "Type u → Type u", "List.{u}")],
                    single(&[], 0, "Bad", "Type", vec![("Bad.mk", "MyList.{0} Bad → Bad")]),
                    skip,
                )
            },
        },
        Case {
            name: "nested_negative_occurrence",
            declaration: "inductive Bad : Type | mk : (List Bad → Nat) → Bad",
            violates: "strict positivity of the auxiliary block (`check_positivity` after `elim_nested_inductive`)",
            control: Some("non positive occurrence"),
            skip: &[Positivity],
            build: |skip| {
                let mut b = single(
                    &[],
                    0,
                    "Bad",
                    "Type",
                    vec![("Bad.mk", "(List.{0} Bad → Nat) → Bad")],
                );
                b.nested = 1;
                build(b, skip)
            },
        },
        Case {
            name: "nested_restored_recursor_differs",
            declaration: "inductive Tree : Type | node : List Tree → Tree, auxiliary recursor rule rhs swapped",
            violates: "restored members equal the export (`add_inductive`, `elim_nested_inductive_result::restore`)",
            control: Some("differs from the generated one"),
            skip: &[ExportedMembers],
            build: |_| {
                let mut b = single(
                    &[],
                    0,
                    "Tree",
                    "Type",
                    vec![("Tree.node", "List.{0} Tree → Tree")],
                );
                b.nested = 1;
                edited(b, |_, recs| {
                    if let ConstKind::Rec { rules, .. } = &mut recs[1].kind {
                        let (a, b) = (rules[0].rhs, rules[1].rhs);
                        rules[0].rhs = b;
                        rules[1].rhs = a;
                    }
                })
            },
        },
    ]
}

/// A proposition whose recursor eliminates into every universe.
fn prop_large(ctors: Vec<(&'static str, &'static str)>, skip: &[Check]) -> Built {
    build(single(&[], 0, "Bad", "Prop", ctors), skip)
}

/// A certificate a malicious prover would write for a bad declaration: the lenient tracer
/// with recorder switches, then an optional edit of rows, so that the violated property is the
/// only thing wrong.
pub struct Forgery {
    pub name: &'static str,
    /// The case whose declaration is presented.
    pub case: &'static str,
    /// What the forged rows claim.
    pub forged: &'static str,
    pub skip: &'static [Check],
    pub edit: Option<fn(&mut vlean_cert::Certificate)>,
}

pub fn case(name: &str) -> Case {
    cases()
        .into_iter()
        .find(|c| c.name == name)
        .unwrap_or_else(|| panic!("no case {name}"))
}

fn integer(row: &vlean_cert::RuleInstance, field: &str) -> u64 {
    match row.fields.get(field) {
        Some(vlean_cert::Field::Integer(n)) => *n,
        _ => panic!("{} has no integer {field}", row.rule),
    }
}

/// Set the bit of the `Occurs` row of every field that a `family-hyps-plain` row presents
/// as plain although it mentions the block, so that the plain premise `Occurs = 0` exists.
fn forge_occurs_bits(cert: &mut vlean_cert::Certificate) {
    let plain: Vec<(u64, u64)> = cert
        .rules
        .iter()
        .filter(|r| r.rule == "family-hyps-plain")
        .map(|r| (integer(r, "domain"), integer(r, "block")))
        .collect();
    let mut forged = 0;
    for row in &mut cert.rules {
        if row.rule.starts_with("occurs-")
            && row.fields.contains_key("bit")
            && plain.contains(&(integer(row, "e"), integer(row, "block")))
            && integer(row, "bit") == 1
        {
            row.fields
                .insert("bit".into(), vlean_cert::Field::Integer(0));
            forged += 1;
        }
    }
    assert!(forged > 0, "no occurrence bit to forge");
}

/// Present the first nested replacement site as a miss whose parameters are block-free.
fn site_as_miss(cert: &mut vlean_cert::Certificate) {
    let row = cert
        .rules
        .iter_mut()
        .find(|r| r.rule == "nested-site-replace")
        .expect("a nested site");
    row.rule = "nested-site-clear".into();
}

/// Drop the specialized copy of the container's last constructor.
fn omit_constructor_copy(cert: &mut vlean_cert::Certificate) {
    let last = cert
        .rules
        .iter()
        .rposition(|r| r.rule == "nested-copy-ctor")
        .expect("a constructor copy");
    cert.rules.remove(last);
}

/// Give the second constructor's slot the first constructor's name.
fn duplicate_constructor_name(cert: &mut vlean_cert::Certificate) {
    let digest = |name: &str| {
        let parts: Vec<_> = name
            .split('.')
            .map(|p| vlean_hash::NamePart::Str(p.into()))
            .collect();
        vlean_hash::to_u32s(&vlean_hash::name_digest(&parts).unwrap())
    };
    let (base, next) = (digest("Good.base"), digest("Good.next"));
    let slot = cert
        .slots
        .rows
        .iter_mut()
        .find(|r| r.node.name == next)
        .expect("Good.next slot");
    slot.node.name = base;
}

pub fn forgeries() -> Vec<Forgery> {
    vec![
        Forgery {
            name: "negative_field_with_open_domains",
            case: "negative_occurrence",
            forged: "`family-hyps-erased` whose opened argument domains mention the block",
            skip: &[Positivity, ForgeArgumentDomains],
            edit: None,
        },
        Forgery {
            name: "negative_field_as_plain",
            case: "negative_occurrence",
            forged: "`family-hyps-plain` for a field that mentions the block (honest `Occurs` = 1)",
            skip: &[Positivity, ForgePlainField],
            edit: None,
        },
        Forgery {
            name: "negative_field_as_plain_with_forged_occurs",
            case: "negative_occurrence",
            forged: "`family-hyps-plain` with the field's `Occurs` bit forged to 0",
            skip: &[Positivity, ForgePlainField],
            edit: Some(forge_occurs_bits),
        },
        Forgery {
            name: "doubly_negative_field_with_open_domains",
            case: "negative_occurrence_two_arrows_deep",
            forged: "`family-hyps-erased` whose opened argument domains mention the block",
            skip: &[Positivity, ForgeArgumentDomains],
            edit: None,
        },
        Forgery {
            name: "negative_definition_field_with_open_domains",
            case: "negative_occurrence_under_definition",
            forged: "`family-hyps-erased` after head reduction, argument domains mention the block",
            skip: &[Positivity, ForgeArgumentDomains],
            edit: None,
        },
        Forgery {
            name: "negative_definition_field_as_plain_with_forged_occurs",
            case: "negative_occurrence_under_definition",
            forged: "`family-hyps-plain` with the field's `Occurs` bit forged to 0",
            skip: &[Positivity, ForgePlainField],
            edit: Some(forge_occurs_bits),
        },
        Forgery {
            name: "result_index_occurrence",
            case: "occurrence_in_result_index",
            forged: "`ind-args-snoc` appending an index that mentions the block",
            skip: &[ConstructorResult, ForgeIndexOccurrence],
            edit: None,
        },
        Forgery {
            name: "recursive_field_index_occurrence",
            case: "occurrence_in_recursive_field_index",
            forged: "`ind-args-snoc` appending an index that mentions the block",
            skip: &[Positivity, ForgeIndexOccurrence],
            edit: None,
        },
        Forgery {
            name: "non_uniform_parameter_application",
            case: "non_uniform_parameter",
            forged: "`uniform-target` / `ind-app` for `Bad Nat` with parameter `Nat`",
            skip: &[
                UniformOccurrences,
                Positivity,
                ForgeApplication,
                RecursorRules,
                ForgeRecursorChecks,
            ],
            edit: None,
        },
        Forgery {
            name: "constructor_result_wrong_parameter_application",
            case: "constructor_result_wrong_parameter",
            forged: "`ind-app` for the constructor result `Bad Nat` with parameter `Nat`",
            skip: &[ForgeApplication, ForgeRecursorChecks],
            edit: None,
        },
        Forgery {
            name: "mutual_parameters_forged_defeq",
            case: "mutual_parameters_disagree",
            forged: "`open-tele-snoc` reusing the `Nat` parameter for `Bool`, citing rank 1 for `DefEq`",
            skip: &[ForgeDefEq],
            edit: None,
        },
        Forgery {
            name: "constructor_parameters_forged_defeq",
            case: "constructor_parameters_disagree",
            forged: "`open-tele-snoc` reusing the `Nat` parameter for `Bool`, citing rank 1 for `DefEq`",
            skip: &[ForgeDefEq],
            edit: None,
        },
        Forgery {
            name: "field_universe_forged_leq",
            case: "field_universe_too_big",
            forged: "`family-fields-snoc` citing rank 1 for `LvlLeq(1, 0)`",
            skip: &[FieldUniverse, ForgeLevelLeq],
            edit: None,
        },
        Forgery {
            name: "polymorphic_field_universe_forged_leq",
            case: "field_universe_too_big_polymorphic",
            forged: "`family-fields-snoc` citing rank 1 for `LvlLeq(u+1, u)`",
            skip: &[FieldUniverse, ForgeLevelLeq],
            edit: None,
        },
        Forgery {
            name: "imax_field_universe_forged_leq",
            case: "field_universe_imax_parameter",
            forged: "a field check citing rank 1 for `LvlLeq(imax u v, imax (u+1) v)`",
            skip: &[FieldUniverse, ForgeLevelLeq],
            edit: None,
        },
        Forgery {
            name: "mutual_universes_forged_leq",
            case: "mutual_different_sorts",
            forged: "`adm-family` giving one side's normal form for the universe equality of `Type` and `Prop`",
            skip: &[MutualUniverse, ForgeLevelLeq],
            edit: None,
        },
        Forgery {
            name: "mutual_field_universe_forged_leq",
            case: "mutual_field_universe_in_larger_sort",
            forged: "one side's normal form for the universe equality, rank 1 for the field bound",
            skip: &[MutualUniverse, FieldUniverse, ForgeLevelLeq],
            edit: None,
        },
        Forgery {
            name: "type_not_a_sort_at_level_zero",
            case: "type_not_a_sort",
            forged: "`adm-family` with result sort `Nat` and result level 0",
            skip: &[TypeFormation, RecursorRules, ForgeSort, ForgeRecursorChecks],
            edit: None,
        },
        Forgery {
            name: "type_mentioning_its_block",
            case: "type_mentions_its_block",
            forged: "`adm-family-type` for `Bad : Bad → Type`",
            skip: &[TypeFormation, RecursorRules, ForgeTypeOccurrence],
            edit: None,
        },
        Forgery {
            name: "container_index_field_as_plain_with_forged_occurs",
            case: "nested_occurrence_in_container_index",
            forged: "`family-hyps-plain` for `Eq Type Nat Bad` with its `Occurs` bit forged to 0",
            skip: &[Positivity, ForgePlainField],
            edit: Some(forge_occurs_bits),
        },
        Forgery {
            name: "definition_container_field_as_plain_with_forged_occurs",
            case: "nested_container_is_a_definition",
            forged: "`family-hyps-plain` for `MyList Bad` with its `Occurs` bit forged to 0",
            skip: &[Positivity, ForgePlainField],
            edit: Some(forge_occurs_bits),
        },
        Forgery {
            name: "nested_negative_field_with_open_domains",
            case: "nested_negative_occurrence",
            forged: "auxiliary block field `(aux → Nat)` as `family-hyps-erased` with open domains",
            skip: &[Positivity, ForgeArgumentDomains],
            edit: None,
        },
        Forgery {
            name: "exported_rule_rhs",
            case: "recursor_rule_differs",
            forged: "`family-ctor` rule right-hand side replaced by the exported one",
            skip: &[ExportedMembers, ForgeRuleRhs, ForgeRecursorChecks],
            edit: None,
        },
        Forgery {
            name: "exported_restored_rule",
            case: "nested_restored_recursor_differs",
            forged: "`nested-restore-rule` result replaced by the exported rule",
            skip: &[ExportedMembers, ForgeRestoredTerm],
            edit: None,
        },
        Forgery {
            name: "nested_site_as_miss",
            case: "honest_tree",
            forged: "`nested-site-clear` (a miss) for the site `List Tree`, leaving it unexpanded",
            skip: &[],
            edit: Some(site_as_miss),
        },
        Forgery {
            name: "auxiliary_copy_omits_constructor",
            case: "honest_tree",
            forged: "the auxiliary copy of `List` without its `cons` constructor (`nested-copy-ctor` row dropped)",
            skip: &[],
            edit: Some(omit_constructor_copy),
        },
        Forgery {
            name: "duplicate_constructor_name",
            case: "honest_pair",
            forged: "the slot of `Good.next` renamed to `Good.base`",
            skip: &[],
            edit: Some(duplicate_constructor_name),
        },
    ]
}

/// An honest block a forgery starts from: `honest_pair` (`Good | base | next : Good → Good`)
/// or `honest_tree` (`Tree | node : List Tree → Tree`).
pub fn honest_export(name: &str) -> Built {
    match name {
        "honest_pair" => build(honest_pair(), &[]),
        "honest_tree" => build(honest_tree(), &[]),
        _ => panic!("no honest block {name}"),
    }
}

/// The switches a forgery runs under: its case's and its own.
pub fn forgery_skip(f: &Forgery) -> Vec<Check> {
    let mut skip = if f.case.starts_with("honest_") {
        Vec::new()
    } else {
        case(f.case).skip.to_vec()
    };
    skip.extend(
        f.skip
            .iter()
            .filter(|c| !skip.contains(c))
            .copied()
            .collect::<Vec<_>>(),
    );
    skip
}

pub fn forgery_export(f: &Forgery) -> Built {
    if f.case.starts_with("honest_") {
        return honest_export(f.case);
    }
    (case(f.case).build)(&forgery_skip(f))
}
