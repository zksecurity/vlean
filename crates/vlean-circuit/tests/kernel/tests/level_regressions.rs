//! Kernel universe comparisons and instantiation, including generated recursor admission,
//! normal forms, and single-field AIR mutations.
mod guard_privacy;

use super::nested::Mutations;
use super::*;
use vlean_circuit::air::Bus;
use vlean_trace::lenient::{
    export::{self, Block},
    Check,
};

/// Accepted by the reference checker and by every AIR constraint and bus.
fn verdict(m: &Mutations, cert: &Certificate) -> Result<(), String> {
    let reference = vlean_refcheck::check(cert).map_err(|e| format!("refcheck: {e}"));
    let traces = match vlean_prove::kernel::witness::build(&m.circuit, cert, &m.vk) {
        Ok(t) => t.0,
        Err(e) => return Err(format!("witness: {e:#}; {reference:?}")),
    };
    let failing = m.failing_airs(&traces);
    let unbalanced = m.unbalanced_buses(&traces);
    let air = failing.is_empty() && unbalanced.is_empty();
    match (reference.is_ok(), air) {
        (true, true) => Ok(()),
        _ => Err(format!(
            "refcheck {:?}; failing airs {failing:?}; unbalanced buses {unbalanced:?}",
            reference.err()
        )),
    }
}

/// Full acceptance: also the STARK debugger, and the exported cores are the importer's.
fn accept(m: &Mutations, cert: &Certificate, text: &str, names: &[String]) {
    verdict(m, cert).unwrap();
    let traces = m.honest(cert);
    let reference = vlean_refcheck::check(cert).unwrap();
    assert_eq!(
        traces[EXPORTS_AIR].as_ref().unwrap().public_values,
        hash::from_u32s(reference.export_root).to_vec()
    );
    let mut importer = vlean_import::Import::new();
    importer.read(Cursor::new(text)).unwrap();
    let names = names.iter().map(String::as_str).collect::<Vec<_>>();
    let cores = expected_exports(cert, &mut importer, &names)
        .into_iter()
        .map(|(_, core)| core)
        .collect::<Vec<_>>();
    assert_eq!(
        traces[EXPORTS_AIR].as_ref().unwrap().public_values,
        hash::export_tree(&cores)
    );
}

/// A block that Lean 4.36.0 rejects in `check_recursors` (`kernel/inductive.cpp`) when `@` is
/// `imax u 1`, and accepts when `@` is `max u 1`: `(name, admission row, params, nested,
/// [(type, [(constructor, type)])], head)`, over `axiom B.{w} : Sort w` and `axiom b.{w} :
/// B.{w}` (the direct block uses the axiom-free `PEmpty.{w} : Sort w` instead, as direct blocks
/// have empty axiom sets). The recursor type applies a member it instantiates, so `mk_imax`
/// rebuilt `imax u 1` to `max u 1`, to a local whose type is copied from the declaration.
/// `normalize (imax u 1)` is `max u 1` and `normalize (max u 1)` is `max 1 u`, so the two are
/// not equivalent. The constructor types alone are accepted. Lean reports `application type
/// mismatch` at the application of `head`; every verdict was obtained with `addDeclCore` on
/// fresh universe objects.
type Variant = (
    &'static str,
    &'static str,
    u64,
    u64,
    &'static [(
        &'static str,
        &'static str,
        &'static [(&'static str, &'static str)],
    )],
    &'static str,
);

const VARIANTS: &[Variant] = &[
    (
        "field",
        "adm-direct",
        0,
        0,
        &[("I", "Sort (max 1 u)", &[("I.mk", "PEmpty.{@} → I.{u}")])],
        "I.mk",
    ),
    (
        "second field",
        "adm-family",
        0,
        0,
        &[("I", "Sort (max 1 u)", &[("I.mk", "Nat → B.{@} → I.{u}")])],
        "I.mk",
    ),
    (
        "field after a parameter",
        "adm-family",
        1,
        0,
        &[(
            "I",
            "Sort u → Sort (max 1 u)",
            &[("I.mk", "(α : Sort u) → B.{@} → I.{u} α")],
        )],
        "I.mk",
    ),
    (
        "proposition field",
        "adm-family",
        0,
        0,
        &[("I", "Prop", &[("I.mk", "B.{@} → I.{u}")])],
        "I.mk",
    ),
    (
        "reflexive field",
        "adm-family",
        0,
        0,
        &[(
            "I",
            "Sort (max 1 u)",
            &[("I.mk", "(B.{@} → I.{u}) → I.{u}")],
        )],
        "I.mk",
    ),
    (
        "mutual field",
        "adm-family",
        0,
        0,
        &[
            ("I", "Sort (max 1 u)", &[("I.mk", "B.{@} → J.{u} → I.{u}")]),
            ("J", "Sort (max 1 u)", &[("J.mk", "J.{u}")]),
        ],
        "I.mk",
    ),
    (
        "index binder",
        "adm-family",
        0,
        0,
        &[("J", "B.{@} → Type", &[("J.mk", "J.{u} b.{max u 1}")])],
        "J",
    ),
    (
        "index binder without constructors",
        "adm-family",
        0,
        0,
        &[("J", "B.{@} → Type", &[])],
        "J",
    ),
];

fn variant_export(variant: &Variant, level: &str, skip: &[Check]) -> String {
    let (_, _, params, nested, types, _) = *variant;
    let mut export = export::Export::new(INDUCTIVES);
    export.axiom("B", &["w"], "Sort w");
    export.axiom("b", &["w"], "B.{w}");
    let owned: Vec<(String, Vec<(&str, String)>)> = types
        .iter()
        .map(|(_, ty, ctors)| {
            let ctors = ctors
                .iter()
                .map(|(name, ty)| (*name, ty.replace('@', level)))
                .collect();
            (ty.replace('@', level), ctors)
        })
        .collect();
    let block = Block {
        universes: &["u"],
        params,
        types: types
            .iter()
            .zip(&owned)
            .map(|((name, _, _), (ty, ctors))| {
                (
                    *name,
                    ty.as_str(),
                    ctors.iter().map(|(n, t)| (*n, t.as_str())).collect(),
                )
            })
            .collect(),
        nested,
    };
    export.block(&block, skip, |_, _| ()).unwrap();
    export.text()
}

/// The slot of a constant with one universe, and that universe rendered with parameters by
/// position. (`B` is imported, so its slot has no opened name.)
fn b_universe(cert: &Certificate, e: u64) -> (u64, String) {
    let ExprNode::Const { slot, levels } = cert.stores.expressions.rows[e as usize].node.node
    else {
        panic!("expected a constant");
    };
    let array = &cert.stores.level_arrays.rows[levels as usize].node;
    let vlean_cert::ArrayNode::Snoc { prefix, entry } = array.node else {
        panic!("expected one universe");
    };
    assert_eq!(cert.stores.level_arrays.rows[prefix as usize].node.len, 0);
    (slot, render_level(cert, entry))
}

fn slot_name(cert: &Certificate, slot: u64) -> String {
    cert.slots.rows[slot as usize]
        .node
        .name_components
        .iter()
        .map(|part| match part {
            vlean_cert::NameComponent::Str(s) | vlean_cert::NameComponent::Num(s) => s.clone(),
        })
        .collect::<Vec<_>>()
        .join(".")
}

fn render_level(cert: &Certificate, l: u64) -> String {
    match cert.stores.levels.rows[l as usize].node.node {
        LevelNode::Zero => "0".into(),
        LevelNode::Succ { level } => format!("({} + 1)", render_level(cert, level)),
        LevelNode::Max { left, right } => {
            format!(
                "(max {} {})",
                render_level(cert, left),
                render_level(cert, right)
            )
        }
        LevelNode::Imax { left, right } => {
            format!(
                "(imax {} {})",
                render_level(cert, left),
                render_level(cert, right)
            )
        }
        LevelNode::Param { index } => format!("u{index}"),
    }
}

/// The head of an application spine: a constant's name and whether its slot is private, or
/// `None` for a local (a motive).
fn head_name(cert: &Certificate, mut e: u64) -> Option<(String, bool)> {
    loop {
        match cert.stores.expressions.rows[e as usize].node.node {
            ExprNode::App { function, .. } => e = function,
            ExprNode::Const { slot, .. } => {
                return Some((
                    slot_name(cert, slot),
                    cert.slots.rows[slot as usize].node.role.is_private(),
                ))
            }
            ExprNode::Fvar { .. } => return None,
            ref other => panic!("unexpected head {other:?}"),
        }
    }
}

/// K rejects every variant for the reason Lean gives: the recursor type checks only with a
/// `DefEq` between `B.{imax u 1}` and `B.{max u 1}` that no rule derives. With the generated
/// recursor checks skipped, the lenient tracer writes the rows of that derivation and cites
/// rank 1 for each underivable `DefEq`. Every forged citation is the argument comparison of a
/// `check-app` whose function is the instantiated member and whose argument is a recursor-type
/// local; no AIR constraint fails, the `DefEq` bus is the only unbalanced one, and the
/// reference checker names the same premise. The controls are admitted, with the exported
/// cores the importer computes.
#[test]
fn generated_recursor_type_rejects_inequivalent_instantiated_universes() {
    let m = Mutations::new();
    for variant in VARIANTS {
        let (name, admission, _, _, _, head) = *variant;
        let skip = [Check::RecursorRules, Check::RestoredMembers];
        let text = variant_export(variant, "imax u 1", &skip);
        let names = export::last_block_members(&text);
        let port = export::port_verdict(&text).unwrap_err();
        assert!(
            format!("{port:?}").contains("application type mismatch"),
            "{name}: {port:?}"
        );
        assert!(export::certify_default(&text, &names).is_err(), "{name}");

        let cert =
            export::certify(&text, &names, &[&skip[..], &[Check::ForgeDefEq]].concat()).unwrap();
        assert!(cert.rules.iter().any(|row| row.rule == admission), "{name}");
        assert!(
            !cert
                .rules
                .iter()
                .any(|row| row.rank == Some(1) && row.rule.starts_with("defeq-")),
            "{name}: rank 1 must not be a derived equality"
        );
        let mut forged = std::collections::BTreeSet::new();
        let mut reported = false;
        for row in &cert.rules {
            let schema = vlean_cert::schema::catalog().rule(&row.rule).unwrap();
            let cited: Vec<_> = (0..schema.premises.len())
                .filter(|i| {
                    schema.premises[*i].fact.starts_with("DefEq(")
                        && row.fields.get(&format!("premise_{i}_rank")) == Some(&Field::Integer(1))
                })
                .collect();
            if cited.is_empty() {
                continue;
            }
            // The argument comparison of an application, directly or as the domains of two
            // function types (a reflexive field).
            forged.insert(format!(
                "({}): missing ranked premise {} DefEq(",
                row.rule, cited[0]
            ));
            let (sides, application) = match (row.rule.as_str(), &cited[..]) {
                ("check-app" | "check-app-open", [3]) => {
                    ((number(row, "A_prime"), number(row, "A")), row)
                }
                ("defeq-pi", [0]) => {
                    let outer = (number(row, "a"), number(row, "b"));
                    let application = cert
                        .rules
                        .iter()
                        .find(|app| {
                            matches!(app.rule.as_str(), "check-app" | "check-app-open")
                                && (number(app, "A_prime"), number(app, "A")) == outer
                                && Some(number(app, "premise_3_rank")) == row.rank
                        })
                        .unwrap_or_else(|| panic!("{name}: no application uses {row:?}"));
                    ((number(row, "A"), number(row, "A_prime")), application)
                }
                other => panic!("{name}: unexpected forged equality {other:?}"),
            };
            // The two sides are `B.{imax p 1}` and `B.{max p 1}` for one parameter `p`, in the
            // order of the application: the member's instantiated domain against a local's
            // copied type, or a motive's copied domain against an instantiated index.
            let ((b, left), (c, right)) = (b_universe(&cert, sides.0), b_universe(&cert, sides.1));
            assert_eq!(b, c, "{name}");
            let mut universes = [left, right];
            universes.sort();
            assert!(
                ["u0", "u1"]
                    .iter()
                    .any(|p| universes
                        == [format!("(imax {p} (0 + 1))"), format!("(max {p} (0 + 1))")]),
                "{name}: {universes:?}"
            );
            let argument = &cert.stores.expressions.rows[number(application, "a") as usize];
            match head_name(&cert, number(application, "f")) {
                Some((found, false)) if found == head => {
                    assert!(
                        matches!(argument.node.node, ExprNode::Fvar { .. }),
                        "{name}"
                    );
                    reported = true;
                }
                // A motive applied to a constructor's index.
                None => assert_eq!(admission, "adm-family", "{name}"),
                other => panic!("{name}: unexpected head {other:?}"),
            }
        }
        assert!(reported, "{name}: no forged comparison at {head}");
        let traces = vlean_prove::kernel::witness::build(&m.circuit, &cert, &m.vk)
            .unwrap()
            .0;
        assert!(m.failing_airs(&traces).is_empty(), "{name}");
        assert_eq!(
            m.unbalanced_buses(&traces),
            [Bus::DefEq as u16].into(),
            "{name}"
        );
        let error = vlean_refcheck::check(&cert).unwrap_err().to_string();
        assert!(
            forged.iter().any(|premise| error.contains(premise)),
            "{name}: {error}"
        );

        let text = variant_export(variant, "max u 1", &[]);
        let names = export::last_block_members(&text);
        assert!(export::port_verdict(&text).is_ok(), "{name}");
        let cert = export::certify_default(&text, &names).unwrap();
        assert!(
            cert.rules.iter().any(|row| row.rule == admission),
            "{name} control"
        );
        accept(&m, &cert, &text, &names);
    }
}

/// The admission row and recursor-type premise index of every recursor type check.
fn recursor_type_checks(cert: &Certificate) -> Vec<(u64, u64)> {
    cert.rules
        .iter()
        .filter_map(|row| {
            let premise = match row.rule.as_str() {
                "adm-empty" | "adm-direct" | "adm-direct-prop" => 0,
                "adm-family" => 2,
                _ => return None,
            };
            let ty = cert.slots.rows[number(row, "r") as usize].node.ty;
            Some((ty, number(row, &format!("premise_{premise}_rank"))))
        })
        .collect()
}

/// An honest certificate without the new evidence: every generated recursor type check, every
/// `recursor-rule`, or every `recursor-direct-rule`. Each omission leaves exactly the bus of
/// the omitted fact unbalanced and the reference checker reports it. The cases cover the
/// constructor-free, direct and family (mutual) admissions.
#[test]
fn inductive_publication_requires_recursor_typing_and_computation_checks() {
    let m = Mutations::new();
    let blocks = [
        ("constructor-free", vec![("E", "Type", vec![])], 0),
        (
            "direct",
            vec![("D", "Type", vec![("D.a", "D"), ("D.b", "D → D")])],
            0,
        ),
        (
            "mutual",
            vec![
                ("I", "Type", vec![("I.mk", "J → I")]),
                ("J", "Type", vec![("J.z", "J"), ("J.s", "I → J")]),
            ],
            0,
        ),
    ];
    for (name, types, nested) in blocks {
        let mut export = export::Export::new(INDUCTIVES);
        let block = Block {
            universes: &[],
            params: 0,
            types,
            nested,
        };
        export.block(&block, &[], |_, _| ()).unwrap();
        let text = export.text();
        let names = export::last_block_members(&text);
        let cert = export::certify_default(&text, &names).unwrap();
        accept(&m, &cert, &text, &names);

        let admission = match name {
            "constructor-free" => "adm-empty",
            "direct" => "adm-direct",
            _ => "adm-family-block",
        };
        assert!(cert.rules.iter().any(|row| row.rule == admission), "{name}");
        let checks = recursor_type_checks(&cert);
        assert_eq!(checks.len(), block.types.len(), "{name}");
        let mut omissions: Vec<(&str, Certificate, Bus, &str)> = Vec::new();
        let mut without_types = cert.clone();
        let count = without_types.rules.len();
        without_types.rules.retain(|row| {
            !row.rule.starts_with("check-")
                || !checks
                    .iter()
                    .any(|&(ty, rank)| row.rank == Some(rank) && number(row, "e") == ty)
        });
        assert_eq!(count - without_types.rules.len(), checks.len(), "{name}");
        omissions.push(("type", without_types, Bus::Check, "missing ranked premise"));
        for (rule, bus, message) in [
            (
                "recursor-rule",
                Bus::RecursorRuleCheck,
                "missing generated recursor computation check",
            ),
            (
                "recursor-direct-rule",
                Bus::DirectRuleCheck,
                "missing generated recursor computation check",
            ),
        ] {
            if cert.rules.iter().any(|row| row.rule == rule) {
                let mut without = cert.clone();
                without.rules.retain(|row| row.rule != rule);
                omissions.push((rule, without, bus, message));
            } else {
                assert!(
                    name == "constructor-free" || rule == "recursor-direct-rule",
                    "{name}: no {rule}"
                );
            }
        }
        if name == "direct" {
            assert_eq!(omissions.len(), 3);
        }
        for (omitted, without, bus, message) in omissions {
            let label = format!("{name} without {omitted}");
            let traces = vlean_prove::kernel::witness::build(&m.circuit, &without, &m.vk)
                .unwrap()
                .0;
            assert!(m.failing_airs(&traces).is_empty(), "{label}");
            assert_eq!(m.unbalanced_buses(&traces), [bus as u16].into(), "{label}");
            let error = vlean_refcheck::check(&without).unwrap_err().to_string();
            assert!(error.contains(message), "{label}: {error}");
        }
    }
}

fn set(row: &mut RuleInstance, field: &str, value: u64) {
    *row.fields.get_mut(field).unwrap() = Field::Integer(value);
}

type Members = Vec<(
    &'static str,
    &'static str,
    Vec<(&'static str, &'static str)>,
)>;

fn honest_block(types: Members) -> (Certificate, String, Vec<String>) {
    let mut export = export::Export::new(INDUCTIVES);
    let block = Block {
        universes: &[],
        params: 0,
        types,
        nested: 0,
    };
    export.block(&block, &[], |_, _| ()).unwrap();
    let text = export.text();
    let names = export::last_block_members(&text);
    let cert = export::certify_default(&text, &names).unwrap();
    (cert, text, names)
}

/// The provisional member types that the recursor checks consume exist only inside the block's
/// interval and only after the constructor checks. Moving `ready` below the constructor and
/// telescope premises (consistently, so every other lookup still balances) violates the rank
/// bound of `family-ctor`. Offering a staged constructor type from `first` instead of `ready`
/// has no authorizing publication. A direct block whose interval starts at the rank of its
/// field check violates the bound of the constructor step.
#[test]
fn staged_member_types_are_visible_only_to_the_recursor_checks() {
    let m = Mutations::new();
    let (cert, text, names) = honest_block(vec![
        ("I", "Type", vec![("I.mk", "J → I")]),
        ("J", "Type", vec![("J.z", "J"), ("J.s", "I → J")]),
    ]);
    accept(&m, &cert, &text, &names);
    let seal = cert
        .rules
        .iter()
        .find(|row| row.rule == "adm-family-block")
        .unwrap();
    let (block, first, ready) = (
        number(seal, "block"),
        number(seal, "first"),
        number(seal, "ready"),
    );
    assert!(first < ready);
    let staged = |row: &RuleInstance| {
        row.rule == "nested-stage" && number(row, "block") == block && number(row, "first") == ready
    };
    assert_eq!(cert.rules.iter().filter(|row| staged(row)).count(), 5);

    let mut early = cert.clone();
    for row in &mut early.rules {
        if staged(row) {
            set(row, "first", first);
        } else if matches!(
            row.rule.as_str(),
            "adm-family-block" | "adm-family" | "family-ctor"
        ) && number(row, "block") == block
        {
            set(row, "ready", first);
        }
    }
    // A rank bound is a range check of the difference: the negative one fails the high limb.
    let traces = vlean_prove::kernel::witness::build(&m.circuit, &early, &m.vk)
        .unwrap()
        .0;
    assert!(m.failing_airs(&traces).is_empty());
    assert_eq!(m.unbalanced_buses(&traces), [Bus::Range12 as u16].into());
    let error = vlean_refcheck::check(&early).unwrap_err().to_string();
    assert!(
        error.contains(
            "constructor or inductive telescope check uses the recursor staging interval"
        ),
        "{error}"
    );

    let mut before = cert.clone();
    let stage = before.rules.iter().position(staged).unwrap();
    set(&mut before.rules[stage], "first", first);
    let traces = vlean_prove::kernel::witness::build(&m.circuit, &before, &m.vk)
        .unwrap()
        .0;
    assert!(m.failing_airs(&traces).is_empty());
    assert_eq!(
        m.unbalanced_buses(&traces),
        [Bus::NestedStageSlot as u16].into()
    );
    let error = vlean_refcheck::check(&before).unwrap_err().to_string();
    assert!(
        error.contains("staged inductive slot has no matching publication"),
        "{error}"
    );

    let (cert, text, names) = honest_block(vec![("D", "Type", vec![("D.mk", "Nat → D")])]);
    accept(&m, &cert, &text, &names);
    let admission = cert
        .rules
        .iter()
        .find(|row| row.rule == "adm-direct")
        .unwrap();
    let (owner, first) = (number(admission, "ctors"), number(admission, "first"));
    let field = cert
        .rules
        .iter()
        .find(|row| row.rule == "ctor-field")
        .unwrap()
        .rank
        .unwrap();
    assert!(field < first);
    let mut late = cert.clone();
    for row in &mut late.rules {
        let ours = match row.rule.as_str() {
            "adm-direct" => true,
            "admission-span" | "nested-stage" => {
                number(
                    row,
                    if row.rule == "nested-stage" {
                        "block"
                    } else {
                        "owner"
                    },
                ) == owner
                    && number(row, "first") == first
            }
            _ => false,
        };
        if ours {
            set(row, "first", field);
        }
    }
    let traces = vlean_prove::kernel::witness::build(&m.circuit, &late, &m.vk)
        .unwrap()
        .0;
    assert!(m.failing_airs(&traces).is_empty());
    assert_eq!(m.unbalanced_buses(&traces), [Bus::Range12 as u16].into());
    let error = vlean_refcheck::check(&late).unwrap_err().to_string();
    assert!(
        error.contains("missing prior constructor field check"),
        "{error}"
    );
}

/// Parameter order: K orders by position, the kernel by name.
#[test]
fn normalization_orders_universe_parameters_by_position() {
    let m = Mutations::new();
    for (universes, expect) in [(["v", "u"], true), (["u", "v"], false)] {
        let mut x = export::Export::new(PHASE);
        x.def(
            "f",
            &universes,
            "Sort (max v (u+1)) → Sort (imax v (u+1))",
            "fun (a : Sort (max v (u+1))) => a",
        );
        let text = x.text();
        let cert = export::certify_default(&text, &["f".to_owned()]);
        println!(
            "f.{{{}}}: recorder {:?}",
            universes.join(","),
            cert.as_ref().map(|_| ())
        );
        assert_eq!(cert.is_ok(), expect);
        if let Ok(cert) = cert {
            accept(&m, &cert, &text, &["f".to_owned()]);
        }
    }
}

/// Sharing: K instantiates with fresh arguments.
#[test]
fn instantiation_uses_fresh_universe_arguments() {
    let m = Mutations::new();
    for (name, ty, expect) in [
        ("d1", "Sort (max u 1)", true),
        ("d2", "Sort (imax u 1)", false),
    ] {
        let mut x = export::Export::new(PHASE);
        x.axiom("A", &["u"], "Sort (imax u 1)");
        x.def(name, &["u"], ty, "A.{u}");
        let text = x.text();
        let cert = export::certify_default(&text, &[name.to_owned()]);
        println!(
            "{name} : {ty} := A.{{u}}: recorder {:?}",
            cert.as_ref().map(|_| ())
        );
        assert_eq!(cert.is_ok(), expect);
        if let Ok(cert) = cert {
            accept(&m, &cert, &text, &[name.to_owned()]);
        }
    }
}

// ---------------------------------------------------------------------------------------------
// Single-field mutants of the level rules through the real AIR constraints.
//
// Every honest row of a level rule is copied with one field replaced and appended to the
// certificate. An appended copy has no consumer, so nothing but its own constraints and its own
// lookups can reject it. A copy that survives has locally valid constraints and provided premises.
// ---------------------------------------------------------------------------------------------

use p3_field::PrimeField32;
use std::collections::{BTreeMap, BTreeSet};
use vlean_cert::schema::{catalog, FieldType};

const LEVEL_RULES: &[&str] = &[
    "llt-", "lflat-", "lnorm-", "lnlist-", "ldom-", "ldomn-", "lmax-", "limax-", "loffset-",
    "linstls-", "linstas-", "geq-", "lvleqa-", "lz-", "lp-",
];

fn is_level_rule(rule: &str) -> bool {
    LEVEL_RULES.iter().any(|p| rule.starts_with(p)) || rule == "defeq-sort"
}

/// The honest certificate the sweep mutates: definitions and inductive blocks whose checks use
/// every level rule.
fn sweep_export() -> (String, Vec<String>) {
    let mut x = export::Export::new(INDUCTIVES);
    let mut names = Vec::new();
    // Pairs the kernel accepts as equal (from the exhaustive run), chosen for variety.
    let equal: &[(&str, &str)] = &[
        ("max u v", "max v u"),
        ("max u (max v u)", "max v u"),
        ("max (u+1) u", "u+1"),
        ("max 1 (u+1)", "u+1"),
        ("max 2 (max u 1)", "max u 2"),
        ("imax u (v+1)", "max u (v+1)"),
        ("imax 1 v", "v"),
        ("imax 0 v", "max v v"),
        ("imax u 0", "0"),
        ("imax u u", "u"),
        ("max (imax u v) (imax v u)", "max (imax v u) (imax u v)"),
        ("(max u v)+1", "max (v+1) (u+1)"),
        ("max (max u 1) (max v 2)", "max 2 (max v u)"),
        ("imax (max u v) (max v u)", "max u v"),
        ("max (imax u v) u", "max u (imax u v)"),
        ("imax (u+1) (imax v u)", "imax (u+1) (imax v u)"),
        (
            "max (imax (u+1) v) (imax u v)",
            "max (imax u v) (imax (u+1) v)",
        ),
        ("max 0 u", "u"),
        ("max u 0", "max u u"),
        ("max 3 (max (u+2) (v+4))", "max (v+4) (u+2)"),
    ];
    for (i, (a, b)) in equal.iter().enumerate() {
        let name = format!("eqv{i}");
        x.def(
            &name,
            &["u", "v"],
            &format!("Sort ({a}) → Sort ({b})"),
            &format!("fun (a : Sort ({a})) => a"),
        );
        names.push(name);
    }
    // Instantiation through every `mk_max` branch, argument arrays, and universe congruence
    // of an axiom: `P.{a,b} : Sort (max a b)`, `Q.{a,b} : Sort (imax a b)`, `W.{w} : Sort w`.
    x.axiom("SwP", &["a", "b"], "Sort (max a b)");
    x.axiom("SwQ", &["a", "b"], "Sort (imax a b)");
    x.axiom("SwW", &["w"], "Sort w");
    x.axiom("SwV", &["a", "b"], "SwW.{max a (b+1)}");
    let instances: &[(&str, &str, &str)] = &[
        ("SwP.{1,2}", "Sort 2", "explicit"),
        ("SwP.{u,0}", "Sort u", "zero-r"),
        ("SwP.{0,u}", "Sort u", "zero-l"),
        ("SwP.{u,max u v}", "Sort (max u v)", "absorb-r"),
        ("SwP.{max u v,v}", "Sort (max u v)", "absorb-l"),
        ("SwP.{u+2,u}", "Sort (u+2)", "offset"),
        ("SwQ.{u,v+1}", "Sort (max u (v+1))", "imax-pos"),
        ("SwQ.{1,v}", "Sort v", "imax-one"),
        ("SwQ.{u,imax u v}", "Sort (imax u (imax u v))", "imax-plain"),
    ];
    for (i, (value, ty, _)) in instances.iter().enumerate() {
        let name = format!("ins{i}");
        x.def(&name, &["u", "v"], ty, value);
        names.push(name);
    }
    let congruences: &[(&str, &str)] = &[
        ("SwW.{max u v}", "SwW.{max v u}"),
        ("SwV.{u,v}", "SwW.{max (v+1) u}"),
        ("SwW.{max (imax u (v+1)) v}", "SwW.{max v (max u (v+1))}"),
    ];
    for (i, (a, b)) in congruences.iter().enumerate() {
        let name = format!("cng{i}");
        x.def(
            &name,
            &["u", "v"],
            &format!("{a} → {b}"),
            &format!("fun (a : {a}) => a"),
        );
        names.push(name);
    }
    (x.text(), names)
}

fn sweep_blocks() -> Vec<(String, Vec<String>)> {
    // (result universe, field universe) with `is_geq` true, one per branch of `is_geq_core`.
    let geq: &[(&str, &str)] = &[
        ("max 1 (max u v)", "imax u v"),
        ("max (u+1) (v+1)", "max u v"),
        ("(max u v)+1", "u"),
        ("max (u+1) v", "imax v u"),
        ("u+2", "u+1"),
        ("max 1 (imax u v)", "v"),
        ("max 1 u", "0"),
        ("max 2 (u+1)", "max 1 u"),
        ("(imax u v)+1", "v+1"),
        ("max (v+1) (imax (u+1) v)", "v"),
    ];
    let mut out = Vec::new();
    for (i, (result, field)) in geq.iter().enumerate() {
        let mut x = export::Export::new(INDUCTIVES);
        let (a, ind, ctor) = (format!("FA{i}"), format!("FI{i}"), format!("FI{i}.mk"));
        x.axiom(&a, &["u", "v"], &format!("Sort ({field})"));
        let ty = format!("Sort ({result})");
        let cty = format!("{a}.{{u,v}} → {ind}.{{u,v}}");
        let block = Block {
            universes: &["u", "v"],
            params: 0,
            types: vec![(
                ind.as_str(),
                ty.as_str(),
                vec![(ctor.as_str(), cty.as_str())],
            )],
            nested: 0,
        };
        match x.block(&block, &[], |_, _| ()) {
            Ok(_) => {
                let text = x.text();
                let names = export::last_block_members(&text);
                out.push((text, names));
            }
            Err(e) => println!("block {i} ({result} >= {field}) not generated: {e}"),
        }
    }
    out
}

fn field_value(row: &RuleInstance, key: &str) -> Option<u64> {
    match row.fields.get(key) {
        Some(Field::Integer(n)) => Some(*n),
        _ => None,
    }
}

struct Sweep {
    accepted: usize,
    tried: usize,
    by_rule: BTreeMap<String, (usize, usize)>,
}

/// Append `mutants` to `cert`, build the traces and return the indices of the mutants whose row
/// satisfies every constraint and whose lookups are all provided.
fn surviving(
    m: &Mutations,
    cert: &Certificate,
    mutants: &[RuleInstance],
) -> Result<Vec<usize>, String> {
    fixpoint(m, cert, mutants).map(|(survivors, _)| survivors)
}

type RowKey = (String, Vec<(String, u64)>);

/// The surviving mutants, and every rule row of the extended certificate that is not in the
/// greatest consistent set (a constraint fails or a lookup has no surviving provider).
fn fixpoint(
    m: &Mutations,
    cert: &Certificate,
    mutants: &[RuleInstance],
) -> Result<(Vec<usize>, BTreeSet<RowKey>), String> {
    let mut extended = cert.clone();
    extended.rules.extend(mutants.iter().cloned());
    let traces = std::panic::catch_unwind(AssertUnwindSafe(|| {
        vlean_prove::kernel::witness::build(&m.circuit, &extended, &m.vk)
    }))
    .map_err(|p| format!("panic: {}", panic_message(&*p)))?
    .map_err(|e| format!("{e:#}"))?
    .0;
    // Per row: constraint failure, lookups (positive count) and provisions (negative count).
    type Key = (u16, Vec<F>);
    let half = F::ORDER_U32 / 2;
    let mut per_air: Vec<Vec<usize>> = Vec::new();
    let mut fails_of: Vec<bool> = Vec::new();
    let mut lookups_of: Vec<Vec<Key>> = Vec::new();
    let mut providers: HashMap<Key, Vec<usize>> = HashMap::new();
    for (air, trace) in traces.iter().enumerate() {
        let mut ids = Vec::new();
        if let Some(trace) = trace {
            let dag = &m.vk.inner.per_air[air].symbolic_constraints;
            let width = trace.matrix.width;
            let height = trace.matrix.values.len() / width;
            let rows = &trace.matrix.values;
            for i in 0..height {
                let next = (i + 1) % height;
                let values = vlean_prove::kernel::interactions::eval_all(
                    &dag.constraints.nodes,
                    &rows[i * width..(i + 1) * width],
                    &rows[next * width..(next + 1) * width],
                    &trace.public_values,
                    i == 0,
                    i + 1 == height,
                );
                let fails = dag
                    .constraints
                    .constraint_idx
                    .iter()
                    .any(|&node| values[node] != F::ZERO);
                let id = fails_of.len();
                let mut lookups = Vec::new();
                for interaction in &dag.interactions {
                    let count = values[interaction.count];
                    if count == F::ZERO {
                        continue;
                    }
                    let message: Vec<F> = interaction.message.iter().map(|&x| values[x]).collect();
                    let key = (interaction.bus_index, message);
                    if count.as_canonical_u32() > half {
                        providers.entry(key).or_default().push(id);
                    } else {
                        lookups.push(key);
                    }
                }
                fails_of.push(fails);
                lookups_of.push(lookups);
                ids.push(id);
            }
        }
        per_air.push(ids);
    }
    // Greatest set of rows that satisfy their constraints and whose lookups are provided by
    // rows of the set (provider multiplicities are free).
    let mut alive: Vec<bool> = fails_of.iter().map(|f| !f).collect();
    loop {
        let mut changed = false;
        for id in 0..alive.len() {
            if alive[id]
                && lookups_of[id].iter().any(|key| {
                    !providers
                        .get(key)
                        .is_some_and(|rows| rows.iter().any(|&r| alive[r]))
                })
            {
                alive[id] = false;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    // Locate each mutant's row by its input columns.
    let mut index: HashMap<RowKey, Vec<usize>> = HashMap::new();
    for (i, row) in mutants.iter().enumerate() {
        index.entry(key_of(row)).or_default().push(i);
    }
    let rules: BTreeSet<&str> = mutants.iter().map(|r| r.rule.as_str()).collect();
    let mut survivors = Vec::new();
    for rule in rules {
        let schema = catalog().rules.iter().find(|s| s.rule == rule).unwrap();
        let (air, rows) = rule_rows(&m.circuit, &traces, rule);
        let columns: Vec<(String, usize)> = schema
            .fields
            .iter()
            .filter(|(_, kind)| !matches!(kind, FieldType::Digest | FieldType::Digests))
            .map(|(name, _)| (name.clone(), witness_column(&m.circuit, rule, name)))
            .collect();
        let matrix = &traces[air].as_ref().unwrap().matrix;
        for r in rows {
            let values: Vec<(String, u64)> = columns
                .iter()
                .map(|(name, col)| {
                    (
                        name.clone(),
                        u64::from(matrix.values[r * matrix.width + col].as_canonical_u32()),
                    )
                })
                .collect();
            let Some(ids) = index.get(&(rule.to_owned(), values)) else {
                continue;
            };
            if alive[per_air[air][r]] {
                survivors.extend(ids.iter().copied());
            }
        }
    }
    survivors.sort_unstable();
    survivors.dedup();
    let mut dead = BTreeSet::new();
    let all: BTreeSet<&str> = extended.rules.iter().map(|r| r.rule.as_str()).collect();
    for rule in all {
        let Some(schema) = catalog().rules.iter().find(|s| s.rule == rule) else {
            continue;
        };
        let Some((air, _)) = m.circuit.locate(rule) else {
            continue;
        };
        if traces[air].is_none() {
            continue;
        }
        let (air, rows) = rule_rows(&m.circuit, &traces, rule);
        let columns: Option<Vec<(String, usize)>> = schema
            .fields
            .iter()
            .filter(|(_, kind)| !matches!(kind, FieldType::Digest | FieldType::Digests))
            .map(|(name, _)| try_column(&m.circuit, rule, name).map(|c| (name.clone(), c)))
            .collect();
        let columns = columns.unwrap_or_default();
        let matrix = &traces[air].as_ref().unwrap().matrix;
        for r in rows {
            if !alive[per_air[air][r]] {
                let values = columns
                    .iter()
                    .map(|(name, col)| {
                        (
                            name.clone(),
                            u64::from(matrix.values[r * matrix.width + col].as_canonical_u32()),
                        )
                    })
                    .collect();
                dead.insert((rule.to_owned(), values));
            }
        }
    }
    Ok((survivors, dead))
}

fn key_of(row: &RuleInstance) -> (String, Vec<(String, u64)>) {
    let schema = catalog().rules.iter().find(|s| s.rule == row.rule).unwrap();
    (
        row.rule.clone(),
        schema
            .fields
            .iter()
            .filter(|(_, kind)| !matches!(kind, FieldType::Digest | FieldType::Digests))
            .map(|(name, _)| (name.clone(), field_value(row, name).unwrap()))
            .collect(),
    )
}

fn sweep_certificate(m: &Mutations, cert: &Certificate, sweep: &mut Sweep, label: &str) {
    let honest: BTreeSet<_> = cert
        .rules
        .iter()
        .filter(|r| is_level_rule(&r.rule))
        .map(key_of)
        .collect();
    let nlevels = cert.stores.levels.rows.len() as u64;
    let narrays = cert.stores.level_arrays.rows.len() as u64;
    assert_eq!(cert.stores.levels.providers, 1);
    assert_eq!(cert.stores.level_arrays.providers, 1);
    let mut mutants: Vec<RuleInstance> = Vec::new();
    let mut seen = BTreeSet::new();
    for row in cert.rules.iter().filter(|r| is_level_rule(&r.rule)) {
        let schema = catalog().rules.iter().find(|s| s.rule == row.rule).unwrap();
        for (name, kind) in &schema.fields {
            let Some(current) = field_value(row, name) else {
                continue;
            };
            let candidates: Vec<u64> = match kind {
                FieldType::Level => (0..nlevels).collect(),
                FieldType::LevelArray => (0..narrays).collect(),
                FieldType::Natural => vec![0, 1, 2, 3, current + 1, current.saturating_sub(1)],
                _ => continue,
            };
            for value in candidates {
                if value == current {
                    continue;
                }
                let mut mutant = row.clone();
                mutant.fields.insert(name.clone(), Field::Integer(value));
                let key = key_of(&mutant);
                if honest.contains(&key) || !seen.insert(key) {
                    continue;
                }
                mutants.push(mutant);
            }
        }
    }
    println!(
        "{label}: {} level rows, {nlevels} levels, {narrays} level arrays, {} mutants",
        cert.rules.iter().filter(|r| is_level_rule(&r.rule)).count(),
        mutants.len()
    );
    for (chunk_index, chunk) in mutants.chunks(4000).enumerate() {
        let survivors = match surviving(m, cert, chunk) {
            Ok(s) => s,
            Err(e) => {
                println!(
                    "{label}: chunk {chunk_index} failed to build ({e}); retrying smaller chunks"
                );
                // Fall back to smaller chunks.
                let mut all = Vec::new();
                for (j, small) in chunk.chunks(100).enumerate() {
                    match surviving(m, cert, small) {
                        Ok(s) => all.extend(s.into_iter().map(|i| j * 100 + i)),
                        Err(_) => {
                            for (k, one) in small.iter().enumerate() {
                                if let Ok(s) = surviving(m, cert, std::slice::from_ref(one)) {
                                    all.extend(s.into_iter().map(|_| j * 100 + k));
                                }
                            }
                        }
                    }
                }
                all
            }
        };
        for row in chunk {
            sweep.by_rule.entry(row.rule.clone()).or_default().0 += 1;
        }
        sweep.tried += chunk.len();
        for i in survivors {
            let row = &chunk[i];
            sweep.by_rule.entry(row.rule.clone()).or_default().1 += 1;
            sweep.accepted += 1;
        }
    }
}

/// Every honest certificate of the sweep is accepted, and its single-field level mutants are run
/// through the constraints and lookups.
#[test]
fn honest_level_rows_and_their_unconsumed_mutants() {
    let m = Mutations::new();
    let mut sweep = Sweep {
        accepted: 0,
        tried: 0,
        by_rule: BTreeMap::new(),
    };
    let mut rules_seen: BTreeMap<String, usize> = BTreeMap::new();
    let mut certs: Vec<(String, Certificate)> = Vec::new();
    let (text, names) = sweep_export();
    for name in &names {
        match export::certify_default(&text, std::slice::from_ref(name)) {
            Ok(cert) => certs.push((name.clone(), cert)),
            Err(e) => println!("{name}: recorder refuses: {e}"),
        }
    }
    for (i, (text, names)) in sweep_blocks().into_iter().enumerate() {
        match export::certify_default(&text, &names) {
            Ok(cert) => certs.push((format!("block{i}"), cert)),
            Err(e) => println!("block {i}: recorder refuses: {e}"),
        }
    }
    for (label, cert) in &certs {
        verdict(&m, cert).unwrap_or_else(|e| panic!("{label}: honest certificate rejected: {e}"));
        for row in cert.rules.iter().filter(|r| is_level_rule(&r.rule)) {
            *rules_seen.entry(row.rule.clone()).or_default() += 1;
        }
        sweep_certificate(&m, cert, &mut sweep, label);
    }
    println!("honest level rows by rule: {rules_seen:?}");
    let missing: Vec<&str> = catalog()
        .rules
        .iter()
        .map(|s| s.rule.as_str())
        .filter(|r| is_level_rule(r) && !rules_seen.contains_key(*r))
        .collect();
    println!("level rules with no honest row in the sweep: {missing:?}");
    println!(
        "mutants tried {}, surviving {}",
        sweep.tried, sweep.accepted
    );
    println!("by rule (tried, surviving): {:?}", sweep.by_rule);
    assert!(!rules_seen.is_empty());
    assert!(sweep.tried > sweep.accepted);
}

/// All single-field mutants of the level rows of `cert` (as in the sweep).
fn level_mutants(cert: &Certificate) -> Vec<RuleInstance> {
    let honest: BTreeSet<_> = cert
        .rules
        .iter()
        .filter(|r| is_level_rule(&r.rule))
        .map(key_of)
        .collect();
    let nlevels = cert.stores.levels.rows.len() as u64;
    let narrays = cert.stores.level_arrays.rows.len() as u64;
    let mut mutants = Vec::new();
    let mut seen = BTreeSet::new();
    for row in cert.rules.iter().filter(|r| is_level_rule(&r.rule)) {
        let schema = catalog().rules.iter().find(|s| s.rule == row.rule).unwrap();
        for (name, kind) in &schema.fields {
            let Some(current) = field_value(row, name) else {
                continue;
            };
            let candidates: Vec<u64> = match kind {
                FieldType::Level => (0..nlevels).collect(),
                FieldType::LevelArray => (0..narrays).collect(),
                FieldType::Natural => vec![0, 1, 2, 3, current + 1, current.saturating_sub(1)],
                _ => continue,
            };
            for value in candidates {
                let mut mutant = row.clone();
                mutant.fields.insert(name.clone(), Field::Integer(value));
                let key = key_of(&mutant);
                if value != current && !honest.contains(&key) && seen.insert(key) {
                    mutants.push(mutant);
                }
            }
        }
    }
    mutants
}

/// Two derivations that need a false level fact: the certificate a prover writes by asserting it
/// (recorded with lenient switches), and whether any single-field variant of its level rows,
/// together with the others, repairs it.
#[test]
fn forged_level_rows_cannot_repair_rejected_derivations() {
    use vlean_trace::lenient::cases::{forgeries, forgery_export, forgery_skip};
    let m = Mutations::new();
    let mut x = export::Export::new(PHASE);
    x.def(
        "f",
        &["u", "v"],
        "Sort (max u (imax u v)) → Sort (max u v)",
        "fun (a : Sort (max u (imax u v))) => a",
    );
    let text = x.text();
    println!(
        "f, honest recorder: {:?}",
        export::certify_default(&text, &["f".to_owned()]).map(|_| ())
    );
    let f = export::certify(
        &text,
        &["f".to_owned()],
        &[Check::LevelEquivalence, Check::ForgeLevelLeq],
    )
    .unwrap();
    let forgery = forgeries()
        .into_iter()
        .find(|f| f.name == "imax_field_universe_forged_leq")
        .unwrap();
    let built = forgery_export(&forgery);
    built.generation.as_ref().unwrap();
    let names = export::last_block_members(&built.text);
    println!("I, port verdict: {:?}", export::port_verdict(&built.text));
    let i = export::certify(&built.text, &names, &forgery_skip(&forgery)).unwrap();
    for (label, cert) in [("f", &f), ("I", &i)] {
        println!(
            "{label}: K verdict on the forged certificate: {:?}",
            verdict(&m, cert)
        );
        let (_, dead) = fixpoint(&m, cert, &[]).unwrap();
        println!(
            "{label}: rows outside the consistent set: {:?}",
            dead.iter().map(|d| d.0.clone()).collect::<Vec<_>>()
        );
        let mutants = level_mutants(cert);
        let mut repaired = BTreeSet::new();
        let mut survivors = 0;
        for chunk in mutants.chunks(4000) {
            let (alive, still_dead) = fixpoint(&m, cert, chunk).unwrap();
            survivors += alive.len();
            for d in &dead {
                if !still_dead.contains(d) {
                    repaired.insert(d.clone());
                }
            }
        }
        println!("{label}: {} mutants of {} level rows, {survivors} survive, repaired rows: {repaired:?}",
            mutants.len(), cert.rules.iter().filter(|r| is_level_rule(&r.rule)).count());
        assert!(!dead.is_empty());
        assert!(repaired.is_empty());
    }
}

fn try_column(circuit: &KernelCircuit, rule: &str, name: &str) -> Option<usize> {
    let (air, member) = circuit.locate(rule)?;
    match &circuit.tables()[air - 2] {
        vlean_circuit::Table::Single(spec) => spec.input_column(name),
        vlean_circuit::Table::Group(group) => {
            let member = member?;
            Some(group.member_columns(member)[group.members()[member].input_column(name)?])
        }
    }
}

type Shape = (
    &'static str,
    u64,
    &'static [(
        &'static str,
        &'static str,
        &'static [(&'static str, &'static str)],
    )],
    &'static [(&'static str, bool)],
);

/// Shapes beyond `VARIANTS`, with the verdict of the Lean 4.36.0 C++ kernel for each spelling
/// of `@` (`tests/lean/RecursorShapesKernel.lean`, `addDeclCore` on fresh universe objects).
const KERNEL_SHAPES: &[Shape] = &[
    (
        "field",
        0,
        &[("I", "Sort (max 1 u)", &[("I.mk", "B.{@} → I.{u}")])],
        KERNEL_SPELLINGS,
    ),
    (
        "struct-param",
        1,
        &[(
            "I",
            "Sort u → Sort (max 1 u)",
            &[("I.mk", "(α : Sort u) → α → B.{@} → I.{u} α")],
        )],
        KERNEL_SPELLINGS,
    ),
    (
        "k-like",
        0,
        &[("K", "B.{@} → Prop", &[("K.mk", "K.{u} b.{max u 1}")])],
        &[("imax u 1", false), ("max u 1", true)],
    ),
    (
        "small-elim",
        0,
        &[("P", "Prop", &[("P.a", "B.{@} → P.{u}"), ("P.c", "P.{u}")])],
        KERNEL_SPELLINGS,
    ),
    (
        "indexed-recursive",
        0,
        &[(
            "V",
            "Nat → Sort (max 1 u)",
            &[
                ("V.nil", "V.{u} Nat.zero"),
                ("V.cons", "(n : Nat) → B.{@} → V.{u} n → V.{u} (Nat.succ n)"),
            ],
        )],
        KERNEL_SPELLINGS,
    ),
    (
        "reflexive-prop",
        0,
        &[("R", "Prop", &[("R.mk", "(B.{@} → R.{u}) → R.{u}")])],
        KERNEL_SPELLINGS,
    ),
];

const KERNEL_SPELLINGS: &[(&str, bool)] = &[
    ("imax u 1", false),
    ("max u 1", true),
    ("imax u 0", true),
    ("imax 1 u", true),
    ("max u u", true),
    ("u", true),
];

/// K's verdict equals the kernel's on every shape and spelling: an accepted block certifies and
/// passes every AIR and bus; a rejected one does not certify, and its lenient certificate with a
/// forged equality leaves exactly the `DefEq` bus unbalanced.
#[test]
fn additional_recursor_shapes_match_kernel_universe_verdicts() {
    let m = Mutations::new();
    let skip = [Check::RecursorRules, Check::RestoredMembers];
    let output = include_str!("../../../../../tests/lean/RecursorShapesKernel.out");
    let mut kernel: HashMap<_, _> = output
        .lines()
        .map(|line| {
            let (label, verdict) = line.split_once(": ").unwrap();
            assert!(verdict == "ACCEPTED" || verdict.starts_with("REJECTED:"));
            (label, verdict == "ACCEPTED")
        })
        .collect();
    for (name, params, types, spellings) in KERNEL_SHAPES {
        for (spelling, lean_accepts) in *spellings {
            let label = format!("{name} [{spelling}]");
            assert_eq!(
                kernel.remove(label.as_str()),
                Some(*lean_accepts),
                "{label}"
            );
            let variant: Variant = (name, "adm-family", *params, 0, types, "");
            let text = variant_export(&variant, spelling, &skip);
            let names = export::last_block_members(&text);
            assert_eq!(
                export::port_verdict(&text).is_ok(),
                *lean_accepts,
                "{label}: port"
            );
            let strict = export::certify_default(&text, &names);
            assert_eq!(strict.is_ok(), *lean_accepts, "{label}: recorder");
            if *lean_accepts {
                accept(&m, &strict.unwrap(), &text, &names);
            } else {
                let cert =
                    export::certify(&text, &names, &[&skip[..], &[Check::ForgeDefEq]].concat())
                        .unwrap();
                let traces = vlean_prove::kernel::witness::build(&m.circuit, &cert, &m.vk)
                    .unwrap()
                    .0;
                assert!(m.failing_airs(&traces).is_empty(), "{label}");
                assert_eq!(
                    m.unbalanced_buses(&traces),
                    [Bus::DefEq as u16].into(),
                    "{label}"
                );
                assert!(vlean_refcheck::check(&cert).is_err(), "{label}");
            }
        }
    }
    assert!(kernel.is_empty(), "unused kernel verdicts: {kernel:?}");
}

/// Perturb numeric cells and ranks in generated recursor evidence and staging premises.
/// The only survivors are two changes to an unused staging row in a constructor-free block.
#[test]
fn recursor_evidence_field_mutations_preserve_only_unused_staging_facts() {
    let m = Mutations::new();
    let blocks: Vec<(&str, Members, u64)> = vec![
        ("empty", vec![("E", "Type", vec![])], 0),
        (
            "direct",
            vec![("D", "Type", vec![("D.a", "D"), ("D.b", "D → D")])],
            0,
        ),
        (
            "mutual",
            vec![
                ("I", "Type", vec![("I.mk", "J → I")]),
                ("J", "Type", vec![("J.z", "J"), ("J.s", "I → J")]),
            ],
            0,
        ),
    ];
    let (mut rejected, mut unbuildable) = (0usize, 0usize);
    let mut survivors = Vec::new();
    let mut lenient_reference = Vec::new();
    for (name, types, nested) in blocks {
        let mut export = export::Export::new(INDUCTIVES);
        let block = Block {
            universes: &[],
            params: 0,
            types,
            nested,
        };
        export.block(&block, &[], |_, _| ()).unwrap();
        let text = export.text();
        let names = export::last_block_members(&text);
        let cert = export::certify_default(&text, &names).unwrap();
        verdict(&m, &cert).unwrap();
        for (index, row) in cert.rules.iter().enumerate() {
            let evidence = matches!(
                row.rule.as_str(),
                "recursor-rule" | "recursor-direct-rule" | "nested-stage"
            );
            let admission = row.rule.starts_with("adm-") || row.rule.starts_with("family-");
            let mut targets: Vec<Option<String>> = Vec::new();
            for (key, value) in row.fields.iter() {
                let key: &str = key.as_ref();
                if !matches!(value, Field::Integer(_)) {
                    continue;
                }
                let staging = matches!(key, "first" | "ready" | "rec_S")
                    || (admission && key.starts_with("premise_") && key.ends_with("_rank"));
                if evidence || staging {
                    targets.push(Some(key.to_string()));
                }
            }
            if evidence && row.rank.is_some() {
                targets.push(None);
            }
            for target in targets {
                for up in [true, false] {
                    let mut mutant = cert.clone();
                    let cell = &mut mutant.rules[index];
                    let old = match &target {
                        Some(key) => number(cell, key),
                        None => cell.rank.unwrap(),
                    };
                    if !up && old == 0 {
                        continue;
                    }
                    let new = if up { old + 1 } else { old - 1 };
                    match &target {
                        Some(key) => set(cell, key, new),
                        None => cell.rank = Some(new),
                    }
                    let label = format!(
                        "{name}: {} #{index} {} {old} -> {new}",
                        row.rule,
                        target.as_deref().unwrap_or("rank")
                    );
                    let built = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                        vlean_prove::kernel::witness::build(&m.circuit, &mutant, &m.vk).map(|t| t.0)
                    }));
                    let reference = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                        vlean_refcheck::check(&mutant).is_ok()
                    }))
                    .unwrap_or(false);
                    match built {
                        Ok(Ok(traces)) => {
                            if m.failing_airs(&traces).is_empty()
                                && m.unbalanced_buses(&traces).is_empty()
                            {
                                survivors.push(format!("{label} (refcheck accepts: {reference})"));
                            } else {
                                rejected += 1;
                                if reference {
                                    lenient_reference.push(label);
                                }
                            }
                        }
                        _ => {
                            unbuildable += 1;
                            eprintln!("NO-WITNESS {label} (refcheck accepts: {reference})");
                            if reference {
                                lenient_reference.push(format!("{label} (no witness)"));
                            }
                        }
                    }
                }
            }
        }
    }
    eprintln!(
        "recursor mutants: {rejected} rejected by AIRs or buses, {unbuildable} without a witness, {} accepted",
        survivors.len()
    );
    for label in &survivors {
        eprintln!("ACCEPTED {label}");
    }
    for label in &lenient_reference {
        eprintln!("REFCHECK-ONLY ACCEPTS {label}");
    }
    // The constructor-free block never reads the staged type of its recursor (the recursor
    // type mentions only the inductive type), so its `nested-stage` row is unused evidence:
    // re-pointing it at the other staged slot, or moving it inside the interval, is still a
    // valid derivation. Nothing else survives.
    assert_eq!(
        survivors,
        [
            "empty: nested-stage #2 c 1 -> 0 (refcheck accepts: true)",
            "empty: nested-stage #2 rank 2 -> 3 (refcheck accepts: true)"
        ]
    );
    assert!(lenient_reference.is_empty());
}

/// `Normal(rec, 2)` by `normal-partial-rec` for the bare recursor constant of the family
/// admitted by `admission`, with the `RecData` premise that the admission provides.
fn partial_recursor_fact(cert: &Certificate, admission: &RuleInstance) -> Certificate {
    let len = |key: &str| {
        cert.stores.expression_arrays.rows[number(admission, key) as usize]
            .node
            .len
    };
    let slot = number(admission, "r");
    let (e, us) = cert
        .stores
        .expressions
        .rows
        .iter()
        .enumerate()
        .find_map(|(i, row)| match row.node.node {
            ExprNode::Const { slot: s, levels } if s == slot => Some((i as u64, levels)),
            _ => None,
        })
        .unwrap();
    let nil = cert
        .stores
        .expression_arrays
        .rows
        .iter()
        .position(|row| row.node.len == 0)
        .unwrap() as u64;
    let integer = |pairs: &[(&str, u64)]| {
        pairs
            .iter()
            .map(|(key, value)| (key.to_string(), Field::Integer(*value)))
            .collect()
    };
    let mut forged = cert.clone();
    if !cert
        .rules
        .iter()
        .any(|row| row.rule == "spine-head" && number(row, "e") == e)
    {
        forged.rules.push(RuleInstance {
            rule: "spine-head".into(),
            fields: integer(&[("e", e), ("as", nil)]),
            rank: None,
        });
    }
    let last = cert.rules.iter().filter_map(|row| row.rank).max().unwrap();
    forged.rules.push(RuleInstance {
        rule: "normal-partial-rec".into(),
        fields: integer(&[
            ("e", e),
            ("l", 2),
            ("head", e),
            ("args", nil),
            ("c", slot),
            ("us", us),
            ("np", len("params") + len("block") + len("minors")),
            ("ni", len("indices")),
            ("premise_0_rank", admission.rank.unwrap()),
        ]),
        rank: Some(last + 1),
    });
    forged
}

/// The merged Nat guard rules read recursor data of public members only. A partial
/// application of a public recursor is `Normal`; the same row about the recursor of a private
/// family is refused by the `SlotPrivate` lookup and by the reference checker. Private families
/// came from nested blocks; the private family here is the same block with its slots marked
/// private, whose own seal message `PrivateFamilyUse` is unconsumed in any case.
#[test]
fn partial_recursor_guard_rejects_private_recursors() {
    let m = Mutations::new();
    let (cert, _, _) = honest_block(vec![
        ("I", "Type", vec![("I.mk", "J → I")]),
        ("J", "Type", vec![("J.z", "J"), ("J.s", "I → J")]),
    ]);
    let admission = cert
        .rules
        .iter()
        .find(|row| row.rule == "adm-family")
        .unwrap();
    assert!(!cert.slots.rows[number(admission, "r") as usize]
        .node
        .role
        .is_private());
    verdict(&m, &partial_recursor_fact(&cert, admission)).unwrap();

    let mut hidden = cert.clone();
    let mut members = Vec::new();
    for (i, row) in hidden.slots.rows.iter_mut().enumerate() {
        if let vlean_cert::SlotRole::Admitted { rank } = row.node.role {
            if matches!(
                row.node.kind,
                SlotKind::Inductive | SlotKind::Constructor | SlotKind::Recursor
            ) {
                row.node.role = vlean_cert::SlotRole::Private { rank };
                members.push(i as u64);
            }
        }
    }
    hidden.exports.retain(|e| !members.contains(e));
    hidden.rules.retain(|row| row.rule != "digest");
    let admission = hidden
        .rules
        .iter()
        .find(|row| row.rule == "adm-family")
        .unwrap();
    assert!(hidden.slots.rows[number(admission, "r") as usize]
        .node
        .role
        .is_private());
    let unforged = vlean_prove::kernel::witness::build(&m.circuit, &hidden, &m.vk)
        .unwrap()
        .0;
    assert_eq!(
        m.unbalanced_buses(&unforged),
        [Bus::PrivateFamilyUse as u16].into()
    );
    let forged = partial_recursor_fact(&hidden, admission);
    let traces = vlean_prove::kernel::witness::build(&m.circuit, &forged, &m.vk)
        .unwrap()
        .0;
    assert!(m.failing_airs(&traces).is_empty());
    assert_eq!(
        m.unbalanced_buses(&traces),
        [Bus::SlotPrivate as u16, Bus::PrivateFamilyUse as u16].into()
    );
    let error = vlean_refcheck::check(&forged).unwrap_err().to_string();
    assert!(error.contains("expected a public recursor head"), "{error}");
}
