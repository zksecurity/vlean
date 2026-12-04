//! Adversarial certificates for inductive admission (`DESIGN.md` section 11.10): the lenient
//! tracer's certificates for declarations the kernel rejects (class C) and the forgeries of
//! `vlean_trace::lenient::cases`, replayed in the AIR debugger. Traces come from the witness
//! generator in its permissive mode, which keeps lookups without a provider, so that the
//! rejection is the AIRs' and not the honest witness generator's. The reference checker's view of
//! the same certificates is `crates/vlean-refcheck/tests/adversarial.rs`.
use super::nested::{Expect, Mutations};
use super::*;
use vlean_circuit::air::Bus;
use vlean_trace::lenient::{
    cases::{cases, forgeries, forgery_export, forgery_skip},
    export,
};

enum Circuit {
    /// The debugger accepts, and the export root is the reference checker's (whose test shows
    /// that it certifies only members the kernel accepts).
    Accepted,
    /// The debugger rejects, with these unbalanced buses or failing AIRs among the reasons.
    Rejected(&'static [Expect]),
}
use Circuit::*;

const ELIMINATION: Circuit = Rejected(&[Expect::Air("group-admission")]);
const K_FLAG: Circuit = Rejected(&[Expect::Air("group-family-member")]);
const INTERFACE: Circuit = Rejected(&[Expect::Bus(Bus::InterfaceFold)]);

/// The circuit outcome of every case for which the lenient tracer produces a certificate.
const CASES: &[(&str, Circuit)] = &[
    ("positive_occurrence_under_definition", Accepted),
    ("field_universe_imax_parameter_control", Accepted),
    ("prop_two_constructors_large_elimination", ELIMINATION),
    ("prop_data_field_large_elimination", ELIMINATION),
    ("prop_k_with_field", K_FLAG),
    ("mutual_prop_k", K_FLAG),
    ("recursor_num_motives_differs", INTERFACE),
    ("recursor_num_minors_differs", INTERFACE),
    ("recursor_num_indices_differs", INTERFACE),
    ("recursor_k_differs", INTERFACE),
];

const ARRAY_OCCURS: Circuit = Rejected(&[Expect::Bus(Bus::ArrayOccurs)]);
const OCCURS: Circuit = Rejected(&[Expect::Bus(Bus::Occurs)]);
const OCCURS_BIT: Circuit = Rejected(&[Expect::Air("group-occurs")]);
const IND_ARGS: Circuit = Rejected(&[Expect::Bus(Bus::IndArgs)]);
const DEFEQ: Circuit = Rejected(&[Expect::Bus(Bus::DefEq)]);
const LEQ: Circuit = Rejected(&[Expect::Bus(Bus::Leq)]);

/// The circuit outcome of every forgery that yields a certificate.
const FORGED: &[(&str, Circuit)] = &[
    ("negative_field_with_open_domains", ARRAY_OCCURS),
    ("negative_field_as_plain", OCCURS),
    ("negative_field_as_plain_with_forged_occurs", OCCURS_BIT),
    ("doubly_negative_field_with_open_domains", ARRAY_OCCURS),
    ("negative_definition_field_with_open_domains", ARRAY_OCCURS),
    (
        "negative_definition_field_as_plain_with_forged_occurs",
        OCCURS_BIT,
    ),
    ("result_index_occurrence", OCCURS),
    ("recursive_field_index_occurrence", OCCURS),
    ("non_uniform_parameter_application", IND_ARGS),
    ("constructor_result_wrong_parameter_application", IND_ARGS),
    ("mutual_parameters_forged_defeq", DEFEQ),
    ("constructor_parameters_forged_defeq", DEFEQ),
    ("field_universe_forged_leq", LEQ),
    ("polymorphic_field_universe_forged_leq", LEQ),
    ("imax_field_universe_forged_leq", LEQ),
    (
        "mutual_universes_forged_leq",
        Rejected(&[Expect::Bus(Bus::LNorm)]),
    ),
    ("mutual_field_universe_forged_leq", LEQ),
    (
        "type_not_a_sort_at_level_zero",
        Rejected(&[Expect::Air("group-family-member")]),
    ),
    (
        "container_index_field_as_plain_with_forged_occurs",
        OCCURS_BIT,
    ),
    (
        "definition_container_field_as_plain_with_forged_occurs",
        OCCURS_BIT,
    ),
    ("nested_negative_field_with_open_domains", ARRAY_OCCURS),
    ("exported_rule_rhs", Rejected(&[Expect::Bus(Bus::Get)])),
    (
        "exported_restored_rule",
        Rejected(&[Expect::Bus(Bus::CloseLam)]),
    ),
    ("nested_site_as_miss", ARRAY_OCCURS),
    (
        "auxiliary_copy_omits_constructor",
        Rejected(&[Expect::Bus(Bus::NestedCopy)]),
    ),
    (
        "duplicate_constructor_name",
        Rejected(&[Expect::Air("direct-ctor-name"), Expect::Bus(Bus::ExprHash)]),
    ),
];

fn replay(m: &Mutations, cert: &Certificate, expected: &Circuit, label: &str) {
    match expected {
        Accepted => {
            let traces = m.honest(cert);
            let reference = vlean_refcheck::check(cert).unwrap();
            assert_eq!(
                traces[EXPORTS_AIR].as_ref().unwrap().public_values,
                hash::from_u32s(reference.export_root),
                "{label}"
            );
        }
        Rejected(reasons) => {
            let traces = vlean_prove::kernel::witness::build(&m.circuit, cert, &m.vk)
                .unwrap_or_else(|e| panic!("{label}: {e:#}"))
                .0;
            for reason in reasons.iter() {
                let reason = match reason {
                    Expect::Bus(bus) => Expect::Bus(*bus),
                    Expect::Air(air) => Expect::Air(air),
                };
                m.reject(&traces, reason, label);
            }
        }
    }
}

#[test]
fn adversarial_inductive_certificates_fail_in_the_air_debugger() {
    let m = Mutations::new();
    let mut certified = Vec::new();
    for case in cases() {
        let built = (case.build)(case.skip);
        if built.generation.is_err() {
            continue;
        }
        let names = export::last_block_members(&built.text);
        if let Ok(cert) = export::certify(&built.text, &names, case.skip) {
            certified.push(case.name);
            let (_, expected) = CASES
                .iter()
                .find(|(name, _)| *name == case.name)
                .unwrap_or_else(|| panic!("{}: unexpected certificate", case.name));
            replay(&m, &cert, expected, case.name);
        }
    }
    assert_eq!(
        certified,
        CASES.iter().map(|(name, _)| *name).collect::<Vec<_>>()
    );

    let mut forged = Vec::new();
    for forgery in forgeries() {
        let built = forgery_export(&forgery);
        let names = export::last_block_members(&built.text);
        let Ok(mut cert) = export::certify(&built.text, &names, &forgery_skip(&forgery)) else {
            continue;
        };
        if let Some(edit) = forgery.edit {
            edit(&mut cert);
        }
        forged.push(forgery.name);
        let (_, expected) = FORGED
            .iter()
            .find(|(name, _)| *name == forgery.name)
            .unwrap_or_else(|| panic!("{}: unexpected certificate", forgery.name));
        replay(&m, &cert, expected, forgery.name);
    }
    assert_eq!(
        forged,
        FORGED.iter().map(|(name, _)| *name).collect::<Vec<_>>()
    );
}
