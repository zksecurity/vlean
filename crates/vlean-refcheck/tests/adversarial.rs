//! Adversarial certificates for inductive admission (`DESIGN.md` section 11.10).
//!
//! Each case appends to an honest fixture an inductive block that the kernel rejects
//! (`vlean_trace::lenient::cases`). The ordinary port must reject it with the intended check
//! (the control). With that check skipped by a test-only lenient switch, the tracer attempts a
//! certificate; the reference checker must reject every certificate it produces, unless the
//! certificate certifies only declarations the kernel accepts. Forgeries then write the rows a
//! malicious prover would write where the recorder refuses, so that the violated property is the
//! only thing wrong, and the reference checker must reject them for that reason.
use vlean_cert::Certificate;
use vlean_hash as hash;
use vlean_trace::lenient::{
    cases::{cases, forgeries, forgery_export, forgery_skip, honest_export, Case},
    export,
};

/// What happens to a case's lenient attempt.
enum Outcome {
    /// A positive control: the kernel accepts it and the certificate certifies its members.
    Accepted,
    /// Even the lenient port cannot carry on (substring of its error).
    NotGenerable(&'static str),
    /// The recorder cannot write the rows (class N; substring of its error).
    NoCertificate(&'static str),
    /// A certificate is produced and the reference checker rejects it (class C).
    Rejected(&'static str),
    /// A certificate is produced and accepted, but it certifies the kernel's members, not the
    /// exported ones: the changed member's exported core is not certified, and every certified
    /// core is the core of the honest block the kernel accepts.
    CertifiesKernelMembers(&'static str),
}
use Outcome::*;

const NONPOSITIVE: Outcome = NoCertificate("recursive field has a nonpositive argument domain");
const INDEX: Outcome = NoCertificate("block occurrence in an inductive index");
const APPLICATION: Outcome =
    NoCertificate("inductive parameters, universes or index count do not match");
const LEQ: Outcome = NoCertificate("level inequality is false");
const LEVEL_EQ: Outcome = NoCertificate("levels are not equivalent");
const SORT: Outcome = NoCertificate("expected the family telescope to end in a sort");
const DEFEQ: Outcome = NoCertificate("no base equality rule for kernel equality");
const OTHER_BLOCK: Outcome = NoCertificate("recursive field targets a different block");
const ELIMINATION: Outcome = Rejected("(adm-family-block): incorrect elimination mode");
const K_FLAG: Outcome = Rejected("(adm-family): incorrect K flag");

/// The reference outcome of every case, in catalogue order.
const OUTCOMES: &[(&str, Outcome)] = &[
    ("negative_occurrence", NONPOSITIVE),
    ("negative_occurrence_two_arrows_deep", NONPOSITIVE),
    ("negative_occurrence_under_definition", NONPOSITIVE),
    ("positive_occurrence_under_definition", Accepted),
    ("occurrence_in_result_index", INDEX),
    ("occurrence_in_recursive_field_index", INDEX),
    ("non_uniform_parameter", APPLICATION),
    (
        "constructor_returns_another_type",
        NotGenerable("invalid inductive application"),
    ),
    ("constructor_result_wrong_parameter", APPLICATION),
    (
        "constructor_result_too_few_arguments",
        NotGenerable("invalid inductive application"),
    ),
    ("field_universe_too_big", LEQ),
    ("field_universe_too_big_polymorphic", LEQ),
    ("field_universe_imax_parameter", LEQ),
    ("field_universe_imax_parameter_control", Accepted),
    ("mutual_field_universe_in_larger_sort", LEVEL_EQ),
    ("mutual_different_sorts", LEVEL_EQ),
    ("type_not_a_sort", SORT),
    ("type_reduces_to_non_sort", SORT),
    ("mutual_parameters_disagree", DEFEQ),
    ("constructor_parameters_disagree", DEFEQ),
    (
        "duplicate_constructor_names",
        NotGenerable("duplicate declaration name"),
    ),
    ("prop_two_constructors_large_elimination", ELIMINATION),
    ("prop_data_field_large_elimination", ELIMINATION),
    ("prop_k_with_field", K_FLAG),
    ("mutual_prop_k", K_FLAG),
    (
        "recursor_rule_differs",
        NoCertificate("constructed computation rule differs from the export"),
    ),
    (
        "recursor_num_motives_differs",
        CertifiesKernelMembers("Good.rec"),
    ),
    (
        "recursor_num_minors_differs",
        CertifiesKernelMembers("Good.rec"),
    ),
    (
        "recursor_num_indices_differs",
        CertifiesKernelMembers("Good.rec"),
    ),
    ("recursor_k_differs", CertifiesKernelMembers("Good.rec")),
    (
        "type_mentions_its_block",
        NoCertificate("an inductive type mentions its block"),
    ),
    (
        "nested_loose_bound_variable",
        NotGenerable("expansion does not terminate"),
    ),
    ("nested_occurrence_in_container_index", OTHER_BLOCK),
    ("nested_container_is_a_definition", OTHER_BLOCK),
    ("nested_negative_occurrence", NONPOSITIVE),
    (
        "nested_restored_recursor_differs",
        NoCertificate("restored term differs from the nested export"),
    ),
];

/// The reference checker's error for every forgery, or the recorder's when even the forging
/// switches cannot write a certificate.
const FORGED: &[(&str, Result<&str, &str>)] = &[
    (
        "negative_field_with_open_domains",
        Ok("(family-hyps-erased): missing structural premise ArrayOccurs"),
    ),
    (
        "negative_field_as_plain",
        Ok("(family-hyps-plain): missing structural premise Occurs"),
    ),
    (
        "negative_field_as_plain_with_forged_occurs",
        Ok("(occurs-pi): incorrect occurrence bit"),
    ),
    (
        "doubly_negative_field_with_open_domains",
        Ok("(family-hyps-erased): missing structural premise ArrayOccurs"),
    ),
    (
        "negative_definition_field_with_open_domains",
        Ok("(family-hyps-erased): missing structural premise ArrayOccurs"),
    ),
    (
        "negative_definition_field_as_plain_with_forged_occurs",
        Ok("(occurs-app): incorrect occurrence bit"),
    ),
    (
        "result_index_occurrence",
        Ok("(ind-args-snoc): missing structural premise Occurs"),
    ),
    (
        "recursive_field_index_occurrence",
        Ok("(ind-args-snoc): missing structural premise Occurs"),
    ),
    (
        "non_uniform_parameter_application",
        Ok("(ind-app): missing structural premise IndArgs"),
    ),
    (
        "constructor_result_wrong_parameter_application",
        Ok("(ind-app): missing structural premise IndArgs"),
    ),
    (
        "mutual_parameters_forged_defeq",
        Ok("(open-tele-snoc): missing ranked premise 2 DefEq"),
    ),
    (
        "constructor_parameters_forged_defeq",
        Ok("(open-tele-snoc): missing ranked premise 2 DefEq"),
    ),
    (
        "field_universe_forged_leq",
        Ok("(ctor-field): missing ranked premise 2 Leq"),
    ),
    (
        "polymorphic_field_universe_forged_leq",
        Ok("(ctor-field): missing ranked premise 2 Leq"),
    ),
    (
        "imax_field_universe_forged_leq",
        Ok("missing ranked premise 3 Leq"),
    ),
    (
        "mutual_universes_forged_leq",
        Ok("(adm-family): missing structural premise LNorm"),
    ),
    (
        "mutual_field_universe_forged_leq",
        Ok("(family-fields-snoc): missing ranked premise 3 Leq"),
    ),
    (
        "type_not_a_sort_at_level_zero",
        Ok("(adm-family): expression result_sort is not Sort"),
    ),
    ("type_mentioning_its_block", Err("unknown constant")),
    (
        "container_index_field_as_plain_with_forged_occurs",
        Ok("(occurs-app): incorrect occurrence bit"),
    ),
    (
        "definition_container_field_as_plain_with_forged_occurs",
        Ok("(occurs-app): incorrect occurrence bit"),
    ),
    (
        "nested_negative_field_with_open_domains",
        Ok("(family-hyps-erased): missing structural premise ArrayOccurs"),
    ),
    (
        "exported_rule_rhs",
        Ok("(family-ctor): missing structural premise Get"),
    ),
    (
        "exported_restored_rule",
        Ok("(nested-restore-rule): missing structural premise CloseLam"),
    ),
    (
        "nested_site_as_miss",
        Ok("(nested-site-clear): missing structural premise ArrayOccurs"),
    ),
    (
        "auxiliary_copy_omits_constructor",
        Ok("(nested-ctors-step): missing ranked premise 1 NestedCopy"),
    ),
    (
        "duplicate_constructor_name",
        Ok("(digest): structural digest mismatch"),
    ),
];

fn certified_cores(cert: &Certificate) -> Vec<[u32; 8]> {
    let batch = vlean_refcheck::check(cert).unwrap();
    batch
        .exports
        .iter()
        .map(|c| {
            hash::to_u32s(&hash::core(
                &hash::from_u32s(c.address),
                &hash::from_u32s(c.info),
                &hash::from_u32s(c.axioms),
            ))
        })
        .collect()
}

fn run_case(case: &Case, outcome: &Outcome) {
    let name = case.name;
    let built = (case.build)(case.skip);
    // (K) The ordinary port rejects the declaration with the intended check.
    let verdict = export::port_verdict(&built.text);
    match case.control {
        None => verdict.unwrap_or_else(|e| panic!("{name}: positive control rejected: {e}")),
        Some(expected) => {
            let error = verdict.expect_err(name);
            assert!(error.contains(expected), "{name}: control {error:?}");
        }
    }
    if let NotGenerable(expected) = outcome {
        let error = built.generation.expect_err(name);
        assert!(error.contains(expected), "{name}: {error:?}");
        return;
    }
    built.generation.unwrap_or_else(|e| panic!("{name}: {e}"));
    let names = export::last_block_members(&built.text);
    let certificate = export::certify(&built.text, &names, case.skip);
    match outcome {
        NotGenerable(_) => unreachable!(),
        NoCertificate(expected) => {
            let error = certificate.expect_err(name);
            assert!(error.contains(expected), "{name}: {error:?}");
        }
        Rejected(expected) => {
            let cert = certificate.unwrap_or_else(|e| panic!("{name}: {e}"));
            let error = vlean_refcheck::check(&cert).expect_err(name).to_string();
            assert!(error.contains(expected), "{name}: {error:?}");
        }
        Accepted => {
            let cert = certificate.unwrap_or_else(|e| panic!("{name}: {e}"));
            let expected: Vec<_> = export::importer_cores(&built.text, &names)
                .into_iter()
                .map(|(_, core)| core)
                .collect();
            let mut certified = certified_cores(&cert);
            let mut sorted = expected.clone();
            certified.sort();
            sorted.sort();
            assert_eq!(certified, sorted, "{name}");
        }
        CertifiesKernelMembers(changed) => {
            let cert = certificate.unwrap_or_else(|e| panic!("{name}: {e}"));
            let certified = certified_cores(&cert);
            let bad = export::importer_cores(&built.text, &names);
            let honest = honest_export("honest_pair");
            let honest = export::importer_cores(&honest.text, &names);
            for ((member, bad_core), (_, honest_core)) in bad.iter().zip(&honest) {
                assert!(certified.contains(honest_core), "{name}: {member}");
                if member == changed {
                    assert_ne!(bad_core, honest_core, "{name}");
                    assert!(!certified.contains(bad_core), "{name}: SOUNDNESS: {member}");
                }
            }
            assert_eq!(certified.len(), honest.len(), "{name}");
        }
    }
}

#[test]
fn bad_inductive_declarations_are_not_certified() {
    let cases = cases();
    assert_eq!(
        cases.iter().map(|c| c.name).collect::<Vec<_>>(),
        OUTCOMES.iter().map(|(n, _)| *n).collect::<Vec<_>>()
    );
    for (case, (_, outcome)) in cases.iter().zip(OUTCOMES) {
        run_case(case, outcome);
    }
}

#[test]
fn forged_certificates_are_rejected_for_the_forged_property() {
    let forgeries = forgeries();
    assert_eq!(
        forgeries.iter().map(|f| f.name).collect::<Vec<_>>(),
        FORGED.iter().map(|(n, _)| *n).collect::<Vec<_>>()
    );
    for (forgery, (name, expected)) in forgeries.iter().zip(FORGED) {
        let built = forgery_export(forgery);
        built.generation.unwrap_or_else(|e| panic!("{name}: {e}"));
        let names = export::last_block_members(&built.text);
        let certificate = export::certify(&built.text, &names, &forgery_skip(forgery));
        match expected {
            Err(expected) => {
                let error = certificate.expect_err(name);
                assert!(error.contains(expected), "{name}: {error:?}");
            }
            Ok(expected) => {
                let mut cert = certificate.unwrap_or_else(|e| panic!("{name}: {e}"));
                if let Some(edit) = forgery.edit {
                    edit(&mut cert);
                }
                let error = vlean_refcheck::check(&cert).expect_err(name).to_string();
                assert!(error.contains(expected), "{name}: {error:?}");
            }
        }
    }
}

/// Without a lenient scope the tracer emits exactly what it emits inside an empty one, and the
/// honest blocks the forgeries start from are certified as exported.
#[test]
fn lenient_switches_are_off_by_default() {
    for honest in ["honest_pair", "honest_tree"] {
        let built = honest_export(honest);
        built.generation.unwrap();
        export::port_verdict(&built.text).unwrap();
        let names = export::last_block_members(&built.text);
        let outside = vlean_trace::lenient::export::certify_default(&built.text, &names).unwrap();
        let inside = export::certify(&built.text, &names, &[]).unwrap();
        assert_eq!(outside, inside, "{honest}");
        let mut certified = certified_cores(&outside);
        let mut expected: Vec<_> = export::importer_cores(&built.text, &names)
            .into_iter()
            .map(|(_, core)| core)
            .collect();
        certified.sort();
        expected.sort();
        assert_eq!(certified, expected, "{honest}");
    }
}
