use super::*;
use vlean_trace::lenient::{
    export::{certify, last_block_members, Block, Export},
    Check,
};

fn source(name: &str, ty: &str, ctor: &str, skip: &[Check]) -> String {
    let mut export = Export::new(INDUCTIVES);
    export.axiom("SeparationPredicate", &[], "(A : Type) → A → Type");
    export.axiom("SeparationNumber", &[], "(A : Type) → A → Nat");
    export
        .block(
            &Block {
                universes: &[],
                params: 0,
                types: vec![(name, ty, vec![("mk", ctor)])],
                nested: 0,
            },
            skip,
            |_, _| {},
        )
        .unwrap();
    export.text()
}

#[test]
fn separation_reads_plain_argument_and_erased_subjects() {
    let text = source("SeparationSites", "Type", "(child : SeparationSites) → Nat → (Bool → SeparationSites) → Ignores.{0} SeparationSites → SeparationSites", &[]);
    let cert = control(&Mutations::new(), &text, "SeparationSites.rec");
    let m = Mutations::new();
    let mut sites = std::collections::BTreeSet::new();
    for (rule, subject) in [
        ("family-hyps-plain", "subject"),
        ("family-hyps-rec", "argument_domains"),
        ("family-hyps-erased", "subject"),
    ] {
        let step = cert
            .rules
            .iter()
            .find(|r| {
                r.rule == rule
                    && number(
                        r,
                        if rule == "family-hyps-rec" {
                            "previous_recursive_fields"
                        } else {
                            "recursive_fields"
                        },
                    ) != 0
                    && number(r, subject) != 0
            })
            .expect(rule);
        let locals = number(
            step,
            if rule == "family-hyps-rec" {
                "previous_recursive_fields"
            } else {
                "recursive_fields"
            },
        );
        let xs = number(step, subject);
        assert!(
            sites.insert((locals, xs)),
            "each site needs a distinct absence lookup"
        );
        let mut bad = cert.clone();
        bad.rules.retain(|r| {
            !(r.rule == "locals-array-absent"
                && number(r, "locals") == locals
                && number(r, "xs") == xs)
        });
        assert_eq!(bad.rules.len() + 1, cert.rules.len());
        m.reject(&m.traces(&bad), Expect::Bus(Bus::LocalsArrayAbsent), rule);
    }
}

fn forbidden_dependency(index: bool) {
    let m = Mutations::new();
    let skip = [
        Check::RecursorRules,
        Check::ForgeRecursorChecks,
        Check::ConstructorResult,
        Check::Positivity,
        Check::ForgePlainField,
        Check::ForgeIndexOccurrence,
    ];
    let (name, ty, good, bad) = if index {
        ("SeparationIndex", "Nat → Type", "(child : SeparationIndex Nat.zero) → SeparationIndex Nat.zero", "(child : SeparationIndex Nat.zero) → SeparationIndex (SeparationNumber (SeparationIndex Nat.zero) child)")
    } else {
        ("SeparationDomain", "Type", "(child : SeparationDomain) → Nat → SeparationDomain", "(child : SeparationDomain) → (SeparationPredicate SeparationDomain child) → SeparationDomain")
    };
    control(&m, &source(name, ty, good, &[]), &format!("{name}.rec"));
    let text = source(name, ty, bad, &skip);
    let cert = vlean_trace::certificate::with_forged_separation_for_test(|| {
        certify(&text, &last_block_members(&text), &skip)
    })
    .unwrap();
    assert!(vlean_refcheck::check(&cert).is_err());
    m.reject(&m.traces(&cert), Expect::Air("group-local-absence"), name);
}

#[test]
fn a_recursive_field_cannot_occur_in_a_later_domain() {
    forbidden_dependency(false);
}
#[test]
fn a_recursive_field_cannot_occur_in_a_result_index() {
    forbidden_dependency(true);
}
