//! Which rule AIRs share a selector group (DESIGN.md section 8.13).
//!
//! Every row of a group pays the LogUp cost of all its members' interactions, so only cold-path
//! rules are grouped: inductive admission and its structural helpers. The hot base calculus
//! stays one AIR per rule. Members must be row-local and have a silent padding row
//! (`Group::new` checks both).

use std::sync::Arc;

use crate::{
    air::{Group, Spec},
    Table,
};

/// Group name and member rule AIRs, in selector order.
pub const GROUPS: &[(&str, &[&str])] = &[
    (
        "group-quotient",
        &[
            "adm-quot-type",
            "adm-quot-mk",
            "adm-quot-lift",
            "adm-quot-ind",
            "red-quot-lift",
            "red-quot-ind",
            "import-opening-7",
            "import-opening-8",
            "import-opening-9",
            "import-opening-10",
        ],
    ),
    // The two widest admission AIRs: inductive family members and their constructors.
    ("group-family-member", &["adm-family", "family-ctor"]),
    (
        "group-admission",
        &[
            "adm-empty",
            "adm-direct",
            "adm-direct-prop",
            "adm-family-type",
            "adm-family-block",
            "direct-start",
            "recursor-rule",
            "recursor-direct-rule",
        ],
    ),
    (
        "group-direct",
        &[
            "direct-nullary",
            "direct-unary",
            "direct-field",
            "ctor-field",
        ],
    ),
    (
        "group-family-hyps",
        &[
            "family-hyps-nil",
            "family-hyps-plain",
            "family-hyps-rec",
            "family-hyps-erased",
        ],
    ),
    ("group-telescope", &["open-tele-nil", "open-tele-snoc"]),
    (
        "group-local-absence",
        &["local-absent", "local-array-absent", "locals-array-absent"],
    ),
    (
        "group-structural",
        &[
            "close-pi-nil",
            "close-pi-snoc",
            "close-lam-nil",
            "close-lam-snoc",
            "locals-after-nil",
            "locals-after-snoc",
            "contains-nil",
            "contains-snoc",
            "reverse-nil",
            "reverse-snoc",
            "array-occurs-nil",
            "array-occurs-snoc",
            "pi-tail-nil",
            "pi-tail-step",
            "lam-tail-nil",
            "lam-tail-step",
        ],
    ),
    (
        "group-occurs",
        &[
            "occurs-app",
            "occurs-const",
            "occurs-lam",
            "occurs-leaf",
            "occurs-proj",
            "occurs-let",
            "occurs-pi",
            "uniform-plain",
            "uniform-target",
            "uniform-app",
            "uniform-lam",
            "uniform-pi",
            "uniform-proj",
            "uniform-let",
            "annotation-leaf",
            "annotation-const",
            "annotation-step",
        ],
    ),
    (
        "group-inductive-helpers",
        &[
            "ind-member-nil",
            "ind-member-snoc",
            "lparams-nil",
            "lparams-snoc",
            "lam-prefix-nil",
            "lam-prefix-step",
            "bvar-app-nil",
            "bvar-app-snoc",
            "ind-args-base",
            "ind-args-snoc",
            "ind-app",
            "nested-stage",
        ],
    ),
    (
        "group-natural-comparison",
        &[
            "red-nat-ble-true",
            "red-nat-ble-false",
            "red-nat-zero",
            "red-nat-succ",
            "red-nat-succ-lit",
        ],
    ),
    (
        "group-natural-difference",
        &[
            "red-nat-sub",
            "red-nat-sub-trunc",
            "red-nat-beq-true",
            "red-nat-beq-less",
            "red-nat-shift-left",
            "red-nat-shift-right",
            "red-nat-shift-left-zero",
            "red-nat-shift-right-zero",
            "red-nat-land",
            "red-nat-lor",
            "red-nat-xor",
            "red-nat-beq-greater",
        ],
    ),
    (
        "group-natural-product",
        &[
            "nat-product-start",
            "nat-product-step",
            "nat-product-inner-start",
            "nat-product-inner-step",
            "nat-product-small",
            "nat-product-complete",
            "red-nat-mul",
            "nat-power-zero",
            "nat-power-even",
            "nat-power-odd",
            "red-nat-pow",
            "red-nat-pow-base",
            "red-nat-gcd-left",
            "red-nat-gcd-right",
            "red-nat-div",
            "red-nat-mod",
            "red-nat-div-zero",
            "red-nat-mod-zero",
        ],
    ),
    // Carry rows also serve standalone addition and literal expansion.
    ("group-nat-add", &["nat-add-nil", "nat-add-snoc"]),
    (
        "group-nat-logic-shift",
        &[
            "nat-logic-nil",
            "nat-logic-step",
            "nat-shift-nil",
            "nat-shift-left",
            "nat-shift-right",
        ],
    ),
    // `red-iota*`, the projection rules, and structure and unit eta consume `Bus::Concat`,
    // `Bus::Apps`, and `Bus::CtorOf` on the reduction path, in batches that may admit no
    // inductive at all; in their own small group they do not pay for the admission helpers.
    (
        "group-reduction-helpers",
        &[
            "concat-nil",
            "concat-snoc",
            "apps-nil",
            "apps-snoc",
            "ctor-parent",
        ],
    ),
    // Positional renaming of universe parameters into a recursor's scope (`docs/rules.md`
    // sections 3.2 and 3.3): used only by inductive admission, so cold-path.
    (
        "group-level-shift",
        &[
            "linstl-skip",
            "linstl-param",
            "linstl-zero",
            "linstl-succ",
            "linstl-max",
            "linstl-imax",
            "linsta-nil",
            "linsta-snoc",
            "linst-skip",
            "linst-sort",
            "linst-const",
            "linst-app",
            "linst-lam",
            "linst-pi",
            "linst-proj",
            "linst-let",
        ],
    ),
    // The kernel's `mk_max` and `mk_imax` (`docs/rules.md` section 3.10).
    (
        "group-level-combine",
        &[
            "lmax-explicit",
            "lmax-same",
            "lmax-zero-l",
            "lmax-zero-r",
            "lmax-absorb-r",
            "lmax-absorb-l",
            "lmax-offset",
            "lmax-plain",
            "limax-pos",
            "limax-zero-r",
            "limax-zero-l",
            "limax-one-l",
            "limax-same",
            "limax-plain",
        ],
    ),
    // The kernel's level order and normal form (`docs/rules.md` section 5).
    (
        "group-level-normal",
        &[
            "llt-offset",
            "llt-zero",
            "llt-max",
            "llt-imax",
            "llt-param",
            "llt-lhs",
            "llt-rhs",
            "lflat-leaf",
            "lflat-l",
            "lflat-r",
            "lnorm-atom",
            "lnorm-imax",
            "lnorm-max",
            "lnorm-arg",
            "lnlist-one",
            "lnlist-snoc",
            "ldom-max",
            "ldom-leaf",
            "ldomn-max",
            "ldomn-leaf",
        ],
    ),
    // The kernel's `is_geq` (`docs/rules.md` section 5): only inductive admission compares
    // universes by `is_geq`, so cold-path.
    (
        "group-level-geq",
        &[
            "geq-eq",
            "geq-zero",
            "geq-max-r",
            "geq-max-l",
            "geq-imax-r",
            "geq-imax-l",
            "geq-offset",
            "geq-succ",
        ],
    ),
    (
        "group-block-digest",
        &[
            "bldigest",
            "block-digest-0",
            "block-digest-2",
            "block-digest-3",
            "block-digest-4",
            "block-digest-5",
            "block-digest-6",
            "block-digest-7",
            "block-digest-8",
            "block-digest-9",
            "block-digest-10",
            "block-digest-self",
            "block-index-nil",
            "block-index-snoc",
        ],
    ),
    (
        "group-family-fields",
        &[
            "family-fields-nil",
            "family-fields-prop",
            "family-fields-snoc",
        ],
    ),
    (
        "group-string",
        &[
            "string-list-nil",
            "string-list-cons",
            "string-expand",
            "defeq-string",
            "red-proj-string",
            "red-iota-string",
        ],
    ),
    // Evidence that the kernel's `reduce_nat` returns no result (`docs/rules.md` section 7.4).
    (
        "group-evaluation-guards",
        &[
            "red-delta-nat-left",
            "red-delta-nat-right",
            "stuck-fvar",
            "stuck-const",
            "stuck-proj",
            "stuck-rec",
            "stuck-rec-one",
            "stuck-rec-opaque",
            "stuck-quot",
            "stuck-succ",
            "defeq-red-ev",
            "defeq-app-ev",
            "defeq-delta-nat",
            // Structure eta in iota consumes `Stuck`; grouped so that it does not activate
            // this group from a standalone AIR.
            "red-iota-eta",
        ],
    ),
    // `NatSafe` evidence: consumed by the standalone `red-iota-succ`, so kept narrow.
    ("group-nat-safe", &["nat-safe-red", "nat-safe-stuck"]),
    // `whnf_core` normality: `Shape` for the plain `defeq-app` and `defeq-red`, `Normal` for
    // the evidence variants and the rarer comparisons (`docs/rules.md` section 7.4).
    ("group-shape", &["shape-const", "shape-other"]),
    (
        "group-normal",
        &[
            "normal-shape",
            "normal-stuck",
            "normal-partial-rec",
            "normal-partial-quot",
            "normal-proj",
        ],
    ),
];

/// Default selector group by family, in `vlean_cert::schema::NESTED_PUBLIC_FAMILIES`
/// order. Single-variable instantiation and abstraction have a separate group
/// (see `production`). The 16 groups and `block-spec-prefix` bring K to 255 AIRs.
pub const NESTED_PUBLIC_GROUPS: &[(&str, &str)] = &[
    ("shift", "group-np-shift"),
    ("apps", "group-np-replace"),
    ("occur", "group-np-occur"),
    ("tele", "group-np-tele"),
    ("level", "group-np-level"),
    ("header", "group-np-seal"),
    ("view", "group-np-view"),
    ("infer", "group-np-infer"),
    ("compare", "group-np-compare"),
    ("walk", "group-np-walk"),
    ("classes", "group-np-class"),
    ("generator", "group-np-class"),
    ("select", "group-np-select"),
    ("apart", "group-np-apart"),
    ("recursor", "group-np-recursor"),
    ("iota", "group-np-iota"),
    ("tables", "group-np-iota"),
    ("seal", "group-np-seal"),
];

/// The groups of the production circuit, with nested rules in catalog order within each group.
pub fn production() -> Vec<(&'static str, Vec<&'static str>)> {
    assert!(
        NESTED_PUBLIC_GROUPS
            .iter()
            .map(|(family, _)| family)
            .eq(vlean_cert::schema::NESTED_PUBLIC_FAMILIES),
        "every nested public family needs a group"
    );
    let mut groups: Vec<(&'static str, Vec<&'static str>)> = GROUPS
        .iter()
        .map(|&(name, members)| (name, members.to_vec()))
        .collect();
    let start = groups.len();
    for &(family, group) in NESTED_PUBLIC_GROUPS {
        let members = vlean_cert::schema::nested_public_rules(family)
            .filter(|schema| !schema.reference_only)
            .map(|schema| schema.rule.as_str());
        match groups[start..].iter_mut().find(|(name, _)| *name == group) {
            Some((_, existing)) => existing.extend(members),
            None => groups.push((group, members.collect())),
        }
    }
    // Closing and reopening recursor telescopes accounts for almost all shift rows on
    // large blocks (1.49M of 1.51M on EqCnstr). Each padded row pays for every member's
    // interactions. Keep these two operations out of the much wider general shift group.
    let (_, shift) = groups[start..]
        .iter_mut()
        .find(|(name, _)| *name == "group-np-shift")
        .expect("the shift group");
    let (single, other) = std::mem::take(shift).into_iter().partition(|rule| {
        rule.starts_with("np-shift-inst1-") || rule.starts_with("np-shift-abs1-")
    });
    *shift = other;
    groups.push(("group-np-shift-single", single));
    groups.retain(|(_, members)| !members.is_empty());
    groups
}

/// Compile `groups` out of `specs`. Ungrouped specs keep their order and come first.
pub fn tables(specs: Vec<Spec>, groups: &[(&str, &[&str])]) -> Vec<Table> {
    let table = groups;
    let mut specs: Vec<Option<Spec>> = specs.into_iter().map(Some).collect();
    let mut groups = Vec::with_capacity(table.len());
    for &(name, rules) in table {
        let members = rules
            .iter()
            .map(|&rule| {
                let index = specs
                    .iter()
                    .position(|spec| spec.as_ref().is_some_and(|spec| spec.name == rule))
                    .unwrap_or_else(|| panic!("group {name}: no ungrouped AIR named {rule}"));
                specs[index].take().unwrap()
            })
            .collect();
        groups.push(Table::Group(Arc::new(Group::new(name, members))));
    }
    specs
        .into_iter()
        .flatten()
        .map(|spec| Table::Single(Arc::new(spec)))
        .chain(groups)
        .collect()
}
