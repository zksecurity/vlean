//! Controls of the nested public certificate rules, one module per family
//! (`docs/nested-public/<family>.json`). Rows are written by hand over small terms with
//! [`harness::Rows`]: an accepted control replays in `vlean-refcheck` and passes the AIR
//! debugger, a rejected control is refused by both, at a named bus or AIR.
use super::*;
use nested::{Expect, Mutations};
use vlean_circuit::air::Bus;

pub(super) mod harness;
mod np_apart;
mod np_apps;
mod np_classes;
mod np_compare;
mod np_generator;
mod np_header;
mod np_infer;
mod np_iota;
mod np_level;
mod np_occur;
mod np_recursor;
mod np_seal;
mod np_select;
mod np_shift;
mod np_tables;
mod np_tele;
mod np_view;
pub(super) use np_view::with_literal_rows;
mod np_walk;
mod producer;

use harness::Rows;

/// Every rule a family declares has controls in its module: each module lists the rules it
/// covers in `COVERED`.
#[test]
fn every_nested_public_rule_has_controls() {
    let covered: &[(&str, &[&str])] = &[
        ("shift", np_shift::COVERED),
        ("apps", np_apps::COVERED),
        ("occur", np_occur::COVERED),
        ("tele", np_tele::COVERED),
        ("level", np_level::COVERED),
        ("header", np_header::COVERED),
        ("view", np_view::COVERED),
        ("infer", np_infer::COVERED),
        ("compare", np_compare::COVERED),
        ("walk", np_walk::COVERED),
        ("classes", np_classes::COVERED),
        ("generator", np_generator::COVERED),
        ("select", np_select::COVERED),
        ("apart", np_apart::COVERED),
        ("recursor", np_recursor::COVERED),
        ("iota", np_iota::COVERED),
        ("tables", np_tables::COVERED),
        ("seal", np_seal::COVERED),
    ];
    assert!(covered
        .iter()
        .map(|(family, _)| family)
        .eq(vlean_cert::schema::NESTED_PUBLIC_FAMILIES));
    for &(family, rules) in covered {
        let declared: std::collections::BTreeSet<_> =
            vlean_cert::schema::nested_public_rules(family)
                .map(|schema| schema.rule.as_str())
                .collect();
        let rules: std::collections::BTreeSet<_> = rules.iter().copied().collect();
        assert_eq!(declared, rules, "{family}: declared rules and controls");
    }
}

/// The harness itself, on the existing `Spine` relation: `f a b` has head `f` and arguments
/// `[a, b]`.
fn spine_rows(rows: &mut Rows) -> [u64; 3] {
    let ty = rows.sort_zero();
    let f = rows.fvar(0, ty);
    let a = rows.fvar(1, ty);
    let b = rows.bvar(0);
    let fa = rows.app(f, a);
    let fab = rows.app(fa, b);
    let nil = rows.exprs(&[]);
    let one = rows.exprs(&[a]);
    let two = rows.exprs(&[a, b]);
    rows.row("spine-head", &[("e", f), ("as", nil)]);
    rows.row(
        "spine-app",
        &[
            ("e", fa),
            ("f", f),
            ("a", a),
            ("h", f),
            ("as", nil),
            ("as_prime", one),
        ],
    );
    rows.row(
        "spine-app",
        &[
            ("e", fab),
            ("f", fa),
            ("a", b),
            ("h", f),
            ("as", one),
            ("as_prime", two),
        ],
    );
    [fab, f, two]
}

#[test]
fn hand_built_rows_are_accepted() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    spine_rows(&mut rows);
    rows.accept(&m);
}

#[test]
fn hand_built_rows_are_rejected_at_the_missing_premise() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    spine_rows(&mut rows);
    // Without the inner `Spine(f a)` row, the outer row's premise has no provider.
    rows.remove("spine-app", 0);
    rows.reject(
        &m,
        "missing structural premise Spine",
        Expect::Bus(Bus::Spine),
        "spine without its inner row",
    );
}

#[test]
fn hand_built_rows_are_rejected_at_a_row_equation() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let [fab, _, two] = spine_rows(&mut rows);
    // A head row for an application: `spine-head` requires a non-application.
    rows.row("spine-head", &[("e", fab), ("as", two)]);
    rows.reject(
        &m,
        "spine-head shape mismatch",
        Expect::Air(harness::air_of(&m, "spine-head")),
        "spine-head on an application",
    );
}

#[test]
fn hand_built_traces_are_rejected_after_a_cell_mutation() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let [_, f, _] = spine_rows(&mut rows);
    let mut traces = rows.accept(&m);
    // The outer row claims head `f a` instead of `f`: its premise `Spine(f a) = (f a, …)` has no
    // provider. A mutated store-typed cell also unbalances that store's bus: the store
    // multiplicities were counted for the honest trace.
    let fa = rows.certificate().rules[1].fields["e"].clone();
    let Field::Integer(fa) = fa else {
        unreachable!()
    };
    assert_ne!(fa, f);
    *harness::cell(&m, &mut traces, "spine-app", 1, "h") = F::from_u64(fa);
    harness::reject_exact(
        &m,
        &traces,
        &[],
        &[Bus::Expr, Bus::Spine],
        "spine-app with a wrong head",
    );
}

#[test]
fn the_nested_rule_citations_resolve() {
    let check = std::process::Command::new("python3")
        .args(["-I", "scripts/check-citations.py"])
        .current_dir(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."))
        .output()
        .expect("python3 runs the citation check");
    assert!(
        check.status.success(),
        "{}",
        String::from_utf8_lossy(&check.stdout)
    );
}

/// The contract is declared once: the generated declarations follow the table
/// (`rule/nested_public/contract.tsv`, regenerate with `scripts/nested-public-contract.py`),
/// names and buses are unique, every name is the bus's own, the table's buses take the ids after
/// the hand-written ones in table order, and `vlean-refcheck` knows every bus at its width.
#[test]
fn the_bus_contract_is_declared_consistently() {
    use vlean_circuit::rule::nested_public::contract::{Ty, DECLS};
    // The generated files are what the generator writes from the table, byte for byte after
    // rustfmt: a hand edit of one (two same-typed fields swapped, an argument renamed) fails.
    let check = std::process::Command::new("python3")
        .args(["scripts/nested-public-contract.py", "--check"])
        .current_dir(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."))
        .output()
        .expect("python3 runs the contract generator");
    assert!(
        check.status.success(),
        "{}",
        String::from_utf8_lossy(&check.stderr)
    );
    let table: Vec<_> = include_str!("../../../src/rule/nested_public/contract.tsv")
        .lines()
        .filter(|line| !line.is_empty() && !line.starts_with('#'))
        .map(|line| line.split('\t').collect::<Vec<_>>())
        .collect();
    assert_eq!(table.len(), DECLS.len(), "regenerate the contract");
    for (row, decl) in table.iter().zip(DECLS) {
        assert_eq!(
            (row[0], row[1]),
            (decl.family, decl.name),
            "regenerate the contract"
        );
        let types: Vec<_> = row[3]
            .split(' ')
            .flat_map(|field| match field.split_once(':') {
                Some((_, ty)) => vec![ty],
                None => vec!["EA", "N"],
            })
            .collect();
        let declared: Vec<_> = decl
            .fields
            .iter()
            .map(|(_, ty)| format!("{ty:?}"))
            .collect();
        assert_eq!(types, declared, "{}: regenerate the contract", decl.name);
        assert_eq!(
            decl.bus.index(),
            row[2].parse::<u16>().unwrap(),
            "{}",
            decl.name
        );
    }
    let names: std::collections::BTreeSet<_> = DECLS.iter().map(|decl| decl.name).collect();
    let buses: std::collections::BTreeSet<_> = DECLS.iter().map(|decl| decl.bus.index()).collect();
    assert_eq!((names.len(), buses.len()), (DECLS.len(), DECLS.len()));
    let first = DECLS[0].bus.index();
    let rows = Rows::new();
    for (position, decl) in DECLS.iter().enumerate() {
        assert_eq!(format!("{:?}", decl.bus), decl.name);
        assert_eq!(decl.bus.index(), first + position as u16, "{}", decl.name);
        assert!(
            vlean_cert::schema::NESTED_PUBLIC_FAMILIES.contains(&decl.family),
            "{}",
            decl.name
        );
        let width: usize = decl
            .fields
            .iter()
            .map(|(_, ty)| if *ty == Ty::D { 8 } else { 1 })
            .sum();
        // An unread provide-once fact is refused for its count, after it was recognised.
        if let Err(e) =
            vlean_refcheck::check_assuming(rows.certificate(), &[(decl.name, vec![0; width])])
        {
            assert!(e.to_string().contains("provide-once"), "{}: {e}", decl.name);
        }
        assert!(vlean_refcheck::check_assuming(
            rows.certificate(),
            &[(decl.name, vec![0; width + 1])]
        )
        .is_err());
    }
}

/// The bus ids are contiguous: `0..N` for the `N` variants of `Bus`, with no gap and no
/// duplicate. The hand-written variants carry no explicit discriminant, so Rust numbers them
/// `0, 1, …`; the generated ones carry the ids of `contract.tsv`, which must continue that
/// sequence. The enum is read from `air.rs`, and the ids read for the generated variants are
/// compared with the compiled `Bus` values, so a removed bus cannot leave a hole silently.
#[test]
fn bus_ids_are_contiguous() {
    use vlean_circuit::rule::nested_public::contract::DECLS;
    let source = include_str!("../../../src/air.rs");
    let enum_body = source
        .split_once("pub enum Bus {\n")
        .and_then(|(_, rest)| rest.split_once("\n}\n"))
        .expect("the Bus enum")
        .0;
    let mut ids: Vec<(String, u16)> = Vec::new();
    let mut generated = false;
    for line in enum_body.lines().map(str::trim) {
        if line.starts_with("// BEGIN nested public buses") {
            generated = true;
        }
        if line.is_empty() || line.starts_with("//") || line.starts_with('#') {
            continue;
        }
        let variant = line.strip_suffix(',').expect("one variant per line");
        let (name, id) = match variant.split_once(" = ") {
            Some((name, id)) => {
                assert!(generated, "{name}: hand-written bus with a discriminant");
                (name, id.parse::<u16>().unwrap())
            }
            None => {
                assert!(!generated, "{variant}: generated bus without an id");
                (variant, ids.last().map_or(0, |(_, id)| id + 1))
            }
        };
        ids.push((name.to_string(), id));
    }
    let numbered: Vec<u16> = ids.iter().map(|(_, id)| *id).collect();
    let expected: Vec<u16> = (0..ids.len() as u16).collect();
    assert_eq!(numbered, expected, "bus ids are not contiguous");
    // The ids read here are the compiled ones.
    assert_eq!(Bus::Range.index(), 0);
    for decl in DECLS {
        let read = ids.iter().find(|(name, _)| name == decl.name).unwrap().1;
        assert_eq!(read, decl.bus.index(), "{}", decl.name);
    }
    assert_eq!(ids.last().unwrap().1, DECLS.last().unwrap().bus.index());
}

/// The key has exactly 256 AIRs, within the recursion verifier's 256: 238 before the port, the
/// restored `block-spec-prefix` and the 17 nested public groups, each present by name.
#[test]
fn the_nested_public_groups_fit_the_air_cap() {
    let groups: std::collections::BTreeSet<&str> = vlean_circuit::groups::NESTED_PUBLIC_GROUPS
        .iter()
        .map(|(_, group)| *group)
        .chain(
            vlean_circuit::groups::NESTED_FREQUENT
                .iter()
                .map(|(name, _)| *name),
        )
        .collect();
    assert_eq!(groups.len(), 17);
    let circuit = KernelCircuit::new();
    let present: std::collections::BTreeSet<&str> = circuit
        .tables()
        .iter()
        .map(|table| table.name())
        .filter(|name| name.starts_with("group-np-"))
        .collect();
    assert_eq!(present, groups, "the nested public groups of the key");
    assert!(circuit
        .tables()
        .iter()
        .any(|table| table.name() == "block-spec-prefix"));
    // The two range tables and Poseidon2 are AIRs besides the tables.
    assert_eq!(circuit.tables().len() + 3, 256, "the key's AIRs");
}

/// `BlockSpecPrefix` is provided for every prefix of any spec list, so it authenticates nothing
/// alone: it is sound only because its one reader, `np-view-blocktype`, pins the root through
/// `Address(c)`. A second reader must bring its own binding. The
/// `block-spec-prefix` AIR reads its own previous prefix, which is the chain, not a reader.
#[test]
fn block_spec_prefix_has_one_reader() {
    let ungrouped = KernelCircuit::with_groups(&[]);
    let readers: Vec<&str> = ungrouped
        .tables()
        .iter()
        .filter_map(|table| match table {
            vlean_circuit::Table::Single(spec) => Some(spec),
            vlean_circuit::Table::Group(_) => None,
        })
        .filter(|spec| {
            spec.bus_roles()
                .any(|role| role == (Bus::BlockSpecPrefix, false))
        })
        .map(|spec| spec.name.as_str())
        .collect();
    assert_eq!(readers, ["np-view-blocktype", "block-spec-prefix"]);
}

/// A premise stated by hand with `Rows::assume` stands in for a fact that another family's rows
/// will provide: the row is accepted with the assumption and refused without it.
#[test]
fn hand_stated_facts_stand_in_for_other_families() {
    let m = Mutations::new();
    let build = |assume: bool| {
        let mut rows = Rows::new();
        let ty = rows.sort_zero();
        let (f, v) = (rows.fvar(0, ty), rows.fvar(1, ty));
        let a = rows.bvar(0);
        let (e, out) = (rows.app(f, a), rows.app(f, v));
        rows.row("np-shift-inst1-fvar", &[("e", f), ("v", v), ("d", 0)]);
        let fields = [("e", e), ("v", v), ("d", 0), ("f", f), ("a", a)];
        let images = [("f_prime", f), ("a_prime", v), ("out", out)];
        rows.row("np-shift-inst1-app", &[&fields[..], &images].concat());
        if assume {
            rows.assume(Bus::NpInst1, &[a, v, 0, v]);
        }
        rows
    };
    build(true).accept(&m);
    build(false).reject(
        &m,
        "missing structural premise NestedPublic(NpInst1",
        Expect::Bus(Bus::NpInst1),
        "an unstated premise",
    );
}

/// A `block-spec-prefix` row provides `BlockSpecPrefix` for every prefix of its member
/// specifications (the facts `np-view-blocktype` reads): one AIR row per prefix, and the replay
/// concludes the same chain.
#[test]
fn block_spec_prefix_rows_provide_every_prefix() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let specs = vec![[1; 8], [2; 8]];
    let fields = [("u", 1), ("params", 0), ("count", 2)]
        .into_iter()
        .map(|(key, value)| (key.to_string(), Field::Integer(value)))
        .chain([("specs".to_string(), Field::Digests(specs))])
        .collect();
    rows.certificate_mut().rules.push(RuleInstance {
        rule: "block-spec-prefix".into(),
        fields,
        rank: None,
    });
    let traces = rows.accept(&m);
    assert_eq!(
        rule_rows(&m.circuit, &traces, "block-spec-prefix").1.len(),
        3
    );
}

/// A provide-once fact must be read as often as it is provided, in the replay as in the circuit.
#[test]
fn provide_once_facts_are_counted_in_the_replay() {
    let rows = Rows::new();
    let anchor = ("NpAnchor", vec![0, 1, 2]);
    let error = vlean_refcheck::check_assuming(rows.certificate(), &[anchor])
        .unwrap_err()
        .to_string();
    assert!(error.contains("provided 1 times, read 0 times"), "{error}");
}

/// The nested admission builders agree with the circuit's chains: the root `Rows::nested_root`
/// gives publication rows is the state the `block-spec-prefix` chain reaches over the members'
/// specifications (what `np-view-blocktype` reads), and a `bldigest` row replays.
#[test]
fn nested_admission_builders_agree_with_the_prefix_chain() {
    let mut rows = Rows::new();
    let one = {
        let zero = rows.zero();
        rows.succ(zero)
    };
    let sort = rows.sort(one);
    let ind = rows.admitted_slot(vlean_cert::SlotKind::Inductive, "T", 0, sort, None, 5);
    let lnil = rows.levels(&[]);
    let t = rows.cnst(ind, lnil);
    let ctor = rows.admitted_slot(vlean_cert::SlotKind::Constructor, "T.mk", 0, t, None, 5);
    let block = rows.exprs(&[t]);
    let root = rows.nested_root(0, 0, block, &[(ind, &[ctor])]);
    let relative = |rows: &Rows, slot: u64| {
        let ty = rows.certificate().slots.rows[slot as usize].node.ty;
        let d = vlean_refcheck::test_support::block_digest(rows.certificate(), block, ty).unwrap();
        hash::from_u32s(d)
    };
    let name = |rows: &Rows, slot: u64| {
        hash::from_u32s(rows.certificate().slots.rows[slot as usize].node.name)
    };
    let spec = hash::ind_spec(&hash::IndSpec {
        name: name(&rows, ind),
        ty: relative(&rows, ind),
        ctors: vec![(name(&rows, ctor), relative(&rows, ctor))],
    })
    .unwrap();
    let start = hash::hash_tagged(hash::tag::ADDR_BLOCK, &[0, 0, 1], &[]).unwrap();
    assert_eq!(hash::to_u32s(&hash::compress(&start, &spec)), root);
    // The block-relative digest of `T.mk`'s type reads `T` by position, not by address.
    let d = rows.bldigest(block, t);
    assert_eq!(hash::from_u32s(d), relative(&rows, ctor));
}
