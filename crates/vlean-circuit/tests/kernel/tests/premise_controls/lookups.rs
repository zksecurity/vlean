//! Withhold one use of one independently constructed fact. The consumer must issue that
//! precise request, every AIR equation must still hold, and only its bus may be unbalanced.
use super::*;
use vlean_prove::kernel::{interactions, witness};

struct Lookups<'a> {
    m: &'a Mutations,
    cert: Certificate,
    traces: Traces,
    counts: interactions::LookupCounts,
}
impl<'a> Lookups<'a> {
    fn new(m: &'a Mutations, cert: Certificate) -> Self {
        vlean_refcheck::check(&cert).unwrap();
        let traces = m.honest(&cert);
        let cert = vlean_prove::kernel::normalize::certificate(cert).unwrap();
        let counts = interactions::collect_lookups(&m.vk, &traces);
        Self {
            m,
            cert,
            traces,
            counts,
        }
    }

    fn row(&self, rule: &str) -> &RuleInstance {
        self.cert
            .rules
            .iter()
            .find(|r| r.rule == rule)
            .unwrap_or_else(|| panic!("missing {rule}"))
    }

    fn ty(&self, slot: u64) -> u64 {
        self.cert.slots.rows[slot as usize].node.ty
    }
    fn len(&self, array: u64) -> u64 {
        self.cert.stores.expression_arrays.rows[array as usize]
            .node
            .len
    }

    fn check(&self, row: &RuleInstance, bus: Bus, fields: &[u64], premise: &str) {
        let label = format!("{} {premise} {bus:?}{fields:?}", row.rule);
        let (air, rows) = rule_rows(&self.m.circuit, &self.traces, &row.rule);
        let trace = self.traces[air].as_ref().unwrap();
        let cells = trace
            .matrix
            .values
            .chunks_exact(trace.matrix.width)
            .nth(rows[0])
            .unwrap();
        assert_rule_inputs(&self.m.circuit, row, cells);
        let dag = &self.m.vk.inner.per_air[air].symbolic_constraints;
        let values =
            interactions::eval_all(&dag.constraints.nodes, cells, cells, &[], false, false);
        let message = fields.iter().copied().map(F::from_u64).collect::<Vec<_>>();
        let interaction = dag
            .interactions
            .iter()
            .find(|it| {
                it.bus_index == bus.index()
                    && it.count_weight == 1
                    && values[it.count] == F::ONE
                    && it
                        .message
                        .iter()
                        .map(|&i| values[i])
                        .eq(message.iter().copied())
            })
            .unwrap_or_else(|| panic!("{label}: missing from selected consumer row"));
        // These are constants of the compiled rule, with no witness cell to mutate.
        // Checking evaluated messages alone would also accept a mutable cell that
        // merely happened to contain the expected constant in this certificate.
        let constants: Vec<usize> = if bus == Bus::Address {
            (1..fields.len()).collect()
        } else if bus == Bus::IndData && matches!(row.rule.as_str(), "red-proj" | "red-proj-string")
        {
            vec![2, 3] // zero indices and exactly one constructor
        } else {
            vec![]
        };
        for i in constants {
            assert!(
                matches!(&dag.constraints.nodes[interaction.message[i]],
                openvm_stark_backend::air_builders::symbolic::SymbolicExpressionNode::Constant(v)
                if *v == message[i]),
                "{label}: field {i} must be a compile-time constant"
            );
        }

        let mut counts = self.counts.clone();
        let count = counts.get_mut(&(bus.index(), message)).expect(&label);
        assert_ne!(*count, F::ZERO, "{label}");
        *count -= F::ONE;
        let mut bad = self.traces.clone();
        witness::assign_multiplicities(&self.m.circuit, &self.m.vk, &mut bad, &mut counts);
        assert!(counts.values().all(|&count| count == F::ZERO), "{label}");
        assert!(
            self.m.failing_airs(&bad).is_empty(),
            "{label}: unrelated local constraint failed"
        );
        assert_eq!(
            self.m.unbalanced_buses(&bad),
            [bus.index()].into(),
            "{label}"
        );
        reject_trace(&self.m.engine, &self.m.circuit, &bad, &label);
    }

    fn ranked(&self, r: &RuleInstance, index: usize, bus: Bus, args: &[u64]) {
        let mut message = args.to_vec();
        message.push(number(r, &format!("premise_{index}_rank")));
        self.check(r, bus, &message, &format!("premise {index}"));
    }

    fn members(&self, rule: &str, members: &[(&str, u64)]) {
        let r = self.row(rule);
        for (i, &(field, arity)) in members.iter().enumerate() {
            let member = number(r, field);
            let pinned = match field {
                "c" if rule.ends_with("-nat") => hash::nat_address(),
                "c" => hash::string_address(),
                "nat_zero" => hash::nat_constructor_address(false),
                "nat_succ" => hash::nat_constructor_address(true),
                "string_of_list" => hash::string_of_list_address(),
                "list_nil" => hash::list_nil_address(),
                "list_cons" => hash::list_cons_address(),
                "char_of_nat" => hash::char_of_nat_address(),
                _ => panic!("unknown literal member {field}"),
            };
            let mut address = vec![member];
            address.extend(hash::to_u32s(&pinned).map(u64::from));
            self.check(
                r,
                Bus::Address,
                &address,
                &format!("pinned address of {field}"),
            );
            self.ranked(r, i, Bus::ConstType, &[member, arity, self.ty(member)]);
        }
    }

    fn iota(&self, rule: &str, first: usize) {
        let r = self.row(rule);
        let n = |s: &str| number(r, s);
        self.ranked(
            r,
            first,
            Bus::CtorData,
            &[n("k"), self.len(n("ctor_prefix")), self.len(n("fields"))],
        );
        let rec = &self.cert.slots.rows[n("r") as usize].node;
        self.ranked(r, first + 1, Bus::ConstType, &[n("r"), rec.u, rec.ty]);
        self.check(
            r,
            Bus::PiTail,
            &[rec.ty, self.len(n("through_major")), n("rec_tail")],
            "telescope through major",
        );
        if rule == "red-iota-k" {
            self.ranked(
                r,
                first + 2,
                Bus::Infer,
                &[n("major_type"), n("major_sort_ty")],
            );
        } else {
            if n("certificate") == 0 {
                self.ranked(r, first + 2, Bus::FormerPositive, &[n("family_slot")]);
            } else {
                let store = &self.cert.stores.expressions;
                let head = &store
                    .rows
                    .iter()
                    .find(|row| row.id(store.providers) == Some(n("ctor_head")))
                    .unwrap()
                    .node
                    .node;
                let ExprNode::Const { levels, .. } = head else {
                    panic!("expected a constructor head")
                };
                self.ranked(
                    r,
                    first + 2,
                    Bus::IotaCertificate,
                    &[
                        n("r"),
                        n("us"),
                        n("before_major"),
                        n("k"),
                        n("family_slot"),
                        *levels,
                        n("ctor_prefix"),
                        n("ctor_args"),
                        n("indices"),
                        n(&format!("premise_{first}_rank")),
                    ],
                );
            }
            self.check(
                r,
                Bus::CtorOf,
                &[n("k"), n("family_slot"), n("ordinal")],
                "constructor owner and ordinal",
            );
        }
    }
}

#[test]
fn literal_typing_reads_each_package_member_at_its_declared_arity() {
    let m = Mutations::new();
    let nat = Lookups::new(
        &m,
        corpus::with_literal_inference(emit(RESIDUAL, &["revOld"]), "nat"),
    );
    for rule in ["check-nat", "infer-nat"] {
        nat.members(rule, &[("c", 0), ("nat_zero", 0), ("nat_succ", 0)]);
    }
    let string = Lookups::new(
        &m,
        corpus::with_literal_inference(emit(string::SOURCE, &["stringEmptyEq"]), "string"),
    );
    for rule in ["check-string", "infer-string"] {
        string.members(
            rule,
            &[
                ("c", 0),
                ("nat_zero", 0),
                ("nat_succ", 0),
                ("string_of_list", 0),
                ("list_nil", 1),
                ("list_cons", 1),
                ("char_of_nat", 0),
            ],
        );
    }
    let r = nat.row("red-nat-succ-lit");
    let zero = number(r, "nat_zero");
    nat.ranked(r, 3, Bus::ConstType, &[zero, 0, nat.ty(zero)]);
    let mut address = vec![zero];
    address.extend(hash::to_u32s(&hash::nat_constructor_address(false)).map(u64::from));
    nat.check(r, Bus::Address, &address, "pinned Nat.zero address");
}

#[test]
fn iota_reads_constructor_and_recursor_data_and_the_major_telescope() {
    let m = Mutations::new();
    for &(source, name, rule, first) in IOTA.iter().chain(IOTA_CERTIFICATE) {
        Lookups::new(&m, emit(source, &[name])).iota(rule, first);
    }
    let data = Lookups::new(&m, emit(INDUCTIVES, &["computedValue"]));
    let r = data.row("former-positive");
    let id = number(r, "c");
    data.ranked(
        r,
        0,
        Bus::ConstType,
        &[id, data.cert.slots.rows[id as usize].node.u, data.ty(id)],
    );
    data.check(
        r,
        Bus::PiTail,
        &[data.ty(id), number(r, "depth"), number(r, "tail")],
        "declared sort",
    );
    data.check(
        r,
        Bus::Pos,
        &[number(r, "l")],
        "positive under every assignment",
    );
}

#[test]
fn literal_iota_certificate_alternatives_require_their_selected_messages() {
    let m = Mutations::new();
    for case in literal_certificates() {
        for (route, cert) in [(1, case.certificate.clone()), (0, case.positive.clone())] {
            let data = Lookups::new(&m, cert);
            assert_eq!(
                number(data.row(case.rule), "certificate"),
                route,
                "{}",
                case.rule
            );
            data.iota(case.rule, case.first);
        }
    }
}

#[test]
fn both_constructor_walks_and_the_parameter_prefix_have_providers() {
    let m = Mutations::new();
    let data = Lookups::new(&m, emit(CONVERSIONS, &["parameterConversion"]));
    let r = data.row("iota-certificate");
    let n = |s| number(r, s);
    let k = n("k");
    data.ranked(
        r,
        0,
        Bus::ConstType,
        &[
            k,
            data.cert.stores.level_arrays.rows[n("vs") as usize]
                .node
                .len,
            data.ty(k),
        ],
    );
    data.ranked(
        r,
        1,
        Bus::PeelArgs,
        &[0, n("rec_instance"), n("before_major"), n("major_pi")],
    );
    data.ranked(r, 3, Bus::ParameterPairs, &[n("ctor_prefix"), n("params")]);
    data.ranked(
        r,
        4,
        Bus::PeelArgs,
        &[1, n("ctor_instance"), n("ctor_args"), n("residual")],
    );
    let r = data.row("parameter-pairs-snoc");
    data.ranked(
        r,
        0,
        Bus::ParameterPairs,
        &[number(r, "xp"), number(r, "yp")],
    );
    let r = data.row("peel-checked");
    data.ranked(r, 1, Bus::Check, &[number(r, "x"), number(r, "T")]);
}

#[test]
fn projections_read_the_family_type_guard_and_structure_data() {
    let m = Mutations::new();
    let data = Lookups::new(&m, emit(INDUCTIVES, &["ProofPackage.identity"]));
    for rule in ["check-proj", "infer-proj"] {
        let r = data.row(rule);
        let n = |s| number(r, s);
        data.ranked(r, 6, Bus::ConstType, &[n("c"), n("u"), data.ty(n("c"))]);
        data.ranked(
            r,
            7,
            Bus::ProjectionGuard,
            &[n("c"), n("k"), n("us"), data.len(n("params")), n("i")],
        );
    }
    let r = data.row("projection-guard-fields");
    let n = |s| number(r, s);
    data.ranked(
        r,
        0,
        Bus::FieldPrefix,
        &[n("raw"), n("np"), n("np") + n("i"), n("cursor")],
    );
    data.ranked(r, 1, Bus::Infer, &[n("A"), n("S")]);
    let former = Lookups::new(&m, emit(INDUCTIVES, &["Package.carrier"]));
    let r = former.row("projection-guard-former");
    former.check(
        r,
        Bus::PiTail,
        &[
            former.ty(number(r, "c")),
            number(r, "depth"),
            number(r, "tail"),
        ],
        "declared sort",
    );
    for (source, name, rule, index) in [
        (INDUCTIVES, "computedProjection", "red-proj", 2),
        (
            string::SOURCE,
            "String.toByteArray_empty",
            "red-proj-string",
            4,
        ),
    ] {
        let data = Lookups::new(&m, emit(source, &[name]));
        let r = data.row(rule);
        data.ranked(
            r,
            1,
            Bus::CtorData,
            &[number(r, "k"), number(r, "np"), number(r, "nf")],
        );
        data.ranked(
            r,
            index,
            Bus::IndData,
            &[number(r, "c"), number(r, "np"), 0, 1, number(r, "rec")],
        );
    }
}

#[test]
fn eta_conversions_read_the_opened_body_type_and_structure_family() {
    let m = Mutations::new();
    let eta = Lookups::new(&m, emit(CONVERSIONS, &["etaConversion"]));
    let r = eta.row("defeq-eta");
    let n = |s| number(r, s);
    eta.ranked(r, 5, Bus::Check, &[n("s_prime"), n("U")]);
    eta.ranked(r, 6, Bus::DefEq, &[n("U"), n("V"), 0]);
    eta.check(
        r,
        Bus::Inst,
        &[n("B"), n("args"), 0, n("V")],
        "open Pi codomain at z",
    );
    let structure = Lookups::new(&m, emit(CONVERSIONS, &["universeEta"]));
    let r = structure.row("defeq-struct");
    let n = |s| number(r, s);
    structure.ranked(r, 8, Bus::Red, &[n("A"), n("family")]);
    structure.ranked(r, 9, Bus::LevelEqArray, &[n("us"), n("vs")]);
    structure.ranked(
        r,
        10,
        Bus::ParameterPairs,
        &[n("params"), n("family_params")],
    );
}
