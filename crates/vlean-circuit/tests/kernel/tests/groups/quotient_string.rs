//! Field-level oracle for the two groups. Read the member's serialized row in layout
//! order. Even a malformed advice cell is read verbatim, so dependent columns need not
//! have the values an honest witness generator would assign them.
use super::*;
use std::collections::{BTreeMap, HashMap, HashSet};
use vlean_cert::schema::FieldType;
use vlean_circuit::store::{APP, CONST, CTOR, IND, NAT, PROJ, QUOT, REC, STR, ZERO};
use vlean_hash as hash;

type Message = (u16, u32, Vec<F>, F);

#[derive(Default)]
struct Observed {
    residuals: HashSet<F>,
    messages: Vec<Message>,
}

struct Member<'a> {
    cells: std::slice::Iter<'a, F>,
    inputs: BTreeMap<String, F>,
    selector: F,
    store_records: Option<HashMap<(Bus, F), Vec<F>>>,
    observed: &'a mut Observed,
}

fn f(i: u32) -> F {
    F::from_u32(i)
}

impl Member<'_> {
    fn cell(&mut self) -> F {
        *self.cells.next().expect("member row ended")
    }
    fn input(&mut self, name: &str) -> F {
        if let Some(&x) = self.inputs.get(name) {
            return x;
        }
        let x = self.cell();
        self.inputs.insert(name.to_owned(), x);
        x
    }
    fn names<const N: usize>(&self, names: [&str; N]) -> [F; N] {
        names.map(|name| self.inputs[name])
    }
    fn eq(&mut self, left: F, right: F) {
        self.gated(F::ONE, left - right);
    }
    fn gated(&mut self, gate: F, residual: F) {
        self.observed
            .residuals
            .insert(self.selector * gate * residual);
    }
    fn boolean(&mut self, x: F) {
        self.eq(x * (x - F::ONE), F::ZERO);
    }
    fn lookup(&mut self, bus: Bus, payload: impl IntoIterator<Item = F>, gate: F) {
        self.boolean(gate);
        self.observed.messages.push((
            bus.index(),
            1,
            payload.into_iter().collect(),
            self.selector * gate,
        ));
    }
    fn need(&mut self, bus: Bus, payload: impl IntoIterator<Item = F>) {
        self.lookup(bus, payload, F::ONE);
    }
    fn give(&mut self, bus: Bus, payload: impl IntoIterator<Item = F>, gate: F) {
        let mult = self.cell();
        // Each provider has a dedicated column even when another member is selected.
        self.observed
            .residuals
            .insert((F::ONE - self.selector) * mult);
        self.gated(F::ONE - gate, mult);
        self.observed
            .messages
            .push((bus.index(), 0, payload.into_iter().collect(), -mult));
    }
    fn record<const N: usize>(&mut self, bus: Bus, id: F) -> [F; N] {
        // This oracle evaluates fixed pseudo-random field rows. The serialized
        // layout and full message sequence independently check which ids coincide.
        let store = matches!(
            bus,
            Bus::Expr | Bus::Level | Bus::ExprArray | Bus::LevelArray | Bus::Slot | Bus::AxiomSet
        );
        if store {
            if let Some(fields) = self.store_records.as_ref().and_then(|m| m.get(&(bus, id))) {
                return fields.as_slice().try_into().expect("store record width");
            }
        }
        let result = std::array::from_fn(|_| self.cell());
        if store {
            if let Some(m) = self.store_records.as_mut() {
                m.insert((bus, id), result.to_vec());
            }
        }
        self.need(bus, std::iter::once(id).chain(result));
        result
    }
    fn range(&mut self, gate: F, x: F) {
        let [lo, hi] = std::array::from_fn(|_| self.cell());
        self.gated(gate, x - lo - f(65536) * hi);
        self.lookup(Bus::Range, [lo], gate);
        self.lookup(Bus::Range12, [hi], gate);
    }
    fn and(&mut self, x: F, y: F) -> F {
        let out = self.cell();
        self.eq(x * y, out);
        out
    }
    fn zero(&mut self, x: F) -> F {
        let [z, inv] = std::array::from_fn(|_| self.cell());
        self.eq(x * z, F::ZERO);
        self.eq(x * inv, F::ONE - z);
        z
    }
    fn premise(&mut self, index: usize, bus: Bus, args: impl IntoIterator<Item = F>, gate: F) {
        let rank = self.input(&format!("premise_{index}_rank"));
        self.range(gate, self.inputs["rank"] - rank - F::ONE);
        self.lookup(bus, args.into_iter().chain([rank]), gate);
    }
    fn optional(&mut self, index: usize, bus: Bus, a: F, b: F) {
        let same = self.zero(a - b);
        let gate = self.and(F::ONE, F::ONE - same);
        self.premise(index, bus, [a, b], gate);
    }
    /// A `DefEq` premise in `mode`, omitted for equal ids.
    fn optional_defeq(&mut self, index: usize, a: F, b: F, mode: F) {
        let same = self.zero(a - b);
        let gate = self.and(F::ONE, F::ONE - same);
        self.premise(index, Bus::DefEq, [a, b, mode], gate);
    }
    fn conclusion(&mut self, bus: Bus, args: &[F]) {
        if matches!(bus, Bus::DefEq | Bus::Red) {
            for &id in args {
                let node = self.record::<8>(Bus::Expr, id);
                self.eq(node[4], F::ZERO);
            }
        }
        self.give(
            bus,
            args.iter().copied().chain([self.inputs["rank"]]),
            F::ONE,
        );
    }
    fn expr(&mut self, id: F, kind: u32, fields: &[F]) -> [F; 3] {
        let [tag, x, y, z, ..] = self.record::<8>(Bus::Expr, id);
        self.eq(tag, f(kind));
        for (actual, &expected) in [x, y, z].into_iter().zip(fields) {
            self.eq(actual, expected);
        }
        [x, y, z]
    }
    fn slot(&mut self, id: F) -> [F; 23] {
        self.record(Bus::Slot, id)
    }
    fn levels(&mut self, id: F) -> [F; 5] {
        self.record(Bus::LevelArray, id)
    }
    fn array(&mut self, id: F) -> [F; 6] {
        self.record(Bus::ExprArray, id)
    }
    fn snoc(&mut self, id: F, p: F, e: F) {
        let [tag, prefix, entry, ..] = self.array(id);
        self.eq(tag, F::ONE);
        self.eq(prefix, p);
        self.eq(entry, e);
    }
    fn digest(&mut self, name: &str) -> [F; 8] {
        std::array::from_fn(|i| self.input(&format!("{name}.{i}")))
    }
    fn digest_eq(&mut self, a: &[F], b: &[F; 8]) {
        assert_eq!(a.len(), 8);
        for (&x, &y) in a.iter().zip(b) {
            self.eq(x, y);
        }
    }
    fn hash(&mut self, left: [F; 8], right: [F; 8]) -> [F; 8] {
        let out = std::array::from_fn(|_| self.cell());
        let raw: [F; 8] = std::array::from_fn(|i| out[i] - left[i]);
        self.need(Bus::Compress, left.into_iter().chain(right).chain(raw));
        out
    }
    fn header(&mut self, name: &str) {
        for (key, kind) in &vlean_cert::schema::catalog().rule(name).unwrap().fields {
            if matches!(kind, FieldType::Digest | FieldType::Digests) {
                continue;
            }
            let x = self.input(key);
            match kind {
                FieldType::Expression => {
                    let _ = self.record::<8>(Bus::Expr, x);
                }
                FieldType::Level => {
                    let _ = self.record::<6>(Bus::Level, x);
                }
                FieldType::ExpressionArray => {
                    let _ = self.array(x);
                }
                FieldType::LevelArray => {
                    let _ = self.levels(x);
                }
                FieldType::Slot => {
                    let _ = self.slot(x);
                }
                FieldType::AxiomSet => {
                    let _ = self.record::<10>(Bus::AxiomSet, x);
                }
                FieldType::Natural => self.range(F::ONE, x),
                FieldType::Digest | FieldType::Digests => unreachable!(),
            }
        }
        let rank = self.input("rank");
        self.range(F::ONE, rank);
        self.range(F::ONE, rank - F::ONE);
    }
    fn admission(&mut self, i: usize) {
        let [rank, eq, id, sort] = self.names(["rank", "eq", "c", "S"]);
        let pkg = hash::quotient::package();
        let m = &pkg.members[i];
        self.need(Bus::AdmissionSpan, [F::ZERO, F::ZERO, rank, rank]);
        let eq_slot = self.slot(eq);
        self.eq(eq_slot[0], f(IND));
        self.need(Bus::Address, std::iter::once(eq).chain(pkg.eq));
        self.need(Bus::ExprHash, std::iter::once(eq_slot[2]).chain(pkg.eq_ty));
        self.premise(0, Bus::ConstType, [eq, F::ONE, eq_slot[2]], F::ONE);
        if i == 2 {
            let k = self.input("k");
            let ctor = self.slot(k);
            let mk = &pkg.members[1];
            self.eq(ctor[0], f(QUOT + 1));
            self.need(Bus::Address, std::iter::once(k).chain(mk.hashes.address));
            self.premise(
                2,
                Bus::ConstType,
                [k, f(mk.universes as u32), ctor[2]],
                F::ONE,
            );
        }
        let slot = self.slot(id);
        self.eq(slot[0], f(QUOT + i as u32));
        self.eq(slot[1], F::from_u64(m.universes));
        self.eq(slot[6], rank);
        self.digest_eq(&slot[7..15], &m.name);
        self.need(Bus::ExprHash, std::iter::once(slot[2]).chain(m.ty));
        self.premise(1, Bus::Check, [slot[2], sort], F::ONE);
        let ty = self.record::<8>(Bus::Expr, slot[2]);
        let empty = hash::axiom_set(&[]).unwrap();
        for ax in [slot[5], ty[7]] {
            let set = self.record::<10>(Bus::AxiomSet, ax);
            self.digest_eq(&set[2..], &empty);
        }
        self.digest_eq(&slot[15..], &m.hashes.address);
        self.give(
            Bus::Address,
            std::iter::once(id).chain(m.hashes.address),
            F::ONE,
        );
        self.give(
            Bus::ExportCore,
            std::iter::once(id).chain(hash::core(&m.hashes.address, &m.hashes.info, &empty)),
            F::ONE,
        );
        self.conclusion(Bus::ConstType, &[id, slot[1], slot[2]]);
        self.conclusion(Bus::Admitted, &[id]);
    }
    fn opening(&mut self, i: usize) {
        let m = &hash::quotient::package().members[i];
        let id = self.input("slot");
        let slot = self.slot(id);
        self.eq(slot[6], F::ZERO);
        self.eq(slot[0], f(QUOT + i as u32));
        let u = self.input("u");
        self.eq(slot[1], u);
        let [ty, addr, ax, info] =
            ["type", "address", "axioms", "info"].map(|key| self.digest(key));
        self.digest_eq(&slot[15..], &addr);
        let set = self.record::<10>(Bus::AxiomSet, slot[5]);
        self.digest_eq(&ax, &set[2..].try_into().unwrap());
        self.eq(u, F::from_u64(m.universes));
        self.digest_eq(&addr, &m.hashes.address);
        self.digest_eq(&ty, &m.ty);
        self.digest_eq(&ax, &hash::axiom_set(&[]).unwrap());
        self.digest_eq(&slot[7..15], &m.name);
        self.digest_eq(&m.hashes.info, &info);
        let initial = hash::hash_tagged(hash::tag::CORE, &[], &[]).unwrap();
        let chain = self.hash(initial, addr);
        let chain = self.hash(chain, info);
        let core = self.hash(chain, ax);
        self.need(Bus::ImportCore, std::iter::once(id).chain(core));
        self.give(Bus::VerifiedImport, std::iter::once(id).chain(core), F::ONE);
        self.give(Bus::Address, std::iter::once(id).chain(addr), F::ONE);
        self.give(Bus::Imported, [id], F::ONE);
        let bind = self.input("bind-type");
        self.boolean(bind);
        let gate = self.and(F::ONE, bind);
        self.lookup(Bus::ExprHash, std::iter::once(slot[2]).chain(ty), gate);
        self.give(Bus::ConstType, [id, u, slot[2], F::ZERO], gate);
        let value = self.input("bind-value");
        self.boolean(value);
        self.eq(value, F::ZERO);
    }
    fn quotient(&mut self, lift: bool) {
        let [first, vs] = self.names(["first", "vs"]);
        for (j, (s, h, i)) in [
            ("c", "head", if lift { 2 } else { 3 }),
            ("k", "ctor_head", 1),
        ]
        .into_iter()
        .enumerate()
        {
            let [id, head] = self.names([s, h]);
            let [_, us, _] = self.expr(head, CONST, &[id]);
            if j == 1 {
                self.eq(us, vs);
            } else if lift {
                let [tag, prefix, ..] = self.levels(us);
                self.eq(tag, F::ONE);
                self.eq(prefix, first);
            } else {
                self.eq(us, first);
            }
            let slot = self.slot(id);
            self.eq(slot[0], f(QUOT + i as u32));
            let member = &hash::quotient::package().members[i];
            self.need(
                Bus::Address,
                std::iter::once(id).chain(member.hashes.address),
            );
            self.premise(
                j,
                Bus::ConstType,
                [id, F::from_u64(member.universes), slot[2]],
                F::ONE,
            );
        }
        let [_, _, u, len, _] = self.levels(first);
        if lift {
            let check = self.inputs["check_rep"];
            self.boolean(check);
            let active = self.and(F::ONE, check);
            let positive = self.and(F::ONE, F::ONE - check);
            self.lookup(Bus::Pos, [u], positive);
            let [x, ty, alpha] = self.names(["x", "rep_type", "alpha"]);
            self.premise(6, Bus::Check, [x, ty], active);
            self.optional_defeq(7, ty, alpha, F::ZERO);
        }
        self.eq(len, F::ONE);
        self.optional(5, Bus::LevelEqArray, first, vs);
        let [p, cp] = self.names(["prefix", "ctor_args"]);
        for (j, (a, b)) in [("alpha", "ctor_alpha"), ("relation", "ctor_relation")]
            .into_iter()
            .enumerate()
        {
            let [a, b] = self.names([a, b]);
            self.need(Bus::Get, [p, f(j as u32), a]);
            self.need(Bus::Get, [cp, f(j as u32), b]);
            self.optional_defeq(3 + j, a, b, F::ONE);
        }
        self.need(Bus::Spine, self.names(["e", "head", "args"]));
        let len = self.array(p)[3];
        self.eq(len, f(if lift { 5 } else { 4 }));
        let [through, major, mk, function, x, fx, out] =
            self.names(["through", "major", "mk", "function", "x", "fx", "e_prime"]);
        self.snoc(through, p, major);
        self.need(Bus::Concat, self.names(["through", "tail", "args"]));
        self.need(Bus::Get, [p, f(3), function]);
        self.optional(2, Bus::Red, major, mk);
        self.need(Bus::Spine, self.names(["mk", "ctor_head", "ctor_args"]));
        let len = self.array(cp)[3];
        self.eq(len, f(3));
        self.need(Bus::Get, [cp, f(2), x]);
        let _ = self.expr(fx, APP, &[function, x]);
        self.need(Bus::Apps, self.names(["fx", "tail", "e_prime"]));
        self.conclusion(Bus::Red, &[self.inputs["e"], out]);
    }
    fn app(&mut self, id: F) -> (F, F) {
        let [head, arg, _] = self.expr(id, APP, &[]);
        (head, arg)
    }
    fn constant<const IMPLICIT: bool>(&mut self, head: F, addr: [F; 8], list: bool, j: usize) {
        let [id, us, _] = self.expr(head, CONST, &[]);
        let [tag, _, level, len, _] = self.levels(us);
        if list {
            self.eq(len, F::ONE);
            let level = self.record::<6>(Bus::Level, level);
            self.eq(level[0], f(ZERO));
        } else {
            self.eq(tag, F::ZERO);
        }
        self.need(Bus::Address, std::iter::once(id).chain(addr));
        let pinned = self.slot(id);
        if IMPLICIT {
            let set = self.record::<10>(Bus::AxiomSet, pinned[5]);
            self.digest_eq(&set[2..], &hash::axiom_set(&[]).unwrap());
        }
        let ty = pinned[2];
        self.premise(j, Bus::ConstType, [id, F::from_bool(list), ty], F::ONE);
    }
    fn string_list(&mut self, nil: bool) {
        let [s, i, xs] = self.names(["s", "i", "xs"]);
        let count = self.expr(s, STR, &[])[0];
        let (head, arg) = self.app(xs);
        if nil {
            self.eq(i, count);
            self.constant::<true>(head, hash::list_nil_address(), true, 0);
            self.constant::<true>(arg, hash::char_address(), false, 1);
        } else {
            self.eq(arg, self.inputs["tail"]);
            self.premise(0, Bus::StringList, [s, i + F::ONE, arg], F::ONE);
            let (applied, ch) = self.app(head);
            let (cons, ty) = self.app(applied);
            self.constant::<true>(cons, hash::list_cons_address(), true, 1);
            self.constant::<true>(ty, hash::char_address(), false, 2);
            let (of_nat, nat) = self.app(ch);
            self.constant::<true>(of_nat, hash::char_of_nat_address(), false, 3);
            let scalar = self.inputs["scalar"];
            self.need(Bus::StringScalar, [s, i, scalar]);
            let length = F::ONE - self.zero(scalar);
            let _ = self.expr(nat, NAT, &[length]);
            let active = self.and(F::ONE, length);
            self.lookup(Bus::NatDigit, [nat, F::ZERO, scalar], active);
        }
        self.conclusion(Bus::StringList, &[s, i, xs]);
    }
    fn expand(&mut self) {
        let [s, expanded, list, ty] = self.names(["s", "expanded", "list", "T"]);
        let (head, arg) = self.app(expanded);
        self.eq(arg, list);
        self.premise(0, Bus::StringList, [s, F::ZERO, arg], F::ONE);
        self.constant::<true>(head, hash::string_of_list_address(), false, 1);
        self.premise(2, Bus::Check, [s, ty], F::ONE);
        self.conclusion(Bus::StringExpansion, &[s, expanded]);
    }
    fn equality(&mut self) {
        let [a, b, expanded, norm, strict] =
            self.names(["a", "b", "expanded", "normalized", "strict"]);
        self.boolean(strict);
        let strict = self.and(F::ONE, strict);
        self.premise(0, Bus::StringExpansion, [a, expanded], F::ONE);
        let (head, _) = self.app(b);
        self.constant::<false>(head, hash::string_of_list_address(), false, 3);
        self.optional(1, Bus::Red, expanded, norm);
        self.optional_defeq(2, norm, b, strict);
        for &id in &[a, b] {
            let node = self.record::<8>(Bus::Expr, id);
            self.eq(node[4], F::ZERO);
        }
        let rank = self.inputs["rank"];
        self.give(Bus::DefEq, [a, b, F::ZERO, rank], F::ONE);
        self.give(Bus::DefEq, [a, b, F::ONE, rank], strict);
    }
    fn major(&mut self, source: F, target: F, first: usize) {
        let [s, expanded] = self.names(["s", "expanded"]);
        self.optional(first, Bus::Red, source, s);
        self.premise(2, Bus::StringExpansion, [s, expanded], F::ONE);
        self.optional(3, Bus::Red, expanded, target);
    }
    fn projection(&mut self) {
        let [e, id, i, x, head, k, major, np, nf, args, out] = self.names([
            "e", "c", "i", "x", "head", "k", "major", "np", "nf", "args", "e_prime",
        ]);
        let _ = self.expr(e, PROJ, &[id, i, x]);
        let [_, levels, _] = self.expr(head, CONST, &[k]);
        let arity = self.levels(levels)[3];
        let family = self.slot(id);
        self.eq(arity, family[1]);
        self.eq(self.inputs["j"], F::ZERO);
        let count = self.array(args)[3];
        self.eq(count, np + nf);
        self.premise(
            4,
            Bus::IndData,
            [id, np, F::ZERO, F::ONE, self.inputs["rec"]],
            F::ONE,
        );
        self.major(x, major, 0);
        self.premise(1, Bus::CtorData, [k, np, nf], F::ONE);
        self.range(F::ONE, nf - i - F::ONE);
        self.need(Bus::CtorOf, [k, id, self.inputs["j"]]);
        self.need(Bus::Spine, [major, head, args]);
        self.need(Bus::Get, [args, np + i, out]);
        self.conclusion(Bus::Red, &[e, out]);
    }
    fn iota(&mut self) {
        let [e, head, r, us, p, indices, before, major, through, reduced, k, rhs] = self.names([
            "e",
            "head",
            "r",
            "us",
            "prefix",
            "indices",
            "before_major",
            "major",
            "through_major",
            "major_reduced",
            "k",
            "rhs",
        ]);
        let _ = self.expr(head, CONST, &[r, us]);
        let slot = self.slot(r);
        self.eq(slot[0], f(REC));
        let levels = self.levels(us)[3];
        self.eq(levels, slot[1]);
        self.need(Bus::Spine, [e, head, self.inputs["args"]]);
        let np = self.array(p)[3];
        let ni = self.array(indices)[3];
        self.premise(0, Bus::RecData, [r, np, ni], F::ONE);
        self.need(Bus::Concat, [p, indices, before]);
        self.snoc(through, before, major);
        self.need(Bus::Concat, self.names(["through_major", "tail", "args"]));
        self.major(major, reduced, 1);
        let [_, ctor_levels, _] = self.expr(self.inputs["ctor_head"], CONST, &[k]);
        let ctor = self.slot(k);
        self.eq(ctor[0], f(CTOR));
        self.need(Bus::SlotPrivate, [r, F::ZERO]);
        self.need(Bus::SlotPrivate, [k, F::ZERO]);
        self.need(Bus::ExprPrivate, [rhs, F::ZERO]);
        let ctor_np = self.array(self.inputs["ctor_prefix"])[3];
        let ctor_nf = self.array(self.inputs["fields"])[3];
        self.premise(4, Bus::CtorData, [k, ctor_np, ctor_nf], F::ONE);
        self.premise(5, Bus::ConstType, [r, slot[1], slot[2]], F::ONE);
        self.eq(self.inputs["premise_5_rank"], self.inputs["premise_0_rank"]);
        let depth = self.array(through)[3];
        self.need(Bus::PiTail, [slot[2], depth, self.inputs["rec_tail"]]);
        let ind = self.inputs["family_slot"];
        self.need(Bus::CtorOf, [k, ind, self.inputs["ordinal"]]);
        let certificate = self.inputs["certificate"];
        self.boolean(certificate);
        let positive = self.and(F::ONE, F::ONE - certificate);
        let checked = self.and(F::ONE, certificate);
        self.premise(6, Bus::FormerPositive, [ind], positive);
        self.premise(
            6,
            Bus::IotaCertificate,
            [
                r,
                us,
                before,
                k,
                ind,
                ctor_levels,
                self.inputs["ctor_prefix"],
                self.inputs["ctor_args"],
                indices,
                self.inputs["premise_4_rank"],
            ],
            checked,
        );
        let addr = self.record::<8>(Bus::Address, k);
        self.need(
            Bus::Spine,
            self.names(["major_reduced", "ctor_head", "ctor_args"]),
        );
        self.need(
            Bus::Concat,
            self.names(["ctor_prefix", "fields", "ctor_args"]),
        );
        let nf = self.array(self.inputs["fields"])[3];
        let node = self.record::<8>(Bus::Expr, rhs);
        self.eq(node[4], F::ZERO);
        self.eq(node[5], F::ZERO);
        self.range(F::ONE, slot[1] - node[6]);
        let ty = self.record::<8>(Bus::ExprHash, rhs);
        let mut header = [F::ZERO; 8];
        header[0] = f(hash::tag::REC_RULE);
        header[1] = nf;
        let initial = self.hash([F::ZERO; 8], header);
        let chain = self.hash(initial, addr);
        let item = self.hash(chain, ty);
        self.need(Bus::RecItem, [r, self.inputs["j"]].into_iter().chain(item));
        self.need(Bus::LInstS, self.names(["rhs", "us", "rhs_shifted"]));
        for names in [
            ["rhs_shifted", "prefix", "prefix_app"],
            ["prefix_app", "fields", "field_app"],
            ["field_app", "tail", "e_prime"],
        ] {
            self.need(Bus::Apps, self.names(names));
        }
        self.conclusion(Bus::Red, &[e, self.inputs["e_prime"]]);
    }
}

fn expected(group: &Group, row: &[F]) -> Observed {
    let mut out = Observed::default();
    let sum: F = row[..group.members().len()].iter().copied().sum();
    out.residuals.insert(sum * (sum - F::ONE));
    for (i, spec) in group.members().iter().enumerate() {
        let selector = row[i];
        out.residuals.insert(selector * (selector - F::ONE));
        let values = group.member_values(i, row);
        let mut m = Member {
            cells: values[1..].iter(),
            inputs: BTreeMap::new(),
            selector,
            store_records: (!spec.name.starts_with("import-opening-")).then(HashMap::new),
            observed: &mut out,
        };
        let name = spec.name.as_str();
        if let Some(kind) = name.strip_prefix("import-opening-") {
            m.opening(kind.parse::<usize>().unwrap() - QUOT as usize);
        } else {
            m.header(name);
            match name {
                "adm-quot-type" => m.admission(0),
                "adm-quot-mk" => m.admission(1),
                "adm-quot-lift" => m.admission(2),
                "adm-quot-ind" => m.admission(3),
                "red-quot-lift" | "red-quot-ind" => m.quotient(name == "red-quot-lift"),
                "string-list-nil" | "string-list-cons" => m.string_list(name == "string-list-nil"),
                "string-expand" => m.expand(),
                "defeq-string" => m.equality(),
                "red-proj-string" => m.projection(),
                "red-iota-string" => m.iota(),
                _ => panic!("unexpected member {name}"),
            }
        }
        assert_eq!(m.cells.len(), 0, "unused columns for {name}");
    }
    out.residuals.remove(&F::ZERO);
    out
}

/// Keygen interns equal polynomials. Compare the nonzero residual set and
/// the signed balance of each (bus, weight, payload) on a malformed field
/// row. The node values stay valid across deletions because only the list
/// of roots changes. Every deletion is restored before the next probe.
#[test]
fn quotient_and_string_single_deletions_change_the_rule_equations_or_messages() {
    let circuit = KernelCircuit::new();
    let (_, mut vk) = circuit.keygen(&engine());
    for name in ["group-quotient", "group-string"] {
        let (air, g) = groups(&circuit).find(|(_, g)| g.name == name).unwrap();
        let key = &mut vk.inner.per_air[air].symbolic_constraints;
        for seed in [23, 71] {
            let row = random_row(g.width(), seed);
            let expected = expected(g, &row);
            let values = eval_all(&key.constraints.nodes, &row, &row, &[], false, false);
            let residuals = |indices: &[usize]| {
                indices
                    .iter()
                    .map(|&i| values[i])
                    .filter(|&x| x != F::ZERO)
                    .collect::<HashSet<_>>()
            };
            let indices = &mut key.constraints.constraint_idx;
            assert_eq!(residuals(indices), expected.residuals, "{name}");
            for i in 0..indices.len() {
                let removed = indices.remove(i);
                assert_ne!(
                    residuals(indices),
                    expected.residuals,
                    "{name} equation {i}"
                );
                indices.insert(i, removed);
            }

            let messages =
                |key: &openvm_stark_backend::air_builders::symbolic::SymbolicConstraintsDag<F>| {
                    key.interactions
                        .iter()
                        .map(|x| {
                            (
                                x.bus_index,
                                x.count_weight,
                                x.message.iter().map(|&node| values[node]).collect(),
                                values[x.count],
                            )
                        })
                        .collect::<Vec<Message>>()
                };
            assert_eq!(messages(key), expected.messages, "{name} bus messages");
            for i in 0..key.interactions.len() {
                let removed = key.interactions.remove(i);
                let (bus, weight, payload, _) = &expected.messages[i];
                let balance = |packets: &[Message]| {
                    packets
                        .iter()
                        .filter(|(b, w, p, _)| (b, w, p) == (bus, weight, payload))
                        .map(|x| x.3)
                        .sum::<F>()
                };
                assert_ne!(
                    balance(&messages(key)),
                    balance(&expected.messages),
                    "{name} interaction {i}"
                );
                key.interactions.insert(i, removed);
            }
        }
    }
}
