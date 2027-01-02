use std::collections::BTreeMap;

use vlean_cert::schema::{FieldType, RuleSchema};
use vlean_hash::tag;

use crate::air::{c, Bus, Spec, D, E};
use crate::store::*;

mod constructor;
mod family;
mod guard;
mod inductive;
mod natural;
pub mod nested_public;
mod order;
mod power;
mod product;
mod projection;
mod quotient;
mod separation;
mod shift;
mod simplify;
mod string;
mod structure;
pub(crate) use inductive::admission_airs;

pub(crate) fn build(schema: &RuleSchema) -> Option<Spec> {
    let rule = schema.rule.as_str();
    if matches!(
        rule,
        "digest"
            | "ldigest"
            | "ladigest"
            | "bldigest"
            | "block-spec-prefix"
            | "admission-span"
            | "inductive-interfaces"
    ) {
        // These relations have dedicated AIRs.
        return None;
    }
    let mut s = Spec::new_rule(rule);
    let g = s.valid.clone();
    if rule == "adm-family-block" {
        s.lookup(Bus::BatchMode, [c(0)], g.clone());
    }
    // Inst (fv/Spec/Rules/Substitution.lean). The two parent
    // constructor openings below already bind all child ids. The store
    // checks their existence and strict descent. Every recursive row
    // passes s unchanged to at least one such child, so a leaf must
    // authenticate the array and check closedness. Keep k ranged here.
    let recursive_inst = matches!(
        rule,
        "inst-app"
            | "inst-lam"
            | "inst-pi"
            | "inst-let"
            | "inst-proj"
            | "inst-app-skip-fn"
            | "inst-app-skip-arg"
            | "inst-lam-skip-domain"
            | "inst-pi-skip-domain"
    );
    let mut scalars = BTreeMap::new();
    for (name, kind) in &schema.fields {
        if matches!(kind, FieldType::Digest | FieldType::Digests) {
            continue;
        }
        let field = s.input(name);
        match kind {
            FieldType::Expression | FieldType::ExpressionArray if recursive_inst => {}
            FieldType::Expression => {
                s.record::<8>(Bus::Expr, field.clone(), &g);
            }
            FieldType::Level => {
                s.record::<6>(Bus::Level, field.clone(), &g);
            }
            FieldType::ExpressionArray => {
                s.record::<6>(Bus::ExprArray, field.clone(), &g);
            }
            FieldType::LevelArray => {
                s.record::<5>(Bus::LevelArray, field.clone(), &g);
            }
            FieldType::Slot => {
                s.record::<23>(Bus::Slot, field.clone(), &g);
            }
            FieldType::AxiomSet => {
                s.record::<10>(Bus::AxiomSet, field.clone(), &g);
            }
            FieldType::Natural => s.range(&g, field.clone()),
            FieldType::Digest | FieldType::Digests => unreachable!(),
        }
        scalars.insert(name.as_str(), field);
    }
    let rank = if schema.ranked {
        let rank = s.input("rank");
        s.range(&g, rank.clone());
        s.lt(&g, c(0), rank.clone());
        rank
    } else {
        c(0)
    };
    let mut r = Rule {
        s,
        g,
        scalars,
        rank,
    };
    if let Some(family) = schema.family {
        r.nested_public(family, rule);
    } else if schema.ranked {
        r.ranked(rule);
    } else {
        r.structural(rule);
    }
    Some(r.s.finish_rule())
}

struct Rule<'a> {
    s: Spec,
    g: E,
    scalars: BTreeMap<&'a str, E>,
    rank: E,
}

impl Rule<'_> {
    fn n(&self, key: &str) -> E {
        self.scalars[key].clone()
    }

    fn eq(&mut self, l: E, r: E) {
        self.s.eq(self.g.clone(), l, r);
    }
    fn le(&mut self, l: E, r: E) {
        self.s.le(&self.g, l, r);
    }
    fn lt(&mut self, l: E, r: E) {
        self.s.lt(&self.g, l, r);
    }

    fn need(&mut self, bus: Bus, args: impl IntoIterator<Item = E>) {
        self.s.lookup(bus, args, self.g.clone());
    }

    fn give(&mut self, bus: Bus, args: impl IntoIterator<Item = E>) {
        self.s.provide(bus, args, self.g.clone());
    }

    fn ex(&mut self, id: E, kind: u32, fields: &[E]) -> Expr {
        let node = expression(&mut self.s, &self.g, id);
        self.eq(node.kind.clone(), c(kind));
        for (actual, expected) in node.fields.iter().zip(fields) {
            self.eq(actual.clone(), expected.clone());
        }
        node
    }

    fn lev(&mut self, id: E, kind: u32, fields: &[E]) -> Level {
        let node = level(&mut self.s, &self.g, id);
        self.eq(node.kind.clone(), c(kind));
        for (actual, expected) in node.fields.iter().zip(fields) {
            self.eq(actual.clone(), expected.clone());
        }
        node
    }

    fn ea(&mut self, id: E) -> [E; 6] {
        self.s.record(Bus::ExprArray, id, &self.g)
    }
    fn la(&mut self, id: E) -> [E; 5] {
        self.s.record(Bus::LevelArray, id, &self.g)
    }

    fn array(&mut self, universe: bool, a: E, p: E, e: E) -> E {
        let (snoc, prefix, entry, len) = if universe {
            let [snoc, prefix, entry, len, _] = self.la(a);
            (snoc, prefix, entry, len)
        } else {
            let [snoc, prefix, entry, len, _, _] = self.ea(a);
            (snoc, prefix, entry, len)
        };
        self.eq(snoc, c(1));
        self.eq(prefix, p);
        self.eq(entry, e);
        len
    }

    fn singleton(&mut self, entry: E) -> E {
        let nil = self.n("nil");
        let args = self.n("args");
        let [snoc, ..] = self.ea(nil.clone());
        self.eq(snoc, c(0));
        self.array(false, args.clone(), nil, entry);
        args
    }

    fn fresh(&mut self, field: &str, domain: E, subjects: &[E]) -> E {
        let d = self.n("d");
        let x = self.n(field);
        for subject in subjects {
            let bound = expression(&mut self.s, &self.g, subject.clone()).fvb;
            self.le(bound, d.clone());
        }
        self.ex(x.clone(), FVAR, &[d, domain]);
        self.singleton(x)
    }

    fn inst(&mut self, e: E, args: E, result: E) {
        self.need(Bus::Inst, [e, args, c(0), result]);
    }

    fn premise(&mut self, index: usize, bus: Bus, message: impl IntoIterator<Item = E>) -> E {
        self.premise_when(index, bus, message, self.g.clone())
    }

    fn premise_when(
        &mut self,
        index: usize,
        bus: Bus,
        message: impl IntoIterator<Item = E>,
        gate: E,
    ) -> E {
        let q = self.s.input(&format!("premise_{index}_rank"));
        self.s.lt(&gate, q.clone(), self.rank.clone());
        self.s
            .lookup(bus, message.into_iter().chain([q.clone()]), gate);
        q
    }

    fn optional(&mut self, index: usize, bus: Bus, left: E, right: E) {
        let eq = self.s.is_zero(&self.g, left.clone() - right.clone());
        let enabled = self.s.and(self.g.clone(), c(1) - eq);
        self.premise_when(index, bus, [left, right], enabled);
    }

    // Late equality fallbacks run after lazy delta has exhausted both heads.
    fn delta_free(&mut self, subject: E, head: E, args: E) {
        self.need(Bus::Spine, [subject, head.clone(), args]);
        let node = expression(&mut self.s, &self.g, head);
        let constant = self.s.is_zero(&self.g, node.kind - c(CONST));
        let active = self.s.and(self.g.clone(), constant);
        let kind = slot(&mut self.s, &active, node.fields[0].clone()).kind;
        for unfoldable in [DEF, THM] {
            let matches = self.s.is_zero(&active, kind.clone() - c(unfoldable));
            self.s.eq(active.clone(), matches, c(0));
        }
    }

    /// The `DefEq` premise `DefEq(left, right, mode)` at `index`, omitted exactly when the two
    /// ids are equal. Returns its presence. `mode = 1` asks for a fact that holds in the
    /// kernel's eager-reduction mode, `mode = 0` for one that holds outside it.
    fn defeq_optional(&mut self, index: usize, left: E, right: E, mode: E) -> E {
        let eq = self.s.is_zero(&self.g, left.clone() - right.clone());
        let enabled = self.s.and(self.g.clone(), c(1) - eq);
        self.premise_when(index, Bus::DefEq, [left, right, mode], enabled.clone());
        enabled
    }

    /// The `strict` flag of a `DefEq` rule row: its conclusion also holds in the kernel's
    /// eager-reduction mode. Zero off valid rows, so it can enable a provider.
    fn strict(&mut self) -> E {
        let strict = self.s.flag(&self.g, "strict");
        self.s.and(self.g.clone(), strict)
    }

    /// `DefEq(a, b, 0)` always, and `DefEq(a, b, 1)` when the row is strict. A consumer
    /// outside eager mode accepts either kind of row; one in eager mode only a strict one.
    fn defeq_conclusion(&mut self, a: E, b: E, strict: E) {
        for arg in [&a, &b] {
            let node = expression(&mut self.s, &self.g, arg.clone());
            self.eq(node.lbr, c(0));
        }
        self.give(Bus::DefEq, [a.clone(), b.clone(), c(0), self.rank.clone()]);
        self.s
            .provide(Bus::DefEq, [a, b, c(1), self.rank.clone()], strict);
    }

    fn conclusion(&mut self, bus: Bus, args: impl IntoIterator<Item = E>) {
        let args: Vec<_> = args.into_iter().collect();
        if matches!(bus, Bus::Check | Bus::Infer | Bus::Red | Bus::DefEq) {
            for arg in &args {
                let node = expression(&mut self.s, &self.g, arg.clone());
                self.eq(node.lbr, c(0));
            }
        }
        self.give(bus, args.into_iter().chain([self.rank.clone()]));
    }

    fn structural(&mut self, rule: &str) {
        let (family, form) = rule.split_once('-').unwrap();
        match family {
            "ctor" if form == "parent" => self.ctor_parent(),
            "pi" => self.binder_tail(PI, Bus::PiTail, form == "tail-step"),
            "lam" if form.starts_with("tail-") => {
                self.binder_tail(LAM, Bus::LamTail, form == "tail-step")
            }
            "reverse" => self.array_reverse(form == "snoc"),
            "local" | "locals" if form.ends_with("absent") => self.local_absence(rule),
            "shape" => self.shape(form),
            "nat" if form.starts_with("power-") => self.natural_power(form),
            "nat" if form.starts_with("shift-") => self.natural_shift(form),
            "nat" if form.starts_with("logic-") => self.natural_logic(form == "logic-nil"),
            "nat" if form.starts_with("product-") => self.natural_product(form),
            "nat" => self.natural_addition(form == "add-nil"),
            "get" | "lget" => {
                let level = family == "lget";
                let bus = if level { Bus::LGet } else { Bus::Get };
                let (a, p, i, e) = (self.n("a"), self.n("p"), self.n("i"), self.n("e"));
                let tail = if form == "last" {
                    e.clone()
                } else {
                    self.n("tail")
                };
                let len = self.array(level, a.clone(), p.clone(), tail);
                if form == "last" {
                    self.eq(len, i.clone() + c(1));
                } else {
                    self.lt(i.clone() + c(1), len);
                    self.need(bus, [p, i.clone(), e.clone()]);
                }
                self.give(bus, [a, i, e]);
            }
            "linstl" => self.level_substitution(form),
            "llt" => self.level_order(form),
            "lflat" => self.level_leaf(form),
            "lnorm" => self.level_normal(form),
            "lnlist" => self.level_list(form),
            "ldom" | "ldomn" => self.level_domination(family == "ldomn", form),
            "linsta" => {
                let (src, us, dst) = (self.n("vs"), self.n("us"), self.n("vs_prime"));
                if form == "nil" {
                    let [a, ..] = self.la(src.clone());
                    let [b, ..] = self.la(dst.clone());
                    self.eq(a, c(0));
                    self.eq(b, c(0));
                } else {
                    self.array(true, src.clone(), self.n("p"), self.n("u"));
                    self.array(true, dst.clone(), self.n("p_prime"), self.n("u_prime"));
                    self.need(Bus::LInstA, [self.n("p"), us.clone(), self.n("p_prime")]);
                    self.need(Bus::LInstL, [self.n("u"), us.clone(), self.n("u_prime")]);
                }
                self.give(Bus::LInstA, [src, us, dst]);
            }
            "inst" | "abs" | "linst" | "linsts" => self.expr_substitution(family, form),
            "linstls" | "linstas" | "loffset" | "lmax" | "limax" => {
                self.level_simplification(family, form)
            }
            "ind" => match form {
                "member-nil" | "member-snoc" => self.inductive_member(form),
                _ => self.inductive_application(form),
            },
            "occurs" => self.occurs(form),
            "concat" | "apps" | "close" => self.construction(family, form),
            "locals" => self.ordered_locals(form == "after-nil"),
            "contains" => self.contains_expr(form == "nil"),
            "uniform" => self.uniform_occurrences(form),
            "annotation" => self.annotation(form),
            "array" => self.array_occurrences(form == "occurs-nil"),
            "lam" => {
                let (t, e) = (self.n("t"), self.n("e"));
                let (n, tail) = if form == "prefix-nil" {
                    (c(0), e.clone())
                } else {
                    let (t_body, e_body, n) = (self.n("t_body"), self.n("e_body"), self.n("n"));
                    let [a, body, _] = self.ex(t.clone(), PI, &[]).fields;
                    self.eq(body, t_body.clone());
                    self.ex(e.clone(), LAM, &[a, e_body.clone()]);
                    self.lt(c(0), n.clone());
                    let tail = self.n("tail");
                    self.need(
                        Bus::LamPrefix,
                        [t_body, e_body, n.clone() - c(1), tail.clone()],
                    );
                    (n, tail)
                };
                self.give(Bus::LamPrefix, [t, e, n, tail]);
            }
            "bvar" => {
                let (head, i) = (self.n("head"), self.n("index"));
                let (e, n) = if form == "app-nil" {
                    (head.clone(), c(0))
                } else {
                    let (e, f, n) = (self.n("e"), self.n("f"), self.n("n"));
                    let [_, arg, _] = self.ex(e.clone(), APP, std::slice::from_ref(&f)).fields;
                    self.ex(arg, BVAR, std::slice::from_ref(&i));
                    self.lt(c(0), n.clone());
                    self.need(
                        Bus::BvarApp,
                        [f, head.clone(), i.clone() + c(1), n.clone() - c(1)],
                    );
                    (e, n)
                };
                self.give(Bus::BvarApp, [e, head, i, n]);
            }
            "lparams" => {
                let (us, start) = (self.n("us"), self.n("start"));
                if form == "nil" {
                    let [snoc, ..] = self.la(us.clone());
                    self.eq(snoc, c(0));
                } else {
                    let (p, u) = (self.n("p"), self.n("u"));
                    let len = self.array(true, us.clone(), p.clone(), u.clone());
                    self.lev(u, PARAM, &[start.clone() + len - c(1)]);
                    self.need(Bus::LevelParams, [p, start.clone()]);
                }
                self.give(Bus::LevelParams, [us, start]);
            }
            "spine" => {
                let (e, array) = (self.n("e"), self.n("as"));
                if form == "head" {
                    let node = expression(&mut self.s, &self.g, e.clone());
                    let is_app = self.s.is_zero(&self.g, node.kind - c(APP));
                    self.eq(is_app, c(0));
                    let [snoc, ..] = self.ea(array.clone());
                    self.eq(snoc, c(0));
                    self.give(Bus::Spine, [e.clone(), e, array]);
                } else {
                    let (f, a, h, result) =
                        (self.n("f"), self.n("a"), self.n("h"), self.n("as_prime"));
                    self.ex(e.clone(), APP, &[f.clone(), a.clone()]);
                    self.array(false, result.clone(), array.clone(), a);
                    self.need(Bus::Spine, [f, h.clone(), array]);
                    self.give(Bus::Spine, [e, h, result]);
                }
            }
            "lz" | "lp" => {
                let zero = family == "lz";
                let bus = if zero { Bus::Zero } else { Bus::Pos };
                let l = self.n("l");
                match form {
                    "zero" => {
                        self.lev(l.clone(), ZERO, &[]);
                    }
                    "succ" => {
                        self.lev(l.clone(), SUCC, &[self.n("a")]);
                    }
                    "max" | "max-l" | "max-r" | "imax" => {
                        let a = self.n("a");
                        let b = self.n("b");
                        self.lev(
                            l.clone(),
                            if form == "imax" { IMAX } else { MAX },
                            &[a.clone(), b.clone()],
                        );
                        if matches!(form, "max" | "max-l") {
                            self.need(bus, [a]);
                        }
                        if form != "max-l" {
                            self.need(bus, [b]);
                        }
                    }
                    _ => unreachable!(),
                }
                self.give(bus, [l]);
            }
            _ => unreachable!("unhandled structural rule {rule}"),
        }
    }

    fn construction(&mut self, family: &str, form: &str) {
        match family {
            "concat" => {
                let (a, b) = (self.n("a"), self.n("b"));
                let out = if form == "nil" {
                    let [snoc, ..] = self.ea(b.clone());
                    self.eq(snoc, c(0));
                    a.clone()
                } else {
                    let (p, q, x, out) = (self.n("p"), self.n("q"), self.n("x"), self.n("out"));
                    self.array(false, b.clone(), p.clone(), x.clone());
                    self.array(false, out.clone(), q.clone(), x);
                    self.need(Bus::Concat, [a.clone(), p, q]);
                    out
                };
                self.give(Bus::Concat, [a, b, out]);
            }
            "apps" => {
                let (f, xs) = (self.n("f"), self.n("xs"));
                let out = if form == "nil" {
                    let [snoc, ..] = self.ea(xs.clone());
                    self.eq(snoc, c(0));
                    f.clone()
                } else {
                    let (p, x, g, out) = (self.n("p"), self.n("x"), self.n("g"), self.n("out"));
                    self.array(false, xs.clone(), p.clone(), x.clone());
                    self.ex(out.clone(), APP, &[g.clone(), x]);
                    self.need(Bus::Apps, [f.clone(), p, g]);
                    out
                };
                self.give(Bus::Apps, [f, xs, out]);
            }
            "close" => {
                let pi = form.starts_with("pi-");
                let bus = if pi { Bus::ClosePi } else { Bus::CloseLam };
                let (e, xs) = (self.n("e"), self.n("xs"));
                let out = if form.ends_with("-nil") {
                    let [snoc, ..] = self.ea(xs.clone());
                    self.eq(snoc, c(0));
                    e.clone()
                } else {
                    let (p, x, ty, body) = (self.n("p"), self.n("x"), self.n("A"), self.n("body"));
                    self.array(false, xs.clone(), p.clone(), x.clone());
                    self.ex(x.clone(), FVAR, &[self.n("d"), ty.clone()]);
                    let args = self.singleton(x);
                    let d = self.n("d");
                    let fvb = expression(&mut self.s, &self.g, body.clone()).fvb;
                    self.le(fvb, d.clone());
                    self.need(Bus::Abs, [e.clone(), args, d, c(0), body.clone()]);
                    let (wrapped, out) = (self.n("wrapped"), self.n("out"));
                    self.ex(wrapped.clone(), if pi { PI } else { LAM }, &[ty, body]);
                    self.need(bus, [wrapped, p, out.clone()]);
                    out
                };
                for t in [e.clone(), out.clone()] {
                    let lbr = expression(&mut self.s, &self.g, t).lbr;
                    self.eq(lbr, c(0));
                }
                self.give(bus, [e, xs, out]);
            }
            _ => unreachable!(),
        }
    }

    fn ctor_parent(&mut self) {
        let [ind, ctor, i, j] = ["c", "k", "i", "j"].map(|name| self.n(name));
        let root = self.s.digest("root");
        let [private] = self.s.record(Bus::SlotPrivate, ind.clone(), &self.g);
        self.need(Bus::SlotPrivate, [ctor.clone(), private]);
        for (id, kind, role, position) in [
            (ind.clone(), IND, c(0), c(0)),
            (ctor.clone(), CTOR, c(1), j.clone()),
        ] {
            let member = slot(&mut self.s, &self.g, id.clone());
            self.eq(member.kind, c(kind));
            let address = self.s.declaration_address(
                &self.g,
                tag::ADDR_MEMBER,
                &[role, i.clone(), position],
                std::slice::from_ref(&root),
            );
            self.need(Bus::Address, std::iter::once(id).chain(address));
        }
        self.give(Bus::CtorOf, [ctor, ind, j]);
    }

    fn inductive_member(&mut self, form: &str) {
        let (block, target) = (self.n("block"), self.n("c"));
        let bit = match form {
            "member-nil" => {
                let [snoc, ..] = self.ea(block.clone());
                self.eq(snoc, c(0));
                c(0)
            }
            "member-snoc" => {
                let (prefix, entry, slot) = (self.n("p"), self.n("entry"), self.n("t"));
                self.array(false, block.clone(), prefix.clone(), entry.clone());
                self.ex(entry, CONST, std::slice::from_ref(&slot));
                let hit = self.s.is_zero(&self.g, target.clone() - slot);
                let inner = self.n("inner");
                self.need(Bus::IndMember, [target.clone(), prefix, inner.clone()]);
                let out = self.bit_or(hit, inner);
                self.eq(out, self.n("bit"));
                self.n("bit")
            }
            _ => unreachable!(),
        };
        self.give(Bus::IndMember, [target, block, bit]);
    }

    fn inductive_application(&mut self, form: &str) {
        let (params, block) = (self.n("params"), self.n("block"));
        match form {
            "args-base" => self.give(Bus::IndArgs, [params.clone(), params, block]),
            "args-snoc" => {
                let (args, p, x) = (self.n("args"), self.n("p"), self.n("x"));
                self.array(false, args.clone(), p.clone(), x.clone());
                self.need(Bus::IndArgs, [p, params.clone(), block.clone()]);
                self.need(Bus::Occurs, [x, block.clone(), c(0)]);
                self.give(Bus::IndArgs, [args, params, block]);
            }
            "app" => {
                let (e, head, args) = (self.n("e"), self.n("head"), self.n("args"));
                let (id, levels, i, count) =
                    (self.n("c"), self.n("levels"), self.n("i"), self.n("nidx"));
                let member = self.n("member");
                self.ex(member.clone(), CONST, std::slice::from_ref(&id));
                self.ex(head.clone(), CONST, &[id, levels.clone()]);
                self.need(Bus::Spine, [e.clone(), head, args.clone()]);
                self.need(Bus::Get, [block.clone(), i.clone(), member]);
                self.need(Bus::IndArgs, [args.clone(), params.clone(), block.clone()]);
                let [_, _, _, p_len, ..] = self.ea(params.clone());
                let [_, _, _, len, ..] = self.ea(args);
                self.eq(len, p_len + count.clone());
                self.give(Bus::IndApp, [e, block, i, levels, params, count]);
            }
            _ => unreachable!(),
        }
    }

    fn occurs(&mut self, form: &str) {
        let (e, block) = (self.n("e"), self.n("block"));
        let bit = match form {
            "leaf" => {
                let kind = expression(&mut self.s, &self.g, e.clone()).kind;
                let is_bvar = self.s.is_zero(&self.g, kind.clone() - c(BVAR));
                let is_fvar = self.s.is_zero(&self.g, kind.clone() - c(FVAR));
                let is_sort = self.s.is_zero(&self.g, kind.clone() - c(SORT));
                let is_nat = self.s.is_zero(&self.g, kind.clone() - c(NAT));
                let is_string = self.s.is_zero(&self.g, kind - c(STR));
                self.eq(is_bvar + is_fvar + is_sort + is_nat + is_string, c(1));
                c(0)
            }
            "const" => {
                let (slot, bit) = (self.n("c"), self.n("bit"));
                self.ex(e.clone(), CONST, std::slice::from_ref(&slot));
                self.need(Bus::IndMember, [slot, block.clone(), bit.clone()]);
                bit
            }
            "proj" => {
                let [_, _, target] = self.ex(e.clone(), PROJ, &[]).fields;
                self.eq(target.clone(), self.n("x"));
                let bit = self.n("bit");
                self.need(Bus::Occurs, [target, block.clone(), bit.clone()]);
                bit
            }
            "app" | "lam" | "pi" | "let" => {
                let (a, b) = (self.n("a"), self.n("b"));
                let shape = match form {
                    "app" => APP,
                    "lam" => LAM,
                    "pi" => PI,
                    "let" => LET,
                    _ => unreachable!(),
                };
                let left = self.n("left");
                let right = self.n("right");
                self.need(Bus::Occurs, [a.clone(), block.clone(), left.clone()]);
                self.need(Bus::Occurs, [b.clone(), block.clone(), right.clone()]);
                let mut out = self.bit_or(left, right);
                if shape == LET {
                    let value = self.n("v");
                    let value_bit = self.n("value");
                    self.ex(e.clone(), LET, &[a, value.clone(), b]);
                    self.need(Bus::Occurs, [value, block.clone(), value_bit.clone()]);
                    out = self.bit_or(out, value_bit);
                } else {
                    self.ex(e.clone(), shape, &[a, b]);
                }
                self.eq(out, self.n("bit"));
                self.n("bit")
            }
            _ => unreachable!(),
        };
        self.give(Bus::Occurs, [e, block, bit]);
    }

    fn bit_or(&mut self, left: E, right: E) -> E {
        self.s.bit_or(left, right)
    }

    /// `LInstL(l, us)`: positional substitution without simplification. It renames an
    /// inductive's parameters into its recursor's scope (`docs/rules.md` section 3.2).
    fn level_substitution(&mut self, form: &str) {
        let l = self.n("l");
        let key = vec![self.n("us")];
        let bus = Bus::LInstL;
        let fact = |input, out| std::iter::once(input).chain(key.clone()).chain([out]);
        let out = match form {
            "skip" => {
                let node = level(&mut self.s, &self.g, l.clone());
                self.eq(node.lpb, c(0));
                l.clone()
            }
            "zero" => {
                self.lev(l.clone(), ZERO, &[]);
                l.clone()
            }
            "param" => {
                self.lev(l.clone(), PARAM, &[self.n("i")]);
                self.need(Bus::LGet, [self.n("us"), self.n("i"), self.n("u")]);
                self.n("u")
            }
            "succ" | "max" | "imax" => {
                let (kind, names): (_, &[(&str, &str)]) = match form {
                    "succ" => (SUCC, &[("a", "a_prime")]),
                    "max" => (MAX, &[("a", "a_prime"), ("b", "b_prime")]),
                    _ => (IMAX, &[("a", "a_prime"), ("b", "b_prime")]),
                };
                let old: Vec<_> = names.iter().map(|(a, _)| self.n(a)).collect();
                let new: Vec<_> = names.iter().map(|(_, a)| self.n(a)).collect();
                let result = self.n("l_prime");
                self.lev(l.clone(), kind, &old);
                self.lev(result.clone(), kind, &new);
                for (input, out) in old.into_iter().zip(new) {
                    self.need(bus, fact(input, out));
                }
                result
            }
            _ => unreachable!(),
        };
        self.give(bus, fact(l, out));
    }

    fn expr_substitution(&mut self, family: &str, form: &str) {
        let e = self.n("e");
        let bus = match family {
            "inst" => {
                if matches!(form, "skip" | "var") {
                    let [_, _, _, _, lbr, _] = self.ea(self.n("s"));
                    self.eq(lbr, c(0));
                }
                Bus::Inst
            }
            "abs" => {
                self.need(Bus::AbstractionScope, [self.n("s"), self.n("d")]);
                Bus::Abs
            }
            _ => {
                let node = expression(&mut self.s, &self.g, e.clone());
                self.eq(node.fvb, c(0));
                if family == "linsts" {
                    Bus::LInstS
                } else {
                    Bus::LInst
                }
            }
        };
        // `linsts-*` instantiate levels with the simplifying relations of `docs/rules.md` 3.10.
        let (level_bus, array_bus) = if bus == Bus::LInstS {
            (Bus::LInstLS, Bus::LInstAS)
        } else {
            (Bus::LInstL, Bus::LInstA)
        };
        // The nonrecursive cases and child calls use the same exact message layout.
        let key: Vec<E> = match bus {
            Bus::Inst => vec![self.n("s"), self.n("k")],
            Bus::Abs => vec![self.n("s"), self.n("d"), self.n("k")],
            _ => vec![self.n("us")],
        };
        let fact = |input, binder: bool, out| {
            let mut key = key.clone();
            if binder && matches!(bus, Bus::Inst | Bus::Abs) {
                let cutoff = key.last_mut().unwrap();
                *cutoff = cutoff.clone() + c(1);
            }
            std::iter::once(input).chain(key).chain([out])
        };
        let out = match (family, form) {
            ("inst", "skip") => {
                let node = expression(&mut self.s, &self.g, e.clone());
                self.le(node.lbr, self.n("k"));
                e.clone()
            }
            ("inst", "var") => {
                let i = self.n("i");
                self.ex(e.clone(), BVAR, std::slice::from_ref(&i));
                self.le(self.n("k"), i.clone());
                let index = i - self.n("k");
                let [_, _, _, len, _, _] = self.ea(self.n("s"));
                self.lt(index.clone(), len);
                self.need(Bus::Get, [self.n("s"), index, self.n("x")]);
                self.n("x")
            }
            ("abs", "skip") => {
                let node = expression(&mut self.s, &self.g, e.clone());
                self.le(node.fvb, self.n("d"));
                e.clone()
            }
            ("abs", "keep" | "hit") => {
                self.ex(e.clone(), FVAR, &[self.n("fv_level"), self.n("A")]);
                if form == "hit" {
                    let out = self.n("e_prime");
                    self.ex(out.clone(), BVAR, &[self.n("k") + self.n("j")]);
                    self.need(Bus::Get, [self.n("s"), self.n("j"), e.clone()]);
                    out
                } else {
                    e.clone()
                }
            }
            ("linst" | "linsts", "skip") => {
                let node = expression(&mut self.s, &self.g, e.clone());
                self.eq(node.lpb, c(0));
                e.clone()
            }
            ("linst" | "linsts", "sort") => {
                self.ex(e.clone(), SORT, &[self.n("l")]);
                self.ex(self.n("e_prime"), SORT, &[self.n("l_prime")]);
                self.need(level_bus, [self.n("l"), self.n("us"), self.n("l_prime")]);
                self.n("e_prime")
            }
            ("linst" | "linsts", "const") => {
                self.ex(e.clone(), CONST, &[self.n("c"), self.n("vs")]);
                self.ex(self.n("e_prime"), CONST, &[self.n("c"), self.n("vs_prime")]);
                self.need(array_bus, [self.n("vs"), self.n("us"), self.n("vs_prime")]);
                self.n("e_prime")
            }
            ("inst", "app-skip-fn" | "app-skip-arg" | "lam-skip-domain" | "pi-skip-domain") => {
                let (kind, kept, child, result, binder) = match form {
                    "app-skip-fn" => (APP, "f", "a", "a_prime", false),
                    "app-skip-arg" => (APP, "a", "f", "f_prime", false),
                    "lam-skip-domain" => (LAM, "A", "b", "b_prime", true),
                    "pi-skip-domain" => (PI, "A", "b", "b_prime", true),
                    _ => unreachable!(),
                };
                let fixed = self.n(kept);
                let bound = expression(&mut self.s, &self.g, fixed.clone()).lbr;
                self.le(bound, self.n("k"));
                // Use the very same id in both parent openings.
                let fields = |other| {
                    if form == "app-skip-arg" {
                        [other, fixed.clone()]
                    } else {
                        [fixed.clone(), other]
                    }
                };
                let out = self.n("e_prime");
                self.ex(e.clone(), kind, &fields(self.n(child)));
                self.ex(out.clone(), kind, &fields(self.n(result)));
                self.need(bus, fact(self.n(child), binder, self.n(result)));
                out
            }
            (_, "proj") => {
                let [structure, index, x, xp, out] =
                    ["c", "i", "x", "x_prime", "e_prime"].map(|name| self.n(name));
                self.ex(
                    e.clone(),
                    PROJ,
                    &[structure.clone(), index.clone(), x.clone()],
                );
                self.ex(out.clone(), PROJ, &[structure, index, xp.clone()]);
                self.need(bus, fact(x, false, xp));
                out
            }
            (_, "app" | "lam" | "pi" | "let") => {
                let (kind, names): (_, &[(&str, &str, bool)]) = match form {
                    "app" => (APP, &[("f", "f_prime", false), ("a", "a_prime", false)]),
                    "lam" => (LAM, &[("A", "A_prime", false), ("b", "b_prime", true)]),
                    "pi" => (PI, &[("A", "A_prime", false), ("b", "b_prime", true)]),
                    _ => (
                        LET,
                        &[
                            ("A", "A_prime", false),
                            ("v", "v_prime", false),
                            ("b", "b_prime", true),
                        ],
                    ),
                };
                let old: Vec<_> = names.iter().map(|(a, _, _)| self.n(a)).collect();
                let new: Vec<_> = names.iter().map(|(_, a, _)| self.n(a)).collect();
                let out = self.n("e_prime");
                self.ex(e.clone(), kind, &old);
                self.ex(out.clone(), kind, &new);
                for ((input, out), (_, _, binder)) in old.into_iter().zip(new).zip(names) {
                    self.need(bus, fact(input, *binder, out));
                }
                out
            }
            _ => unreachable!(),
        };
        self.give(bus, fact(e, false, out));
    }

    fn ranked(&mut self, rule: &str) {
        let (family, form) = rule.split_once('-').unwrap();
        match family {
            "check" | "infer" => self.typing(family == "check", form),
            "projection" => self.projection_guard(form == "guard-former"),
            "field" if form.starts_with("prefix-") => self.field_prefix(form),
            "iota" => self.iota_certificate(form == "certificate-indexed"),
            "peel" => self.peel_args(form),
            "former" => self.former_positive(),
            "parameter" => self.parameter_pairs(form == "pairs-nil"),
            "ctor" => self.ctor_field(),
            "string" => self.string_rule(form),
            "nested" if form == "stage" => self.nested_stage(),
            "proj" if form.starts_with("cursor-") => self.projection_cursor(form),
            "proj" => self.projection_result(form == "result-proof"),
            "eta" if form.starts_with("fields-") => self.eta_fields(form == "fields-nil"),
            "eta" if form == "major" => self.eta_major(),
            "eta" if form == "data" => self.eta_data(),
            "open" => self.telescope(form == "tele-nil"),
            "lvleqa" => {
                let (us, vs) = (self.n("us"), self.n("vs"));
                if form == "nil" {
                    let [a, ..] = self.la(us.clone());
                    let [b, ..] = self.la(vs.clone());
                    self.eq(a, c(0));
                    self.eq(b, c(0));
                } else {
                    self.array(true, us.clone(), self.n("p"), self.n("u"));
                    self.array(true, vs.clone(), self.n("p_prime"), self.n("v"));
                    self.premise(0, Bus::LevelEqArray, [self.n("p"), self.n("p_prime")]);
                    // The kernel's `is_equivalent`: equal ids, or equal normal forms.
                    let (u, v, n) = (self.n("u"), self.n("v"), self.n("n"));
                    let same = self.s.is_zero(&self.g, u.clone() - v.clone());
                    let differ = self.s.and(self.g.clone(), c(1) - same);
                    self.s.lookup(Bus::LNorm, [u, n.clone()], differ.clone());
                    self.s.lookup(Bus::LNorm, [v, n], differ);
                }
                self.conclusion(Bus::LevelEqArray, [us, vs]);
            }
            "stuck" => self.stuck(form),
            "normal" => self.normal(form),
            "nat" if form.starts_with("safe-") => self.nat_safe(form == "safe-stuck"),
            "geq" => self.level_geq(form),
            "red" => self.reduction(form),
            "defeq" => self.equality(form),
            "family" if form == "ctor" => self.family_constructor(),
            "family" if form.starts_with("hyps-") => self.family_hyps(form),
            "family" => self.family_fields(form),
            "recursor" => self.recursor_check(form == "direct-rule"),
            "adm" if form == "family-type" => self.family_type(),
            "adm" if form == "family-block" => self.family_block(),
            "adm" if form == "family" => self.family_admission(),
            "adm" if form == "empty" => self.empty_admission(),
            "adm" if matches!(form, "direct" | "direct-prop") => {
                self.direct_admission(form == "direct-prop")
            }
            "adm" if form.starts_with("quot-") => {
                let i = match form {
                    "quot-type" => 0,
                    "quot-mk" => 1,
                    "quot-lift" => 2,
                    "quot-ind" => 3,
                    _ => unreachable!(),
                };
                self.quotient_admission(i);
            }
            "adm" => self.admission(form),
            _ => unreachable!("unhandled ranked rule {rule}"),
        }
    }

    fn const_args(&mut self) -> (E, E, E) {
        let (slot, us, n) = (self.n("c"), self.n("us"), self.n("n"));
        self.ex(self.n("e"), CONST, &[slot.clone(), us.clone()]);
        let [_, _, _, len, _] = self.la(us.clone());
        self.eq(len, n.clone());
        (slot, us, n)
    }

    fn telescope(&mut self, nil: bool) {
        let (t, xs) = (self.n("t"), self.n("xs"));
        let key = vec![
            t.clone(),
            self.n("block"),
            self.n("params"),
            self.s.flag(&self.g, "raw"),
            self.n("index_start"),
        ];
        let opened = if nil {
            let [snoc, ..] = self.ea(xs.clone());
            self.eq(snoc, c(0));
            let [snoc, ..] = self.ea(self.n("domains"));
            self.eq(snoc, c(0));
            t.clone()
        } else {
            let (prefix, cursor, pi) = (self.n("p"), self.n("cursor"), self.n("pi"));
            let (domain, carried, body) = (self.n("A"), self.n("X"), self.n("body"));
            self.ex(pi.clone(), PI, &[domain.clone(), body.clone()]);
            self.premise(
                0,
                Bus::OpenTele,
                key.iter().cloned().chain([
                    prefix.clone(),
                    self.n("previous_domains"),
                    cursor.clone(),
                ]),
            );
            self.optional(1, Bus::Red, cursor.clone(), pi.clone());
            let changed = self.defeq_optional(2, domain.clone(), carried.clone(), c(0));
            let [_, _, _, index, _, bound] = self.ea(prefix.clone());
            self.telescope_domain_sort(3, changed, carried.clone(), ["X_type", "X_sort"]);
            // Former telescopes use a one-based start position. Zero disables index checks.
            let start = self.n("index_start");
            let not_former = self.s.is_zero(&self.g, start.clone());
            let former = self.s.and(self.g.clone(), c(1) - not_former);
            let parameter = self.s.less_than(&former, index.clone() + c(1), start);
            let index_domain = self.s.and(former, c(1) - parameter);
            self.eq(self.n("index_domain"), index_domain.clone());
            self.telescope_domain_sort(5, index_domain, domain, ["A_type", "A_sort"]);
            let raw = self.s.and(self.g.clone(), self.n("raw"));
            self.s.eq(raw, cursor, pi.clone());
            let [_, _, _, len, ..] = self.ea(self.n("params"));
            let shared = self.s.flag(&self.g, "shared");
            let shared = self.s.and(self.g.clone(), shared);
            let fresh_type = self.g.clone() - shared.clone();
            self.s.lt(&shared, index.clone(), len.clone());
            self.s.le(&fresh_type, len, index.clone());
            self.s.lookup(
                Bus::Get,
                [self.n("params"), index, self.n("x")],
                shared.clone(),
            );
            self.s
                .lookup(Bus::Occurs, [self.n("A"), self.n("block"), c(0)], shared);
            let stripped = self.n("stripped");
            self.need(Bus::Annotation, [self.n("A"), stripped.clone()]);
            self.s.eq(fresh_type, stripped, carried.clone());
            self.array(
                false,
                self.n("domains"),
                self.n("previous_domains"),
                self.n("A"),
            );
            self.le(bound, self.n("d"));
            let args = self.fresh("x", carried, &[t.clone(), pi]);
            self.array(false, xs.clone(), prefix, self.n("x"));
            let result = self.n("result");
            self.inst(body, args, result.clone());
            result
        };
        for expr in [t.clone(), opened.clone()] {
            let bound = expression(&mut self.s, &self.g, expr).lbr;
            self.eq(bound, c(0));
        }
        self.conclusion(
            Bus::OpenTele,
            key.into_iter().chain([xs, self.n("domains"), opened]),
        );
    }

    fn telescope_domain_sort(&mut self, premise: usize, gate: E, term: E, fields: [&str; 2]) {
        let [ty, sort] = fields.map(|key| self.n(key));
        let node = expression(&mut self.s, &gate, sort.clone());
        self.s.eq(gate.clone(), node.kind, c(SORT));
        self.premise_when(premise, Bus::Check, [term, ty.clone()], gate.clone());
        // The schema uses equality for the optional reduction, including on inactive rows.
        self.s.eq(self.g.clone() - gate, ty.clone(), sort.clone());
        self.optional(premise + 1, Bus::Red, ty, sort);
    }

    fn empty_pin_axioms(&mut self, ax: E) {
        let (_, _, digest) = crate::axiom::set(&mut self.s, ax, &self.g);
        self.s
            .digest_eq(&self.g, &digest, &crate::axiom::empty().map(E::constant));
    }

    fn implicit_pin(&mut self, id: E) -> crate::store::Slot {
        let pinned = slot(&mut self.s, &self.g, id);
        self.empty_pin_axioms(pinned.ax.clone());
        pinned
    }

    fn literal_member(
        &mut self,
        field: &str,
        address: vlean_hash::Digest,
        arity: u32,
        premise: usize,
    ) {
        let id = self.n(field);
        self.need(
            Bus::Address,
            std::iter::once(id.clone()).chain(address.map(E::constant)),
        );
        let ty = self.implicit_pin(id.clone()).ty;
        self.premise(premise, Bus::ConstType, [id, c(arity), ty]);
    }

    fn typing(&mut self, checking: bool, form: &str) {
        let bus = if checking { Bus::Check } else { Bus::Infer };
        let e = self.n("e");
        let ty = match form {
            "fvar" => {
                self.ex(e.clone(), FVAR, &[self.n("d"), self.n("A")]);
                self.n("A")
            }
            "sort" => {
                self.ex(e.clone(), SORT, &[self.n("l")]);
                self.lev(self.n("succ_l"), SUCC, &[self.n("l")]);
                self.ex(self.n("T"), SORT, &[self.n("succ_l")]);
                self.n("T")
            }
            "const" => {
                let (slot, us, n) = self.const_args();
                self.premise(0, Bus::ConstType, [slot, n, self.n("t")]);
                self.need(Bus::LInstS, [self.n("t"), us, self.n("T")]);
                self.n("T")
            }
            "app" | "app-open" => {
                self.ex(e.clone(), APP, &[self.n("f"), self.n("a")]);
                self.ex(self.n("P"), PI, &[self.n("A"), self.n("B")]);
                self.premise(0, bus, [self.n("f"), self.n("F")]);
                self.optional(1, Bus::Red, self.n("F"), self.n("P"));
                if checking {
                    self.premise(2, Bus::Check, [self.n("a"), self.n("A_prime")]);
                    // `infer_app` compares the argument's type in eager-reduction mode when
                    // the argument is `eagerReduce _ _`. `check-app` asks for a fact that holds
                    // in that mode; `check-app-open` for one outside it, for another argument.
                    let open = form == "app-open";
                    let mode = c(u32::from(!open));
                    self.defeq_optional(3, self.n("A_prime"), self.n("A"), mode);
                    if open {
                        self.not_eager(self.n("a"));
                    }
                }
                let args = self.singleton(self.n("a"));
                self.inst(self.n("B"), args, self.n("R"));
                self.n("R")
            }
            "lam" | "pi" => {
                let lam = form == "lam";
                self.ex(
                    e.clone(),
                    if lam { LAM } else { PI },
                    &[self.n("A"), self.n("b")],
                );
                let args = self.fresh("x", self.n("A"), std::slice::from_ref(&e));
                self.inst(self.n("b"), args.clone(), self.n("b_prime"));
                if checking || !lam {
                    self.premise(0, bus, [self.n("A"), self.n("S")]);
                    self.ex(self.n("sort_u"), SORT, &[self.n("u")]);
                    self.optional(1, Bus::Red, self.n("S"), self.n("sort_u"));
                }
                if lam {
                    self.premise(
                        if checking { 2 } else { 0 },
                        bus,
                        [self.n("b_prime"), self.n("B_prime")],
                    );
                    self.need(
                        Bus::Abs,
                        [self.n("B_prime"), args, self.n("d"), c(0), self.n("B")],
                    );
                    self.ex(self.n("P"), PI, &[self.n("A"), self.n("B")]);
                    let b = self.n("B");
                    let bound = expression(&mut self.s, &self.g, b).fvb;
                    self.le(bound, self.n("d"));
                    self.n("P")
                } else {
                    self.premise(2, bus, [self.n("b_prime"), self.n("S_prime")]);
                    self.ex(self.n("sort_v"), SORT, &[self.n("v")]);
                    self.optional(3, Bus::Red, self.n("S_prime"), self.n("sort_v"));
                    self.need(Bus::LIMaxS, [self.n("u"), self.n("v"), self.n("imax_uv")]);
                    self.ex(self.n("T"), SORT, &[self.n("imax_uv")]);
                    self.n("T")
                }
            }
            "let" => {
                self.ex(e.clone(), LET, &[self.n("A"), self.n("v"), self.n("b")]);
                let args = self.singleton(self.n("v"));
                self.inst(self.n("b"), args, self.n("b_prime"));
                if checking {
                    self.premise(0, Bus::Check, [self.n("A"), self.n("S")]);
                    self.ex(self.n("sort_u"), SORT, &[self.n("u")]);
                    self.optional(1, Bus::Red, self.n("S"), self.n("sort_u"));
                    self.premise(2, Bus::Check, [self.n("v"), self.n("V")]);
                    self.defeq_optional(3, self.n("V"), self.n("A"), c(0));
                }
                self.premise(
                    if checking { 4 } else { 0 },
                    bus,
                    [self.n("b_prime"), self.n("T")],
                );
                self.n("T")
            }
            "check" => {
                self.premise(0, Bus::Check, [e.clone(), self.n("T")]);
                self.n("T")
            }
            "proj" => self.projection_type(bus),
            "nat" | "string" => {
                let [id, us, ty, out] = ["c", "us", "t", "T"].map(|name| self.n(name));
                let (kind, address, validity) = if form == "nat" {
                    (NAT, vlean_hash::nat_address(), Bus::NatBounded)
                } else {
                    (STR, vlean_hash::string_address(), Bus::LiteralValid)
                };
                self.ex(e.clone(), kind, &[]);
                self.need(validity, [e.clone()]);
                self.ex(out.clone(), CONST, &[id.clone(), us.clone()]);
                let [snoc, ..] = self.la(us);
                self.eq(snoc, c(0));
                self.need(
                    Bus::Address,
                    std::iter::once(id.clone()).chain(address.map(E::constant)),
                );
                self.implicit_pin(id.clone());
                self.premise(0, Bus::ConstType, [id, c(0), ty]);
                self.literal_member("nat_zero", vlean_hash::nat_constructor_address(false), 0, 1);
                self.literal_member("nat_succ", vlean_hash::nat_constructor_address(true), 0, 2);
                if form == "string" {
                    self.literal_member(
                        "string_of_list",
                        vlean_hash::string_of_list_address(),
                        0,
                        3,
                    );
                    self.literal_member("list_nil", vlean_hash::list_nil_address(), 1, 4);
                    self.literal_member("list_cons", vlean_hash::list_cons_address(), 1, 5);
                    self.literal_member("char_of_nat", vlean_hash::char_of_nat_address(), 0, 6);
                }
                out
            }
            _ => unreachable!(),
        };
        self.conclusion(bus, [e, ty]);
    }

    fn reduction(&mut self, form: &str) {
        let e = self.n("e");
        let out = match form {
            "beta" => {
                self.ex(e.clone(), APP, &[self.n("f"), self.n("a")]);
                self.ex(self.n("f"), LAM, &[self.n("A"), self.n("b")]);
                let args = self.singleton(self.n("a"));
                self.inst(self.n("b"), args, self.n("e_prime"));
                self.n("e_prime")
            }
            "zeta" => {
                self.ex(e.clone(), LET, &[self.n("A"), self.n("v"), self.n("b")]);
                let args = self.singleton(self.n("v"));
                self.inst(self.n("b"), args, self.n("e_prime"));
                self.n("e_prime")
            }
            "delta" => {
                let (slot, us, n) = self.const_args();
                // Pinned primitives unfold only through `red-delta-nat-*` and `defeq-delta-nat`.
                // A definition is not a recursor or quotient eliminator.
                self.need(Bus::NatOp, [slot.clone(), c(0), c(0)]);
                let value = self.premise(0, Bus::ConstValue, [slot.clone(), self.n("v")]);
                let ty = self.premise(1, Bus::ConstType, [slot, n, self.n("t")]);
                self.eq(value, ty);
                self.need(Bus::LInstS, [self.n("v"), us, self.n("e_prime")]);
                self.n("e_prime")
            }
            "delta-nat-left" | "delta-nat-right" => self.delta_nat(form == "delta-nat-right"),
            "quot-lift" | "quot-ind" => self.quotient_reduction(form == "quot-lift"),
            "iota" | "iota-succ" | "iota-k" | "iota-eta" | "iota-string" => self.iota(form),
            "proj" | "proj-string" => self.projection_reduction(form == "proj-string"),
            "nat-zero" | "nat-succ" | "nat-succ-lit" => self.natural_constructor(form),
            "nat-gcd-left"
            | "nat-gcd-right"
            | "nat-land"
            | "nat-lor"
            | "nat-xor"
            | "nat-pow"
            | "nat-pow-base"
            | "nat-shift-left"
            | "nat-shift-right"
            | "nat-shift-left-zero"
            | "nat-shift-right-zero"
            | "nat-div"
            | "nat-mod"
            | "nat-div-zero"
            | "nat-mod-zero"
            | "nat-mul"
            | "nat-sub"
            | "nat-sub-trunc"
            | "nat-beq-true"
            | "nat-beq-less"
            | "nat-beq-greater"
            | "nat-add"
            | "nat-ble-true"
            | "nat-ble-false" => self.natural_reduction(form),
            "app" => {
                self.ex(e.clone(), APP, &[self.n("f"), self.n("a")]);
                self.ex(self.n("e_prime"), APP, &[self.n("f_prime"), self.n("a")]);
                self.premise(0, Bus::Red, [self.n("f"), self.n("f_prime")]);
                self.n("e_prime")
            }
            "trans" => {
                self.premise(0, Bus::Red, [e.clone(), self.n("e1")]);
                self.premise(1, Bus::Red, [self.n("e1"), self.n("e2")]);
                self.n("e2")
            }
            _ => unreachable!(),
        };
        self.conclusion(Bus::Red, [e, out]);
    }

    fn former_positive(&mut self) {
        let id = self.n("c");
        let s = slot(&mut self.s, &self.g, id.clone());
        self.premise(0, Bus::ConstType, [id.clone(), s.u, s.ty.clone()]);
        self.need(Bus::PiTail, [s.ty, self.n("depth"), self.n("tail")]);
        self.ex(self.n("tail"), SORT, &[self.n("l")]);
        self.need(Bus::Pos, [self.n("l")]);
        self.conclusion(Bus::FormerPositive, [id]);
    }

    fn iota(&mut self, form: &str) -> E {
        let k_like = form == "iota-k";
        let [rec, ctor, head, us] = ["r", "k", "head", "us"].map(|name| self.n(name));
        self.ex(head.clone(), CONST, &[rec.clone(), us.clone()]);
        let rec_slot = slot(&mut self.s, &self.g, rec.clone());
        self.eq(rec_slot.kind, c(REC));
        let [_, _, _, levels, _] = self.la(us.clone());
        self.eq(levels, rec_slot.u.clone());

        let [args, prefix, indices, before, through, tail, major, reduced] = [
            "args",
            "prefix",
            "indices",
            "before_major",
            "through_major",
            "tail",
            "major",
            "major_reduced",
        ]
        .map(|name| self.n(name));
        self.need(Bus::Spine, [self.n("e"), head, args.clone()]);
        let [_, _, _, nprefix, ..] = self.ea(prefix.clone());
        let [_, _, _, nindices, ..] = self.ea(indices.clone());
        let rank = self.premise(0, Bus::RecData, [rec.clone(), nprefix, nindices.clone()]);
        self.need(Bus::Concat, [prefix.clone(), indices, before.clone()]);
        self.array(false, through.clone(), before, major.clone());
        self.need(Bus::Concat, [through, tail.clone(), args]);
        match form {
            "iota-string" => self.string_major(major, reduced.clone(), 1, 2),
            "iota-eta" => {
                // `inductive_reduce_rec` takes the major premise to `whnf` before structure
                // eta, and expands only a result that is not a constructor application.
                let eta = self.n("eta_target");
                self.optional(1, Bus::Red, major, eta.clone());
                self.premise(2, Bus::EtaMajor, [eta.clone(), reduced.clone()]);
                self.premise(3, Bus::Stuck, [eta, c(1)]);
            }
            "iota" | "iota-succ" => self.optional(1, Bus::Red, major, reduced.clone()),
            _ => (),
        }

        let [ctor_head, ctor_args, ctor_prefix, fields, rhs, shifted, prefix_app, field_app, out] =
            [
                "ctor_head",
                "ctor_args",
                "ctor_prefix",
                "fields",
                "rhs",
                "rhs_shifted",
                "prefix_app",
                "field_app",
                "e_prime",
            ]
            .map(|name| self.n(name));
        let [_, ctor_levels, _] = self
            .ex(ctor_head.clone(), CONST, std::slice::from_ref(&ctor))
            .fields;
        let ctor_slot = slot(&mut self.s, &self.g, ctor.clone());
        self.eq(ctor_slot.kind, c(CTOR));
        self.need(Bus::SlotPrivate, [rec.clone(), c(0)]);
        self.need(Bus::SlotPrivate, [ctor.clone(), c(0)]);
        self.need(Bus::ExprPrivate, [rhs.clone(), c(0)]);
        if matches!(form, "iota" | "iota-succ") {
            let major = self.n("major");
            self.successor_major(form == "iota-succ", ctor.clone(), major, reduced.clone());
        }
        let first = match form {
            "iota" => 2,
            "iota-succ" => 3,
            "iota-k" => 5,
            _ => 4,
        };
        let [_, _, _, np, ..] = self.ea(ctor_prefix.clone());
        let [_, _, _, nf, ..] = self.ea(fields.clone());
        let ctor_rank = self.premise(first, Bus::CtorData, [ctor.clone(), np, nf]);
        let type_rank = self.premise(
            first + 1,
            Bus::ConstType,
            [rec.clone(), rec_slot.u.clone(), rec_slot.ty.clone()],
        );
        self.eq(type_rank, rank.clone());
        let [_, _, _, depth, ..] = self.ea(self.n("through_major"));
        self.need(
            Bus::PiTail,
            [rec_slot.ty.clone(), depth, self.n("rec_tail")],
        );
        if k_like {
            self.projection_sort(
                self.n("major_type"),
                ["major_sort_ty", "major_sort", "major_level"],
                first + 2,
                true,
            );
        } else {
            self.need(
                Bus::CtorOf,
                [ctor.clone(), self.n("family_slot"), self.n("ordinal")],
            );
            let certificate = self.s.flag(&self.g, "certificate");
            let positive = self.s.and(self.g.clone(), c(1) - certificate.clone());
            let checked = self.s.and(self.g.clone(), certificate);
            self.premise_when(
                first + 2,
                Bus::FormerPositive,
                [self.n("family_slot")],
                positive,
            );
            self.premise_when(
                first + 2,
                Bus::IotaCertificate,
                [
                    rec.clone(),
                    us.clone(),
                    self.n("before_major"),
                    ctor.clone(),
                    self.n("family_slot"),
                    ctor_levels.clone(),
                    ctor_prefix.clone(),
                    ctor_args.clone(),
                    self.n("indices"),
                    ctor_rank,
                ],
                checked,
            );
        }
        let address = self.s.record(Bus::Address, ctor, &self.g);
        self.need(Bus::Spine, [reduced, ctor_head, ctor_args.clone()]);
        if k_like {
            self.iota_k(
                rank.clone(),
                rec.clone(),
                ctor_args.clone(),
                ctor_levels,
                nindices,
            );
        }
        // Lean takes the final nfields arguments of the constructor application.
        self.need(Bus::Concat, [ctor_prefix, fields.clone(), ctor_args]);
        let [_, _, _, nfields, ..] = self.ea(fields.clone());
        if k_like {
            self.eq(nfields.clone(), c(0));
        }
        let node = expression(&mut self.s, &self.g, rhs.clone());
        self.eq(node.lbr, c(0));
        self.eq(node.fvb, c(0));
        self.le(node.lpb, rec_slot.u);
        let rhs_hash = self.s.record(Bus::ExprHash, rhs.clone(), &self.g);
        let item = self
            .s
            .tagged(&self.g, tag::REC_RULE, &[nfields], &[address, rhs_hash]);
        self.need(Bus::RecItem, [rec, self.n("j")].into_iter().chain(item));
        self.need(Bus::LInstS, [rhs, us, shifted.clone()]);
        self.need(Bus::Apps, [shifted, prefix, prefix_app.clone()]);
        self.need(Bus::Apps, [prefix_app, fields, field_app.clone()]);
        self.need(Bus::Apps, [field_app, tail, out.clone()]);
        out
    }

    fn iota_k(&mut self, rec_rank: E, rec: E, parameters: E, levels: E, index_count: E) {
        let [_, _, _, nparams, ..] = self.ea(parameters.clone());
        let rank = self.premise(1, Bus::RecK, [rec, nparams]);
        self.eq(rank, rec_rank);
        self.eq(self.n("j"), c(0));
        let [major, ty, family, head, family_slot, args, indices] = [
            "major",
            "major_type",
            "family",
            "family_head",
            "family_slot",
            "family_args",
            "family_indices",
        ]
        .map(|name| self.n(name));
        self.premise(2, Bus::Infer, [major.clone(), ty.clone()]);
        self.optional(3, Bus::Red, ty, family.clone());
        // `Red` facts carry no mode: the comparison must hold in eager mode as well.
        self.defeq_optional(4, major, self.n("major_reduced"), c(1));
        self.ex(head.clone(), CONST, &[family_slot.clone(), levels]);
        let member = slot(&mut self.s, &self.g, family_slot.clone());
        self.eq(member.kind, c(IND));
        // The major's type is the recursor's own inductive (`to_cnstr_when_K`).
        self.need(Bus::CtorOf, [self.n("k"), family_slot, c(0)]);
        self.need(Bus::Spine, [family, head, args.clone()]);
        self.need(Bus::Concat, [parameters, indices.clone(), args]);
        let [_, _, _, nindices, ..] = self.ea(indices);
        self.eq(nindices, index_count);
    }

    fn equality(&mut self, form: &str) {
        let a = self.n("a");
        let b = self.n(if form == "eta" { "f" } else { "b" });
        let strict = self.strict();
        match form {
            "string" => self.string_defeq(a.clone(), b.clone(), strict.clone()),
            "symm" => {
                self.premise(0, Bus::DefEq, [b.clone(), a.clone(), strict.clone()]);
            }
            "red" | "red-ev" => {
                self.premise(0, Bus::Red, [a.clone(), self.n("a_prime")]);
                let present = self.defeq_optional(1, self.n("a_prime"), b.clone(), strict.clone());
                if form == "red" {
                    // Where the derivation ends, the kernel has `b` after `whnf_core`.
                    let end = self.g.clone() - present;
                    self.s.lookup(Bus::Shape, [b.clone()], end);
                } else {
                    self.reduction_sides(a.clone(), b.clone(), strict.clone(), present);
                }
            }
            "app" | "app-ev" => {
                self.ex(a.clone(), APP, &[self.n("f"), self.n("x")]);
                self.ex(b.clone(), APP, &[self.n("g"), self.n("y")]);
                self.defeq_optional(0, self.n("f"), self.n("g"), strict.clone());
                self.defeq_optional(1, self.n("x"), self.n("y"), strict.clone());
                if form == "app" {
                    // `is_def_eq_app` runs after `whnf_core` left both sides unchanged.
                    self.need(Bus::Shape, [a.clone()]);
                    self.need(Bus::Shape, [b.clone()]);
                } else {
                    self.congruence_sides(a.clone(), b.clone(), strict.clone());
                }
            }
            "delta-nat" => {
                self.delta_open(a.clone(), b.clone(), strict.clone());
            }
            "lam" | "pi" => {
                let kind = if form == "lam" { LAM } else { PI };
                self.ex(a.clone(), kind, &[self.n("A"), self.n("s")]);
                self.ex(b.clone(), kind, &[self.n("A_prime"), self.n("t")]);
                self.defeq_optional(0, self.n("A"), self.n("A_prime"), strict.clone());
                let args = self.fresh("z", self.n("A"), &[a.clone(), b.clone()]);
                self.inst(self.n("s"), args.clone(), self.n("s_prime"));
                self.inst(self.n("t"), args, self.n("t_prime"));
                let different =
                    self.defeq_optional(1, self.n("s_prime"), self.n("t_prime"), strict.clone());
                if form == "lam" {
                    self.premise_when(
                        2,
                        Bus::Check,
                        [self.n("s_prime"), self.n("U")],
                        different.clone(),
                    );
                    self.premise_when(3, Bus::Check, [self.n("t_prime"), self.n("V")], different);
                    self.defeq_optional(4, self.n("U"), self.n("V"), c(0));
                }
            }
            "sort" => {
                let (u, v) = (self.n("u"), self.n("v"));
                self.ex(a.clone(), SORT, std::slice::from_ref(&u));
                self.ex(b.clone(), SORT, std::slice::from_ref(&v));
                let n = self.n("n");
                self.need(Bus::LNorm, [u, n.clone()]);
                self.need(Bus::LNorm, [v, n]);
            }
            "const" => {
                self.ex(a.clone(), CONST, &[self.n("c"), self.n("us")]);
                self.ex(b.clone(), CONST, &[self.n("c"), self.n("vs")]);
                // The kernel compares universe arguments of a bare constant only after lazy
                // delta has stopped, so for a definition or a theorem only identical arguments
                // (the structural `t == s` of `quick_is_def_eq`) are allowed.
                let id = self.n("c");
                let kind = slot(&mut self.s, &self.g, id).kind;
                let same = self.s.is_zero(&self.g, self.n("us") - self.n("vs"));
                for unfolded in [DEF, THM] {
                    let equal = self.s.is_zero(&self.g, kind.clone() - c(unfolded));
                    self.s.polynomial(
                        crate::air::Row::Every,
                        self.g.clone(),
                        equal,
                        c(1) - same.clone(),
                        c(0),
                    );
                }
                self.premise(0, Bus::LevelEqArray, [self.n("us"), self.n("vs")]);
            }
            "eta" => {
                self.delta_free(b.clone(), self.n("f_head"), self.n("f_args"));
                let kind = expression(&mut self.s, &self.g, b.clone()).kind;
                let lambda = self.s.is_zero(&self.g, kind - c(LAM));
                self.eq(lambda, c(0));
                self.ex(a.clone(), LAM, &[self.n("A"), self.n("s")]);
                self.ex(self.n("P"), PI, &[self.n("A_prime"), self.n("B")]);
                self.premise(0, Bus::Infer, [b.clone(), self.n("F")]);
                self.optional(1, Bus::Red, self.n("F"), self.n("P"));
                self.defeq_optional(2, self.n("A"), self.n("A_prime"), strict.clone());
                let args = self.fresh("z", self.n("A"), &[a.clone(), b.clone()]);
                self.ex(self.n("y"), APP, &[b.clone(), self.n("z")]);
                self.inst(self.n("s"), args.clone(), self.n("s_prime"));
                self.inst(self.n("B"), args, self.n("V"));
                self.premise(5, Bus::Check, [self.n("s_prime"), self.n("U")]);
                self.defeq_optional(6, self.n("U"), self.n("V"), c(0));
                self.defeq_optional(3, self.n("s_prime"), self.n("y"), strict.clone());
                // `try_eta_expansion` runs on the result of the full `whnf_core`.
                self.premise(4, Bus::Normal, [b.clone(), c(2)]);
            }
            "irrel" => {
                let ka = expression(&mut self.s, &self.g, a.clone()).kind;
                let kb = expression(&mut self.s, &self.g, b.clone()).kind;
                for kind in [LAM, PI] {
                    let left = self.s.is_zero(&self.g, ka.clone() - c(kind));
                    let right = self.s.is_zero(&self.g, kb.clone() - c(kind));
                    self.s
                        .polynomial(crate::air::Row::Every, self.g.clone(), left, right, c(0));
                }
                self.premise(0, Bus::Infer, [a.clone(), self.n("P")]);
                self.premise(1, Bus::Infer, [self.n("P"), self.n("S")]);
                self.ex(self.n("sort_l"), SORT, &[self.n("l")]);
                self.optional(2, Bus::Red, self.n("S"), self.n("sort_l"));
                let l = self.n("l");
                let prop = level(&mut self.s, &self.g, l).zero;
                self.eq(prop, c(1));
                self.premise(3, Bus::Infer, [b.clone(), self.n("Q")]);
                self.defeq_optional(4, self.n("P"), self.n("Q"), strict.clone());
                // `is_def_eq_proof_irrel` runs after the first `whnf_core`.
                self.premise(5, Bus::Normal, [a.clone(), c(1)]);
                self.premise(6, Bus::Normal, [b.clone(), c(1)]);
            }
            "unit" => {
                self.delta_free(a.clone(), self.n("a_head"), self.n("a_args"));
                self.delta_free(b.clone(), self.n("b_head"), self.n("b_args"));
                let [ind, ctor, head, params, ty, reduced, other] =
                    ["c", "k", "head", "params", "A", "T", "B"].map(|name| self.n(name));
                let [_, levels, _] = self
                    .ex(head.clone(), CONST, std::slice::from_ref(&ind))
                    .fields;
                let s = slot(&mut self.s, &self.g, ind.clone());
                let [_, _, _, nlevels, _] = self.la(levels);
                self.eq(s.u, nlevels);
                self.need(Bus::Spine, [reduced.clone(), head, params.clone()]);
                self.need(Bus::CtorOf, [ctor.clone(), ind.clone(), c(0)]);
                let [_, _, _, np, ..] = self.ea(params);
                self.premise(0, Bus::Infer, [a.clone(), ty.clone()]);
                self.optional(1, Bus::Red, ty, reduced.clone());
                self.premise(2, Bus::IndData, [ind, np.clone(), c(0), c(1), c(0)]);
                self.premise(3, Bus::CtorData, [ctor, np, c(0)]);
                self.premise(4, Bus::Infer, [b.clone(), other.clone()]);
                let kind = expression(&mut self.s, &self.g, b.clone()).kind;
                let ty_kind = expression(&mut self.s, &self.g, other.clone()).kind;
                let lam = self.s.is_zero(&self.g, kind - c(LAM));
                let pi = self.s.is_zero(&self.g, ty_kind - c(PI));
                let check_lambda = self.s.and(lam, pi);
                self.eq(self.n("check_lambda"), check_lambda.clone());
                let gate = self.s.and(self.g.clone(), check_lambda);
                self.premise_when(8, Bus::Check, [b.clone(), other.clone()], gate);
                self.defeq_optional(5, reduced, other, strict.clone());
                self.premise(6, Bus::Normal, [a.clone(), c(2)]);
                self.premise(7, Bus::Normal, [b.clone(), c(2)]);
            }
            "proj" => {
                let [id, index, x, y] = ["c", "i", "x", "y"].map(|name| self.n(name));
                self.ex(a.clone(), PROJ, &[id.clone(), index.clone(), x.clone()]);
                self.ex(b.clone(), PROJ, &[id, index, y.clone()]);
                self.defeq_optional(0, x, y, strict.clone());
                // The projection comparison follows the first `whnf_core`.
                self.premise(1, Bus::Normal, [a.clone(), c(1)]);
                self.premise(2, Bus::Normal, [b.clone(), c(1)]);
            }
            "struct" => {
                self.structure_equality(a.clone(), b.clone(), strict.clone());
                self.premise(6, Bus::Normal, [a.clone(), c(2)]);
                self.premise(7, Bus::Normal, [b.clone(), c(2)]);
            }
            _ => unreachable!(),
        }
        self.defeq_conclusion(a, b, strict);
    }

    fn admission(&mut self, form: &str) {
        self.point_admission();
        let kind = match form {
            "axiom" => AXIOM,
            "def" => DEF,
            "thm" => THM,
            "opaque" => OPAQUE,
            _ => unreachable!(),
        };
        let id = self.n("c");
        let slot = slot(&mut self.s, &self.g, id.clone());
        self.eq(slot.kind, c(kind));
        self.eq(slot.u.clone(), self.n("u"));
        self.eq(slot.ty.clone(), self.n("t"));
        self.eq(slot.ax.clone(), self.n("ax"));
        self.eq(slot.rank, self.rank.clone());
        self.eq(slot.has_value, c(u32::from(kind != AXIOM)));
        self.ex(self.n("sort_l"), SORT, &[self.n("l")]);
        self.premise(0, Bus::Check, [slot.ty.clone(), self.n("S")]);
        self.optional(1, Bus::Red, self.n("S"), self.n("sort_l"));
        let ty = expression(&mut self.s, &self.g, slot.ty.clone());
        let ty_hash = self.s.record(Bus::ExprHash, slot.ty.clone(), &self.g);
        let value_hash = if matches!(kind, DEF | OPAQUE) {
            Some(self.s.record(Bus::ExprHash, slot.value.clone(), &self.g))
        } else {
            None
        };
        let (addr, info) = declaration(
            &mut self.s,
            &self.g,
            kind,
            slot.u.clone(),
            slot.name,
            ty_hash,
            value_hash,
        );
        self.s.digest_eq(&self.g, &addr, &slot.address);
        let added = if kind != AXIOM {
            self.eq(slot.value.clone(), self.n("v"));
            self.premise(2, Bus::Check, [slot.value.clone(), self.n("V")]);
            self.defeq_optional(3, self.n("V"), slot.ty.clone(), c(0));
            expression(&mut self.s, &self.g, slot.value.clone()).ax
        } else {
            let singleton = self.s.input("singleton");
            self.need(
                Bus::AxiomSingleton,
                std::iter::once(singleton.clone()).chain(addr.clone()),
            );
            singleton
        };
        if kind == THM {
            // `add_theorem` requires `is_prop(type)`, i.e. `normalizes_to_zero`.
            let l = self.n("l");
            let prop = level(&mut self.s, &self.g, l).zero;
            self.eq(prop, c(1));
        }
        let [_, _, a, b, d, e, f, h, i, j] = self.s.record(Bus::AxiomSet, slot.ax.clone(), &self.g);
        self.need(Bus::AxiomUnion, [slot.ax, ty.ax, added, c(0)]);
        self.give(
            Bus::Address,
            std::iter::once(id.clone()).chain(addr.clone()),
        );
        let core = self.s.tagged(
            &self.g,
            tag::CORE,
            &[],
            &[addr, info, [a, b, d, e, f, h, i, j]],
        );
        self.give(Bus::ExportCore, std::iter::once(id.clone()).chain(core));
        self.conclusion(Bus::Admitted, [id.clone()]);
        self.conclusion(Bus::ConstType, [id.clone(), slot.u, slot.ty]);
        if kind == DEF {
            self.conclusion(Bus::ConstValue, [id, slot.value]);
        }
    }

    fn point_admission(&mut self) {
        self.need(
            Bus::AdmissionSpan,
            [c(0), c(0), self.rank.clone(), self.rank.clone()],
        );
    }
}

pub(crate) fn declaration(
    s: &mut Spec,
    g: &E,
    kind: u32,
    u: E,
    name: D,
    ty: D,
    value: Option<D>,
) -> (D, D) {
    let payload = if let Some(value) = &value {
        vec![name.clone(), ty.clone(), value.clone()]
    } else {
        vec![name.clone(), ty.clone()]
    };
    let info_payload = if kind == DEF {
        vec![ty, value.expect("definition value")]
    } else if kind == OPAQUE {
        vec![name, ty]
    } else {
        vec![ty]
    };
    let addr = s.declaration_address(
        g,
        tag::ADDR_AXIOM + kind,
        std::slice::from_ref(&u),
        &payload,
    );
    let info = s.tagged(g, tag::INFO_AXIOM + kind, &[u], &info_payload);
    (addr, info)
}

pub(crate) fn abstraction_scope_air() -> Spec {
    let mut s = Spec::new("abstraction-scope", 0);
    let v = s.valid.clone();
    let id = s.input("array");
    let d = s.input("d");
    s.range(&v, d.clone());
    let [snoc, prefix, entry, _, _, _] = s.record(Bus::ExprArray, id.clone(), &v);
    let more = s.and(v.clone(), snoc);
    let var = expression(&mut s, &more, entry);
    s.eq(more.clone(), var.kind, c(FVAR));
    s.eq(more.clone(), var.fields[0].clone(), d.clone());
    s.lookup(Bus::AbstractionScope, [prefix, d.clone() + c(1)], more);
    s.provide(Bus::AbstractionScope, [id, d], v);
    s
}

pub fn admission_spans() -> Spec {
    let mut s = Spec::new("admission-span", 0);
    let g = s.valid.clone();
    let first = s.input("first");
    let last = s.input("last");
    let owner = s.input("owner");
    let staged = s.flag(&g, "staged");
    let staged_gate = s.and(g.clone(), staged.clone());
    let point = g.clone() - staged_gate.clone();
    let next = s.next_valid();
    s.range(&g, first.clone());
    s.range(&g, last.clone());
    s.lt(&g, c(0), first.clone());
    s.eq(point.clone(), first.clone(), last.clone());
    s.eq(point, owner.clone(), c(0));
    s.lt(&staged_gate, first.clone(), last.clone());
    s.record::<6>(Bus::ExprArray, owner.clone(), &staged_gate);
    s.lt(&next, last.clone(), first.next());
    s.provide(Bus::AdmissionSpan, [staged, owner, first, last], g);
    s
}
