use super::*;

mod expand;
mod group;
mod map;
mod publish;
mod recursor;
mod restore;
mod scan;

impl Rule<'_> {
    pub(super) fn block_type(&mut self) {
        let [ind, i, count, u, params] = ["c", "i", "count", "u", "params"].map(|key| self.n(key));
        let root = self.s.digest("root");
        self.need(
            Bus::BlockSpecPrefix,
            [u.clone(), params.clone(), count.clone(), count.clone()]
                .into_iter()
                .chain(root.clone()),
        );
        self.lt(i.clone(), count.clone());
        let member = slot(&mut self.s, &self.g, ind.clone());
        self.eq(member.kind, c(IND));
        self.eq(member.u, u.clone());
        let interfaces = self.s.digest("interfaces");
        let bound = crate::interface::bound_root(&mut self.s, &self.g, root.clone(), interfaces);
        let address = self.s.tagged(
            &self.g,
            tag::ADDR_MEMBER,
            &[c(0), i.clone(), c(0)],
            &[bound],
        );
        self.need(Bus::Address, std::iter::once(ind.clone()).chain(address));
        self.give(
            Bus::BlockType,
            root.into_iter().chain([u, params, count, i, ind]),
        );
    }

    pub(super) fn binder_tail(&mut self, tag: u32, bus: Bus, step: bool) {
        let ty = self.n("t");
        let tail = if step {
            let [count, body, tail] = ["n", "body", "tail"].map(|key| self.n(key));
            self.lt(c(0), count.clone());
            let [_, inner, _] = self.ex(ty.clone(), tag, &[]).fields;
            self.eq(inner, body.clone());
            self.need(bus, [body, count.clone() - c(1), tail.clone()]);
            [count, tail]
        } else {
            [c(0), ty.clone()]
        };
        self.give(bus, std::iter::once(ty).chain(tail));
    }

    pub(super) fn array_reverse(&mut self, step: bool) {
        let xs = self.n("xs");
        let out = if step {
            let [p, x, prev, result] = ["p", "x", "prev", "out"].map(|key| self.n(key));
            self.array(false, xs.clone(), p.clone(), x.clone());
            let one = self.singleton(x);
            self.need(Bus::ArrayReverse, [p, prev.clone()]);
            self.need(Bus::Concat, [one, prev, result.clone()]);
            result
        } else {
            let [snoc, ..] = self.ea(xs.clone());
            self.eq(snoc, c(0));
            xs.clone()
        };
        self.give(Bus::ArrayReverse, [xs, out]);
    }

    pub(super) fn nested_copy(&mut self, ctor: bool) {
        let [ind, u, np, count, i, ty, levels, args, params, shifted, tail, instance, out] = [
            "c", "u", "np", "count", "i", "t", "us", "args", "params", "shifted", "tail",
            "instance", "out",
        ]
        .map(|key| self.n(key));
        let root = self.s.digest("root");
        self.need(
            Bus::BlockType,
            root.clone().into_iter().chain([
                u.clone(),
                np.clone(),
                count.clone(),
                i.clone(),
                ind.clone(),
            ]),
        );
        let source = if ctor {
            let ctor = self.n("k");
            let j = self.n("j");
            self.need(Bus::CtorOf, [ctor.clone(), ind.clone(), j.clone()]);
            let parent = slot(&mut self.s, &self.g, ind.clone()).name;
            let name = slot(&mut self.s, &self.g, ctor.clone()).name;
            self.need(
                Bus::NestedNameChild,
                parent.clone().into_iter().chain(name.clone()),
            );
            let spec = self.s.digest("selected-spec");
            let n = self.s.input("ctor-count");
            self.s.range(&self.g, n.clone());
            self.lt(j.clone(), n.clone());
            self.need(
                Bus::NestedSelectedSpec,
                parent
                    .into_iter()
                    .chain([n.clone(), j, n])
                    .chain(name)
                    .chain(spec.clone()),
            );
            self.lt(i.clone(), count.clone());
            self.need(
                Bus::NestedSelectedBlock,
                [u.clone(), np.clone(), count.clone(), i, count]
                    .into_iter()
                    .chain(spec)
                    .chain(root),
            );
            ctor
        } else {
            ind.clone()
        };
        self.need(Bus::SlotPrivate, [ind.clone(), c(0)]);
        self.need(Bus::SlotPrivate, [source.clone(), c(0)]);
        self.premise(0, Bus::ConstType, [source.clone(), u.clone(), ty.clone()]);
        let [_, _, _, nlevels, _] = self.la(levels.clone());
        self.eq(nlevels, u);
        let [_, _, _, nargs, _, _] = self.ea(args.clone());
        self.eq(nargs, np.clone());
        // Universe instantiation simplifies `max` and `imax` as Lean's kernel does
        // (`docs/rules.md` section 3.10).
        self.need(Bus::LInstS, [ty, levels.clone(), shifted.clone()]);
        self.need(Bus::PiTail, [shifted, np, tail.clone()]);
        let reversed = self.n("reversed");
        self.need(Bus::ArrayReverse, [args.clone(), reversed.clone()]);
        self.inst(tail, reversed, instance.clone());
        self.need(Bus::LocalsAfter, [params.clone(), c(0)]);
        self.need(Bus::ClosePi, [instance, params.clone(), out.clone()]);
        self.need(Bus::ExprPrivate, [out.clone(), c(0)]);
        self.conclusion(Bus::NestedCopy, [ind, source, levels, args, params, out]);
    }

    pub(super) fn nested_miss(&mut self, constant: bool) {
        let [e, head, args, block] = ["e", "head", "args", "block"].map(|key| self.n(key));
        self.ex(e.clone(), APP, &[]);
        self.need(Bus::Spine, [e.clone(), head.clone(), args]);
        if constant {
            let c_slot = self.n("c");
            self.ex(head, CONST, std::slice::from_ref(&c_slot));
            let decl = slot(&mut self.s, &self.g, c_slot.clone());
            let ind = self.s.is_zero(&self.g, decl.kind - c(IND));
            let active = self.s.and(self.g.clone(), ind);
            self.s
                .lookup(Bus::IndMember, [c_slot, block.clone(), c(1)], active);
        } else {
            let kind = expression(&mut self.s, &self.g, head).kind;
            let is_const = self.s.is_zero(&self.g, kind - c(CONST));
            self.eq(is_const, c(0));
        }
        self.conclusion(Bus::NestedMiss, [e, block]);
    }

    pub(super) fn nested_site(&mut self, form: &str) {
        let [e, head, all, block, container, np, ni, nctors, is_rec] = [
            "e", "head", "all", "block", "c", "np", "ni", "nctors", "is_rec",
        ]
        .map(|key| self.n(key));
        self.ex(e.clone(), APP, &[]);
        let [_, levels, _] = self
            .ex(head.clone(), CONST, std::slice::from_ref(&container))
            .fields;
        self.need(Bus::Spine, [e.clone(), head, all.clone()]);
        self.need(Bus::IndMember, [container.clone(), block.clone(), c(0)]);
        self.need(Bus::SlotPrivate, [container.clone(), c(0)]);
        self.premise(
            0,
            Bus::IndData,
            [container.clone(), np.clone(), ni, nctors, is_rec],
        );
        if form == "site-short" {
            let [_, _, _, nargs, _, _] = self.ea(all);
            self.lt(nargs, np);
            self.conclusion(Bus::NestedMiss, [e, block]);
            return;
        }
        let [parameters, indices] = ["params", "indices"].map(|key| self.n(key));
        let [_, _, _, count, lbr, _] = self.ea(parameters.clone());
        self.eq(count, np);
        self.need(Bus::Concat, [parameters.clone(), indices.clone(), all]);
        let hit = form == "site-replace";
        self.need(
            Bus::ArrayOccurs,
            [parameters.clone(), block.clone(), c(u32::from(hit))],
        );
        if hit {
            self.eq(lbr, c(0));
            self.conclusion(
                Bus::NestedSite,
                [e, block, container, levels, parameters, indices],
            );
        } else {
            self.conclusion(Bus::NestedMiss, [e, block]);
        }
    }
}
