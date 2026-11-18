use super::*;

impl Rule<'_> {
    pub(super) fn block_type(&mut self) {
        let [ind, i, count, u, params] = ["c", "i", "count", "u", "params"].map(|key| self.n(key));
        let chain = self.s.digest("chain");
        let root = self.s.tagged(
            &self.g,
            tag::ADDR_BLOCK,
            &[u.clone(), params.clone(), count.clone()],
            &[chain],
        );
        self.lt(i.clone(), count.clone());
        let member = slot(&mut self.s, &self.g, ind.clone());
        self.eq(member.kind, c(IND));
        self.eq(member.u, u.clone());
        let address = self.s.tagged(
            &self.g,
            tag::ADDR_MEMBER,
            &[c(0), i.clone(), c(0)],
            std::slice::from_ref(&root),
        );
        self.need(Bus::Address, std::iter::once(ind.clone()).chain(address));
        self.give(
            Bus::BlockType,
            root.into_iter().chain([u, params, count, i, ind]),
        );
    }

    pub(super) fn pi_tail(&mut self, step: bool) {
        let ty = self.n("t");
        let tail = if step {
            let [count, body, tail] = ["n", "body", "tail"].map(|key| self.n(key));
            self.lt(c(0), count.clone());
            let [_, inner, _] = self.ex(ty.clone(), PI, &[]).fields;
            self.eq(inner, body.clone());
            self.need(Bus::PiTail, [body, count.clone() - c(1), tail.clone()]);
            [count, tail]
        } else {
            [c(0), ty.clone()]
        };
        self.give(Bus::PiTail, std::iter::once(ty).chain(tail));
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
            root.into_iter()
                .chain([u.clone(), np.clone(), count, i, ind.clone()]),
        );
        let source = if ctor {
            let ctor = self.n("k");
            self.need(Bus::CtorOf, [ctor.clone(), ind.clone(), self.n("j")]);
            ctor
        } else {
            ind.clone()
        };
        self.premise(0, Bus::ConstType, [source.clone(), u.clone(), ty.clone()]);
        let [_, _, _, nlevels, _] = self.la(levels.clone());
        self.eq(nlevels, u);
        let [_, _, _, nargs, _, _] = self.ea(args.clone());
        self.eq(nargs, np.clone());
        self.need(Bus::LInst, [ty, levels.clone(), shifted.clone()]);
        self.need(Bus::PiTail, [shifted, np, tail.clone()]);
        self.inst(tail, args.clone(), instance.clone());
        self.need(Bus::LocalsAfter, [params.clone(), c(0)]);
        self.need(Bus::ClosePi, [instance, params.clone(), out.clone()]);
        self.conclusion(Bus::NestedCopy, [ind, source, levels, args, params, out]);
    }
}
