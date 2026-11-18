use super::*;

impl Replay<'_, '_> {
    pub(super) fn nested_copy(&self, ctor: bool) -> Result<Fact> {
        use StructuralFact::{BlockType, ClosePi, CtorOf, Inst, LInst, LocalsAfter, PiTail};
        let n = |key| self.n(key);
        let root = hash::to_u32s(&crate::digest_field(&self.row.fields, "root")?);
        let [ind, u, np, count, i, ty, levels, args, params, shifted, tail, instance, out] = [
            "c", "u", "np", "count", "i", "t", "us", "args", "params", "shifted", "tail",
            "instance", "out",
        ]
        .map(n);
        self.structural
            .premise(BlockType(root, [u, np, count, i, ind]))?;
        let source = if ctor {
            let ctor = n("k");
            self.structural.premise(CtorOf(ctor, ind, n("j")))?;
            ctor
        } else {
            ind
        };
        self.premise(0, Fact::ConstType(source, u, ty))?;
        require(
            self.stores.level_arrays.get(levels)?.len == u
                && self.stores.expression_arrays.get(args)?.len == np,
            "nested specialization has the wrong number of levels or arguments",
        )?;
        for fact in [
            LInst(ty, levels, shifted),
            PiTail(shifted, np, tail),
            Inst(tail, args, 0, instance),
            LocalsAfter(params, 0),
            ClosePi(instance, params, out),
        ] {
            self.structural.premise(fact)?;
        }
        Ok(Fact::NestedCopy([ind, source, levels, args, params, out]))
    }
}
