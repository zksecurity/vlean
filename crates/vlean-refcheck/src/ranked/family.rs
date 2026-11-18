use super::*;

impl Replay<'_, '_> {
    pub(super) fn family_type(&self) -> Result<(Id, Fact)> {
        let (id, block, last) = (self.n("c"), self.n("block"), self.n("last"));
        let ind = self.stores.slots.get(id)?;
        let info = self.stores.expression_arrays.get(block)?;
        let ArrayNode::Snoc { entry, .. } = info.node else {
            return Err(Error("expected singleton inductive block".into()));
        };
        let ExprNode::Const { slot, levels } = self.stores.expressions.get(entry)?.node else {
            return Err(Error("expected a slot in the inductive block".into()));
        };
        require(
            ind.kind == SlotKind::Inductive
                && ind.role == (SlotRole::Admitted { rank: last })
                && info.len == 1
                && slot == id
                && self.stores.level_arrays.get(levels)?.len == 0
                && self.facts.spans.contains(&(block, self.rank, last))
                && self.facts.completed.contains(&(block, self.rank, last)),
            "unsealed or inconsistent inductive type stage",
        )?;
        self.structural
            .premise(StructuralFact::Occurs(ind.ty, block, 0))?;
        self.formed_type(ind.ty)?;
        Ok((id, Fact::FamilyType(block, id, last)))
    }

    fn formed_type(&self, ty: Id) -> Result<()> {
        let (s, sort) = (self.n("S"), self.n("sort"));
        require(
            matches!(
                self.stores.expressions.get(sort)?.node,
                ExprNode::Sort { .. }
            ),
            "expected declaration sort",
        )?;
        self.premise(0, Fact::Check(ty, s))?;
        self.optional_red(1, s, sort)
    }

    pub(super) fn family_fields(&self) -> Result<Fact> {
        let (block, fields, indices, l) = (
            self.n("block"),
            self.n("fields"),
            self.n("result_indices"),
            self.n("l"),
        );
        let xs = self.stores.expression_arrays.get(fields)?;
        let erasable = if self.row.rule == "family-fields-nil" {
            require(xs.node == ArrayNode::Nil, "expected empty field telescope")?;
            1
        } else {
            let (p, x, ty, field_level) =
                (self.n("p"), self.n("x"), self.n("A"), self.n("field_level"));
            require(
                xs.node
                    == (ArrayNode::Snoc {
                        prefix: p,
                        entry: x,
                    })
                    && matches!(self.stores.expressions.get(x)?.node, ExprNode::Fvar { ty: carried, .. } if carried == ty),
                "constructor field domain mismatch",
            )?;
            self.expr("sort", ExprNode::Sort { level: field_level })?;
            let prefix = self.n("prefix_erasable");
            self.premise(0, Fact::FamilyFields(block, p, indices, l, prefix))?;
            self.premise(1, Fact::Check(ty, self.n("S")))?;
            self.optional_red(2, self.n("S"), self.n("sort"))?;
            if self.row.rule == "family-fields-prop" {
                self.structural.premise(StructuralFact::Zero(l))?;
            } else {
                self.premise(3, Fact::Leq(field_level, 0, l, 0))?;
            }
            let visible = self.n("visible");
            self.structural
                .premise(StructuralFact::Contains(indices, x, visible))?;
            let (zero, _) = self.stores.level_flags(field_level)?;
            let erasable = self.n("erasable");
            require(
                erasable == u64::from(prefix == 1 && (zero || visible == 1)),
                "incorrect constructor field erasure flag",
            )?;
            erasable
        };
        Ok(Fact::FamilyFields(block, fields, indices, l, erasable))
    }

    pub(super) fn family_admission(&self) -> Result<[Id; 3]> {
        use StructuralFact::*;
        let (id, ctor_id, rec_id) = (self.n("c"), self.n("k"), self.n("r"));
        let (ind, ctor, rec) = (
            self.stores.slots.get(id)?,
            self.stores.slots.get(ctor_id)?,
            self.stores.slots.get(rec_id)?,
        );
        let (block, first, last) = (self.n("block"), self.n("first"), self.rank);
        require(
            self.facts.spans.contains(&(block, first, last))
                && self
                    .facts
                    .judgments
                    .contains(&(Fact::FamilyType(block, id, last), first)),
            "missing staged inductive type",
        )?;
        let large = self.n("large");
        require(
            large <= 1
                && ind.kind == SlotKind::Inductive
                && ctor.kind == SlotKind::Constructor
                && rec.kind == SlotKind::Recursor
                && ctor.u == ind.u
                && rec.u == ind.u + large,
            "invalid family member kind or universes",
        )?;
        for member in [ind, ctor, rec] {
            require(
                member.role == (SlotRole::Admitted { rank: last })
                    && member.value.is_none()
                    && self.stores.expressions.get(member.ty)?.ax == member.ax
                    && self.stores.axioms.get(member.ax)?.digest
                        == hash::to_u32s(&hash::axiom_set(&[])?),
                "invalid family member rank, value or axiom set",
            )?;
        }
        require(
            hash::name_str(&canonical(ind.name)?, "rec")? == canonical(rec.name)?
                && ctor.name != ind.name
                && ctor.name != rec.name,
            "incorrect recursor name or duplicate family name",
        )?;
        self.formed_type(ctor.ty)?;
        let shifted = self.n("shifted");
        let need = |fact| self.structural.premise(fact);
        require(
            self.stores.level_arrays.get(shifted)?.len == ind.u,
            "incorrect shifted universe count",
        )?;
        need(LevelParams(shifted, large))?;
        need(LInst(ind.ty, shifted, self.n("t_shifted")))?;
        need(LInst(ctor.ty, shifted, self.n("k_shifted")))?;
        self.expr(
            "ind_const",
            ExprNode::Const {
                slot: id,
                levels: shifted,
            },
        )?;
        self.expr(
            "ctor_const",
            ExprNode::Const {
                slot: ctor_id,
                levels: shifted,
            },
        )?;
        let (params, indices, fields) = (self.n("params"), self.n("indices"), self.n("fields"));
        let (full_indices, full_fields) = (self.n("full_indices"), self.n("full_fields"));
        need(Concat(params, indices, full_indices))?;
        need(Concat(params, fields, full_fields))?;
        need(LocalsAfter(full_indices, 0))?;
        need(LocalsAfter(full_fields, 0))?;
        let l = self.n("l");
        self.expr("result_sort", ExprNode::Sort { level: l })?;
        need(ClosePi(
            self.n("result_sort"),
            full_indices,
            self.n("t_shifted"),
        ))?;
        need(ClosePi(self.n("result"), full_fields, self.n("k_shifted")))?;
        need(IndApp(
            self.n("result"),
            block,
            0,
            shifted,
            params,
            self.stores.expression_arrays.get(indices)?.len,
        ))?;
        let (zero, positive) = self.stores.level_flags(l)?;
        let erasable = self.n("erasable");
        self.premise(
            2,
            Fact::FamilyFields(block, fields, self.n("result_indices"), l, erasable),
        )?;
        require(
            large == u64::from(positive || erasable == 1),
            "incorrect elimination mode",
        )?;
        let nullary = self.stores.expression_arrays.get(fields)?.len == 0;
        require(
            self.n("has_k") == u64::from(zero && nullary),
            "incorrect K flag",
        )?;
        self.expr(
            "rec_const",
            ExprNode::Const {
                slot: rec_id,
                levels: self.n("rec_levels"),
            },
        )?;
        require(
            self.stores.level_arrays.get(self.n("rec_levels"))?.len == rec.u,
            "incorrect recursor universe count",
        )?;
        need(LevelParams(self.n("rec_levels"), 0))?;
        self.family_rec_shape(rec.ty)?;
        Ok([id, ctor_id, rec_id])
    }

    fn family_rec_shape(&self, rec_ty: Id) -> Result<()> {
        use StructuralFact::*;
        let need = |fact| self.structural.premise(fact);
        let n = |key| self.n(key);
        let (params, indices, fields) = (n("params"), n("indices"), n("fields"));
        let (motive, minor, major) = (n("motive"), n("minor"), n("major"));
        let depth = |id, expected| {
            let ExprNode::Fvar { level, ty } = self.stores.expressions.get(id)?.node else {
                return Err(Error("recursor binder is not a local".into()));
            };
            require(ty == expected, "recursor binder domain mismatch")?;
            Ok(level)
        };
        let md = depth(motive, n("motive_ty"))?;
        let kd = depth(minor, n("minor_ty"))?;
        let ad = depth(major, n("major_type"))?;
        require(
            self.stores.expression_arrays.get(params)?.fvb <= md
                && md < kd
                && kd < ad
                && self.stores.expression_arrays.get(n("full_indices"))?.fvb <= ad,
            "recursor binder levels are out of order",
        )?;
        need(LocalsAfter(indices, kd + 1))?;
        need(LocalsAfter(fields, kd + 1))?;
        need(Apps(n("ind_const"), n("full_indices"), n("major_type")))?;
        need(Concat(
            params,
            n("result_indices"),
            n("full_result_indices"),
        ))?;
        need(Apps(n("ind_const"), n("full_result_indices"), n("result")))?;
        need(Apps(n("ctor_const"), n("full_fields"), n("constructor")))?;

        let ExprNode::Sort { level } = self.stores.expressions.get(n("motive_sort"))?.node else {
            return Err(Error("motive does not return a sort".into()));
        };
        require(
            self.stores.levels.get(level)?.node
                == if n("large") == 1 {
                    LevelNode::Param { index: 0 }
                } else {
                    LevelNode::Zero
                },
            "wrong elimination universe",
        )?;
        self.expr(
            "motive_tail",
            ExprNode::Pi {
                domain: n("major_type"),
                body: n("motive_sort"),
            },
        )?;
        need(ClosePi(n("motive_tail"), indices, n("motive_ty")))?;
        need(Apps(motive, n("result_indices"), n("at_result")))?;
        self.expr(
            "minor_result",
            ExprNode::App {
                function: n("at_result"),
                argument: n("constructor"),
            },
        )?;
        need(Concat(fields, n("hyps"), n("minor_binders")))?;
        need(ClosePi(
            n("minor_result"),
            n("minor_binders"),
            n("minor_ty"),
        ))?;
        need(Apps(motive, indices, n("at_major")))?;
        self.expr(
            "conclusion",
            ExprNode::App {
                function: n("at_major"),
                argument: major,
            },
        )?;
        let array = |id| self.stores.expression_arrays.get(id);
        let one = array(n("major_array"))?;
        require(
            one.len == 1
                && matches!(one.node, ArrayNode::Snoc { entry, .. } if entry == major)
                && array(n("prefix_with_motive"))?.node
                    == (ArrayNode::Snoc {
                        prefix: params,
                        entry: motive,
                    })
                && array(n("prefix"))?.node
                    == (ArrayNode::Snoc {
                        prefix: n("prefix_with_motive"),
                        entry: minor,
                    }),
            "recursor binder array mismatch",
        )?;
        need(Concat(indices, n("major_array"), n("major_args")))?;
        need(ClosePi(n("conclusion"), n("major_args"), n("rec_body")))?;
        need(ClosePi(n("rec_body"), n("prefix"), rec_ty))?;
        need(Apps(n("rec_const"), n("prefix"), n("rec_applied")))?;
        let min = array(fields)?.fvb.max(kd + 1);
        let count = array(indices)?.len;
        need(LocalsAfter(n("hyps"), min))?;
        need(FamilyHyps(
            [
                n("block"),
                params,
                n("ind_const"),
                motive,
                n("rec_applied"),
                count,
                min,
            ],
            fields,
            n("hyps"),
            n("calls"),
        ))?;
        need(Concat(n("prefix"), fields, n("rhs_binders")))?;
        need(Apps(minor, fields, n("rhs_body")))?;
        need(Apps(n("rhs_body"), n("calls"), n("rhs_tail")))?;
        need(CloseLam(n("rhs_tail"), n("rhs_binders"), n("rhs")))
    }
}
