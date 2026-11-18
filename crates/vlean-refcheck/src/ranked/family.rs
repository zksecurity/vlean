use super::*;

pub(super) struct Constructor {
    pub slot: Id,
    erasable: bool,
    nullary: bool,
}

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
                && self
                    .facts
                    .completed
                    .get(&(block, last))
                    .is_some_and(|row| number(&row.fields, "first") == self.rank),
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

    pub(super) fn family_admission(&self) -> Result<[Id; 2]> {
        use StructuralFact::*;
        let n = |key| self.n(key);
        let (id, rec_id) = (n("c"), n("r"));
        let (ind, rec) = (self.stores.slots.get(id)?, self.stores.slots.get(rec_id)?);
        let (block, first, last) = (n("block"), n("first"), self.rank);
        require(
            self.facts.spans.contains(&(block, first, last))
                && self
                    .facts
                    .judgments
                    .contains(&(Fact::FamilyType(block, id, last), first)),
            "missing staged inductive type",
        )?;
        let large = n("large");
        require(
            large <= 1
                && ind.kind == SlotKind::Inductive
                && rec.kind == SlotKind::Recursor
                && rec.u == ind.u + large,
            "invalid family member kind or universes",
        )?;
        self.family_member(ind)?;
        self.family_member(rec)?;
        require(
            hash::name_str(&canonical(ind.name)?, "rec")? == canonical(rec.name)?,
            "incorrect recursor name",
        )?;

        let shifted = n("shifted");
        let need = |fact| self.structural.premise(fact);
        require(
            self.stores.level_arrays.get(shifted)?.len == ind.u,
            "incorrect shifted universe count",
        )?;
        need(LevelParams(shifted, large))?;
        need(LInst(ind.ty, shifted, n("t_shifted")))?;
        self.expr(
            "ind_const",
            ExprNode::Const {
                slot: id,
                levels: shifted,
            },
        )?;
        let (params, indices, full_indices) = (n("params"), n("indices"), n("full_indices"));
        need(Concat(params, indices, full_indices))?;
        need(LocalsAfter(full_indices, 0))?;
        let l = n("l");
        self.expr("result_sort", ExprNode::Sort { level: l })?;
        need(ClosePi(n("result_sort"), full_indices, n("t_shifted")))?;

        let arrays = &self.stores.expression_arrays;
        let count = arrays.get(n("ctors"))?.len;
        require(
            arrays.get(n("minors"))?.len == count && arrays.get(n("rhses"))?.len == count,
            "inductive family arrays have different lengths",
        )?;
        let mut seen = FxHashSet::default();
        let mut erasable = true;
        let mut nullary = true;
        for j in 0..count {
            let member = self
                .facts
                .family_ctors
                .get(&(block, last, j))
                .ok_or_else(|| Error("missing inductive constructor proof".into()))?;
            let slot = self.stores.slots.get(member.slot)?;
            require(seen.insert(slot.name), "duplicate constructor name")?;
            erasable &= member.erasable;
            nullary &= member.nullary;
        }
        let (zero, positive) = self.stores.level_flags(l)?;
        require(
            large == u64::from(positive || count == 0 || (count == 1 && erasable)),
            "incorrect elimination mode",
        )?;
        require(
            n("has_k") == u64::from(zero && count == 1 && nullary),
            "incorrect K flag",
        )?;

        self.expr(
            "rec_const",
            ExprNode::Const {
                slot: rec_id,
                levels: n("rec_levels"),
            },
        )?;
        require(
            self.stores.level_arrays.get(n("rec_levels"))?.len == rec.u,
            "incorrect recursor universe count",
        )?;
        need(LevelParams(n("rec_levels"), 0))?;
        self.family_rec_shape(rec.ty)?;
        Ok([id, rec_id])
    }

    fn family_member(&self, member: &vlean_cert::Slot) -> Result<()> {
        require(
            member.role == (SlotRole::Admitted { rank: self.rank })
                && member.value.is_none()
                && self.stores.expressions.get(member.ty)?.ax == member.ax
                && self.stores.axioms.get(member.ax)?.digest
                    == hash::to_u32s(&hash::axiom_set(&[])?),
            "invalid family member rank, value or axiom set",
        )
    }

    fn family_rec_shape(&self, rec_ty: Id) -> Result<()> {
        use StructuralFact::*;
        let need = |fact| self.structural.premise(fact);
        let n = |key| self.n(key);
        let (params, indices, minors) = (n("params"), n("indices"), n("minors"));
        let (motive, major, prefix) = (n("motive"), n("major"), n("prefix"));
        let md = self.local_depth(motive, n("motive_ty"))?;
        let ad = self.local_depth(major, n("major_type"))?;
        let array = |id| self.stores.expression_arrays.get(id);
        let bound = array(prefix)?.fvb;
        require(
            array(params)?.fvb <= md && bound <= ad && array(n("full_indices"))?.fvb <= ad,
            "recursor binder levels are out of order",
        )?;
        need(LocalsAfter(minors, md + 1))?;
        need(LocalsAfter(indices, bound))?;
        need(Apps(n("ind_const"), n("full_indices"), n("major_type")))?;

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

        need(Apps(motive, indices, n("at_major")))?;
        self.expr(
            "conclusion",
            ExprNode::App {
                function: n("at_major"),
                argument: major,
            },
        )?;
        let one = array(n("major_array"))?;
        require(
            one.len == 1
                && matches!(one.node, ArrayNode::Snoc { entry, .. } if entry == major)
                && array(n("prefix_with_motive"))?.node
                    == (ArrayNode::Snoc {
                        prefix: params,
                        entry: motive,
                    }),
            "recursor binder array mismatch",
        )?;
        need(Concat(indices, n("major_array"), n("major_args")))?;
        need(ClosePi(n("conclusion"), n("major_args"), n("rec_body")))?;
        need(Concat(n("prefix_with_motive"), minors, prefix))?;
        need(ClosePi(n("rec_body"), prefix, rec_ty))?;
        need(Apps(n("rec_const"), prefix, n("rec_applied")))
    }

    fn local_depth(&self, id: Id, expected: Id) -> Result<u64> {
        let ExprNode::Fvar { level, ty } = self.stores.expressions.get(id)?.node else {
            return Err(Error("recursor binder is not a local".into()));
        };
        require(ty == expected, "recursor binder domain mismatch")?;
        Ok(level)
    }

    pub(super) fn family_constructor(&self) -> Result<(Id, u64, Constructor)> {
        use StructuralFact::*;
        let n = |key| self.n(key);
        let need = |fact| self.structural.premise(fact);
        let (block, j) = (n("block"), n("j"));
        let header = self
            .facts
            .completed
            .get(&(block, self.rank))
            .ok_or_else(|| Error("missing constructor's inductive context".into()))?;
        for key in [
            "c",
            "r",
            "ctors",
            "minors",
            "rhses",
            "params",
            "ind_const",
            "motive",
            "rec_applied",
            "prefix",
            "shifted",
            "l",
        ] {
            require(
                n(key) == number(&header.fields, key),
                "mismatched inductive constructor context",
            )?;
        }
        let array = |id| self.stores.expression_arrays.get(id);
        let nidx = array(number(&header.fields, "indices"))?.len;
        require(n("nidx") == nidx, "incorrect index count for constructor")?;
        for (xs, entry) in [
            ("ctors", "ctor_entry"),
            ("minors", "minor"),
            ("rhses", "rhs"),
        ] {
            need(Get(n(xs), j, n(entry)))?;
        }
        let slot = n("k");
        let ExprNode::Const {
            slot: entry,
            levels,
        } = self.stores.expressions.get(n("ctor_entry"))?.node
        else {
            return Err(Error("constructor entry is not a constant".into()));
        };
        require(
            entry == slot && self.stores.level_arrays.get(levels)?.len == 0,
            "incorrect constructor entry",
        )?;
        let (ind, ctor, rec) = (
            self.stores.slots.get(n("c"))?,
            self.stores.slots.get(slot)?,
            self.stores.slots.get(n("r"))?,
        );
        require(
            ctor.kind == SlotKind::Constructor
                && ctor.u == ind.u
                && ctor.name != ind.name
                && ctor.name != rec.name,
            "invalid constructor kind, universes or name",
        )?;
        self.family_member(ctor)?;
        self.formed_type(ctor.ty)?;

        let shifted = n("shifted");
        need(LInst(ctor.ty, shifted, n("k_shifted")))?;
        self.expr(
            "ctor_const",
            ExprNode::Const {
                slot,
                levels: shifted,
            },
        )?;
        let (params, fields, full_fields) = (n("params"), n("fields"), n("full_fields"));
        need(Concat(params, fields, full_fields))?;
        need(LocalsAfter(full_fields, 0))?;
        need(ClosePi(n("result"), full_fields, n("k_shifted")))?;
        need(IndApp(n("result"), block, 0, shifted, params, nidx))?;
        let erasable = n("erasable");
        self.premise(
            2,
            Fact::FamilyFields(block, fields, n("result_indices"), n("l"), erasable),
        )?;
        self.family_minor()?;
        Ok((
            block,
            j,
            Constructor {
                slot,
                erasable: erasable == 1,
                nullary: array(fields)?.len == 0,
            },
        ))
    }

    fn family_minor(&self) -> Result<()> {
        use StructuralFact::*;
        let n = |key| self.n(key);
        let need = |fact| self.structural.premise(fact);
        let array = |id| self.stores.expression_arrays.get(id);
        let (params, fields, indices) = (n("params"), n("fields"), n("result_indices"));
        let (motive, minor, prefix) = (n("motive"), n("minor"), n("prefix"));
        self.local_depth(minor, n("minor_ty"))?;
        let bound = array(prefix)?.fvb;
        need(LocalsAfter(fields, bound))?;

        need(Concat(params, indices, n("full_result_indices")))?;
        need(Apps(n("ind_const"), n("full_result_indices"), n("result")))?;
        need(Apps(n("ctor_const"), n("full_fields"), n("constructor")))?;
        need(Apps(motive, indices, n("at_result")))?;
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

        let min = array(fields)?.fvb.max(bound);
        need(LocalsAfter(n("hyps"), min))?;
        need(FamilyHyps(
            [
                n("block"),
                params,
                n("ind_const"),
                motive,
                n("rec_applied"),
                n("nidx"),
                min,
            ],
            fields,
            n("hyps"),
            n("calls"),
        ))?;
        need(Concat(prefix, fields, n("rhs_binders")))?;
        need(Apps(minor, fields, n("rhs_body")))?;
        need(Apps(n("rhs_body"), n("calls"), n("rhs_tail")))?;
        need(CloseLam(n("rhs_tail"), n("rhs_binders"), n("rhs")))
    }
}
