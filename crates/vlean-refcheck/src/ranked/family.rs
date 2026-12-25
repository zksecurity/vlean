use super::*;
mod fields;

pub(super) struct Constructor {
    pub slot: Id,
    erasable: bool,
    nullary: bool,
    rhs_axioms: Id,
}

impl Replay<'_, '_> {
    /// `nested-stage`: a slot staged by its admission has its type at a rank inside the span.
    pub(super) fn nested_stage(&self) -> Result<(Fact, [u64; 4])> {
        let [block, id, first, last] = ["block", "c", "first", "last"].map(|key| self.n(key));
        let slot = self.stores.slots.get(id)?;
        require(
            first < self.rank && self.rank < last && slot.role.admission_rank() == Some(last),
            "invalid staged inductive slot or rank",
        )?;
        Ok((
            Fact::ConstType(id, slot.u, slot.ty),
            [block, id, first, last],
        ))
    }

    pub(super) fn family_type(&self) -> Result<(Id, Fact)> {
        let (id, block, last) = (self.n("c"), self.n("block"), self.n("last"));
        let ind = self.stores.slots.get(id)?;
        self.family_entry("block", "entry", id)?;
        require(
            ind.kind == SlotKind::Inductive
                && ind.role.admission_rank() == Some(last)
                && self.facts.spans.contains(&(block, self.rank, last))
                && self
                    .facts
                    .completed
                    .get(&(block, last))
                    .is_some_and(|seal| number(&seal.fields, "first") == self.rank),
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
        let domains = self.n("domains");
        let ds = self.stores.expression_arrays.get(domains)?;
        let erasable = if self.row.rule == "family-fields-nil" {
            require(
                xs.node == ArrayNode::Nil && ds.node == ArrayNode::Nil,
                "expected empty field telescope",
            )?;
            1
        } else {
            let (p, x, ty, field_level) =
                (self.n("p"), self.n("x"), self.n("A"), self.n("field_level"));
            let previous_domains = self.n("previous_domains");
            require(
                xs.node
                    == (ArrayNode::Snoc {
                        prefix: p,
                        entry: x,
                    })
                    && ds.node
                        == (ArrayNode::Snoc {
                            prefix: previous_domains,
                            entry: ty,
                        })
                    && matches!(self.stores.expressions.get(x)?.node, ExprNode::Fvar { .. }),
                "constructor field domain mismatch",
            )?;
            self.expr("sort", ExprNode::Sort { level: field_level })?;
            let prefix = self.n("prefix_erasable");
            self.premise(
                0,
                Fact::FamilyFields(block, p, previous_domains, indices, l, prefix),
            )?;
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
        Ok(Fact::FamilyFields(
            block, fields, domains, indices, l, erasable,
        ))
    }

    pub(super) fn family_block(&self) -> Result<(Vec<Id>, Vec<Id>, bool)> {
        use StructuralFact::*;
        let n = |key| self.n(key);
        let (owner, first, last) = (n("block"), n("first"), self.rank);
        require(
            first <= n("ready") && n("ready") < last,
            "invalid recursor staging interval",
        )?;
        require(
            self.facts.spans.contains(&(owner, first, last)),
            "missing family admission interval",
        )?;
        let array = |id| self.stores.expression_arrays.get(id);
        let count = array(owner)?.len;
        require(
            count > 0 && array(n("rec_entries"))?.len == count && array(n("motives"))?.len == count,
            "invalid block member, recursor, or motive count",
        )?;
        let (params, motives, with_motives, minors) = (
            n("params"),
            n("motives"),
            n("prefix_with_motives"),
            n("minors"),
        );
        let need = |fact| self.structural.premise(fact);
        need(Concat(params, motives, with_motives))?;
        need(LocalsAfter(motives, array(params)?.fvb))?;
        need(Concat(with_motives, minors, n("prefix")))?;
        need(LocalsAfter(minors, array(with_motives)?.fvb))?;
        let mut seen = FxHashSet::default();
        let mut own_types = FxHashSet::default();
        let mut roots = Vec::new();
        let mut generated = Vec::new();
        let mut total = 0;
        let mut erasable = true;
        let mut visibility = None;
        for i in 0..count {
            let member = self
                .facts
                .family_members
                .get(&(owner, last, i))
                .ok_or_else(|| Error("missing inductive member proof".into()))?;
            let field = |key| number(&member.fields, key);
            require(
                field("offset") == total,
                "minor order differs from constructor order",
            )?;
            let private = self.stores.slots.get(field("c"))?.role.is_private();
            require(
                visibility.get_or_insert(private) == &private,
                "inductive family mixes private and public members",
            )?;
            own_types.insert(field("c"));
            roots.push(self.stores.slots.get(field("c"))?.ty);
            generated.push(
                self.stores
                    .expressions
                    .get(self.stores.slots.get(field("r"))?.ty)?
                    .ax,
            );
            for slot in [field("c"), field("r")] {
                require(
                    seen.insert(self.stores.slots.get(slot)?.name),
                    "duplicate name in inductive block",
                )?;
            }
            let nctors = array(field("ctors"))?.len;
            for j in 0..nctors {
                let ctor = self
                    .facts
                    .family_ctors
                    .get(&(owner, last, i, j))
                    .ok_or_else(|| Error("missing inductive constructor proof".into()))?;
                require(
                    seen.insert(self.stores.slots.get(ctor.slot)?.name),
                    "duplicate name in inductive block",
                )?;
                roots.push(self.stores.slots.get(ctor.slot)?.ty);
                generated.push(ctor.rhs_axioms);
                erasable &= ctor.erasable;
            }
            total += nctors;
            require(
                total <= array(minors)?.len,
                "constructor count exceeds the complete minor list",
            )?;
        }
        require(
            total == array(minors)?.len,
            "minor and constructor counts differ",
        )?;
        let (_, positive) = self.stores.level_flags(n("l"))?;
        let large = positive || (count == 1 && (total == 0 || (total == 1 && erasable)));
        require(n("large") == u64::from(large), "incorrect elimination mode")?;

        let external = self.block_external_axioms(roots, &own_types)?;
        Ok((external, generated, visibility.expect("nonempty family")))
    }

    pub(in crate::ranked) fn block_external_axioms(
        &self,
        mut roots: Vec<Id>,
        own_types: &FxHashSet<Id>,
    ) -> Result<Vec<Id>> {
        let mut visited = FxHashSet::default();
        let mut external = FxHashSet::default();
        while let Some(e) = roots.pop() {
            if !visited.insert(e) {
                continue;
            }
            match self.stores.expressions.get(e)?.node {
                ExprNode::Const { slot, .. } if !own_types.contains(&slot) => {
                    external.insert(self.stores.slots.get(slot)?.ax);
                }
                ExprNode::App { function, argument } => roots.extend([function, argument]),
                ExprNode::Pi { domain, body } | ExprNode::Lam { domain, body } => {
                    roots.extend([domain, body])
                }
                ExprNode::Let { ty, value, body } => roots.extend([ty, value, body]),
                ExprNode::Proj { target, .. } => roots.push(target),
                _ => (),
            }
        }
        Ok(external.into_iter().collect())
    }

    fn family_entry(&self, array: &str, field: &str, slot: Id) -> Result<()> {
        let entry = self.n(field);
        self.structural
            .premise(StructuralFact::Get(self.n(array), self.n("i"), entry))?;
        let ExprNode::Const {
            slot: actual,
            levels,
        } = self.stores.expressions.get(entry)?.node
        else {
            return Err(Error("expected a slot in the inductive block".into()));
        };
        require(
            actual == slot && self.stores.level_arrays.get(levels)?.len == 0,
            "incorrect inductive block member",
        )
    }

    pub(super) fn family_admission(&self) -> Result<[Id; 2]> {
        use StructuralFact::*;
        let n = |key| self.n(key);
        let (id, rec_id) = (n("c"), n("r"));
        let (ind, rec) = (self.stores.slots.get(id)?, self.stores.slots.get(rec_id)?);
        require(
            ind.role.is_private() == rec.role.is_private(),
            "recursor and inductive type have different visibility",
        )?;
        let (block, first, last) = (n("block"), n("first"), self.rank);
        let group = self.facts.family_seal(block, last)?;
        for key in [
            "rec_entries",
            "params",
            "shifted",
            "prefix",
            "motives",
            "minors",
            "l",
            "large",
            "first",
            "ready",
            "ax",
        ] {
            require(
                n(key) == number(&group.fields, key),
                "invalid inductive block context",
            )?;
        }
        require(
            self.facts
                .judgments
                .contains(&(Fact::FamilyType(block, id, last), first)),
            "missing staged inductive type",
        )?;
        crate::dependencies::implicit(Fact::FamilyType(block, id, last), first);
        self.family_entry("block", "ind_entry", id)?;
        self.family_entry("rec_entries", "rec_entry", rec_id)?;
        self.structural
            .premise(Get(n("motives"), n("i"), n("motive")))?;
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
        let result_level = n("result_level");
        self.expr(
            "result_sort",
            ExprNode::Sort {
                level: result_level,
            },
        )?;
        self.equivalent(result_level, l, n("n"))?;
        let shared = n("shared_params");
        let shared_matches = if n("i") == 0 {
            self.stores.expression_arrays.get(shared)?.node == ArrayNode::Nil
        } else {
            shared == params
        };
        require(shared_matches, "wrong shared parameters for member type")?;
        self.premise(
            0,
            Fact::OpenTele(
                n("t_shifted"),
                block,
                shared,
                0,
                self.stores.expression_arrays.get(params)?.len + 1,
                full_indices,
                n("domains"),
                n("terminal"),
            ),
        )?;
        self.optional_red(1, n("terminal"), n("result_sort"))?;
        self.before_recursor_checks(0..2)?;

        let arrays = &self.stores.expression_arrays;
        let count = arrays.get(n("ctors"))?.len;
        require(
            arrays.get(n("rhses"))?.len == count,
            "constructor and rule arrays have different lengths",
        )?;
        let (zero, _) = self.stores.level_flags(l)?;
        let k = zero
            && arrays.get(block)?.len == 1
            && count == 1
            && self
                .facts
                .family_ctors
                .get(&(block, last, n("i"), 0))
                .is_some_and(|c| c.nullary);
        require(n("has_k") == u64::from(k), "incorrect K flag")?;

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
        self.check_recursor_type(rec.ty, 2)?;
        Ok([id, rec_id])
    }

    fn family_member(&self, member: &vlean_cert::Slot) -> Result<()> {
        let expected = self.stores.axioms.get(self.n("ax"))?;
        require(
            member.role.admission_rank() == Some(self.rank)
                && member.value.is_none()
                && self.stores.axioms.get(member.ax)?.digest == expected.digest,
            "invalid family member rank, value or axiom set",
        )
    }

    fn family_rec_shape(&self, rec_ty: Id) -> Result<()> {
        use StructuralFact::*;
        let need = |fact| self.structural.premise(fact);
        let n = |key| self.n(key);
        let (params, indices) = (n("params"), n("indices"));
        let (motive, major, prefix) = (n("motive"), n("major"), n("prefix"));
        let md = self.local_depth(motive, n("motive_ty"))?;
        let ad = self.local_depth(major, n("major_type"))?;
        let array = |id| self.stores.expression_arrays.get(id);
        let bound = array(prefix)?.fvb;
        require(
            array(params)?.fvb <= md && bound <= ad && array(n("full_indices"))?.fvb <= ad,
            "recursor binder levels are out of order",
        )?;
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
            one.len == 1 && matches!(one.node, ArrayNode::Snoc { entry, .. } if entry == major),
            "recursor major array mismatch",
        )?;
        need(Concat(indices, n("major_array"), n("major_args")))?;
        need(ClosePi(n("conclusion"), n("major_args"), n("rec_body")))?;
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

    pub(super) fn family_constructor(&self) -> Result<(Id, u64, u64, Constructor)> {
        use StructuralFact::*;
        let n = |key| self.n(key);
        let need = |fact| self.structural.premise(fact);
        let (block, i, j) = (n("block"), n("i"), n("j"));
        self.facts.family_seal(block, self.rank)?;
        let header = self
            .facts
            .family_members
            .get(&(block, self.rank, i))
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
            "rec_const",
            "prefix",
            "shifted",
            "l",
            "rec_entries",
            "motives",
            "offset",
            "large",
            "ax",
            "ready",
        ] {
            require(
                n(key) == number(&header.fields, key),
                "mismatched inductive constructor context",
            )?;
        }
        let array = |id| self.stores.expression_arrays.get(id);
        let nidx = array(number(&header.fields, "indices"))?.len;
        require(n("nidx") == nidx, "incorrect index count for constructor")?;
        for (xs, entry) in [("ctors", "ctor_entry"), ("rhses", "rhs")] {
            need(Get(n(xs), j, n(entry)))?;
        }
        need(Get(n("minors"), n("offset") + j, n("minor")))?;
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
            ind.role.is_private() == ctor.role.is_private(),
            "constructor and inductive type have different visibility",
        )?;
        if !ind.role.is_private() {
            self.stores.public_expression(n("rhs"))?;
        }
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
        let (params_ty, domain_ty, full_ty) = (n("param_domains"), n("domains"), n("full_domains"));
        require(
            array(params_ty)?.len == array(params)?.len,
            "wrong constructor parameter domain count",
        )?;
        need(Concat(params_ty, domain_ty, full_ty))?;
        self.premise(
            3,
            Fact::OpenTele(
                n("k_shifted"),
                block,
                params,
                1,
                0,
                full_fields,
                full_ty,
                n("result"),
            ),
        )?;
        need(IndApp(n("result"), block, i, shifted, params, nidx))?;
        let erasable = n("erasable");
        self.premise(
            2,
            Fact::FamilyFields(
                block,
                fields,
                domain_ty,
                n("result_indices"),
                n("l"),
                erasable,
            ),
        )?;
        self.family_minor()?;
        self.before_recursor_checks(0..5)?;
        self.facts.recursor_check(
            Fact::RecursorRuleCheck([
                n("rec_const"),
                n("prefix"),
                n("result_indices"),
                n("constructor"),
                n("rhs_binders"),
                n("rhs"),
            ]),
            self.rank,
        )?;
        Ok((
            block,
            i,
            j,
            Constructor {
                slot,
                erasable: erasable == 1,
                nullary: array(fields)?.len == 0,
                rhs_axioms: self.stores.expressions.get(n("rhs"))?.ax,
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
        self.structural
            .locals_absent(self.stores, n("recursive_fields"), n("result_indices"))?;
        self.premise(
            4,
            Fact::FamilyHyps(
                [
                    n("block"),
                    n("rec_entries"),
                    params,
                    n("shifted"),
                    prefix,
                    n("motives"),
                    min,
                ],
                fields,
                n("domains"),
                n("hyps"),
                n("calls"),
                n("recursive_fields"),
                n("is_rec"),
            ),
        )?;
        need(Concat(prefix, fields, n("rhs_binders")))?;
        need(Apps(minor, fields, n("rhs_body")))?;
        need(Apps(n("rhs_body"), n("calls"), n("rhs_tail")))?;
        need(CloseLam(n("rhs_tail"), n("rhs_binders"), n("rhs")))
    }
}
