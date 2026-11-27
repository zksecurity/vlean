use super::*;
use crate::certificate::BlockOpening;
use vlean_hash as hash;

impl Nested<'_, '_> {
    pub(super) fn scan(&mut self) -> R<u64> {
        let mut scan = self.emit("nested-scan-nil", &[], &[], &[], 0)?;
        let mut offset = 0;
        for (i, ty) in self.copy.types.iter().enumerate() {
            let ConstKind::Induct {
                ctors,
                num_indices,
                is_rec,
                ..
            } = &ty.kind
            else {
                unreachable!()
            };
            let original = i < self.originals.len();
            let raw: Vec<_> = ctors
                .iter()
                .map(|&n| {
                    let position = self.copy.ctors.iter().position(|c| c.name == n).unwrap();
                    self.copy.raw_ctors[position]
                })
                .collect();
            let raw_id = self.r.expression_array(&raw);
            let (recipe, sources, source_rank) = if original {
                (ty.ty, 0, 0)
            } else {
                let position = i - self.originals.len();
                let (raw, sources, rank) = self.copied_lists[position].ok_or_else(|| {
                    KernelError::operational("auxiliary was not discovered".into())
                })?;
                if raw != raw_id {
                    return Recording::unsupported(
                        "copied constructor types changed before expansion",
                    );
                }
                (self.templates[position], sources, rank)
            };
            let before = self.cursor;
            let public_offset = offset.min(self.public_ctors.len());
            let mut fields = vec![
                ("i", i as u64),
                ("parent", ty.name as u64),
                ("entry", self.shadows[i] as u64),
                ("raw", raw_id),
                ("start", before as u64),
                ("original", u64::from(original)),
                ("offset", public_offset as u64),
                ("shadow_offset", offset as u64),
                ("recipe", recipe as u64),
                ("local_sources", sources),
                ("ctor_sources", sources),
                ("count", ctors.len() as u64),
                ("ni", u64::from(*num_indices)),
                ("is_rec", u64::from(*is_rec)),
            ];
            let mut visit = self.emit("nested-visit-nil", &fields, &[], &[], 0)?;
            for (j, (&name, &raw)) in ctors.iter().zip(&raw).enumerate() {
                let ctor = self.tc.env.get(name).unwrap().clone();
                let (body, params) = self.raw_open(raw, true)?;
                if original {
                    self.r.uniform_occurrences(
                        &self.tc,
                        body,
                        &self.originals,
                        &self.outer_levels,
                        &params,
                    )?;
                }
                let start = self.cursor;
                let (out, proof) = self.expand(body, &params)?;
                let new_ty = self.r.close_telescope(&mut self.tc, out, &params, true)?;
                if new_ty != ctor.ty {
                    return Recording::unsupported(
                        "ordered expansion differs from the native constructor",
                    );
                }
                self.r.get_expr(&self.tc, raw_id, j, raw)?;
                let private_entry = self.shadow_ctors[offset + j];
                self.r.get_expr(
                    &self.tc,
                    self.value("shadow_ctors"),
                    offset + j,
                    private_entry,
                )?;
                let entry = if original {
                    self.public_ctors[offset + j]
                } else {
                    private_entry
                };
                let source_entry = if original {
                    entry
                } else {
                    self.source_ctors[offset - self.public_ctors.len() + j]
                };
                if original {
                    self.r
                        .get_expr(&self.tc, self.value("public_ctors"), offset + j, entry)?;
                } else {
                    let pos = offset - self.public_ctors.len() + j;
                    self.r
                        .get_expr(&self.tc, self.value("source_ctors"), pos, source_entry)?;
                    self.r.get_expr(&self.tc, sources, j, source_entry)?;
                    self.r
                        .get_expr(&self.tc, self.value("ctor_recipes"), pos, recipe)?;
                }
                let params = self.r.expression_array(&params);
                let mut step = fields.clone();
                step.extend([
                    ("j", j as u64),
                    ("before", start as u64),
                    ("after", self.cursor as u64),
                    ("ty", raw as u64),
                    ("new_ty", new_ty as u64),
                    ("body", body as u64),
                    ("out", out as u64),
                    ("params", params),
                    ("k", name as u64),
                    ("u", ctor.lparams.len() as u64),
                    ("entry", entry as u64),
                    ("original_ctor", self.slot_name(entry) as u64),
                    ("private_entry", private_entry as u64),
                    ("source_entry", source_entry as u64),
                ]);
                visit = self.emit(
                    "nested-visit-step",
                    &step,
                    &[],
                    &[(0, visit), (1, proof), (2, self.private_rank)],
                    0,
                )?;
            }
            self.r
                .get_expr(&self.tc, self.value("shadows"), i, self.shadows[i])?;
            let mut premises = vec![(0, scan), (1, self.private_rank), (2, visit)];
            if original {
                let entry = self.originals[i];
                self.r.get_expr(&self.tc, self.value("block"), i, entry)?;
                fields.extend([
                    ("c", self.slot_name(entry) as u64),
                    ("original_entry", entry as u64),
                ]);
            } else {
                self.r.get_expr(
                    &self.tc,
                    self.value("templates"),
                    i - self.originals.len(),
                    recipe,
                )?;
                premises.push((3, source_rank));
            }
            self.visits.push((scan, before, public_offset, offset));
            fields.extend([("before", before as u64), ("after", self.cursor as u64)]);
            scan = self.emit(
                if original {
                    "nested-scan-original"
                } else {
                    "nested-scan-aux"
                },
                &fields,
                &[],
                &premises,
                0,
            )?;
            offset += ctors.len();
        }
        self.visits
            .push((scan, self.cursor, self.public_ctors.len(), offset));
        self.emit("nested-scan-finish", &[], &[], &[(0, scan)], 0)
    }

    fn expand(&mut self, e: E, params: &[E]) -> R<(E, u64)> {
        let before = self.cursor;
        let array = self.r.expression_array(params);
        let mut fields = vec![
            ("e", e as u64),
            ("params", array),
            ("before", before as u64),
        ];
        let mut premises = Vec::new();
        let node = self.tc.env.store.node(e);
        let mut digests = Vec::new();
        let (form, out) = match node {
            ExprNode::Const(name, us) => {
                fields.push(("c", name as u64));
                let hit = self.r.record_member(&self.tc, name, self.value("block"))?;
                if hit == 0 {
                    ("const", e)
                } else {
                    let i = self
                        .originals
                        .iter()
                        .position(|&entry| self.slot_name(entry) == name)
                        .unwrap();
                    self.r
                        .get_expr(&self.tc, self.value("block"), i, self.originals[i])?;
                    self.r
                        .get_expr(&self.tc, self.value("shadows"), i, self.shadows[i])?;
                    let target = self.slot_name(self.shadows[i]);
                    fields.extend([
                        ("i", i as u64),
                        ("entry", self.originals[i] as u64),
                        ("replacement", self.shadows[i] as u64),
                        ("target", target as u64),
                    ]);
                    ("shadow", self.tc.env.store.mk(ExprNode::Const(target, us)))
                }
            }
            ExprNode::App(..)
            | ExprNode::Pi(..)
            | ExprNode::Lam(..)
            | ExprNode::Let(..)
            | ExprNode::Proj(..) => {
                if matches!(node, ExprNode::App(..)) {
                    match self.site(e, params, &mut fields, &mut digests)? {
                        Site::Replace(form, out, ps) => {
                            fields.extend([("after", self.cursor as u64), ("out", out as u64)]);
                            let q = self.emit(form, &fields, &digests, &ps, 0)?;
                            return Ok((out, q));
                        }
                        Site::Miss(rank) => premises.push((0, rank)),
                    }
                }
                let (form, children) = match node {
                    ExprNode::App(a, b) => ("app", vec![a, b]),
                    ExprNode::Pi(a, b) => ("pi", vec![a, b]),
                    ExprNode::Lam(a, b) => ("lam", vec![a, b]),
                    ExprNode::Let(a, v, b) => ("let", vec![a, v, b]),
                    ExprNode::Proj(c, i, x) => {
                        fields.extend([("owner", c as u64), ("i", i as u64)]);
                        ("proj", vec![x])
                    }
                    _ => unreachable!(),
                };
                let mut rewritten = Vec::new();
                for (i, &child) in children.iter().enumerate() {
                    let (out, proof) = self.expand(child, params)?;
                    premises.push((premises.len(), proof));
                    let [x, y, point] = [
                        ["x", "x_new", "middle"],
                        ["y", "y_new", "next"],
                        ["z", "z_new", ""],
                    ][i];
                    fields.extend([(x, child as u64), (y, out as u64)]);
                    if i + 1 < children.len() {
                        fields.push((point, self.cursor as u64));
                    }
                    rewritten.push(out);
                }
                let n = &rewritten;
                let term = match node {
                    ExprNode::App(..) => ExprNode::App(n[0], n[1]),
                    ExprNode::Pi(..) => ExprNode::Pi(n[0], n[1]),
                    ExprNode::Lam(..) => ExprNode::Lam(n[0], n[1]),
                    ExprNode::Let(..) => ExprNode::Let(n[0], n[1], n[2]),
                    ExprNode::Proj(c, i, _) => ExprNode::Proj(c, i, n[0]),
                    _ => unreachable!(),
                };
                (form, self.tc.env.store.mk(term))
            }
            _ => ("leaf", e),
        };
        fields.extend([("after", self.cursor as u64), ("out", out as u64)]);
        let rank = self.emit(&format!("nested-expand-{form}"), &fields, &[], &premises, 0)?;
        Ok((out, rank))
    }

    fn site(
        &mut self,
        e: E,
        params: &[E],
        fields: &mut Fields,
        digests: &mut Vec<(&'static str, vlean_cert::Digest)>,
    ) -> R<Site> {
        let (head, all) = self.r.record_spine(&self.tc, e)?;
        let basic = [("e", e as u64), ("head", head as u64), ("args", all)];
        let ExprNode::Const(name, lvls) = self.tc.env.store.node(head) else {
            return self
                .emit("nested-miss-head", &basic, &[], &[], 0)
                .map(Site::Miss);
        };
        let mut args = basic.to_vec();
        args.extend([("c", name as u64), ("all", all)]);
        let member = self.r.record_member(&self.tc, name, self.value("block"))?;
        let source = self.tc.env.get(name).cloned();
        let Some(
            source @ ConstInfo {
                kind: ConstKind::Induct { .. },
                ..
            },
        ) = source.filter(|_| member == 0)
        else {
            return self
                .emit("nested-miss-constant", &args, &[], &[], 0)
                .map(Site::Miss);
        };
        let ConstKind::Induct {
            num_params,
            num_indices,
            ref ctors,
            is_rec,
            ref all,
            ..
        } = source.kind
        else {
            unreachable!()
        };
        args.extend([
            ("np", u64::from(num_params)),
            ("ni", u64::from(num_indices)),
            ("nctors", ctors.len() as u64),
            ("is_rec", u64::from(is_rec)),
        ]);
        let source_rank = self.r.constant_fact_rank(&source)?;
        let operands = self.tc.env.store.app_args(e);
        let Some((arguments, indices)) = operands.split_at_checked(num_params as usize) else {
            return self
                .emit("nested-site-short", &args, &[], &[(0, source_rank)], 0)
                .map(Site::Miss);
        };
        self.r.concat_with(Some(&self.tc), arguments, indices)?;
        let arguments_id = self.r.expression_array(arguments);
        let indices_id = self.r.expression_array(indices);
        args.extend([("params", arguments_id), ("indices", indices_id)]);
        if !self.r.array_occurs(&self.tc, arguments, &self.originals)? {
            return self
                .emit("nested-site-clear", &args, &[], &[(0, source_rank)], 0)
                .map(Site::Miss);
        }
        let site = self.emit("nested-site-replace", &args, &[], &[(0, source_rank)], 0)?;
        let app = self.r.apps(&mut self.tc, head, arguments)?;
        let probe = self.r.close_telescope(&mut self.tc, app, params, false)?;
        let abstracted = self.r.binder_tail(&self.tc, probe, params.len(), false)?;
        let digest =
            self.boundary
                .digest_expression(self.tc.env, abstracted, &self.outer_scope, &[])?;
        let mut i = None;
        for pos in 0..self.templates.len() {
            let body = self
                .r
                .binder_tail(&self.tc, self.templates[pos], params.len(), false)?;
            if self
                .boundary
                .digest_expression(self.tc.env, body, &self.outer_scope, &[])?
                == digest
            {
                i = Some((pos, body));
                break;
            }
        }
        let (i, matched) = i.ok_or_else(|| {
            KernelError::operational("nested site has no compiled auxiliary".into())
        })?;
        let recipe = self.templates[i];
        self.r
            .get_expr(&self.tc, self.value("templates"), i, recipe)?;
        let position = all.iter().position(|&c| c == name).unwrap();
        let levels = self.tc.env.store.llist(lvls).to_vec();
        let us = self.r.level_array(&levels);
        let mut ps = vec![(0, site)];
        let form = if i < self.cursor {
            "nested-expand-reuse"
        } else {
            if i != self.cursor + position {
                return Recording::unsupported(
                    "nested discovery order differs from the native translation",
                );
            }
            let opening = self.boundary.block_opening(name)?;
            let rank = self.group(all, &levels, arguments, params, &opening)?;
            self.absence(digest)?;
            fields.extend([
                ("position", position as u64),
                ("count", opening.count),
                ("u", opening.universes),
                ("np", opening.params),
            ]);
            digests.push(("root", opening.address));
            ps.push((1, rank));
            self.cursor += all.len();
            "nested-expand-new"
        };
        let target_pos = self.originals.len() + i;
        let entry = self.shadows[target_pos];
        self.r
            .get_expr(&self.tc, self.value("shadows"), target_pos, entry)?;
        let target = self.slot_name(entry);
        let target_head = self.tc.env.store.cnst(target, &self.outer_levels);
        let applied = self.r.apps(&mut self.tc, target_head, params)?;
        let out = self.r.apps(&mut self.tc, applied, indices)?;
        fields.extend([
            ("i", i as u64),
            ("matched", matched as u64),
            ("recipe", recipe as u64),
            ("c", name as u64),
            ("us", us),
            ("args", arguments_id),
            ("indices", indices_id),
            ("head", head as u64),
            ("app", app as u64),
            ("probe", probe as u64),
            ("abstracted", abstracted as u64),
            ("entry", entry as u64),
            ("target", target as u64),
            ("target_head", target_head as u64),
            ("applied", applied as u64),
        ]);
        digests.push(("D", hash::to_u32s(&digest)));
        Ok(Site::Replace(form, out, ps))
    }

    fn absence(&mut self, target: hash::Digest) -> R<()> {
        let digest = hash::to_u32s(&target);
        self.emit(
            "template-absent-nil",
            &[("nparams", self.np as u64)],
            &[("D", digest)],
            &[],
            0,
        )?;
        for i in 0..self.cursor {
            let entry = self.templates[i];
            let tail = self.r.binder_tail(&self.tc, entry, self.np, false)?;
            self.r
                .get_expr(&self.tc, self.value("templates"), i, entry)?;
            let other =
                self.boundary
                    .digest_expression(self.tc.env, tail, &self.outer_scope, &[])?;
            if other == target {
                return Recording::unsupported("duplicate nested template");
            }
            self.emit(
                "template-absent-step",
                &[
                    ("nparams", self.np as u64),
                    ("i", i as u64),
                    ("entry", entry as u64),
                    ("tail", tail as u64),
                ],
                &[("D", digest), ("entry-digest", hash::to_u32s(&other))],
                &[],
                0,
            )?;
        }
        Ok(())
    }

    fn group(
        &mut self,
        names: &[N],
        levels: &[L],
        args: &[E],
        params: &[E],
        opening: &BlockOpening,
    ) -> R<u64> {
        let us = self.r.level_array(levels);
        let args_id = self.r.expression_array(args);
        let params_id = self.r.expression_array(params);
        let group = vec![
            ("start", self.cursor as u64),
            ("u", opening.universes),
            ("np", opening.params),
            ("count", opening.count),
            ("us", us),
            ("args", args_id),
            ("params", params_id),
        ];
        let root = [("root", opening.address)];
        let mut rank = self.emit("nested-group-nil", &group, &root, &[], 0)?;
        for (i, &name) in names.iter().enumerate() {
            let mut fields: vlean_cert::Fields = [
                ("c", name as u64),
                ("i", i as u64),
                ("u", opening.universes),
                ("params", opening.params),
                ("count", opening.count),
            ]
            .into_iter()
            .map(|(key, value)| (key.into(), Field::Integer(value)))
            .collect();
            fields.insert("specs".into(), Field::Digests(opening.specs.to_vec()));
            let interfaces = opening.interfaces.ok_or_else(|| {
                KernelError::operational(
                    "nested source block lacks a public interface commitment".into(),
                )
            })?;
            fields.insert("interfaces".into(), Field::Digest(interfaces));
            self.r
                .push_fields("block-type", fields, &[], false, 0, (Some(&self.tc), None))?;
            let source = self.tc.env.get(name).unwrap().clone();
            let (out, checked) =
                self.copy_member(&source, &source, i, None, levels, args, params, opening)?;
            let pos = self.cursor + i;
            let recipe = self.templates[pos];
            let entry = self.shadows[self.originals.len() + pos];
            self.r
                .get_expr(&self.tc, self.value("templates"), pos, recipe)?;
            self.r.get_expr(
                &self.tc,
                self.value("shadows"),
                self.originals.len() + pos,
                entry,
            )?;
            let head = self.tc.env.store.cnst(name, levels);
            let app = self.r.apps(&mut self.tc, head, args)?;
            if self.r.close_telescope(&mut self.tc, app, params, false)? != recipe {
                return Recording::unsupported("sibling recipe differs from native specialization");
            }
            let mut step = group.clone();
            step.extend([
                ("i", i as u64),
                ("source", name as u64),
                ("out", out as u64),
                ("target", self.slot_name(entry) as u64),
                ("entry", entry as u64),
                ("head", head as u64),
                ("app", app as u64),
                ("recipe", recipe as u64),
            ]);
            rank = self.emit(
                "nested-group-step",
                &step,
                &root,
                &[(0, rank), (1, checked)],
                0,
            )?;
            let ConstKind::Induct {
                ref ctors,
                num_params,
                num_indices,
                is_rec,
                ..
            } = source.kind
            else {
                unreachable!()
            };
            let mut raw = Vec::new();
            let mut sources = Vec::new();
            let mut checked = Vec::new();
            for (j, &name) in ctors.iter().enumerate() {
                let ctor = self.tc.env.get(name).unwrap().clone();
                let (ty, q) =
                    self.copy_member(&source, &ctor, i, Some(j), levels, args, params, opening)?;
                raw.push(ty);
                sources.push(self.tc.env.store.cnst(name, &[]));
                checked.push(q);
            }
            let raw_id = self.r.expression_array(&raw);
            let source_id = self.r.expression_array(&sources);
            let ctx = [
                ("c", name as u64),
                ("us", us),
                ("args", args_id),
                ("params", params_id),
                ("raw", raw_id),
                ("ctors", source_id),
            ];
            let mut copy_rank = self.emit("nested-ctors-nil", &ctx, &[], &[], 0)?;
            for j in 0..raw.len() {
                self.r.get_expr(&self.tc, raw_id, j, raw[j])?;
                self.r.get_expr(&self.tc, source_id, j, sources[j])?;
                let mut values = ctx.to_vec();
                values.extend([
                    ("j", j as u64),
                    ("k", ctors[j] as u64),
                    ("entry", sources[j] as u64),
                    ("ty", raw[j] as u64),
                ]);
                copy_rank = self.emit(
                    "nested-ctors-step",
                    &values,
                    &[],
                    &[(0, copy_rank), (1, checked[j])],
                    0,
                )?;
            }
            let data = self.r.constant_fact_rank(self.tc.env.get(name).unwrap())?;
            let mut view = ctx.to_vec();
            view.extend([
                ("recipe", recipe as u64),
                ("head", head as u64),
                ("app", app as u64),
                ("np", u64::from(num_params)),
                ("ni", u64::from(num_indices)),
                ("nctors", ctors.len() as u64),
                ("is_rec", u64::from(is_rec)),
            ]);
            let sealed = self.emit(
                "nested-ctors-seal",
                &view,
                &[],
                &[(0, data), (1, copy_rank)],
                0,
            )?;
            self.copied_lists[pos] = Some((raw_id, source_id, sealed));
        }
        Ok(rank)
    }

    #[allow(clippy::too_many_arguments)]
    fn copy_member(
        &mut self,
        parent: &ConstInfo,
        member: &ConstInfo,
        i: usize,
        j: Option<usize>,
        levels: &[L],
        args: &[E],
        params: &[E],
        opening: &BlockOpening,
    ) -> R<(E, u64)> {
        let shifted = self.r.instantiate_lparams_simplifying(
            &mut self.tc,
            member.ty,
            &member.lparams,
            levels,
        )?;
        let tail = self.r.binder_tail(&self.tc, shifted, args.len(), true)?;
        let reverse = self.r.reverse(&self.tc, args)?;
        let instance = self.r.instantiate(&mut self.tc, tail, &reverse, 0)?;
        let out = self
            .r
            .close_telescope(&mut self.tc, instance, params, true)?;
        self.r.ordered_locals(&self.tc, params, 0)?;
        let rank = self.r.constant_fact_rank(member)?;
        let base = [
            ("c", parent.name as u64),
            ("k", member.name as u64),
            ("i", i as u64),
            ("j", j.unwrap_or(0) as u64),
            ("u", opening.universes),
            ("np", opening.params),
            ("count", opening.count),
            ("t", member.ty as u64),
            ("us", self.r.level_array(levels)),
            ("args", self.r.expression_array(args)),
            ("params", self.r.expression_array(params)),
            ("reversed", self.r.expression_array(&reverse)),
            ("shifted", shifted as u64),
            ("tail", tail as u64),
            ("instance", instance as u64),
            ("out", out as u64),
        ];
        let q = self.emit_scoped(
            if j.is_some() {
                "nested-copy-ctor"
            } else {
                "nested-copy-type"
            },
            &base,
            &[("root", opening.address)],
            &[(0, rank)],
            0,
            Some(&member.lparams),
        )?;

        Ok((out, q))
    }

    pub(super) fn specification(
        &mut self,
        types: &[ConstInfo],
        ctors: &[ConstInfo],
        compiled: u64,
    ) -> R<(u64, vlean_cert::Digest)> {
        let mut rank = self.emit("nested-spec-nil", &[], &[], &[], 0)?;
        let mut chain = hash::hash_tagged(
            hash::tag::ADDR_BLOCK,
            &[
                self.outer_scope.len() as u64,
                self.np as u64,
                types.len() as u64,
            ],
            &[],
        )?;
        let mut offset = 0;
        let names: Vec<_> = types.iter().map(|c| c.name).collect();
        for (i, ty) in types.iter().enumerate() {
            let ConstKind::Induct {
                ctors: names_order, ..
            } = &ty.kind
            else {
                unreachable!()
            };
            let rel = self
                .boundary
                .digest_expression(self.tc.env, ty.ty, &ty.lparams, &names)?;
            let mut spec = hash::hash_tagged(
                hash::tag::IND_SPEC,
                &[names_order.len() as u64],
                &[self.boundary.digest_name(ty.name)?, rel],
            )?;
            let entry = self.originals[i];
            let common = [
                ("nctors", names_order.len() as u64),
                ("i", i as u64),
                ("offset", offset as u64),
                ("parent", ty.name as u64),
                ("entry", entry as u64),
            ];
            let mut fields = common.to_vec();
            fields.push(("member", ty.name as u64));
            let mut q = self.emit(
                "nested-spec-ctor-nil",
                &fields,
                &[("relative", hash::to_u32s(&rel))],
                &[],
                0,
            )?;
            for (j, &name) in names_order.iter().enumerate() {
                let ctor = ctors.iter().find(|c| c.name == name).unwrap();
                let rel =
                    self.boundary
                        .digest_expression(self.tc.env, ctor.ty, &ctor.lparams, &names)?;
                let mut fields = common.to_vec();
                fields.extend([
                    ("j", j as u64),
                    ("member", name as u64),
                    ("ctor_entry", self.public_ctors[offset + j] as u64),
                ]);
                q = self.emit(
                    "nested-spec-ctor-step",
                    &fields,
                    &[
                        ("relative", hash::to_u32s(&rel)),
                        ("previous", hash::to_u32s(&spec)),
                    ],
                    &[(0, q)],
                    0,
                )?;
                spec = hash::compress(
                    &hash::compress(&spec, &self.boundary.digest_name(name)?),
                    &rel,
                );
            }
            self.specs.push((hash::to_u32s(&spec), q));
            let (prior, before, ..) = self.visits[i];
            let (next, after, ..) = self.visits[i + 1];
            let count = names_order.len();
            let mut fields = common.to_vec();
            fields.extend([
                ("nctors", count as u64),
                ("before", before as u64),
                ("after", after as u64),
            ]);
            rank = self.emit(
                "nested-spec-member",
                &fields,
                &[
                    ("previous", hash::to_u32s(&chain)),
                    ("ctor_spec", hash::to_u32s(&spec)),
                ],
                &[(0, rank), (1, prior), (2, next), (3, q)],
                0,
            )?;
            chain = hash::compress(&chain, &spec);
            offset += count;
        }
        let root = self.boundary.block_opening(types[0].name)?;
        self.spec_chain = root.address;
        if root.address != hash::to_u32s(&chain) {
            return Recording::unsupported("nested block specification differs from importer");
        }
        let q = self.emit(
            "nested-spec-root",
            &[],
            &[("chain", root.address)],
            &[(0, compiled), (1, rank)],
            0,
        )?;
        Ok((q, root.address))
    }
}

enum Site {
    Miss(u64),
    Replace(&'static str, E, Vec<(usize, u64)>),
}
