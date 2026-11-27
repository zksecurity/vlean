use super::*;
use vlean_hash as hash;

/// A restored recursor and its rules, published after the seal (`docs/rules.md` section 9.3).
struct Publication {
    i: usize,
    rec: N,
    ni: u64,
    ty: E,
    checked: u64,
    rules: Vec<PublishedRule>,
}

struct PublishedRule {
    ctor: N,
    entry: E,
    nfields: u64,
    rhs: E,
    checked: u64,
}

struct Checks {
    constructors: HashMap<N, (E, u64)>,
    recursor_terms: HashMap<E, (E, u64)>,
}

struct Names {
    aliases: Vec<E>,
    public: Vec<E>,
    aux_types: Vec<E>,
    aux_ctors: Vec<E>,
}

impl Nested<'_, '_> {
    pub(super) fn restore_and_publish(
        &mut self,
        types: &[ConstInfo],
        ctors: &[ConstInfo],
        compiled: u64,
        root_rank: u64,
        root: vlean_cert::Digest,
    ) -> R<()> {
        let rec_scope = self.copy.public_recs[0].lparams.clone();
        if self
            .copy
            .public_recs
            .iter()
            .chain(&self.copy.recs)
            .any(|r| r.lparams != rec_scope)
        {
            return Recording::unsupported("nested recursors have inconsistent universe scopes");
        }
        self.r.set_scope(rec_scope.clone());
        let u = self.outer_scope.len();
        let large = rec_scope
            .len()
            .checked_sub(u)
            .filter(|&n| n <= 1)
            .ok_or_else(|| KernelError::operational("invalid nested recursor universes".into()))?;
        let shifted = self
            .r
            .record_level_params(&self.tc, &self.outer_levels, large as u64)?;
        let originals = &self.shadows[..types.len()];
        let aux_types = self.shadows[types.len()..].to_vec();
        let original_ctors = &self.shadow_ctors[..self.public_ctors.len()];
        let aux_ctors = self.shadow_ctors[self.public_ctors.len()..].to_vec();
        self.r.concat_with(Some(&self.tc), originals, &aux_types)?;
        self.r
            .concat_with(Some(&self.tc), original_ctors, &aux_ctors)?;
        self.r
            .concat_with(Some(&self.tc), originals, original_ctors)?;
        self.r
            .concat_with(Some(&self.tc), &self.originals, &self.public_ctors)?;
        let shadow_recs = self
            .copy
            .recs
            .iter()
            .map(|r| self.tc.env.store.cnst(r.name, &[]))
            .collect::<Vec<_>>();
        let public_recs = self
            .copy
            .public_recs
            .iter()
            .map(|r| self.tc.env.store.cnst(r.name, &[]))
            .collect::<Vec<_>>();
        let ordinary = [originals, original_ctors].concat();
        let public = [&self.originals[..], &self.public_ctors[..]].concat();
        let alias_id = self
            .r
            .concat_with(Some(&self.tc), &ordinary, &shadow_recs)?;
        let public_id = self.r.concat_with(Some(&self.tc), &public, &public_recs)?;
        let aliases = [&ordinary[..], &shadow_recs].concat();
        let public = [&public[..], &public_recs].concat();
        let aux_names = [&aux_types[..], &aux_ctors].concat();
        let aux_id = self.r.concat_with(Some(&self.tc), &aux_types, &aux_ctors)?;
        let hidden = self.r.concat_with(Some(&self.tc), &aliases, &aux_names)?;
        let ConstKind::Induct { is_rec, .. } = self.copy.types[0].kind else {
            unreachable!()
        };
        self.base.extend([
            ("aliases", alias_id),
            ("targets", public_id),
            ("aux_types", self.r.expression_array(&aux_types)),
            ("aux_ctors", self.r.expression_array(&aux_ctors)),
            ("ctor_sources", self.value("source_ctors")),
            ("shifted", shifted),
            ("shadow_recs", self.r.expression_array(&shadow_recs)),
            ("public_recs", self.r.expression_array(&public_recs)),
            ("u", u as u64),
            ("count", self.copy.types.len() as u64),
            ("nminors", self.shadow_ctors.len() as u64),
            ("is_rec", u64::from(is_rec)),
            ("large", large as u64),
            ("hidden", hidden),
            ("aux_names", aux_id),
        ]);
        let construction = [
            ("original_types", self.r.expression_array(originals)),
            ("original_ctors", self.r.expression_array(original_ctors)),
            ("original_shadow", self.r.expression_array(&ordinary)),
            (
                "original_public",
                self.r
                    .expression_array(&[&self.originals[..], &self.public_ctors[..]].concat()),
            ),
        ];
        let mapped = self.emit(
            "nested-map-seal",
            &construction,
            &[],
            &[(0, compiled), (1, self.private_rank)],
            0,
        )?;

        let names = Names {
            aliases,
            public,
            aux_types,
            aux_ctors,
        };
        let mut publications = Vec::new();
        for i in 0..self.copy.recs.len() {
            let old = &self.copy.recs[i];
            let public = &self.copy.public_recs[i];
            let parent = &self.copy.types[i];
            let ConstKind::Rec {
                rules, num_indices, ..
            } = &old.kind
            else {
                unreachable!()
            };
            let ConstKind::Rec {
                rules: exported, ..
            } = &public.kind
            else {
                unreachable!()
            };
            if rules.len() != exported.len() {
                return Recording::unsupported("nested recursor omitted a computation rule");
            }
            self.r
                .get_expr(&self.tc, self.value("shadows"), i, self.shadows[i])?;
            self.r
                .get_expr(&self.tc, self.value("shadow_recs"), i, shadow_recs[i])?;
            self.r
                .get_expr(&self.tc, self.value("public_recs"), i, public_recs[i])?;
            let common = vec![
                ("i", i as u64),
                ("parent", parent.name as u64),
                ("shadow_type_entry", self.shadows[i] as u64),
                ("old", old.name as u64),
                ("old_entry", shadow_recs[i] as u64),
                ("r", public.name as u64),
                ("rec_entry", public_recs[i] as u64),
                ("ni", u64::from(*num_indices)),
                ("nctors", rules.len() as u64),
            ];
            let q = self.restore_root(old.ty, public.ty, &names, true)?;
            self.clear(public.ty, hidden)?;
            let mut fields = common.clone();
            fields.push(("old_ty", old.ty as u64));
            let checked = self.emit(
                "nested-recursor-type",
                &fields,
                &[],
                &[
                    (0, mapped),
                    (1, self.private_rank),
                    (2, self.private_rank),
                    (3, q),
                ],
                0,
            )?;
            let mut publication = Publication {
                i,
                rec: public.name,
                ni: u64::from(*num_indices),
                ty: public.ty,
                checked,
                rules: Vec::new(),
            };
            let (scan, before, offset, position) = self.visits[i];
            for (j, (rule, expected)) in rules.iter().zip(exported).enumerate() {
                let q = self.restore_root(rule.rhs, expected.rhs, &names, false)?;
                self.clear(expected.rhs, hidden)?;
                let position_i = position + j;
                let private_entry = self.shadow_ctors[position_i];
                let source_entry = if i < types.len() {
                    self.public_ctors[position_i]
                } else {
                    self.source_ctors[position_i - self.public_ctors.len()]
                };
                let original = if i < types.len() {
                    self.value("public_ctors")
                } else {
                    self.value("source_ctors")
                };
                self.r.get_expr(
                    &self.tc,
                    self.value("shadow_ctors"),
                    position_i,
                    private_entry,
                )?;
                self.r.get_expr(
                    &self.tc,
                    original,
                    if i < types.len() {
                        position_i
                    } else {
                        position_i - self.public_ctors.len()
                    },
                    source_entry,
                )?;
                let mut fields = common.clone();
                fields.extend([
                    ("j", j as u64),
                    ("k", rule.ctor as u64),
                    ("ctor_entry", private_entry as u64),
                    ("nfields", u64::from(rule.nfields)),
                    ("rhs", expected.rhs as u64),
                    ("old_rhs", rule.rhs as u64),
                    ("before", before as u64),
                    ("offset", offset as u64),
                    ("shadow_offset", position as u64),
                    ("source_entry", source_entry as u64),
                    ("source", expected.ctor as u64),
                ]);
                let checked = self.emit(
                    "nested-recursor-rule",
                    &fields,
                    &[],
                    &[
                        (0, mapped),
                        (1, self.private_rank),
                        (2, scan),
                        (3, self.private_rank),
                        (4, q),
                    ],
                    0,
                )?;
                publication.rules.push(PublishedRule {
                    ctor: expected.ctor,
                    entry: source_entry,
                    nfields: u64::from(rule.nfields),
                    rhs: expected.rhs,
                    checked,
                });
            }
            publications.push(publication);
        }
        self.r.set_scope(self.outer_scope.clone());
        let block = self.value("block");
        let (first, stages) =
            self.r
                .stage_inductive_types(&mut self.tc, types, &self.originals, block, mapped)?;
        for c in types.iter().chain(ctors) {
            self.clear(c.ty, hidden)?;
        }
        // Stage only the public constant types so the restored recursor bodies can refer
        // to one another. Each stage must be discharged by a publication at the seal.
        let mut floor = first;
        let mut member_stages = Vec::new();
        for (members, kind) in [
            (ctors, SlotKind::Constructor),
            (&self.copy.public_recs[..], SlotKind::Recursor),
        ] {
            for member in members {
                member_stages.push(self.r.rules.len());
                floor = self.emit(
                    "nested-stage",
                    &[("c", member.name as u64), ("first", first), ("last", 0)],
                    &[],
                    &[],
                    floor,
                )?;
                self.r.publish_admission(
                    member,
                    kind.clone(),
                    None,
                    member.name as u64,
                    floor,
                    false,
                );
                self.tc.env.add(member.clone());
            }
        }
        let mut recipes = self.emit("nested-template-nil", &[("templates", 0)], &[], &[], 0)?;
        let mut prefix = 0;
        for &recipe in &self.templates.clone() {
            self.clear(recipe, hidden)?;
            let (ty, proof) = self.r.infer(&mut self.tc, recipe, false)?;
            let array = self.r.expression_snoc(prefix, recipe);
            recipes = self.emit(
                "nested-template-snoc",
                &[
                    ("templates", array),
                    ("prefix", prefix),
                    ("recipe", recipe as u64),
                    ("ty", ty as u64),
                ],
                &[],
                &[(0, recipes), (1, proof)],
                0,
            )?;
            prefix = array;
        }
        let mut checks = Checks {
            constructors: HashMap::new(),
            recursor_terms: HashMap::new(),
        };
        for member in ctors {
            self.r.set_scope(member.lparams.clone());
            let check = self.r.infer(&mut self.tc, member.ty, false)?;
            floor = floor.max(check.1);
            checks.constructors.insert(member.name, check);
        }
        self.r.set_scope(rec_scope);
        for p in &publications {
            floor = floor.max(p.checked);
            for term in std::iter::once(p.ty).chain(p.rules.iter().map(|rule| rule.rhs)) {
                let check = self.r.infer(&mut self.tc, term, false)?;
                floor = floor.max(check.1);
                checks.recursor_terms.insert(term, check);
            }
            for rule in &p.rules {
                floor = floor.max(rule.checked);
            }
        }
        let last = self.emit(
            "adm-nested-block",
            &[("first", first), ("ax", types[0].name as u64)],
            &[("root", root), ("chain", self.spec_chain)],
            &[(0, mapped), (1, root_rank), (2, recipes)],
            floor,
        )?;
        self.publish(types, &publications, checks, first, root, last)?;
        for stage in stages.into_iter().chain(member_stages) {
            self.r.rules[stage]
                .instance
                .fields
                .insert("last".into(), Field::Integer(last));
        }
        self.r.provide_structural(
            &self.tc,
            "admission-span",
            &[
                ("owner", self.value("block")),
                ("first", first),
                ("last", last),
            ],
        )?;
        for (group, kind) in [
            (types, SlotKind::Inductive),
            (ctors, SlotKind::Constructor),
            (&self.copy.public_recs[..], SlotKind::Recursor),
        ] {
            for c in group {
                self.r
                    .publish_admission(c, kind.clone(), None, c.name as u64, last, false);
                self.tc.env.add(c.clone());
            }
        }
        self.r.arena_retention = Some(self.tc.env.store.retention_stamp());
        Ok(())
    }

    /// The outer chain over the public recursors and the inner chain over each recursor's
    /// rules, at the seal's rank.
    fn publish(
        &mut self,
        types: &[ConstInfo],
        publications: &[Publication],
        checks: Checks,
        first: u64,
        root: vlean_cert::Digest,
        last: u64,
    ) -> R<()> {
        let scope = self.copy.public_recs[0].lparams.clone();
        let mut offset = 0u64;
        let mut total = 0u64;
        let mut spec = hash::hash_tagged(
            hash::tag::ADDR_BLOCK,
            &[
                self.outer_scope.len() as u64,
                self.np as u64,
                types.len() as u64,
            ],
            &[],
        )?;
        for p in publications {
            let original = p.i < types.len();
            let (source, entry) = if original {
                (types[p.i].name, self.originals[p.i])
            } else {
                (types[0].name, self.originals[0])
            };
            let ty = self
                .boundary
                .digest_expression(self.tc.env, p.ty, &scope, &[])?;
            let mut chain = hash::hash_tagged(
                hash::tag::INFO_REC,
                &[
                    scope.len() as u64,
                    self.np as u64,
                    p.ni,
                    self.copy.types.len() as u64,
                    self.shadow_ctors.len() as u64,
                    0,
                    p.rules.len() as u64,
                ],
                &[self.boundary.digest_name(p.rec)?, ty],
            )?;
            for (j, rule) in p.rules.iter().enumerate() {
                let digest = hash::rec_rule(&hash::RecRule {
                    ctor: self.boundary.address(rule.ctor)?,
                    nfields: rule.nfields,
                    rhs: self
                        .boundary
                        .digest_expression(self.tc.env, rule.rhs, &scope, &[])?,
                })?;
                let mut fields = vec![
                    ("first", first),
                    ("ax", types[0].name as u64),
                    ("i", p.i as u64),
                    ("offset", offset),
                    ("j", j as u64),
                    ("r", p.rec as u64),
                    ("k", rule.ctor as u64),
                    ("nfields", rule.nfields),
                    ("rhs", rule.rhs as u64),
                ];
                let (ty, checked) = checks.recursor_terms[&rule.rhs];
                fields.push(("S", ty as u64));
                let mut premises = vec![(0, rule.checked), (1, checked)];
                if original {
                    let (ty, checked) = checks.constructors[&rule.ctor];
                    fields.extend([("entry", rule.entry as u64), ("ctor_S", ty as u64)]);
                    premises.push((2, checked));
                }
                self.emit(
                    if original {
                        "nested-publish-ctor"
                    } else {
                        "nested-publish-rule"
                    },
                    &fields,
                    &[("root", root), ("previous", hash::to_u32s(&chain))],
                    &premises,
                    last - 1,
                )?;
                chain = hash::compress(&chain, &digest);
            }
            let nctors = p.rules.len() as u64;
            let mut digests = vec![("root", root), ("rules", hash::to_u32s(&chain))];
            digests.push(("spec", hash::to_u32s(&spec)));
            let mut premises = vec![(0, p.checked)];
            if original {
                let (ctor_spec, rank) = self.specs[p.i];
                digests.push(("ctor_spec", ctor_spec));
                premises.push((1, rank));
                spec = hash::compress(&spec, &hash::from_u32s(ctor_spec));
            }
            let (ty, checked) = checks.recursor_terms[&p.ty];
            premises.push((if original { 2 } else { 1 }, checked));
            self.emit(
                if original {
                    "nested-publish-type"
                } else {
                    "nested-publish-aux"
                },
                &[
                    ("first", first),
                    ("ax", types[0].name as u64),
                    ("i", p.i as u64),
                    ("offset", offset),
                    ("total", total),
                    ("c", source as u64),
                    ("entry", entry as u64),
                    ("r", p.rec as u64),
                    ("ni", p.ni),
                    ("nctors", nctors),
                    ("S", ty as u64),
                ],
                &digests,
                &premises,
                last - 1,
            )?;
            if original {
                offset += nctors;
            }
            total += nctors;
        }
        Ok(())
    }

    fn restore_root(&mut self, e: E, expected: E, names: &Names, pi: bool) -> R<u64> {
        let (body, params) = self.raw_open(e, pi)?;
        let (restored, q) = self.restore(body, &params, names)?;
        let out = self
            .r
            .close_telescope(&mut self.tc, restored, &params, pi)?;
        let out =
            if out != expected && crate::lenient::skip(crate::lenient::Check::ForgeRestoredTerm) {
                expected
            } else {
                out
            };
        if out != expected {
            return Recording::unsupported("restored term differs from the nested export");
        }
        let params = self.r.expression_array(&params);
        let rank = self.emit(
            if pi {
                "nested-restore-rec"
            } else {
                "nested-restore-rule"
            },
            &[
                ("e", e as u64),
                ("out", out as u64),
                ("body", body as u64),
                ("restored", restored as u64),
                ("params", params),
            ],
            &[],
            &[(0, q)],
            0,
        )?;
        Ok(rank)
    }

    fn restore(&mut self, e: E, params: &[E], names: &Names) -> R<(E, u64)> {
        let params_id = self.r.expression_array(params);
        let mut fields = vec![("e", e as u64), ("params", params_id)];
        let mut premises = Vec::new();
        let node = self.tc.env.store.node(e);
        let head = self.tc.env.store.app_fn(e);
        let occurrence = self.r.occurs(&self.tc, e, &names.aliases)?
            | self.r.occurs(&self.tc, e, &names.aux_types)?
            | self.r.occurs(&self.tc, e, &names.aux_ctors)?;
        let head_slot = match self.tc.env.store.node(head) {
            ExprNode::Const(n, _) => Some(n),
            _ => None,
        };
        let rename = if let ExprNode::Const(n, _) = node {
            names
                .aliases
                .iter()
                .position(|&entry| self.slot_name(entry) == n)
        } else {
            None
        };
        let aux_type = head_slot.and_then(|n| {
            names
                .aux_types
                .iter()
                .position(|&entry| self.slot_name(entry) == n)
        });
        let aux_ctor = head_slot.and_then(|n| {
            names
                .aux_ctors
                .iter()
                .position(|&entry| self.slot_name(entry) == n)
        });
        let (form, out) = if !occurrence {
            ("plain", e)
        } else if let Some(i) = rename {
            let ExprNode::Const(old, us) = node else {
                unreachable!()
            };
            let from = names.aliases[i];
            let to = names.public[i];
            let new = self.slot_name(to);
            self.r.get_expr(&self.tc, self.value("aliases"), i, from)?;
            self.r.get_expr(&self.tc, self.value("targets"), i, to)?;
            fields.extend([
                ("i", i as u64),
                ("from", from as u64),
                ("to", to as u64),
                ("old", old as u64),
                ("new", new as u64),
            ]);
            ("alias", self.tc.env.store.mk(ExprNode::Const(new, us)))
        } else if let Some(i) = aux_type.or(aux_ctor) {
            let ctor = aux_type.is_none();
            let (form, out) = self.restore_application(e, params, names, ctor, i, &mut fields)?;
            (form, out)
        } else {
            let (form, children) = match node {
                ExprNode::App(a, b) => {
                    let (h, all) = self.r.record_spine(&self.tc, e)?;
                    let n = head_slot.unwrap_or_else(|| self.slot_name(self.originals[0]));
                    if head_slot.is_some() {
                        self.r.record_member(&self.tc, n, self.value("aux_types"))?;
                        self.r.record_member(&self.tc, n, self.value("aux_ctors"))?;
                    }
                    fields.extend([("head", h as u64), ("all", all), ("head_slot", n as u64)]);
                    ("app", vec![a, b])
                }
                ExprNode::Pi(a, b) => ("pi", vec![a, b]),
                ExprNode::Lam(a, b) => ("lam", vec![a, b]),
                ExprNode::Let(a, v, b) => ("let", vec![a, v, b]),
                ExprNode::Proj(c, i, x) => {
                    fields.extend([("owner", c as u64), ("i", i as u64)]);
                    ("proj", vec![x])
                }
                _ => return Recording::unsupported("unmapped private reference in recursor"),
            };
            let mut values = Vec::new();
            for (i, x) in children.into_iter().enumerate() {
                let (out, q) = self.restore(x, params, names)?;
                let [before, after] = [["x", "x_new"], ["y", "y_new"], ["z", "z_new"]][i];
                fields.extend([(before, x as u64), (after, out as u64)]);
                premises.push((i, q));
                values.push(out);
            }
            let node = match node {
                ExprNode::App(..) => ExprNode::App(values[0], values[1]),
                ExprNode::Pi(..) => ExprNode::Pi(values[0], values[1]),
                ExprNode::Lam(..) => ExprNode::Lam(values[0], values[1]),
                ExprNode::Let(..) => ExprNode::Let(values[0], values[1], values[2]),
                ExprNode::Proj(c, i, _) => ExprNode::Proj(c, i, values[0]),
                _ => unreachable!(),
            };
            (form, self.tc.env.store.mk(node))
        };
        fields.push(("out", out as u64));
        let q = self.emit(
            &format!("nested-restore-{form}"),
            &fields,
            &[],
            &premises,
            0,
        )?;
        Ok((out, q))
    }

    fn restore_application(
        &mut self,
        e: E,
        params: &[E],
        names: &Names,
        ctor: bool,
        i: usize,
        fields: &mut Fields,
    ) -> R<(&'static str, E)> {
        let (head, all) = self.r.record_spine(&self.tc, e)?;
        let inputs = self.tc.env.store.app_args(e);
        let Some((leading, rest)) = inputs.split_at_checked(params.len()) else {
            return Recording::unsupported("auxiliary application is missing parameters");
        };
        if leading != params {
            return Recording::unsupported("auxiliary application changed its parameters");
        }
        self.r.concat_with(Some(&self.tc), leading, rest)?;
        let (array, entry, recipes, recipe) = if ctor {
            (
                self.value("aux_ctors"),
                names.aux_ctors[i],
                self.value("ctor_recipes"),
                self.ctor_recipes[i],
            )
        } else {
            (
                self.value("aux_types"),
                names.aux_types[i],
                self.value("templates"),
                self.templates[i],
            )
        };
        self.r.get_expr(&self.tc, array, i, entry)?;
        // The recipes are stored in the original block's universe scope.
        let current = self.r.scope().to_vec();
        self.r.set_scope(self.outer_scope.clone());
        self.r.get_expr(&self.tc, recipes, i, recipe)?;
        self.r.set_scope(current);
        let instance = self.r.instantiate_lparams(
            &mut self.tc,
            recipe,
            &self.outer_scope,
            &self.outer_levels,
        )?;
        let tail = self.binder_tail(instance, params.len(), false)?;
        let reverse = self.reverse(params)?;
        let app = self.r.instantiate(&mut self.tc, tail, &reverse, 0)?;
        fields.extend([
            ("i", i as u64),
            ("head", head as u64),
            ("aux", self.slot_name(head) as u64),
            ("entry", entry as u64),
            ("recipe", recipe as u64),
            ("instantiated", instance as u64),
            ("tail", tail as u64),
            ("app", app as u64),
            ("all", all),
            ("leading", self.r.expression_array(leading)),
            ("rest", self.r.expression_array(rest)),
            ("reversed", self.r.expression_array(&reverse)),
        ]);
        let (form, applied) = if ctor {
            let source = self.source_ctors[i];
            self.r
                .get_expr(&self.tc, self.value("ctor_sources"), i, source)?;
            let external = self.slot_name(source);
            let (container, arguments) = self.r.record_spine(&self.tc, app)?;
            let ExprNode::Const(_, levels) = self.tc.env.store.node(container) else {
                unreachable!()
            };
            let ctor = self.tc.env.store.mk(ExprNode::Const(external, levels));
            let args = self.tc.env.store.app_args(app);
            let applied = self.r.apps(&mut self.tc, ctor, &args)?;
            fields.extend([
                ("external", external as u64),
                ("source", source as u64),
                ("container", container as u64),
                ("ctor_head", ctor as u64),
                ("args", arguments),
                ("applied", applied as u64),
            ]);
            ("ctor", applied)
        } else {
            ("type", app)
        };
        let out = self.r.apps(&mut self.tc, applied, rest)?;
        Ok((form, out))
    }
}
