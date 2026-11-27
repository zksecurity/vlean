//! The nested block specification fold and the public seal in rule form (`docs/rules.md`
//! section 9.3).
use super::*;

/// Characters of `rec` and `rec_`, as Lean names spell the generated recursors.
const REC: [u32; 3] = ['r' as u32, 'e' as u32, 'c' as u32];
const DIGIT: u32 = '0' as u32;

impl Rule<'_> {
    fn nested_seal_maps(&self) -> Vec<E> {
        self.nested_maps_context()
    }

    /// The checked seal context `C`: the `NestedMaps` context, the interval's first rank, the
    /// block's axiom set, the block address, and the seal's rank.
    fn nested_seal_context(&mut self) -> (Vec<E>, D) {
        let root = self.s.digest("root");
        let context = self
            .nested_seal_maps()
            .into_iter()
            .chain([self.n("first"), self.n("ax")])
            .chain(root.clone())
            .chain([self.rank.clone()])
            .collect();
        (context, root)
    }

    fn with(context: &[E], extra: impl IntoIterator<Item = E>) -> Vec<E> {
        context.iter().cloned().chain(extra).collect()
    }

    pub(in crate::rule) fn nested_spec(&mut self, form: &str) {
        let context = self.nested_block_context();
        let [block, _, _, public_ctors, levels, np, ..] = context.clone();
        let fact = |extra: Vec<E>| Self::with(&context, extra);
        match form {
            "nil" => {
                let [_, _, _, count, ..] = self.ea(block);
                let [_, _, _, u, _] = self.la(levels);
                let initial = self
                    .s
                    .tagged(&self.g, tag::ADDR_BLOCK, &[u, np, count], &[]);
                let message = fact(
                    [c(0), c(0)]
                        .into_iter()
                        .chain(initial)
                        .chain([c(0)])
                        .collect(),
                );
                self.conclusion(Bus::NestedBlockSpec, message);
            }
            "ctor-nil" | "ctor-step" => {
                let [i, offset, parent, entry, member] =
                    ["i", "offset", "parent", "entry", "member"].map(|key| self.n(key));
                self.need(Bus::Get, [block.clone(), i.clone(), entry.clone()]);
                self.ex(entry, CONST, std::slice::from_ref(&parent));
                let slot = slot(&mut self.s, &self.g, member.clone());
                self.lt(c(0), slot.rank.clone());
                let relative = self.s.digest("relative");
                self.need(
                    Bus::BlockHash,
                    [block.clone(), slot.ty.clone()]
                        .into_iter()
                        .chain(relative.clone()),
                );
                let own = self.s.input("type-axioms");
                self.need(Bus::BlockAxioms, [block, slot.ty.clone(), own.clone()]);
                if form == "ctor-nil" {
                    self.eq(parent, member);
                    self.eq(slot.kind, c(IND));
                    let chain = self.s.tagged(
                        &self.g,
                        tag::IND_SPEC,
                        &[self.n("nctors")],
                        &[slot.name, relative],
                    );
                    let message = fact(
                        [i, offset, self.n("nctors"), c(0)]
                            .into_iter()
                            .chain(chain)
                            .chain([own])
                            .collect(),
                    );
                    self.conclusion(Bus::NestedCtorSpec, message);
                } else {
                    let [j, ctor_entry] = ["j", "ctor_entry"].map(|key| self.n(key));
                    let previous = self.s.digest("previous");
                    let prior = self.s.input("previous-axioms");
                    let premise = fact(
                        [i.clone(), offset.clone(), self.n("nctors"), j.clone()]
                            .into_iter()
                            .chain(previous.clone())
                            .chain([prior.clone()])
                            .collect(),
                    );
                    self.premise(0, Bus::NestedCtorSpec, premise);
                    self.need(
                        Bus::Get,
                        [public_ctors, offset.clone() + j.clone(), ctor_entry.clone()],
                    );
                    self.ex(ctor_entry, CONST, std::slice::from_ref(&member));
                    self.eq(slot.kind, c(CTOR));
                    let next = self.s.input("next-axioms");
                    self.need(Bus::AxiomUnion, [next.clone(), prior, own, c(0)]);
                    let chain = self.s.compress(&self.g, previous, slot.name);
                    let chain = self.s.compress(&self.g, chain, relative);
                    let message = fact(
                        [i, offset, self.n("nctors"), j + c(1)]
                            .into_iter()
                            .chain(chain)
                            .chain([next])
                            .collect(),
                    );
                    self.conclusion(Bus::NestedCtorSpec, message);
                }
            }
            "member" => {
                let [i, offset, nctors, before, after] =
                    ["i", "offset", "nctors", "before", "after"].map(|key| self.n(key));
                let [_, _, _, count, ..] = self.ea(block);
                self.lt(i.clone(), count);
                let [previous, ctor_spec] = ["previous", "ctor_spec"].map(|key| self.s.digest(key));
                let [prior, member_ax, next_ax] =
                    ["previous-axioms", "member-axioms", "next-axioms"]
                        .map(|key| self.s.input(key));
                self.premise(
                    0,
                    Bus::NestedBlockSpec,
                    fact(
                        [i.clone(), offset.clone()]
                            .into_iter()
                            .chain(previous.clone())
                            .chain([prior.clone()])
                            .collect(),
                    ),
                );
                self.premise(
                    1,
                    Bus::NestedScan,
                    fact(vec![i.clone(), before, offset.clone(), offset.clone()]),
                );
                let next = offset.clone() + nctors.clone();
                self.premise(
                    2,
                    Bus::NestedScan,
                    fact(vec![i.clone() + c(1), after, next.clone(), next.clone()]),
                );
                self.premise(
                    3,
                    Bus::NestedCtorSpec,
                    fact(
                        [i.clone(), offset, nctors.clone(), nctors.clone()]
                            .into_iter()
                            .chain(ctor_spec.clone())
                            .chain([member_ax.clone()])
                            .collect(),
                    ),
                );
                let chain = self.s.compress(&self.g, previous, ctor_spec);
                self.need(Bus::AxiomUnion, [next_ax.clone(), prior, member_ax, c(0)]);
                let message = fact(
                    [i + c(1), next]
                        .into_iter()
                        .chain(chain)
                        .chain([next_ax])
                        .collect(),
                );
                self.conclusion(Bus::NestedBlockSpec, message);
            }
            "root" => {
                let chain = self.s.digest("chain");
                let ax = self.s.input("block-axioms");
                let [_, _, _, count, ..] = self.ea(block);
                let [_, _, _, ctors, ..] = self.ea(public_ctors);
                self.premise(0, Bus::NestedCompiled, context.clone());
                self.premise(
                    1,
                    Bus::NestedBlockSpec,
                    fact(
                        [count.clone(), ctors]
                            .into_iter()
                            .chain(chain.clone())
                            .chain([ax.clone()])
                            .collect(),
                    ),
                );
                self.conclusion(
                    Bus::NestedRoot,
                    fact(chain.into_iter().chain([ax]).collect()),
                );
            }
            _ => unreachable!("nested specification rule {form}"),
        }
    }

    pub(in crate::rule) fn nested_seal(&mut self) {
        self.interface_admission(self.g.clone());
        let (context, root) = self.nested_seal_context();
        let maps = self.nested_seal_maps();
        let [block, shadows, templates, public_ctors, ..] = self.nested_block_context();
        let root_spec = root.clone();
        let [first, private, hidden, count, nminors] =
            ["first", "private_rank", "hidden", "count", "nminors"].map(|key| self.n(key));
        self.need(
            Bus::AdmissionSpan,
            [c(1), block.clone(), first.clone(), self.rank.clone()],
        );
        self.need(Bus::PrivateFamilyUse, [shadows, private.clone()]);
        self.lt(private, first.clone());
        let maps_rank = self.premise(0, Bus::NestedMaps, maps);
        self.lt(maps_rank, first.clone());
        let block_ax = self.s.input("block-axioms");
        let spec = Self::with(
            &self.nested_block_context(),
            root_spec.into_iter().chain([block_ax.clone()]),
        );
        self.premise(1, Bus::NestedRoot, spec);
        self.premise(2, Bus::NestedTemplatesChecked, [templates, hidden]);
        let (_, _, accumulated) = crate::axiom::set(&mut self.s, block_ax, &self.g);
        let claimed_set = self.n("ax");
        let (_, _, claimed) = crate::axiom::set(&mut self.s, claimed_set, &self.g);
        self.s.digest_eq(&self.g, &accumulated, &claimed);
        let [_, _, _, ctors, ..] = self.ea(public_ctors);
        // The publication chain folds the specification chain that the block address hashes.
        let chain = self.s.digest("chain");
        let [_, _, _, types, ..] = self.ea(block.clone());
        let [_, _, _, universes, _] = self.la(self.n("levels"));
        let fields = [universes, self.n("np"), types];
        let initial = self.s.tagged(&self.g, tag::ADDR_BLOCK, &fields, &[]);
        self.s.digest_eq(&self.g, &chain, &root);
        self.s.provide_once(
            Bus::NestedOuter,
            Self::with(&context, [c(0), c(0), c(0)].into_iter().chain(initial)),
            self.g.clone(),
        );
        self.need(
            Bus::NestedOuter,
            Self::with(&context, [count, ctors, nminors].into_iter().chain(chain)),
        );
        self.give(Bus::BlockDone, [block, first, self.rank.clone(), c(1)]);
    }

    /// The entry of `array` at `index` is the constant `slot` at the empty universe array.
    fn nested_entry(&mut self, array: E, index: E, entry: E, slot: E) {
        self.need(Bus::Get, [array, index, entry.clone()]);
        let [_, levels, _] = self.ex(entry, CONST, &[slot]).fields;
        let [_, _, _, len, _] = self.la(levels);
        self.eq(len, c(0));
    }

    pub(in crate::rule) fn nested_stage(&mut self) {
        let [block, id, first, last] = ["block", "c", "first", "last"].map(|key| self.n(key));
        let member = slot(&mut self.s, &self.g, id.clone());
        self.eq(member.rank, last.clone());
        self.lt(first.clone(), self.rank.clone());
        self.lt(self.rank.clone(), last.clone());
        self.need(Bus::NestedStageSlot, [block, id.clone(), first, last]);
        self.conclusion(Bus::ConstType, [id, member.u, member.ty]);
    }

    fn nested_stage_slot(&mut self, id: E) {
        self.give(
            Bus::NestedStageSlot,
            [self.n("block"), id, self.n("first"), self.rank.clone()],
        );
    }

    pub(in crate::rule) fn nested_publish(&mut self, form: &str) {
        let (context, root) = self.nested_seal_context();
        let maps = self.nested_seal_maps();
        let [block, _, _, public_ctors, _, np, ..] = self.nested_block_context();
        let [u, count, nminors, is_rec, hidden, first, i, offset] = [
            "u", "count", "nminors", "is_rec", "hidden", "first", "i", "offset",
        ]
        .map(|key| self.n(key));
        let [_, _, _, original_types, ..] = self.ea(block.clone());
        match form {
            "type" | "aux" => {
                let original = form == "type";
                let [total, ind, entry, rec_id, ni, nctors] =
                    ["total", "c", "entry", "r", "ni", "nctors"].map(|key| self.n(key));
                if original {
                    self.lt(i.clone(), original_types.clone());
                    self.nested_entry(block.clone(), i.clone(), entry, ind.clone());
                } else {
                    self.le(original_types.clone(), i.clone());
                    self.nested_entry(block.clone(), c(0), entry, ind.clone());
                }
                self.premise(
                    0,
                    Bus::NestedRecType,
                    Self::with(
                        &maps,
                        [i.clone(), rec_id.clone(), ni.clone(), nctors.clone()],
                    ),
                );
                let spec = self.s.digest("spec");
                self.need(
                    Bus::NestedOuter,
                    Self::with(
                        &context,
                        [i.clone(), offset.clone(), total.clone()]
                            .into_iter()
                            .chain(spec.clone()),
                    ),
                );
                let (next_offset, next_spec) = if original {
                    // Type `i`'s constructors are the specification's at this offset.
                    let ctor_spec = self.s.digest("ctor_spec");
                    let ctor_ax = self.s.input("ctor-axioms");
                    self.premise(
                        1,
                        Bus::NestedCtorSpec,
                        Self::with(
                            &self.nested_block_context(),
                            [i.clone(), offset.clone(), nctors.clone(), nctors.clone()]
                                .into_iter()
                                .chain(ctor_spec.clone())
                                .chain([ctor_ax]),
                        ),
                    );
                    let next = self.s.compress(&self.g, spec, ctor_spec);
                    (offset.clone() + nctors.clone(), next)
                } else {
                    (offset.clone(), spec)
                };
                self.s.provide_once(
                    Bus::NestedOuter,
                    Self::with(
                        &context,
                        [i.clone() + c(1), next_offset, total + nctors.clone()]
                            .into_iter()
                            .chain(next_spec),
                    ),
                    self.g.clone(),
                );
                self.need(Bus::SlotPrivate, [rec_id.clone(), c(0)]);
                let rec = slot(&mut self.s, &self.g, rec_id.clone());
                self.premise(
                    if original { 2 } else { 1 },
                    Bus::Check,
                    [rec.ty.clone(), self.n("S")],
                );
                self.nested_stage_slot(rec_id.clone());
                let rec_fields = [
                    rec.u.clone(),
                    np.clone(),
                    ni.clone(),
                    count.clone(),
                    nminors.clone(),
                    c(0),
                    nctors.clone(),
                ];
                self.interface_fields(rec_id.clone(), [c(2), i.clone(), c(0)], &rec_fields, c(0));
                let rec_ty: D = self.s.record(Bus::ExprHash, rec.ty.clone(), &self.g);
                let seed = self.s.tagged(
                    &self.g,
                    tag::INFO_REC,
                    &rec_fields,
                    &[rec.name.clone(), rec_ty],
                );
                self.s.provide_once(
                    Bus::NestedInner,
                    Self::with(
                        &context,
                        [i.clone(), c(0), offset.clone()].into_iter().chain(seed),
                    ),
                    self.g.clone(),
                );
                let rules = self.s.digest("rules");
                self.need(
                    Bus::NestedInner,
                    Self::with(
                        &context,
                        [i.clone(), nctors.clone(), offset.clone()]
                            .into_iter()
                            .chain(rules.clone()),
                    ),
                );
                let source = slot(&mut self.s, &self.g, ind.clone());
                self.lt(c(0), source.rank.clone());
                let name = if original {
                    self.s.tagged(
                        &self.g,
                        tag::NAME_STR,
                        &[c(3), c(REC[0]), c(REC[1]), c(REC[2])],
                        std::slice::from_ref(&source.name),
                    )
                } else {
                    self.auxiliary_recursor_name(i.clone() - original_types + c(1), &source.name)
                };
                self.s.digest_eq(&self.g, &rec.name, &name);
                self.conclusion(
                    Bus::RecData,
                    [rec_id.clone(), np.clone() + count + nminors, ni.clone()],
                );
                self.publish_family_member(rec_id, rec, 2, c(0), &root, rules);
                if original {
                    self.need(Bus::SlotPrivate, [ind.clone(), c(0)]);
                    self.eq(source.kind.clone(), c(IND));
                    self.eq(source.u.clone(), u.clone());
                    self.need(
                        Bus::FamilyType,
                        [block, ind.clone(), self.rank.clone(), first],
                    );
                    self.need(Bus::ScopeClear, [source.ty.clone(), hidden]);
                    let ind_fields = [u, np.clone(), ni.clone(), nctors.clone(), is_rec.clone()];
                    self.interface_fields(ind.clone(), [c(0), i, c(0)], &ind_fields, c(0));
                    let ty = self.s.record(Bus::ExprHash, source.ty.clone(), &self.g);
                    let info = self.s.tagged(
                        &self.g,
                        tag::INFO_IND,
                        &ind_fields,
                        &[source.name.clone(), ty],
                    );
                    self.conclusion(Bus::IndData, [ind.clone(), np, ni, nctors, is_rec]);
                    self.publish_family_member(ind, source, 0, c(0), &root, info);
                }
            }
            "ctor" | "rule" => {
                let [j, rec_id, ctor_id, nfields, rhs] =
                    ["j", "r", "k", "nfields", "rhs"].map(|key| self.n(key));
                self.premise(
                    0,
                    Bus::NestedRecRule,
                    Self::with(
                        &maps,
                        [
                            i.clone(),
                            rec_id.clone(),
                            j.clone(),
                            ctor_id.clone(),
                            nfields.clone(),
                            rhs.clone(),
                        ],
                    ),
                );
                if form == "ctor" {
                    self.lt(i.clone(), original_types);
                    self.nested_entry(
                        public_ctors,
                        offset.clone() + j.clone(),
                        self.n("entry"),
                        ctor_id.clone(),
                    );
                } else {
                    self.le(original_types, i.clone());
                }
                let address = self.s.record(Bus::Address, ctor_id.clone(), &self.g);
                self.interface_rule(
                    [
                        rec_id.clone(),
                        j.clone(),
                        ctor_id.clone(),
                        nfields.clone(),
                        rhs.clone(),
                    ],
                    c(0),
                );
                self.premise(1, Bus::Check, [rhs.clone(), self.n("S")]);
                self.need(Bus::ExprPrivate, [rhs.clone(), c(0)]);
                let rhs_digest = self.s.record(Bus::ExprHash, rhs.clone(), &self.g);
                let rule = self.s.tagged(
                    &self.g,
                    tag::REC_RULE,
                    std::slice::from_ref(&nfields),
                    &[address, rhs_digest],
                );
                self.give(
                    Bus::RecItem,
                    [rec_id, j.clone()].into_iter().chain(rule.clone()),
                );
                self.family_expression_axioms(rhs);
                let previous = self.s.digest("previous");
                self.need(
                    Bus::NestedInner,
                    Self::with(
                        &context,
                        [i.clone(), j.clone(), offset.clone()]
                            .into_iter()
                            .chain(previous.clone()),
                    ),
                );
                let next = self.s.compress(&self.g, previous, rule);
                self.s.provide_once(
                    Bus::NestedInner,
                    Self::with(
                        &context,
                        [i.clone(), j.clone() + c(1), offset]
                            .into_iter()
                            .chain(next),
                    ),
                    self.g.clone(),
                );
                if form == "ctor" {
                    self.need(Bus::SlotPrivate, [ctor_id.clone(), c(0)]);
                    let ctor = slot(&mut self.s, &self.g, ctor_id.clone());
                    self.eq(ctor.kind.clone(), c(CTOR));
                    self.eq(ctor.u.clone(), u.clone());
                    self.premise(2, Bus::Check, [ctor.ty.clone(), self.n("ctor_S")]);
                    self.nested_stage_slot(ctor_id.clone());
                    self.need(Bus::ScopeClear, [ctor.ty.clone(), hidden]);
                    let ty = self.s.record(Bus::ExprHash, ctor.ty.clone(), &self.g);
                    let ctor_fields = [u, np.clone(), nfields.clone()];
                    self.interface_fields(
                        ctor_id.clone(),
                        [c(1), self.n("i"), j.clone()],
                        &ctor_fields,
                        c(0),
                    );
                    let info = self.s.tagged(
                        &self.g,
                        tag::INFO_CTOR,
                        &ctor_fields,
                        &[ctor.name.clone(), ty],
                    );
                    self.conclusion(Bus::CtorData, [ctor_id.clone(), np, nfields]);
                    self.publish_family_member(ctor_id, ctor, 1, j, &root, info);
                }
            }
            _ => unreachable!("nested publication rule {form}"),
        }
    }

    /// `NAME_STR [5 or 6; r, e, c, _, digits]; prefix`: the name `prefix.rec_k` of the k-th
    /// auxiliary recursor for `1 <= k <= 99` (`docs/hashing.md` section 8). The decimal digits
    /// are witness columns, each range-checked to `0..=9`, without a leading zero.
    fn auxiliary_recursor_name(&mut self, k: E, prefix: &D) -> D {
        let two = self.s.flag(&self.g, "rec-two-digits");
        let [tens, ones] = ["rec-tens", "rec-ones"].map(|key| self.s.input(key));
        for digit in [tens.clone(), ones.clone()] {
            self.s.lookup(Bus::Range, [digit.clone()], self.g.clone());
            self.s
                .lookup(Bus::Range, [digit + c((1 << 16) - 10)], self.g.clone());
        }
        // One digit: `tens = 0`. Two digits: `tens >= 1`, so the spelling has no leading zero.
        self.s.eq(self.g.clone() - two.clone(), tens.clone(), c(0));
        let leading = self.s.and(two.clone(), tens.clone() - c(1));
        self.s.lookup(Bus::Range, [leading], self.g.clone());
        self.eq(k, tens.clone().scale(10) + ones.clone());
        let first = c(DIGIT) + ones.clone() + self.s.and(two.clone(), tens - ones.clone());
        let second = self.s.and(two.clone(), ones + c(DIGIT));
        self.s.tagged(
            &self.g,
            tag::NAME_STR,
            &[
                c(5) + two,
                c(REC[0]),
                c(REC[1]),
                c(REC[2]),
                c('_' as u32),
                first,
                second,
            ],
            std::slice::from_ref(prefix),
        )
    }
}
