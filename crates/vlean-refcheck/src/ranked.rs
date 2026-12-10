use rustc_hash::{FxHashMap, FxHashSet};
use vlean_cert::{ArrayNode, ExprNode, Id, LevelNode, RuleInstance, SlotKind, SlotRole};
use vlean_hash as hash;

use crate::digest::Digests;
mod constructor;
mod family;
mod guard;
mod natural;
mod nested;
pub(crate) use nested::{seed_publication, Seeds};
mod projection;
mod quotient;
mod string;
mod structure;
use crate::structural::{Fact as StructuralFact, LevelShape, Structural};
use crate::{canonical, natural, number, require, Error, Result, Stores};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub(crate) enum Fact {
    Check(Id, Id),
    Infer(Id, Id),
    Red(Id, Id),
    /// `DefEq(a, b, m)`: `m = 1` holds in the kernel's eager-reduction mode, `m = 0` outside it.
    DefEq(Id, Id, u64),
    Leq(Id, u64, Id, u64),
    LevelArraysEqual(Id, Id),
    ConstType(Id, u64, Id),
    ConstValue(Id, Id),
    RecData(Id, u64, u64),
    RecK(Id, u64),
    IndData(Id, [u64; 4]),
    CtorData(Id, u64, u64),
    ProjCursor([u64; 5], Id, Id),
    ProjResult([u64; 7]),
    EtaFields(Id, Id, Id, u64),
    ProjectionGuard([Id; 5]),
    FieldPrefix(Id, u64, u64, Id),
    IotaCertificate([Id; 10]),
    PeelArgs(u64, Id, Id, Id),
    FormerPositive(Id),
    ParameterPairs(Id, Id),
    EtaMajor(Id, Id),
    StringList(Id, u64, Id),
    StringExpansion(Id, Id),
    EtaData(Id),
    Admitted(Id),
    FamilyType(Id, Id, u64),
    FamilyFields(Id, Id, Id, Id, Id, u64),
    FamilyHyps([u64; 7], Id, Id, Id, Id, Id, u64),
    OpenTele(Id, Id, Id, u64, u64, Id, Id, Id),
    NestedCopy([u64; 6]),
    NestedSite([u64; 6]),
    NestedMiss(Id, Id),
    NestedExpand([u64; 5], Id, Id, u64, u64),
    NestedTypeGroup([u64; 10], vlean_cert::Digest, u64),
    NestedCtorCopies([u64; 6], u64),
    NestedCtorList(Id, Id, Id),
    NestedVisit([u64; 9], [u64; 10]),
    NestedScan([u64; 9], [u64; 4]),
    NestedCompiled([u64; 9]),
    NestedRestore([u64; 8], Id, Id, Id),
    NestedRestored([u64; 8], u64, Id, Id),
    FamilySeal([u64; 9]),
    RecursorRuleCheck([Id; 6]),
    DirectRuleCheck([Id; 5]),
    PrivateRecItem([u64; 5]),
    NestedMaps([u64; 9], [u64; 8], [u64; 7], u64, Id),
    NestedTemplatesChecked(Id, Id),
    NestedRecType([u64; 9], [u64; 8], [u64; 9], [u64; 4]),
    NestedRecRule([u64; 9], [u64; 8], [u64; 9], [u64; 6]),
    NestedCtorSpec([u64; 9], [u64; 4], vlean_cert::Digest),
    NestedBlockSpec([u64; 9], [u64; 2], vlean_cert::Digest),
    NestedRoot([u64; 9], vlean_cert::Digest),
    Stuck(Id, u64),
    NatSafe(Id, Id),
    Normal(Id, u64),
}

/// The seal that completed an admission interval `(block, last rank)`. Family and nested
/// seals carry different fields; each consumer requires the kind it reads.
pub(crate) enum Completion {
    Family(RuleInstance),
    Nested(RuleInstance),
}

impl Completion {
    fn first(&self) -> u64 {
        match self {
            Self::Family(row) | Self::Nested(row) => number(&row.fields, "first"),
        }
    }
}

#[derive(Default)]
pub(crate) struct Facts {
    judgments: FxHashSet<(Fact, u64)>,
    fields: FxHashMap<(Id, Id, Id), u64>,
    spans: FxHashSet<(Id, u64, u64)>,
    completed: FxHashMap<(Id, u64), Completion>,
    family_members: FxHashMap<(Id, u64, u64), RuleInstance>,
    family_ctors: FxHashMap<(Id, u64, u64, u64), family::Constructor>,
    rec_items: FxHashSet<(Id, u64, hash::Digest)>,
    recursive_blocks: FxHashSet<(Id, u64)>,
    private_families: FxHashSet<(Id, u64)>,
    /// The accumulated block axiom set of each nested specification fact.
    spec_axioms: FxHashMap<Fact, nested::AxiomList>,
    /// Balance of the same-rank nested publication chain links (`nested::Link`).
    links: FxHashMap<nested::Link, i64>,
    nested_names: FxHashMap<(Id, vlean_cert::Digest), Id>,
    /// Provisional constant types are discharged by the nested publication chain.
    stage_uses: FxHashSet<[u64; 4]>,
    stage_slots: FxHashSet<[u64; 4]>,
}

impl Facts {
    pub fn reserve_span(&mut self, owner: Id, first: u64, last: u64) {
        self.spans.insert((owner, first, last));
    }

    // Indexed before replay. Every indexed completion still has to pass replay.
    pub fn mark_completion(&mut self, row: &RuleInstance, last: u64) -> Result<()> {
        let owner = number(&row.fields, "block");
        let completion = match row.rule.as_str() {
            "adm-family-block" => Completion::Family(row.clone()),
            "adm-nested-block" => Completion::Nested(row.clone()),
            _ => return Err(Error("row is not an inductive completion".into())),
        };
        require(
            self.completed.insert((owner, last), completion).is_none(),
            "duplicate inductive completion",
        )
    }

    /// The `adm-family-block` row sealing `(block, last)`. A nested seal does not complete a
    /// family member or constructor.
    fn family_seal(&self, block: Id, last: u64) -> Result<&RuleInstance> {
        match self.completed.get(&(block, last)) {
            Some(Completion::Family(row)) => Ok(row),
            Some(Completion::Nested(_)) => Err(Error(
                "inductive member is sealed by a nested block, not a family block".into(),
            )),
            None => Err(Error("missing completion for inductive member".into())),
        }
    }

    pub fn register_family_member(&mut self, row: &RuleInstance, rank: u64) -> Result<()> {
        let n = |field| number(&row.fields, field);
        require(
            self.family_members
                .insert((n("block"), rank, n("i")), row.clone())
                .is_none(),
            "duplicate inductive member",
        )
    }

    pub fn import_type(&mut self, id: Id, u: u64, ty: Id) {
        self.judgments.insert((Fact::ConstType(id, u, ty), 0));
    }

    pub fn import_value(&mut self, id: Id, value: Id) {
        self.judgments.insert((Fact::ConstValue(id, value), 0));
    }

    pub fn recursor(&mut self, id: Id, prefix: u64, indices: u64, rank: u64) {
        self.judgments
            .insert((Fact::RecData(id, prefix, indices), rank));
    }

    pub fn rec_item(&mut self, id: Id, index: u64, digest: hash::Digest) {
        self.rec_items.insert((id, index, digest));
    }

    pub fn rec_k(&mut self, id: Id, params: u64, rank: u64) {
        self.judgments.insert((Fact::RecK(id, params), rank));
    }

    pub fn inductive(&mut self, id: Id, data: [u64; 4], rank: u64) {
        self.judgments.insert((Fact::IndData(id, data), rank));
    }

    pub fn constructor(&mut self, id: Id, params: u64, fields: u64, rank: u64) {
        self.judgments
            .insert((Fact::CtorData(id, params, fields), rank));
    }

    fn boundary_fact(opening: &vlean_cert::Judgment) -> Fact {
        use vlean_cert::JudgmentKind::*;
        let (l, r) = (opening.left, opening.right);
        match opening.kind {
            Check => Fact::Check(l, r),
            Infer => Fact::Infer(l, r),
            Red => Fact::Red(l, r),
            DefEq => Fact::DefEq(l, r, 1),
            LvlLeq => Fact::Leq(l, opening.kl, r, opening.kr),
        }
    }

    /// An imported `DefEq` judgment holds in both modes: only a strict fact is exported.
    pub fn import_judgment(&mut self, opening: &vlean_cert::Judgment) {
        let fact = Self::boundary_fact(opening);
        if let Fact::DefEq(a, b, _) = fact {
            self.judgments.insert((Fact::DefEq(a, b, 0), 0));
        }
        self.judgments.insert((fact, 0));
    }

    pub fn derived_judgment(&self, opening: &vlean_cert::Judgment, rank: u64) -> Result<()> {
        require(
            rank > 0,
            "judgment export requires a positive provider rank",
        )?;
        require(
            self.judgments
                .contains(&(Self::boundary_fact(opening), rank)),
            "missing exact judgment export provider",
        )
    }

    pub fn admitted(&self, id: Id, rank: u64) -> bool {
        self.judgments.contains(&(Fact::Admitted(id), rank))
    }

    pub fn recursor_check(&self, fact: Fact, rank: u64) -> Result<()> {
        require(
            self.judgments.contains(&(fact, rank)),
            "missing generated recursor computation check",
        )
    }
    pub fn ctor_field(&self, ind: Id, ctor: Id, domain: Id, rank: u64) -> Result<()> {
        require(
            self.fields
                .get(&(ind, ctor, domain))
                .is_some_and(|&r| r < rank),
            "missing prior constructor field check",
        )
    }

    pub fn validate(
        &mut self,
        row: &RuleInstance,
        rank: u64,
        stores: &mut Stores<'_>,
        structural: &Structural,
        hashes: &mut Digests<'_>,
    ) -> Result<()> {
        let replay = Replay {
            row,
            rank,
            stores,
            structural,
            facts: self,
        };
        let name = row.rule.as_str();
        let conclusion = if name.starts_with("lvleqa-") {
            replay.levels()?
        } else if let Some(form) = name.strip_prefix("geq-") {
            replay.geq(form)?
        } else if name.starts_with("check-") || name.starts_with("infer-") {
            replay.typing(hashes)?
        } else if name.starts_with("red-") {
            replay.reduction(hashes)?
        } else if name.starts_with("defeq-") {
            replay.equality(hashes)?
        } else if name.starts_with("stuck-") {
            replay.stuck(hashes)?
        } else if name.starts_with("nat-safe-") {
            replay.nat_safe()?
        } else if let Some(form) = name.strip_prefix("normal-") {
            replay.normal(form)?
        } else if name.starts_with("string-") {
            replay.string_rule(hashes)?
        } else if name.starts_with("proj-cursor-") {
            replay.projection_cursor()?
        } else if name.starts_with("proj-result-") {
            replay.projection_result()?
        } else if name.starts_with("projection-guard-") {
            replay.projection_guard()?
        } else if name.starts_with("field-prefix-") {
            replay.field_prefix()?
        } else if name.starts_with("iota-certificate") {
            replay.iota_certificate()?
        } else if name.starts_with("peel-") {
            replay.peel_args()?
        } else if name == "former-positive" {
            replay.former_positive()?
        } else if name.starts_with("parameter-pairs-") {
            replay.parameter_pairs()?
        } else if name.starts_with("eta-fields-") {
            replay.eta_fields()?
        } else if name == "eta-major" {
            replay.eta_major()?
        } else if name == "eta-data" {
            replay.eta_data()?
        } else if name.starts_with("nested-copy-") {
            replay.nested_copy(name.ends_with("-ctor"))?
        } else if name.starts_with("nested-miss-") {
            replay.nested_miss(name == "nested-miss-constant")?
        } else if let Some(form) = name.strip_prefix("nested-expand-") {
            replay.nested_expand(form, hashes)?
        } else if name.starts_with("nested-group-") {
            replay.nested_type_group(name == "nested-group-step")?
        } else if let Some(form) = name.strip_prefix("nested-ctors-") {
            replay.nested_ctor_list(form)?
        } else if let Some(form) = name.strip_prefix("nested-visit-") {
            replay.nested_visit(form)?
        } else if let Some(form) = name.strip_prefix("nested-scan-") {
            replay.nested_scan(form)?
        } else if let Some(form) = name.strip_prefix("nested-restore-") {
            replay.nested_restore(form)?
        } else if name == "nested-map-seal" {
            replay.nested_map()?
        } else if name.starts_with("nested-template-") {
            replay.nested_check_templates(name == "nested-template-snoc")?
        } else if name.starts_with("nested-recursor-") {
            replay.nested_recursor(name == "nested-recursor-rule", hashes)?
        } else if let Some(form) = name.strip_prefix("nested-spec-") {
            let (fact, axioms) = replay.nested_spec(form, hashes)?;
            let previous = self.spec_axioms.insert(fact, axioms.clone());
            require(
                previous.is_none_or(|previous| previous == axioms),
                "nested specification fact with two different axiom sets",
            )?;
            fact
        } else if name.starts_with("nested-site-") {
            replay.nested_site(name)?
        } else if matches!(name, "open-tele-nil" | "open-tele-snoc") {
            replay.telescope()?
        } else if name == "ctor-field" {
            let key = replay.check_ctor_field()?;
            self.fields.entry(key).or_insert(rank);
            return Ok(());
        } else if name.starts_with("family-hyps-") {
            replay.family_hyps()?
        } else if name.starts_with("family-fields-") {
            replay.family_fields()?
        } else if name == "adm-family-type" {
            let (id, fact) = replay.family_type()?;
            let slot = stores.slots.get(id)?;
            self.judgments
                .insert((Fact::ConstType(id, slot.u, slot.ty), rank));
            fact
        } else if matches!(name, "recursor-rule" | "recursor-direct-rule") {
            replay.recursor_check(name == "recursor-direct-rule")?
        } else if name == "family-ctor" {
            let (owner, i, j, member) = replay.family_constructor()?;
            let ready = replay.n("ready");
            let id = member.slot;
            let rec = replay.n("r");
            let rhs = replay.n("rhs");
            let fields = stores.expression_arrays.get(replay.n("fields"))?.len;
            let params = stores.expression_arrays.get(replay.n("params"))?.len;
            let recursive = replay.n("is_rec") == 1;
            let item = rec_rule(stores, hashes, id, rhs, fields)?;
            self.rec_item(rec, j, item);
            if stores.slots.get(id)?.role.is_private() {
                self.judgments
                    .insert((Fact::PrivateRecItem([rec, j, id, fields, rhs]), rank));
            }
            self.constructor(id, params, fields, rank);
            if recursive {
                self.recursive_blocks.insert((owner, rank));
            }
            let slot = stores.slots.get(id)?;
            require(
                self.family_ctors
                    .insert((owner, rank, i, j), member)
                    .is_none(),
                "duplicate inductive constructor proof",
            )?;
            self.judgments
                .insert((Fact::ConstType(id, slot.u, slot.ty), rank));
            self.stage_slots.insert([owner, id, ready, rank]);
            Fact::Admitted(id)
        } else if name == "adm-family-block" {
            let expected = stores.axioms.get(replay.n("ax"))?.digest;
            let (roots, generated, private) = replay.family_block()?;
            let inferred = stores.axiom_union(&roots, None)?;
            require(
                hash::to_u32s(&inferred) == expected,
                "inductive block axiom set mismatch",
            )?;
            let mut check = generated;
            check.push(number(&row.fields, "ax"));
            let included = stores.axiom_union(&check, None)?;
            require(
                hash::to_u32s(&included) == expected,
                "recursor uses an axiom outside its block",
            )?;
            let n = |key| number(&row.fields, key);
            let block = n("block");
            if private {
                require(
                    self.private_families.insert((block, rank)),
                    "duplicate private family",
                )?;
            }
            Fact::FamilySeal([
                block,
                n("rec_entries"),
                stores.level_arrays.get(n("shifted"))?.len,
                stores.expression_arrays.get(n("params"))?.len,
                stores.expression_arrays.get(block)?.len,
                stores.expression_arrays.get(n("minors"))?.len,
                u64::from(self.recursive_blocks.contains(&(block, rank))),
                n("large"),
                u64::from(private),
            ])
        } else if name == "adm-family" {
            let ids = replay.family_admission()?;
            let rec = replay.n("r");
            let stage_key = [replay.n("block"), rec, replay.n("ready"), rank];
            let prefix = stores.expression_arrays.get(replay.n("prefix"))?.len;
            let indices = stores.expression_arrays.get(replay.n("indices"))?.len;
            let params = stores.expression_arrays.get(replay.n("params"))?.len;
            let ctors = stores.expression_arrays.get(replay.n("ctors"))?.len;
            let recursive = u64::from(self.recursive_blocks.contains(&(replay.n("block"), rank)));
            let k = replay.n("has_k");
            self.stage_slots.insert(stage_key);
            self.inductive(ids[0], [params, indices, ctors, recursive], rank);
            self.recursor(rec, prefix, indices, rank);
            if k == 1 {
                self.rec_k(rec, params, rank);
            }
            for id in ids {
                let slot = stores.slots.get(id)?;
                self.judgments
                    .insert((Fact::ConstType(id, slot.u, slot.ty), rank));
                self.judgments.insert((Fact::Admitted(id), rank));
            }
            return Ok(());
        } else if name == "adm-empty" {
            let ids = replay.empty_admission()?;
            let first = replay.n("first");
            self.inductive(ids[0], [0; 4], rank);
            self.recursor(ids[1], 1, 0, rank);
            for id in ids {
                self.stage_slots.insert([0, id, first, rank]);
                let slot = stores.slots.get(id)?;
                self.judgments
                    .insert((Fact::ConstType(id, slot.u, slot.ty), rank));
                self.judgments.insert((Fact::Admitted(id), rank));
            }
            return Ok(());
        } else if matches!(name, "adm-direct" | "adm-direct-prop") {
            let block = &hashes.direct_blocks[&replay.n("c")];
            let first = replay.n("first");
            let owner = replay.n("ctors");
            replay.direct_span(owner)?;
            replay.check_recursor_type(stores.slots.get(block.recursor)?.ty, 0)?;
            block.validate(stores, structural, self, first, rank)?;
            for (id, _, _) in block.address_roles() {
                self.stage_slots.insert([owner, id, first, rank]);
                let slot = stores.slots.get(id)?;
                self.judgments
                    .insert((Fact::ConstType(id, slot.u, slot.ty), rank));
                self.judgments.insert((Fact::Admitted(id), rank));
            }
            let rec = block.recursor;
            let recursive = u64::from(block.constructors.iter().any(|c| c.recursive));
            self.inductive(
                block.inductive,
                [0, 0, block.constructors.len() as u64, recursive],
                rank,
            );
            if block.k() {
                self.rec_k(rec, 0, rank);
            }
            let rules: Vec<_> = block
                .constructors
                .iter()
                .map(|c| (c.slot, c.rhs, u64::from(c.recursive || c.field.is_some())))
                .collect();
            self.recursor(rec, 1 + rules.len() as u64, 0, rank);
            for (j, (ctor, rhs, fields)) in rules.into_iter().enumerate() {
                self.rec_item(rec, j as u64, rec_rule(stores, hashes, ctor, rhs, fields)?);
                self.constructor(ctor, 0, fields, rank);
            }
            return Ok(());
        } else if name == "nested-stage" {
            let (fact, key) = replay.nested_stage()?;
            self.stage_uses.insert(key);
            fact
        } else if name == "adm-nested-block" {
            let publication = replay.nested_seal()?;
            let (shadows, private_rank) = (replay.n("shadows"), replay.n("private_rank"));
            require(
                self.private_families.remove(&(shadows, private_rank)),
                "nested admission must consume one private family",
            )?;
            return self.finish_publication(publication, rank, stores, hashes);
        } else if let Some(form) = name.strip_prefix("nested-publish-") {
            let publication = replay.nested_publish(form, hashes)?;
            return self.finish_publication(publication, rank, stores, hashes);
        } else if let Some(form) = name.strip_prefix("adm-quot-") {
            let index = match form {
                "type" => 0,
                "mk" => 1,
                "lift" => 2,
                "ind" => 3,
                _ => unreachable!(),
            };
            let id = replay.quotient_admission(index, hashes)?;
            let slot = stores.slots.get(id)?;
            self.judgments
                .insert((Fact::ConstType(id, slot.u, slot.ty), rank));
            Fact::Admitted(id)
        } else if name.starts_with("adm-") {
            let id = replay.admission()?;
            let slot = stores.slots.get(id)?;
            let ty = stores.expressions.get(slot.ty)?.ax;
            let digest = match slot.value {
                Some(value) => {
                    stores.axiom_union(&[ty, stores.expressions.get(value)?.ax], None)?
                }
                None => {
                    let address = hashes.declaration(stores, id)?.address;
                    stores.axiom_union(&[ty], Some(address))?
                }
            };
            require(
                hash::to_u32s(&digest) == stores.axioms.get(slot.ax)?.digest,
                "admission axiom set mismatch",
            )?;
            self.judgments
                .insert((Fact::ConstType(id, slot.u, slot.ty), rank));
            if slot.kind == SlotKind::Definition {
                self.judgments.insert((
                    Fact::ConstValue(id, slot.value.expect("checked definition value")),
                    rank,
                ));
            }
            Fact::Admitted(id)
        } else {
            return Err(Error("unsupported ranked rule".into()));
        };
        match conclusion {
            Fact::Check(e, t) | Fact::Infer(e, t) | Fact::Red(e, t) | Fact::DefEq(e, t, _) => {
                require(
                    stores.expressions.get(e)?.lbr == 0 && stores.expressions.get(t)?.lbr == 0,
                    "judgment expression has loose bound variables",
                )?;
            }
            _ => (),
        }
        crate::dependencies::conclusion(conclusion, rank);
        self.judgments.insert((conclusion, rank));
        // A strict `DefEq` row also holds in eager-reduction mode.
        if let Fact::DefEq(a, b, 0) = conclusion {
            let strict = number(&row.fields, "strict");
            require(strict <= 1, "non-Boolean strict flag")?;
            if strict == 1 {
                let eager = Fact::DefEq(a, b, 1);
                crate::dependencies::conclusion(eager, rank);
                self.judgments.insert((eager, rank));
            }
        }
        Ok(())
    }
}

struct Replay<'a, 'cert> {
    row: &'a RuleInstance,
    rank: u64,
    stores: &'a Stores<'cert>,
    structural: &'a Structural,
    facts: &'a Facts,
}

fn rec_rule(
    stores: &Stores<'_>,
    hashes: &mut Digests<'_>,
    ctor: Id,
    rhs: Id,
    nfields: u64,
) -> Result<hash::Digest> {
    Ok(hash::rec_rule(&hash::RecRule {
        ctor: hashes.address(stores, ctor)?,
        nfields,
        rhs: hashes.expr(stores, rhs)?,
    })?)
}

const PREMISE_KEYS: [&str; 11] = [
    "premise_0_rank",
    "premise_1_rank",
    "premise_2_rank",
    "premise_3_rank",
    "premise_4_rank",
    "premise_5_rank",
    "premise_6_rank",
    "premise_7_rank",
    "premise_8_rank",
    "premise_9_rank",
    "premise_10_rank",
];

impl Replay<'_, '_> {
    fn direct_span(&self, owner: Id) -> Result<()> {
        require(
            self.facts
                .spans
                .contains(&(owner, self.n("first"), self.rank)),
            "missing direct inductive admission interval",
        )
    }

    fn check_recursor_type(&self, ty: Id, index: usize) -> Result<()> {
        let sort = self.n("rec_S");
        require(
            matches!(
                self.stores.expressions.get(sort)?.node,
                ExprNode::Sort { .. }
            ),
            "recursor type does not infer a sort",
        )?;
        self.premise(index, Fact::Check(ty, sort))
    }

    fn before_recursor_checks(&self, indices: std::ops::Range<usize>) -> Result<()> {
        for field in &PREMISE_KEYS[indices] {
            if self.row.fields.contains_key(*field) {
                require(
                    self.n(field) <= self.n("ready"),
                    "constructor or inductive telescope check uses the recursor staging interval",
                )?;
            }
        }
        Ok(())
    }

    fn recursor_check(&self, direct: bool) -> Result<Fact> {
        use StructuralFact::*;
        let n = |key| self.n(key);
        let need = |fact| self.structural.premise(fact);
        let [rec, prefix, indices, major, binders, rhs] =
            ["rec", "prefix", "indices", "major", "binders", "rhs"].map(n);
        let key = Fact::RecursorRuleCheck([rec, prefix, indices, major, binders, rhs]);
        let arrays = &self.stores.expression_arrays;
        if direct {
            let [entry, fields, count, nfields] = ["entry", "fields", "count", "nfields"].map(n);
            require(
                arrays.get(indices)?.len == 0
                    && arrays.get(prefix)?.len == count + 1
                    && arrays.get(fields)?.len == nfields,
                "incorrect direct recursor computation binders",
            )?;
            need(Concat(prefix, fields, binders))?;
            need(LocalsAfter(binders, 0))?;
            need(CloseLam(n("rhs_open"), binders, rhs))?;
            need(Apps(entry, fields, major))?;
            self.facts.recursor_check(key, self.rank)?;
            return Ok(Fact::DirectRuleCheck([rec, entry, rhs, count, nfields]));
        }
        let ExprNode::Const { levels, .. } = self.stores.expressions.get(rec)?.node else {
            return Err(Error("recursor application head must be a constant".into()));
        };
        need(Apps(rec, prefix, n("rec_applied")))?;
        need(Apps(n("rec_applied"), indices, n("at_indices")))?;
        self.expr(
            "lhs",
            ExprNode::App {
                function: n("at_indices"),
                argument: major,
            },
        )?;
        need(LInstS(rhs, levels, n("rhs_shifted")))?;
        need(LamTail(
            n("rhs_shifted"),
            arrays.get(binders)?.len,
            n("rhs_tail"),
        ))?;
        need(ArrayReverse(binders, n("reversed")))?;
        need(Inst(n("rhs_tail"), n("reversed"), 0, n("reduct")))?;
        self.premise(0, Fact::Infer(n("lhs"), n("expected")))?;
        self.premise(1, Fact::Infer(n("reduct"), n("actual")))?;
        self.optional_eq(2, n("actual"), n("expected"), 0)?;
        Ok(key)
    }

    fn n(&self, field: &str) -> u64 {
        number(&self.row.fields, field)
    }

    fn premise_rank(&self, index: usize) -> u64 {
        self.n(PREMISE_KEYS[index])
    }

    fn premise(&self, index: usize, fact: Fact) -> Result<()> {
        let rank = self.premise_rank(index);
        require(rank < self.rank, "premise rank must be strictly smaller")?;
        if self.facts.judgments.contains(&(fact, rank)) {
            crate::dependencies::ranked(fact, rank, index);
            Ok(())
        } else {
            Err(Error(format!(
                "missing ranked premise {index} {fact:?} at {rank}"
            )))
        }
    }

    fn optional_red(&self, index: usize, source: Id, result: Id) -> Result<()> {
        if source != result {
            self.premise(index, Fact::Red(source, result))?;
        }
        Ok(())
    }

    /// `DefEq(left, right, mode)` at `index`, omitted exactly when the ids are equal.
    fn optional_eq(&self, index: usize, left: Id, right: Id, mode: u64) -> Result<()> {
        if left != right {
            self.premise(index, Fact::DefEq(left, right, mode))?;
        }
        Ok(())
    }

    /// The mode of the premises of a `DefEq` rule row.
    fn strict(&self) -> u64 {
        self.n("strict")
    }

    fn expr(&self, field: &str, expected: ExprNode) -> Result<()> {
        if self.stores.expressions.get(self.n(field))?.node == expected {
            Ok(())
        } else {
            Err(Error(format!("expression {field} is not {expected:?}")))
        }
    }

    fn level(&self, field: &str, expected: LevelNode) -> Result<()> {
        if self.stores.levels.get(self.n(field))?.node == expected {
            Ok(())
        } else {
            Err(Error(format!("level {field} is not {expected:?}")))
        }
    }

    fn level_array(&self, field: &str, expected: ArrayNode) -> Result<()> {
        require(
            self.stores.level_arrays.get(self.n(field))?.node == expected,
            "level array shape mismatch",
        )
    }

    fn singleton(&self, entry: Id) -> Result<Id> {
        let nil = self.n("nil");
        let args = self.n("args");
        require(
            self.stores.expression_arrays.get(nil)?.node == ArrayNode::Nil
                && self.stores.expression_arrays.get(args)?.node
                    == ArrayNode::Snoc { prefix: nil, entry },
            "argument array is not the specified singleton",
        )?;
        Ok(args)
    }

    fn inst(&self, input: Id, args: Id, result: Id) -> Result<()> {
        self.structural
            .premise(StructuralFact::Inst(input, args, 0, result))
    }

    fn fresh(&self, field: &str, domain: Id, subjects: &[Id]) -> Result<Id> {
        let depth = self.n("d");
        for &subject in subjects {
            require(
                depth >= self.stores.expressions.get(subject)?.fvb,
                "free-variable level is not fresh",
            )?;
        }
        self.expr(
            field,
            ExprNode::Fvar {
                level: depth,
                ty: domain,
            },
        )?;
        self.singleton(self.n(field))
    }

    fn const_args(&self) -> Result<(Id, Id, u64)> {
        let slot = self.n("c");
        let levels = self.n("us");
        let arity = self.n("n");
        self.expr("e", ExprNode::Const { slot, levels })?;
        require(
            self.stores.level_arrays.get(levels)?.len == arity,
            "constant universe arity mismatch",
        )?;
        Ok((slot, levels, arity))
    }

    /// The kernel's `is_equivalent(u, v)`: equal ids, or equal normal forms.
    fn equivalent(&self, u: Id, v: Id, n: Id) -> Result<()> {
        if u != v {
            self.structural.premise(StructuralFact::LNorm(u, n))?;
            self.structural.premise(StructuralFact::LNorm(v, n))?;
        }
        Ok(())
    }

    fn levels(&self) -> Result<Fact> {
        use Fact::LevelArraysEqual;
        let n = |field| self.n(field);
        let rule = self.row.rule.as_str();
        if rule == "lvleqa-nil" {
            self.level_array("us", ArrayNode::Nil)?;
            self.level_array("vs", ArrayNode::Nil)?;
            return Ok(LevelArraysEqual(n("us"), n("vs")));
        }
        if rule == "lvleqa-snoc" {
            self.level_array(
                "us",
                ArrayNode::Snoc {
                    prefix: n("p"),
                    entry: n("u"),
                },
            )?;
            self.level_array(
                "vs",
                ArrayNode::Snoc {
                    prefix: n("p_prime"),
                    entry: n("v"),
                },
            )?;
            self.premise(0, LevelArraysEqual(n("p"), n("p_prime")))?;
            self.equivalent(n("u"), n("v"), n("n"))?;
            return Ok(LevelArraysEqual(n("us"), n("vs")));
        }
        Err(Error("unsupported universe rule".into()))
    }

    /// `LvlLeq(u, 0, v, 0)`: the kernel's `is_geq(v, u)`, by the branch of `is_geq_core` on
    /// `n1 = normalize(v)` and `n2 = normalize(u)` (`docs/rules.md` section 5).
    fn geq(&self, form: &str) -> Result<Fact> {
        use Fact::Leq;
        let n = |field| self.n(field);
        let (u, v) = (n("u"), n("v"));
        let norm = |l, out| self.structural.premise(StructuralFact::LNorm(l, out));
        let node = |id| self.stores.levels.get(id).map(|l| l.node.clone());
        let kind_is = |id, shape: fn(&LevelNode) -> bool| node(id).map(|l| shape(&l));
        let is_max = |l: &LevelNode| matches!(l, LevelNode::Max { .. });
        let is_imax = |l: &LevelNode| matches!(l, LevelNode::Imax { .. });
        let is_zero = |l: &LevelNode| matches!(l, LevelNode::Zero);
        match form {
            "eq" => {
                norm(v, n("n"))?;
                norm(u, n("n"))?;
            }
            "zero" => {
                norm(u, n("n2"))?;
                require(kind_is(n("n2"), is_zero)?, "right normal form is not zero")?;
            }
            _ => {
                let (n1, n2) = (n("n1"), n("n2"));
                norm(v, n1)?;
                norm(u, n2)?;
                match form {
                    "max-r" | "imax-r" => {
                        let (a, b) = (n("a"), n("b"));
                        let shape = if form == "max-r" {
                            LevelShape::Max
                        } else {
                            LevelShape::Imax
                        };
                        self.level("n2", shape.node(a, b))?;
                        self.premise(0, Leq(a, 0, n1, 0))?;
                        self.premise(1, Leq(b, 0, n1, 0))?;
                    }
                    "max-l" => {
                        let (a, b, chosen) = (n("a"), n("b"), n("c"));
                        require(!kind_is(n2, is_max)?, "right normal form is a maximum")?;
                        self.level("n1", LevelShape::Max.node(a, b))?;
                        require(chosen == a || chosen == b, "chosen side is not a child")?;
                        self.premise(0, Leq(n2, 0, chosen, 0))?;
                    }
                    "imax-l" => {
                        let (a, b) = (n("a"), n("b"));
                        require(
                            !kind_is(n2, is_max)? && !kind_is(n2, is_imax)?,
                            "right normal form is a maximum",
                        )?;
                        self.level("n1", LevelShape::Imax.node(a, b))?;
                        self.premise(0, Leq(n2, 0, b, 0))?;
                    }
                    "offset" | "succ" => {
                        let (b1, b2) = (n("b1"), n("b2"));
                        require(
                            !kind_is(n2, is_max)?
                                && !kind_is(n2, is_imax)?
                                && !kind_is(n1, is_imax)?,
                            "offset comparison is not reached",
                        )?;
                        let (k1, k2) = if form == "offset" {
                            (n("k1"), n("k2"))
                        } else {
                            (n("k"), n("k"))
                        };
                        self.structural
                            .premise(StructuralFact::LOffset(n1, b1, k1))?;
                        self.structural
                            .premise(StructuralFact::LOffset(n2, b2, k2))?;
                        if form == "offset" {
                            require(
                                (b1 == b2 || kind_is(b2, is_zero)?) && k2 <= k1,
                                "offset comparison fails",
                            )?;
                        } else {
                            require(k1 > 0, "successor comparison needs a positive offset")?;
                            self.premise(0, Leq(b2, 0, b1, 0))?;
                        }
                    }
                    _ => return Err(Error("unsupported universe rule".into())),
                }
            }
        }
        Ok(Leq(u, 0, v, 0))
    }

    fn implicit_pin(&self, id: Id) -> Result<()> {
        let ax = self.stores.slots.get(id)?.ax;
        require(
            self.stores.axioms.get(ax)?.digest == hash::to_u32s(&hash::axiom_set(&[])?),
            "implicit literal pin has a nonempty axiom set",
        )
    }

    fn literal_member(
        &self,
        hashes: &mut Digests<'_>,
        field: &str,
        address: hash::Digest,
        arity: u64,
        premise: usize,
    ) -> Result<()> {
        let id = self.n(field);
        require(
            hashes.address(self.stores, id)? == address,
            "incorrect literal package member",
        )?;
        self.implicit_pin(id)?;
        self.premise(
            premise,
            Fact::ConstType(id, arity, self.stores.slots.get(id)?.ty),
        )
    }

    fn typing(&self, hashes: &mut Digests<'_>) -> Result<Fact> {
        use Fact::{Check, ConstType, Infer};
        let n = |field| self.n(field);
        let (mode, form) = self.row.rule.split_once('-').expect("typing rule name");
        let checking = mode == "check";
        let typing = if checking { Check } else { Infer };
        let e = n("e");
        let ty = match form {
            "fvar" => {
                self.expr(
                    "e",
                    ExprNode::Fvar {
                        level: n("d"),
                        ty: n("A"),
                    },
                )?;
                n("A")
            }
            "sort" => {
                self.expr("e", ExprNode::Sort { level: n("l") })?;
                self.level("succ_l", LevelNode::Succ { level: n("l") })?;
                self.expr("T", ExprNode::Sort { level: n("succ_l") })?;
                n("T")
            }
            "const" => {
                let (slot, levels, arity) = self.const_args()?;
                self.premise(0, ConstType(slot, arity, n("t")))?;
                self.structural
                    .premise(StructuralFact::LInstS(n("t"), levels, n("T")))?;
                n("T")
            }
            "app" | "app-open" => {
                self.expr(
                    "e",
                    ExprNode::App {
                        function: n("f"),
                        argument: n("a"),
                    },
                )?;
                self.expr(
                    "P",
                    ExprNode::Pi {
                        domain: n("A"),
                        body: n("B"),
                    },
                )?;
                self.premise(0, typing(n("f"), n("F")))?;
                self.optional_red(1, n("F"), n("P"))?;
                if checking {
                    self.premise(2, Check(n("a"), n("A_prime")))?;
                    // `infer_app` compares in eager mode for an `eagerReduce _ _` argument.
                    let open = form == "app-open";
                    self.optional_eq(3, n("A_prime"), n("A"), u64::from(!open))?;
                    if open {
                        self.not_eager(n("a"), hashes)?;
                    }
                }
                self.inst(n("B"), self.singleton(n("a"))?, n("R"))?;
                n("R")
            }
            "lam" => {
                self.expr(
                    "e",
                    ExprNode::Lam {
                        domain: n("A"),
                        body: n("b"),
                    },
                )?;
                self.expr(
                    "P",
                    ExprNode::Pi {
                        domain: n("A"),
                        body: n("B"),
                    },
                )?;
                let args = self.fresh("x", n("A"), &[e])?;
                self.inst(n("b"), args, n("b_prime"))?;
                if checking {
                    self.premise(0, Check(n("A"), n("S")))?;
                    self.expr("sort_u", ExprNode::Sort { level: n("u") })?;
                    self.optional_red(1, n("S"), n("sort_u"))?;
                }
                self.premise(
                    if checking { 2 } else { 0 },
                    typing(n("b_prime"), n("B_prime")),
                )?;
                self.structural.premise(StructuralFact::Abs(
                    n("B_prime"),
                    args,
                    n("d"),
                    0,
                    n("B"),
                ))?;
                require(
                    self.stores.expressions.get(n("B"))?.fvb <= n("d"),
                    "abstraction result still contains a local free variable",
                )?;
                n("P")
            }
            "pi" => {
                self.expr(
                    "e",
                    ExprNode::Pi {
                        domain: n("A"),
                        body: n("b"),
                    },
                )?;
                self.expr("sort_u", ExprNode::Sort { level: n("u") })?;
                self.expr("sort_v", ExprNode::Sort { level: n("v") })?;
                self.structural
                    .premise(StructuralFact::LIMaxS(n("u"), n("v"), n("imax_uv")))?;
                self.expr(
                    "T",
                    ExprNode::Sort {
                        level: n("imax_uv"),
                    },
                )?;
                let args = self.fresh("x", n("A"), &[e])?;
                self.inst(n("b"), args, n("b_prime"))?;
                self.premise(0, typing(n("A"), n("S")))?;
                self.optional_red(1, n("S"), n("sort_u"))?;
                self.premise(2, typing(n("b_prime"), n("S_prime")))?;
                self.optional_red(3, n("S_prime"), n("sort_v"))?;
                n("T")
            }
            "let" => {
                self.expr(
                    "e",
                    ExprNode::Let {
                        ty: n("A"),
                        value: n("v"),
                        body: n("b"),
                    },
                )?;
                self.inst(n("b"), self.singleton(n("v"))?, n("b_prime"))?;
                if checking {
                    self.premise(0, Check(n("A"), n("S")))?;
                    self.expr("sort_u", ExprNode::Sort { level: n("u") })?;
                    self.optional_red(1, n("S"), n("sort_u"))?;
                    self.premise(2, Check(n("v"), n("V")))?;
                    self.optional_eq(3, n("V"), n("A"), 0)?;
                }
                self.premise(if checking { 4 } else { 0 }, typing(n("b_prime"), n("T")))?;
                n("T")
            }
            "check" if !checking => {
                self.premise(0, Check(e, n("T")))?;
                n("T")
            }
            "proj" => self.projection_type(typing)?,
            "nat" | "string" => {
                let slot = n("c");
                let levels = n("us");
                let address = match (form, &self.stores.expressions.get(e)?.node) {
                    ("nat", ExprNode::Nat { digits }) => {
                        require(
                            hash::nat_words(digits) <= u64::from(hash::NAT_MAX_WORDS),
                            "Nat literal too large",
                        )?;
                        hash::nat_address()
                    }
                    ("string", ExprNode::Str { .. }) => hash::string_address(),
                    _ => return Err(Error("literal kind does not match the typing rule".into())),
                };
                require(
                    self.stores.level_arrays.get(levels)?.node == ArrayNode::Nil
                        && hashes.address(self.stores, slot)? == address,
                    "incorrect primitive literal type",
                )?;
                self.implicit_pin(slot)?;
                self.premise(0, Fact::ConstType(slot, 0, n("t")))?;
                self.literal_member(
                    hashes,
                    "nat_zero",
                    hash::nat_constructor_address(false),
                    0,
                    1,
                )?;
                self.literal_member(
                    hashes,
                    "nat_succ",
                    hash::nat_constructor_address(true),
                    0,
                    2,
                )?;
                if form == "string" {
                    self.literal_member(
                        hashes,
                        "string_of_list",
                        hash::string_of_list_address(),
                        0,
                        3,
                    )?;
                    self.literal_member(hashes, "list_nil", hash::list_nil_address(), 1, 4)?;
                    self.literal_member(hashes, "list_cons", hash::list_cons_address(), 1, 5)?;
                    self.literal_member(hashes, "char_of_nat", hash::char_of_nat_address(), 0, 6)?;
                }
                self.expr("T", ExprNode::Const { slot, levels })?;
                n("T")
            }
            _ => return Err(Error("unsupported typing rule".into())),
        };
        Ok(typing(e, ty))
    }

    fn reduction(&self, hashes: &mut Digests<'_>) -> Result<Fact> {
        use Fact::{ConstType, ConstValue, Red};
        let n = |field| self.n(field);
        let e = n("e");
        let result = match self.row.rule.as_str() {
            "red-beta" => {
                self.expr(
                    "e",
                    ExprNode::App {
                        function: n("f"),
                        argument: n("a"),
                    },
                )?;
                self.expr(
                    "f",
                    ExprNode::Lam {
                        domain: n("A"),
                        body: n("b"),
                    },
                )?;
                self.inst(n("b"), self.singleton(n("a"))?, n("e_prime"))?;
                n("e_prime")
            }
            "red-zeta" => {
                self.expr(
                    "e",
                    ExprNode::Let {
                        ty: n("A"),
                        value: n("v"),
                        body: n("b"),
                    },
                )?;
                self.inst(n("b"), self.singleton(n("v"))?, n("e_prime"))?;
                n("e_prime")
            }
            "red-delta" => {
                let (slot, levels, arity) = self.const_args()?;
                require(
                    self.primitive_class(slot, hashes)? == 0,
                    "a pinned Nat primitive unfolds only through red-delta-nat",
                )?;
                self.premise(0, ConstValue(slot, n("v")))?;
                self.premise(1, ConstType(slot, arity, n("t")))?;
                require(
                    self.premise_rank(0) == self.premise_rank(1),
                    "delta constant-fact ranks disagree",
                )?;
                self.structural
                    .premise(StructuralFact::LInstS(n("v"), levels, n("e_prime")))?;
                n("e_prime")
            }
            "red-delta-nat-left" | "red-delta-nat-right" => self.delta_nat(hashes)?,
            "red-quot-lift" | "red-quot-ind" => {
                self.quotient_reduction(self.row.rule == "red-quot-lift", hashes)?
            }
            "red-iota" | "red-iota-succ" | "red-iota-k" | "red-iota-eta" | "red-iota-string" => {
                self.iota(hashes)?
            }
            "red-proj" | "red-proj-string" => self.projection_reduction()?,
            "red-nat-zero" | "red-nat-succ" | "red-nat-succ-lit" => {
                self.natural_constructor(hashes)?
            }
            "red-nat-gcd-left"
            | "red-nat-gcd-right"
            | "red-nat-land"
            | "red-nat-lor"
            | "red-nat-xor"
            | "red-nat-pow"
            | "red-nat-pow-base"
            | "red-nat-shift-left"
            | "red-nat-shift-right"
            | "red-nat-shift-left-zero"
            | "red-nat-shift-right-zero"
            | "red-nat-div"
            | "red-nat-mod"
            | "red-nat-div-zero"
            | "red-nat-mod-zero"
            | "red-nat-mul"
            | "red-nat-sub"
            | "red-nat-sub-trunc"
            | "red-nat-beq-true"
            | "red-nat-beq-less"
            | "red-nat-beq-greater"
            | "red-nat-add"
            | "red-nat-ble-true"
            | "red-nat-ble-false" => self.natural_reduction(hashes)?,
            "red-app" => {
                self.expr(
                    "e",
                    ExprNode::App {
                        function: n("f"),
                        argument: n("a"),
                    },
                )?;
                self.expr(
                    "e_prime",
                    ExprNode::App {
                        function: n("f_prime"),
                        argument: n("a"),
                    },
                )?;
                self.premise(0, Red(n("f"), n("f_prime")))?;
                n("e_prime")
            }
            "red-trans" => {
                self.premise(0, Red(e, n("e1")))?;
                self.premise(1, Red(n("e1"), n("e2")))?;
                n("e2")
            }
            _ => return Err(Error("unsupported reduction rule".into())),
        };
        Ok(Red(e, result))
    }

    fn former_positive(&self) -> Result<Fact> {
        let id = self.n("c");
        let s = self.stores.slots.get(id)?;
        self.premise(0, Fact::ConstType(id, s.u, s.ty))?;
        self.structural.premise(StructuralFact::PiTail(
            s.ty,
            self.n("depth"),
            self.n("tail"),
        ))?;
        self.expr("tail", ExprNode::Sort { level: self.n("l") })?;
        self.structural.premise(StructuralFact::Pos(self.n("l")))?;
        Ok(Fact::FormerPositive(id))
    }

    fn iota(&self, hashes: &mut Digests<'_>) -> Result<Id> {
        use StructuralFact::{Apps, Concat, LInstS, Spine};
        let n = |field| self.n(field);
        let (rec, ctor, us) = (n("r"), n("k"), n("us"));
        self.expr(
            "head",
            ExprNode::Const {
                slot: rec,
                levels: us,
            },
        )?;
        let slot = self.stores.slots.get(rec)?;
        require(
            slot.kind == SlotKind::Recursor && self.stores.level_arrays.get(us)?.len == slot.u,
            "iota recursor kind or universe count mismatch",
        )?;
        let len = |field| Ok::<_, Error>(self.stores.expression_arrays.get(n(field))?.len);
        self.premise(0, Fact::RecData(rec, len("prefix")?, len("indices")?))?;
        require(
            self.stores.expression_arrays.get(n("through_major"))?.node
                == (ArrayNode::Snoc {
                    prefix: n("before_major"),
                    entry: n("major"),
                }),
            "iota major premise is at a different position",
        )?;
        let ExprNode::Const {
            slot: actual,
            levels,
        } = self.stores.expressions.get(n("ctor_head"))?.node
        else {
            return Err(Error("iota major must have a constructor head".into()));
        };
        require(
            actual == ctor && self.stores.slots.get(ctor)?.kind == SlotKind::Constructor,
            "iota major must have a constructor head",
        )?;
        let fields = len("fields")?;
        let first = match self.row.rule.as_str() {
            "red-iota" => 2,
            "red-iota-succ" => 3,
            "red-iota-k" => 5,
            _ => 4,
        };
        self.premise(first, Fact::CtorData(ctor, len("ctor_prefix")?, fields))?;
        self.premise(first + 1, Fact::ConstType(rec, slot.u, slot.ty))?;
        require(
            self.premise_rank(first + 1) == self.premise_rank(0),
            "iota recursor type provider differs",
        )?;
        self.structural.premise(StructuralFact::PiTail(
            slot.ty,
            len("through_major")?,
            n("rec_tail"),
        ))?;
        if self.row.rule == "red-iota-k" {
            self.projection_sort(
                n("major_type"),
                ["major_sort_ty", "major_sort", "major_level"],
                first + 2,
                true,
            )?;
        } else {
            self.structural.premise(StructuralFact::CtorOf(
                ctor,
                n("family_slot"),
                n("ordinal"),
            ))?;
            match n("certificate") {
                0 => self.premise(first + 2, Fact::FormerPositive(n("family_slot")))?,
                1 => self.premise(
                    first + 2,
                    Fact::IotaCertificate([
                        rec,
                        us,
                        n("before_major"),
                        ctor,
                        n("family_slot"),
                        levels,
                        n("ctor_prefix"),
                        n("ctor_args"),
                        n("indices"),
                        self.premise_rank(first),
                    ]),
                )?,
                _ => return Err(Error("invalid iota certificate selector".into())),
            }
        }
        match self.row.rule.as_str() {
            "red-iota-k" => {
                require(
                    fields == 0 && n("j") == 0,
                    "K requires a single nullary constructor",
                )?;
                self.iota_k(rec, len("ctor_args")?, levels, len("indices")?)?;
            }
            "red-iota-string" => self.string_major(n("major"), n("major_reduced"), 1, 2)?,
            "red-iota-eta" => {
                // Structure eta applies to the major's `whnf`, not a constructor application.
                self.optional_red(1, n("major"), n("eta_target"))?;
                self.premise(2, Fact::EtaMajor(n("eta_target"), n("major_reduced")))?;
                self.premise(3, Fact::Stuck(n("eta_target"), 1))?;
            }
            _ => self.optional_red(1, n("major"), n("major_reduced"))?,
        }
        if matches!(self.row.rule.as_str(), "red-iota" | "red-iota-succ") {
            self.successor_major(ctor, hashes)?;
        }
        let rhs = n("rhs");
        require(
            !slot.role.is_private() && !self.stores.slots.get(ctor)?.role.is_private(),
            "iota requires a public recursor and constructor",
        )?;
        self.stores.public_expression(rhs)?;
        self.stores.declaration_expr(rhs, slot.u)?;
        let item = rec_rule(self.stores, hashes, ctor, rhs, fields)?;
        require(
            self.facts.rec_items.contains(&(rec, n("j"), item)),
            "iota rule does not open the recursor's computation rule",
        )?;
        for fact in [
            Spine(n("e"), n("head"), n("args")),
            Concat(n("prefix"), n("indices"), n("before_major")),
            Concat(n("through_major"), n("tail"), n("args")),
            Spine(n("major_reduced"), n("ctor_head"), n("ctor_args")),
            Concat(n("ctor_prefix"), n("fields"), n("ctor_args")),
            LInstS(rhs, us, n("rhs_shifted")),
            Apps(n("rhs_shifted"), n("prefix"), n("prefix_app")),
            Apps(n("prefix_app"), n("fields"), n("field_app")),
            Apps(n("field_app"), n("tail"), n("e_prime")),
        ] {
            self.structural.premise(fact)?;
        }
        Ok(n("e_prime"))
    }

    fn iota_k(&self, rec: Id, params: u64, levels: Id, index_count: u64) -> Result<()> {
        use StructuralFact::{Concat, CtorOf, Spine};
        let n = |field| self.n(field);
        self.premise(1, Fact::RecK(rec, params))?;
        require(
            self.premise_rank(0) == self.premise_rank(1),
            "K admission ranks disagree",
        )?;
        self.premise(2, Fact::Infer(n("major"), n("major_type")))?;
        self.optional_red(3, n("major_type"), n("family"))?;
        self.optional_eq(4, n("major"), n("major_reduced"), 1)?;
        let slot = n("family_slot");
        self.expr("family_head", ExprNode::Const { slot, levels })?;
        require(
            self.stores.slots.get(slot)?.kind == SlotKind::Inductive
                && self.stores.expression_arrays.get(n("family_indices"))?.len == index_count,
            "K major has a different inductive kind or number of indices",
        )?;
        // The major's type must be the recursor's own inductive, as in the
        // kernel's `to_cnstr_when_K`. The rule item already binds `k` to the
        // recursor; this binds `family_slot` to `k`.
        self.structural.premise(CtorOf(n("k"), slot, 0))?;
        self.structural
            .premise(Spine(n("family"), n("family_head"), n("family_args")))?;
        self.structural.premise(Concat(
            n("ctor_args"),
            n("family_indices"),
            n("family_args"),
        ))
    }

    fn delta_free(&self, subject: Id, head: Id, args: Id) -> Result<()> {
        self.structural
            .premise(StructuralFact::Spine(subject, head, args))?;
        if let ExprNode::Const { slot, .. } = self.stores.expressions.get(head)?.node {
            require(
                !matches!(
                    self.stores.slots.get(slot)?.kind,
                    SlotKind::Definition | SlotKind::Theorem
                ),
                "late equality has an unfoldable head",
            )?;
        }
        Ok(())
    }

    fn equality(&self, hashes: &mut Digests<'_>) -> Result<Fact> {
        use Fact::{DefEq, Infer, LevelArraysEqual, Red};
        let n = |field| self.n(field);
        let a = n("a");
        let rule = self.row.rule.as_str();
        let b = if rule == "defeq-eta" { n("f") } else { n("b") };
        let strict = self.strict();
        match rule {
            "defeq-string" => self.string_defeq(a, b, strict, hashes)?,
            "defeq-struct" => {
                self.delta_free(a, n("a_head"), n("a_args"))?;
                self.structure_equality(a, b, strict)?;
                self.premise(6, Fact::Normal(a, 2))?;
                self.premise(7, Fact::Normal(b, 2))?;
            }
            "defeq-proj" => {
                let shape = |target| ExprNode::Proj {
                    structure: n("c"),
                    index: n("i"),
                    target,
                };
                self.expr("a", shape(n("x")))?;
                self.expr("b", shape(n("y")))?;
                self.optional_eq(0, n("x"), n("y"), strict)?;
                self.premise(1, Fact::Normal(a, 1))?;
                self.premise(2, Fact::Normal(b, 1))?;
            }
            "defeq-unit" => {
                self.delta_free(a, n("a_head"), n("a_args"))?;
                self.delta_free(b, n("b_head"), n("b_args"))?;
                let (ind, ctor, params) = (n("c"), n("k"), n("params"));
                let slot = self.stores.slots.get(ind)?;
                let ExprNode::Const {
                    slot: actual,
                    levels,
                } = self.stores.expressions.get(n("head"))?.node
                else {
                    return Err(Error("unit-like type has no constant head".into()));
                };
                require(
                    actual == ind && self.stores.level_arrays.get(levels)?.len == slot.u,
                    "unit-like type has the wrong head or universe count",
                )?;
                let np = self.stores.expression_arrays.get(params)?.len;
                self.structural
                    .premise(StructuralFact::Spine(n("T"), n("head"), params))?;
                self.structural
                    .premise(StructuralFact::CtorOf(ctor, ind, 0))?;
                self.premise(0, Infer(a, n("A")))?;
                self.optional_red(1, n("A"), n("T"))?;
                self.premise(2, Fact::IndData(ind, [np, 0, 1, 0]))?;
                self.premise(3, Fact::CtorData(ctor, np, 0))?;
                self.premise(4, Infer(b, n("B")))?;
                self.optional_eq(5, n("T"), n("B"), strict)?;
                let check_lambda =
                    matches!(self.stores.expressions.get(b)?.node, ExprNode::Lam { .. })
                        && matches!(
                            self.stores.expressions.get(n("B"))?.node,
                            ExprNode::Pi { .. }
                        );
                require(
                    n("check_lambda") == u64::from(check_lambda),
                    "incorrect unit typing guard",
                )?;
                if check_lambda {
                    self.premise(8, Fact::Check(b, n("B")))?;
                }
                self.premise(6, Fact::Normal(a, 2))?;
                self.premise(7, Fact::Normal(b, 2))?;
            }
            "defeq-symm" => self.premise(0, DefEq(b, a, strict))?,
            "defeq-red" | "defeq-red-ev" => {
                self.premise(0, Red(a, n("a_prime")))?;
                self.optional_eq(1, n("a_prime"), b, strict)?;
                let end = n("a_prime") == b;
                if rule == "defeq-red" {
                    // Where the derivation ends, the kernel has `b` after `whnf_core`.
                    if end {
                        self.structural.premise(StructuralFact::Shape(b))?;
                    }
                } else {
                    self.reduction_sides(a, b, end, hashes)?;
                }
            }
            "defeq-delta-nat" => self.delta_open(a, b, hashes)?,
            "defeq-app" | "defeq-app-ev" => {
                self.expr(
                    "a",
                    ExprNode::App {
                        function: n("f"),
                        argument: n("x"),
                    },
                )?;
                self.expr(
                    "b",
                    ExprNode::App {
                        function: n("g"),
                        argument: n("y"),
                    },
                )?;
                self.optional_eq(0, n("f"), n("g"), strict)?;
                self.optional_eq(1, n("x"), n("y"), strict)?;
                if rule == "defeq-app" {
                    // `is_def_eq_app` runs after `whnf_core` left both sides unchanged.
                    self.structural.premise(StructuralFact::Shape(a))?;
                    self.structural.premise(StructuralFact::Shape(b))?;
                } else {
                    self.congruence_sides(a, b, hashes)?;
                }
            }
            "defeq-lam" | "defeq-pi" => {
                let node = if rule == "defeq-lam" {
                    |domain, body| ExprNode::Lam { domain, body }
                } else {
                    |domain, body| ExprNode::Pi { domain, body }
                };
                self.expr("a", node(n("A"), n("s")))?;
                self.expr("b", node(n("A_prime"), n("t")))?;
                self.optional_eq(0, n("A"), n("A_prime"), strict)?;
                let args = self.fresh("z", n("A"), &[a, b])?;
                self.inst(n("s"), args, n("s_prime"))?;
                self.inst(n("t"), args, n("t_prime"))?;
                self.optional_eq(1, n("s_prime"), n("t_prime"), strict)?;
                if rule == "defeq-lam" {
                    if n("s_prime") != n("t_prime") {
                        self.premise(2, Fact::Check(n("s_prime"), n("U")))?;
                        self.premise(3, Fact::Check(n("t_prime"), n("V")))?;
                    }
                    self.optional_eq(4, n("U"), n("V"), 0)?;
                }
            }
            "defeq-sort" => {
                let (u, v) = (n("u"), n("v"));
                self.expr("a", ExprNode::Sort { level: u })?;
                self.expr("b", ExprNode::Sort { level: v })?;
                self.structural.premise(StructuralFact::LNorm(u, n("n")))?;
                self.structural.premise(StructuralFact::LNorm(v, n("n")))?;
            }
            "defeq-const" => {
                self.expr(
                    "a",
                    ExprNode::Const {
                        slot: n("c"),
                        levels: n("us"),
                    },
                )?;
                self.expr(
                    "b",
                    ExprNode::Const {
                        slot: n("c"),
                        levels: n("vs"),
                    },
                )?;
                // Lazy delta unfolds definitions and theorems before comparing universes;
                // identical arguments are the structural `t == s` of `quick_is_def_eq`.
                require(
                    n("us") == n("vs")
                        || !matches!(
                            self.stores.slots.get(n("c"))?.kind,
                            SlotKind::Definition | SlotKind::Theorem
                        ),
                    "universe congruence of a constant the kernel unfolds",
                )?;
                self.premise(0, LevelArraysEqual(n("us"), n("vs")))?;
            }
            "defeq-eta" => {
                self.delta_free(b, n("f_head"), n("f_args"))?;
                require(
                    !matches!(self.stores.expressions.get(b)?.node, ExprNode::Lam { .. }),
                    "eta expansion needs a non-lambda side",
                )?;
                self.expr(
                    "a",
                    ExprNode::Lam {
                        domain: n("A"),
                        body: n("s"),
                    },
                )?;
                self.expr(
                    "P",
                    ExprNode::Pi {
                        domain: n("A_prime"),
                        body: n("B"),
                    },
                )?;
                self.premise(0, Infer(b, n("F")))?;
                self.optional_red(1, n("F"), n("P"))?;
                self.optional_eq(2, n("A"), n("A_prime"), strict)?;
                let args = self.fresh("z", n("A"), &[a, b])?;
                self.expr(
                    "y",
                    ExprNode::App {
                        function: b,
                        argument: n("z"),
                    },
                )?;
                self.inst(n("s"), args, n("s_prime"))?;
                self.optional_eq(3, n("s_prime"), n("y"), strict)?;
                self.premise(5, Fact::Check(n("s_prime"), n("U")))?;
                self.inst(n("B"), args, n("V"))?;
                self.optional_eq(6, n("U"), n("V"), 0)?;
                // `try_eta_expansion` runs on the result of the full `whnf_core`.
                self.premise(4, Fact::Normal(b, 2))?;
            }
            "defeq-irrel" => {
                let a_node = &self.stores.expressions.get(a)?.node;
                let b_node = &self.stores.expressions.get(b)?.node;
                require(
                    !matches!(
                        (a_node, b_node),
                        (ExprNode::Lam { .. }, ExprNode::Lam { .. })
                            | (ExprNode::Pi { .. }, ExprNode::Pi { .. })
                    ),
                    "proof irrelevance cannot precede comparison of matching binders",
                )?;
                self.premise(0, Infer(a, n("P")))?;
                self.premise(1, Infer(n("P"), n("S")))?;
                self.expr("sort_l", ExprNode::Sort { level: n("l") })?;
                self.optional_red(2, n("S"), n("sort_l"))?;
                require(
                    self.stores.level_flags(n("l"))?.0,
                    "proof irrelevance outside Prop",
                )?;
                self.premise(3, Infer(b, n("Q")))?;
                self.optional_eq(4, n("P"), n("Q"), strict)?;
                // `is_def_eq_proof_irrel` runs after the first `whnf_core`.
                self.premise(5, Fact::Normal(a, 1))?;
                self.premise(6, Fact::Normal(b, 1))?;
            }
            _ => return Err(Error("unsupported equality rule".into())),
        }
        require(strict <= 1, "non-Boolean strict flag")?;
        Ok(DefEq(a, b, 0))
    }

    fn check_ctor_field(&self) -> Result<(Id, Id, Id)> {
        let n = |f| self.n(f);
        let [ind, ctor, field] = [n("c"), n("k"), n("A")];
        let slot = self.stores.slots.get(ind)?;
        require(
            slot.kind == SlotKind::Inductive
                && self.stores.expressions.get(slot.ty)?.node == ExprNode::Sort { level: n("l_i") },
            "incorrect inductive universe in field check",
        )?;
        self.structural.premise(StructuralFact::Pos(n("l_i")))?;
        self.stores.declaration_expr(field, slot.u)?;
        let ax = self.stores.expressions.get(field)?.ax;
        require(
            canonical(self.stores.axioms.get(ax)?.digest)? == hash::axiom_set(&[])?,
            "constructor field has axioms",
        )?;
        require(
            matches!(self.stores.expressions.get(n("self"))?.node, ExprNode::Const { slot, .. } if slot == ind),
            "field occurrence check is for another inductive",
        )?;
        let block = self.stores.expression_arrays.get(n("block"))?;
        require(
            block.len == 1
                && matches!(block.node, ArrayNode::Snoc { entry, .. } if entry == n("self")),
            "field occurrence check requires a singleton block",
        )?;
        self.structural
            .premise(StructuralFact::Occurs(field, n("block"), 0))?;
        self.expr("sort_a", ExprNode::Sort { level: n("l_a") })?;
        self.premise(0, Fact::Check(field, n("S")))?;
        self.optional_red(1, n("S"), n("sort_a"))?;
        self.premise(2, Fact::Leq(n("l_a"), 0, n("l_i"), 0))?;
        self.structural
            .premise(StructuralFact::Annotation(field, field))?;
        Ok((ind, ctor, field))
    }

    fn telescope(&self) -> Result<Fact> {
        let n = |f| self.n(f);
        let (t, xs) = (n("t"), n("xs"));
        let array = |id| self.stores.expression_arrays.get(id);
        let (block, params, raw) = (n("block"), n("params"), n("raw"));
        require(raw <= 1, "telescope raw mode must be Boolean")?;
        let start = n("index_start");
        let fact =
            |xs, domains, cursor| Fact::OpenTele(t, block, params, raw, start, xs, domains, cursor);
        let domains = n("domains");
        let result = if self.row.rule == "open-tele-nil" {
            require(
                array(xs)?.node == ArrayNode::Nil && array(domains)?.node == ArrayNode::Nil,
                "empty telescope uses a nonempty array",
            )?;
            t
        } else {
            let (p, cursor, pi) = (n("p"), n("cursor"), n("pi"));
            let (a, x_type, body) = (n("A"), n("X"), n("body"));
            self.expr("pi", ExprNode::Pi { domain: a, body })?;
            let previous_domains = n("previous_domains");
            self.premise(0, fact(p, previous_domains, cursor))?;
            require(
                raw == 0 || cursor == pi,
                "raw telescope must open a syntactic Pi",
            )?;
            let index = array(p)?.len;
            let shared = n("shared");
            let stripped = n("stripped");
            self.structural
                .premise(StructuralFact::Annotation(a, stripped))?;
            require(
                array(domains)?.node
                    == (ArrayNode::Snoc {
                        prefix: previous_domains,
                        entry: a,
                    }),
                "telescope domain array mismatch",
            )?;
            require(
                shared == u64::from(index < array(params)?.len),
                "wrong shared parameter position",
            )?;
            if shared == 1 {
                self.structural
                    .premise(StructuralFact::Get(params, index, n("x")))?;
                self.structural
                    .premise(StructuralFact::Occurs(a, block, 0))?;
            } else {
                require(
                    stripped == x_type,
                    "fresh local does not carry the exact binder type",
                )?;
            }
            self.optional_red(1, cursor, pi)?;
            self.optional_eq(2, a, x_type, 0)?;
            let index_domain = start != 0 && index + 1 >= start;
            require(
                n("index_domain") == u64::from(index_domain),
                "wrong former index position",
            )?;
            self.telescope_domain_sort(3, a != x_type, x_type, n("X_type"), n("X_sort"))?;
            self.telescope_domain_sort(5, index_domain, a, n("A_type"), n("A_sort"))?;
            require(
                array(p)?.fvb <= n("d"),
                "telescope local is not fresh for the prefix",
            )?;
            let args = self.fresh("x", x_type, &[t, pi])?;
            require(
                array(xs)?.node
                    == ArrayNode::Snoc {
                        prefix: p,
                        entry: n("x"),
                    },
                "telescope array does not extend the prefix",
            )?;
            self.inst(body, args, n("result"))?;
            n("result")
        };
        for expr in [t, result] {
            require(
                self.stores.expressions.get(expr)?.lbr == 0,
                "open telescope judgment contains loose bound variables",
            )?;
        }
        Ok(fact(xs, domains, result))
    }

    fn telescope_domain_sort(
        &self,
        premise: usize,
        active: bool,
        e: Id,
        ty: Id,
        sort: Id,
    ) -> Result<()> {
        if !active {
            return require(ty == sort, "inactive telescope sort reduction");
        }
        require(
            matches!(
                self.stores.expressions.get(sort)?.node,
                ExprNode::Sort { .. }
            ),
            "telescope domain does not infer a sort",
        )?;
        self.premise(premise, Fact::Check(e, ty))?;
        self.optional_red(premise + 1, ty, sort)
    }

    fn empty_admission(&self) -> Result<[Id; 2]> {
        self.direct_span(0)?;
        let [c, r] = [self.n("c"), self.n("r")];
        let ind = self.stores.slots.get(c)?;
        let rec = self.stores.slots.get(r)?;
        self.check_recursor_type(rec.ty, 0)?;
        let expr = |id| self.stores.expressions.get(id).map(|e| &e.node);
        let empty = hash::axiom_set(&[])?;
        for (slot, kind, u) in [
            (ind, SlotKind::Inductive, ind.u),
            (rec, SlotKind::Recursor, ind.u + 1),
        ] {
            require(
                slot.kind == kind
                    && slot.u == u
                    && slot.value.is_none()
                    && slot.role == SlotRole::Admitted { rank: self.rank }
                    && canonical(self.stores.axioms.get(slot.ax)?.digest)? == empty,
                "constructor-free member interface mismatch",
            )?;
        }
        require(
            canonical(rec.name)? == hash::name_str(&canonical(ind.name)?, "rec")?,
            "constructor-free recursor name mismatch",
        )?;
        let invalid = || Error("constructor-free recursor type mismatch".into());
        let pi = |id| match *expr(id)? {
            ExprNode::Pi { domain, body } => Ok((domain, body)),
            _ => Err(invalid()),
        };
        let (motive, result) = pi(rec.ty)?;
        let (i, sort) = pi(motive)?;
        let ExprNode::Const { slot, levels } = *expr(i)? else {
            return Err(invalid());
        };
        let ExprNode::Sort { level } = *expr(sort)? else {
            return Err(invalid());
        };
        let (major, app) = pi(result)?;
        let ExprNode::App { function, argument } = *expr(app)? else {
            return Err(invalid());
        };
        require(
            slot == c
                && self.stores.level_arrays.get(levels)?.len == ind.u
                && self.stores.levels.get(level)?.node == LevelNode::Param { index: 0 }
                && major == i
                && *expr(function)? == ExprNode::Bvar { index: 1 }
                && *expr(argument)? == ExprNode::Bvar { index: 0 },
            "constructor-free recursor type mismatch",
        )?;
        self.structural
            .premise(StructuralFact::LevelParams(levels, 1))?;
        Ok([c, r])
    }

    fn admission(&self) -> Result<Id> {
        use Fact::Check;
        let n = |field| self.n(field);
        let c = n("c");
        let slot = self.stores.slots.get(c)?;
        let kind = match self.row.rule.as_str() {
            "adm-axiom" => SlotKind::Axiom,
            "adm-def" => SlotKind::Definition,
            "adm-thm" => SlotKind::Theorem,
            "adm-opaque" => SlotKind::Opaque,
            _ => return Err(Error("unsupported admission rule".into())),
        };
        require(
            slot.kind == kind
                && slot.u == n("u")
                && slot.ty == n("t")
                && slot.ax == n("ax")
                && slot.role == SlotRole::Admitted { rank: self.rank },
            "admission slot does not match rule",
        )?;
        self.expr("sort_l", ExprNode::Sort { level: n("l") })?;
        self.premise(0, Check(slot.ty, n("S")))?;
        self.optional_red(1, n("S"), n("sort_l"))?;
        if kind != SlotKind::Axiom {
            require(
                slot.value == Some(n("v")),
                "admission value does not match slot",
            )?;
            self.premise(2, Check(n("v"), n("V")))?;
            self.optional_eq(3, n("V"), slot.ty, 0)?;
        }
        if kind == SlotKind::Theorem {
            require(
                self.stores.level_flags(n("l"))?.0,
                "theorem type is not a proposition",
            )?;
        }
        Ok(c)
    }
}
