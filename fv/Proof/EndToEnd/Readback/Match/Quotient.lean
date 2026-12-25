import Proof.EndToEnd.Readback.Match.Quotient.Record
import Proof.EndToEnd.Readback.Match.Quotient.Table
import Proof.K.History.Quotient.Members

/-! A quotient constant that the consumer submitted has a matching record in
the admitted history if its address is a typed slot there.

The address opens with tag 56, so the history declares a quotient member of
the same position at the slot. The reserved name of this member gives the
pinned address, hence the pinned package digest. The consumer hashes the other
quotient constants of its context from the same package. Their addresses are
then the pinned ones, and the names in the record agree on both sides. -/

set_option autoImplicit false
namespace VLean.EndToEnd
open Core.Admission TermAdmission
open Core.Families (Context)
open Core.Admission.QuotientPackage (Part memberName)
open Encoder (addressName digestAt QuotientOpens)
open K.History (Assignment)
open K.History.Quotient (member_name)
open K.Point.Quotient (part memberPin)
open K.ExportCore (paramDigest root_digest)
open private resolveClaim encodeDeclaration declNames from Proof.EndToEnd.Encoder
open private path8721 path8724 path8728 path8732 from Proof.EndToEnd.Readback.Pins.Address
open private absorb_of_blocks step_of_mem role_injective from Proof.K.History.Quotient.Members

variable {params : Array Swirl.F} {log : J0.Log} {ids : Assignment} {kept : List Declaration}
  {Γ : Context} {claim : Claim} {names : ConLeche.Name → ConLeche.Name}

/-- The kind of the record at each position of the package. -/
private def kindAt (j : Fin 4) : ConLeche.QuotKind :=
  match part j with
  | .former => .type | .ctor => .ctor | .lift => .lift | .ind => .ind

private theorem kindAt_surjective {kind : ConLeche.QuotKind} (ne : kind ≠ .sound) :
    ∃ j, kind = kindAt j := by
  cases kind
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩
  · contradiction

private theorem kindAt_name (j : Fin 4) :
    (ConLeche.quotPin (kindAt j)).toConstantVal.name = memberName (part j) := by
  fin_cases j <;> rfl

private theorem kindAt_role (j : Fin 4) :
    Swirl.ofNat (kindAt j).slot = K.Point.quotientRole (part j) := by
  fin_cases j <;> rfl

private theorem entry_kind {q : QuotientEntry} {j : Fin 4} (role : q.part = part j) :
    q.quotKind = kindAt j := by
  unfold QuotientEntry.quotKind kindAt
  rw [role]
  cases part j <;> rfl

set_option maxRecDepth 20000 in
/-- The four pinned addresses absorb one package digest. -/
theorem quotient_pins_open (setup : K.History.Setup params log) :
    ∃ package, ∀ j : Fin 4, QuotientOpens log (kindAt j) package
      (paramDigest params (memberPin j)) := by
  obtain ⟨arena, replay⟩ := setup.replay
  have good := setup.good
  refine ⟨Pins.payload arena 8720, fun j => ?_⟩
  fin_cases j
  · change J0.Absorb log J0.zero _ (paramDigest params (16 * 87))
    rw [root_digest replay (i := 87) (node := 8721) (by rfl)]
    exact absorb_of_blocks (path8721 replay good)
  · change J0.Absorb log J0.zero _ (paramDigest params (16 * 89))
    rw [root_digest replay (i := 89) (node := 8724) (by rfl)]
    exact absorb_of_blocks (path8724 replay good)
  · change J0.Absorb log J0.zero _ (paramDigest params (16 * 91))
    rw [root_digest replay (i := 91) (node := 8728) (by rfl)]
    exact absorb_of_blocks (path8728 replay good)
  · change J0.Absorb log J0.zero _ (paramDigest params (16 * 93))
    rw [root_digest replay (i := 93) (node := 8732) (by rfl)]
    exact absorb_of_blocks (path8732 replay good)

/-- A typed slot whose address opens as a quotient constant holds the quotient
declaration of that position. -/
theorem quotient_of_opening (good : ¬J0.Bad log) (ok : K.History.Admitted ids log kept Γ)
    {j : Fin 4} {package d : J0.Digest} (opened : QuotientOpens log (kindAt j) package d)
    (typed : HasType Γ (ids.slot d)) :
    ∃ q, Declaration.quotient q ∈ kept ∧ q.index = ids.slot d ∧ q.part = part j := by
  obtain ⟨n, listed⟩ := (typeInHistory ok.reaches _).mp typed
  obtain ⟨decl, mem, owns⟩ := List.mem_flatMap.mp listed
  have bound := ok.recorded.bound mem
  have read {tag role : Swirl.F} {i : Nat} (own : K.Point.PackageMember log
      (K.Judgment.references log ids.slot) i tag role) (same : i = ids.slot d) :
      tag = 56 ∧ role = K.Point.quotientRole (part j) := by
    obtain ⟨address, at_, tail, payload, path⟩ := own
    obtain rfl := ids.distinct (same.symm.trans at_)
    have head := (List.cons.inj ((K.Expressions.blocks_of_absorb good path).symm.trans
      (K.Expressions.blocks_of_absorb good opened))).1
    exact ⟨(List.cons.inj head).1,
      (List.cons.inj (List.cons.inj head).2).1.trans (kindAt_role j)⟩
  cases decl with
  | point p =>
    obtain ⟨address, binding⟩ := bound
    obtain rfl := ids.distinct ((Prod.mk.inj (List.mem_singleton.mp owns)).1.trans binding.index)
    exact (binding.point_only good
      ⟨_, _, List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl), opened⟩).elim
  | quotient q =>
    have same := (Prod.mk.inj (List.mem_singleton.mp owns)).1
    exact ⟨q, mem, same.symm, role_injective (read (show K.Point.PackageMember log
      (K.Judgment.references log ids.slot) q.index 56 _ from bound) same.symm).2⟩
  | family b =>
    obtain ⟨e, inside, eq⟩ := List.mem_map.mp owns
    exact absurd (read (bound e inside) (Prod.mk.inj eq).1).1 (by decide)
  | nested p =>
    obtain ⟨c, inside, eq⟩ := List.mem_map.mp owns
    rcases List.mem_append.mp inside with original | aux
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp original
      exact absurd (read (bound.1 e he) (Prod.mk.inj eq).1).1 (by decide)
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp aux
      exact absurd (read (bound.2 e he) (Prod.mk.inj eq).1).1 (by decide)

/-- The history declares each quotient constant that the type of an entry
mentions. The lift eliminator also requires the constructor. -/
theorem quotient_references (ok : Admits kept Γ) {q : QuotientEntry}
    (mem : Declaration.quotient q ∈ kept) :
    (q.part ≠ .former → ∃ i, (i, memberName .former) ∈ historyEntries kept) ∧
      (q.part = .lift ∨ q.part = .ind → ∃ i, (i, memberName .ctor) ∈ historyEntries kept) := by
  obtain ⟨past, _, _, inc, step⟩ := step_of_mem ok mem
  have old {i : Nat} {n : ConLeche.Name} (hit : canonical past i = some n) :
      ∃ i, (i, n) ∈ historyEntries kept := by
    obtain ⟨d, member, owns⟩ := List.mem_flatMap.mp (canonicalEntry hit)
    exact ⟨i, List.mem_flatMap.mpr ⟨d, inc.subset member, owns⟩⟩
  cases step with
  | admit _ _ _ _ former ctor _ lift =>
    refine ⟨fun h => old (former h), ?_⟩
    rintro (h | h)
    · exact old (lift h).1
    · exact old (ctor h)

private theorem type_refers {kind : ConLeche.QuotKind} (ne : kind ≠ .type)
    (notSound : kind ≠ .sound) :
    Encoder.DependsOn (.quotDecl kind (ConLeche.quotPin kind).toConstantVal) ConLeche.quotName := by
  apply Encoder.mem_declDeps.mp
  revert ne notSound
  cases kind <;> decide

private theorem mk_refers {kind : ConLeche.QuotKind} (h : kind = .lift ∨ kind = .ind) :
    Encoder.DependsOn (.quotDecl kind (ConLeche.quotPin kind).toConstantVal)
      ConLeche.quotMkName := by
  apply Encoder.mem_declDeps.mp
  rcases h with rfl | rfl <;> decide

/-- An installed quotient identifies its package. The lift also fixes the
constructor name under every renaming of shared declarations. -/
theorem quotient_coverage (setup : K.History.Setup params log)
    (ok : K.History.Admitted ids log kept Γ) (named : Pins.Named params ids)
    (shared : SharedNames log claim ids.slot kept names)
    (eqFixed : names ConLeche.eqName = ConLeche.eqName)
    {kind : ConLeche.QuotKind} {cv : ConLeche.ConstantVal}
    (mem : ConLeche.Declaration.quotDecl kind cv ∈ claim.context) {z : J0.Digest}
    (context : ContextAddress log claim z)
    (label : addressName log z ∈
      (ConLeche.Declaration.quotDecl kind cv).constants.map (·.name))
    (typed : HasType Γ (ids.slot z)) :
    (∃ q, Declaration.quotient q ∈ kept) ∧
    (kind = .lift → names ConLeche.quotMkName = ConLeche.quotMkName) ∧
    ∀ k ∈ (ConLeche.Declaration.quotDecl kind cv).constants,
      ∃ src ∈ ConLeche.constantsOf (translate kept), ConstantMatch names src k := by
  have good := setup.good
  obtain ⟨_, _, _, ds, _, _, order, table, _, n, record, run, resolved, built, found, rfl⟩ :=
    context
  have table_named := run.table_named good resolved built
  obtain ⟨package, each⟩ := run.quotient_package good setup.functional resolved built
  obtain ⟨pin, notSound, record', found', opened⟩ := each mem
  obtain ⟨j, rfl⟩ := kindAt_surjective notSound
  subst pin
  -- The given address is the one that the table assigns to this declaration.
  have nameEq : n = (ConLeche.quotPin (kindAt j)).toConstantVal.name := by
    rw [table_named.lookup found] at label
    exact (List.mem_singleton.mp label).trans (ConLeche.Verify.atLps_name _ _)
  subst nameEq
  obtain rfl := Option.some.inj (found.symm.trans found')
  obtain ⟨q, member, index, role⟩ := quotient_of_opening good ok opened typed
  -- The reserved name of the member selects the pinned address.
  have atPin {i : Nat} {j : Fin 4} (listed : (i, memberName (part j)) ∈ historyEntries kept) :
      i = ids.slot (paramDigest params (memberPin j)) :=
    ids.labels ((ok.recorded.named listed).trans (member_name named j).symm)
  have listed : (ids.slot (digestAt ds record.digest), memberName (part j)) ∈
      historyEntries kept :=
    List.mem_flatMap.mpr ⟨.quotient q, member, List.mem_singleton.mpr (by rw [index, role])⟩
  have pinned := ids.distinct (atPin listed)
  obtain ⟨common, pins⟩ := quotient_pins_open setup
  have samePackage : package = common := by
    have eq := (K.Expressions.blocks_of_absorb good opened).symm.trans
      (K.Expressions.blocks_of_absorb good (pinned ▸ pins j))
    exact (List.cons.inj (List.cons.inj eq).2).1
  subst samePackage
  -- Every other submitted quotient constant then has its pinned address.
  have fixes {j' : Fin 4} {i : Nat}
      (inside : ConLeche.Declaration.quotDecl (kindAt j')
        (ConLeche.quotPin (kindAt j')).toConstantVal ∈ claim.context)
      (old : (i, memberName (part j')) ∈ historyEntries kept) :
      names (memberName (part j')) = memberName (part j') := by
    obtain ⟨_, _, r, hit, path⟩ := each inside
    have address : digestAt ds r.digest = paramDigest params (memberPin j') :=
      K.Slot.CtorPositions.absorb_functional setup.functional path (pins j')
    have eq := shared (address ▸ atPin old ▸ old)
      ⟨_, _, _, _, _, _, _, _, _, _, _, run, resolved, built, hit, rfl⟩
    rwa [table_named.lookup hit, kindAt_name] at eq
  have closed {kind : ConLeche.QuotKind} (ne : kind ≠ .sound)
      (dep : Encoder.DependsOn (.quotDecl (kindAt j)
        (ConLeche.quotPin (kindAt j)).toConstantVal) (ConLeche.quotPin kind).name) :
      ConLeche.Declaration.quotDecl kind (ConLeche.quotPin kind).toConstantVal ∈
        claim.context := by
    obtain ⟨d, inside, owns⟩ := (Encoder.resolveClaim_resolved resolved).closed mem
      (Encoder.mem_declDeps.mpr dep)
    exact Encoder.quotient_owner ne resolved inside owns ▸ inside
  obtain ⟨former, ctor⟩ := quotient_references ok.reaches member
  have fixesCtor (elim : kindAt j = .lift ∨ kindAt j = .ind) :
      names ConLeche.quotMkName = ConLeche.quotMkName := by
    have eliminator : q.part = .lift ∨ q.part = .ind := by
      rw [role]
      revert elim
      fin_cases j <;> decide
    obtain ⟨_, old⟩ := ctor eliminator
    exact fixes (j' := 1) (closed (kind := .ctor) (by decide) (mk_refers elim)) old
  refine ⟨⟨q,member⟩, fun lift => fixesCtor (.inl lift), ?_⟩
  intro k has
  obtain rfl := List.mem_singleton.mp has
  have kindEq := entry_kind role
  rw [← kindEq]
  refine matchPublishedQuotient member (by rw [kindEq]) ?_ eqFixed ?_ ?_
  · rw [kindEq]
    change names (ConLeche.quotPin (kindAt j)).toConstantVal.name = _
    exact (congrArg names (kindAt_name j)).trans ((fixes mem listed).trans (kindAt_name j).symm)
  · rw [kindEq]
    intro ne
    have notFormer : q.part ≠ .former := by
      intro h
      apply ne
      rw [kindAt, ← role, h]
    obtain ⟨_, old⟩ := former notFormer
    exact fixes (j' := 0) (closed (kind := .type) (by decide) (type_refers ne notSound)) old
  · rw [kindEq]
    exact fixesCtor

/-- The quotient case of `Slice.dependencies`. The slot of the submitted
constant must have a type in the kept context. -/
theorem quotient_dependency (setup : K.History.Setup params log)
    (ok : K.History.Admitted ids log kept Γ) (named : Pins.Named params ids)
    (shared : SharedNames log claim ids.slot kept names)
    (eqFixed : names ConLeche.eqName = ConLeche.eqName)
    {kind : ConLeche.QuotKind} {cv : ConLeche.ConstantVal}
    (mem : ConLeche.Declaration.quotDecl kind cv ∈ claim.context) {z : J0.Digest}
    (context : ContextAddress log claim z)
    (label : addressName log z ∈
      (ConLeche.Declaration.quotDecl kind cv).constants.map (·.name))
    (typed : HasType Γ (ids.slot z)) :
    ∀ k ∈ (ConLeche.Declaration.quotDecl kind cv).constants,
      ∃ src ∈ ConLeche.constantsOf (translate kept), ConstantMatch names src k :=
  (quotient_coverage setup ok named shared eqFixed mem context label typed).2.2

end VLean.EndToEnd
