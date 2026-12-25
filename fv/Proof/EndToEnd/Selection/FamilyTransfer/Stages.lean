import Proof.K.History.Projection
import Proof.K.History.Stage.Context
import Proof.K.History.Locality.Family
import Proof.K.Judgment.Eligible
import Proof.Families.StageContexts

/-! A family step checked over the prefix `Γ` of a history, with the
observations of its batch and the literal mask of another context `Δ`,
replays over `Δ`. The slice holds the slots typed in both contexts and the
entries of the block. Both contexts come from one history, so they agree on
the common slots. The block assigns every observation of its own entries. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Selection.FamilyTransfer
open Swirl Core Core.Families Core.Admission TermAdmission
open CoreSoundness.Locality (Kept Closed pinTest)
open K.History (Assignment)
open K.History.Projection (placed own_scoped typed_iff total)
open K.History.Stage (Scope base)
open K.History.Closure (MemberKept Receives familyKept entryMember termsKept)
open K.History.Locality (Agreement Transfer Stages)
open K.Judgment (masked)

variable {ds prior kept : List Declaration} {Γ Ξ Δ : Context} {B : Families.Block} {allow : Nat → Bool}
  {roles : Roles} {ann : Nat → Option Nat} {after : Context} {ids : Assignment}
  {params : Array F} {log : J0.Log} {arity : Nat → Nat}

/-- The slots shared by the two contexts, and those of the block. -/
def Common (Γ Δ : Context) (B : Families.Block) (i : Nat) : Prop :=
  (HasType Γ i ∧ HasType Δ i) ∨ ∃ e ∈ B.entries, e.constant.index = i

theorem keptBoth {P Q R : Nat → Prop} (sub : ∀ i, P i → Q i → R i) {t : Expr}
    (left : Kept P t) (right : Kept Q t) : Kept R t := by
  induction t <;> simp_all [Kept]

theorem scopeBoth (i : Nat) (left : Scope Γ B i) (right : Scope Δ B i) : Common Γ Δ B i := by
  rcases left with old | new
  · exact right.imp (⟨old, ·⟩) id
  · exact .inr new

/-- The terms of the block mention only common slots. The step's own checks
bound them by `Γ`, and the premise bounds them by `Δ`. -/
theorem membersCommon (step : FamilyStep roles ann (masked (base Γ ids params log arity) allow) B after)
    (keptTerms : ∀ m ∈ B.members, MemberKept (Scope Δ B) m) :
    ∀ m ∈ B.members, MemberKept (Common Γ Δ B) m := by
  have source := familyKept step (K := Scope Γ B)
    ⟨fun _ h => .inl h, fun e he => .inr ⟨e, he, rfl⟩⟩
  intro m hm
  have left := source m hm
  have right := keptTerms m hm
  exact ⟨keptBoth scopeBoth left.former right.former, keptBoth scopeBoth left.recursor right.recursor,
    fun c hc => ⟨keptBoth scopeBoth (left.ctors c hc).1 (right.ctors c hc).1,
      keptBoth scopeBoth (left.ctors c hc).2 (right.ctors c hc).2⟩⟩

/-- Every fact of the prefix is a fact of the whole history. -/
theorem forward (old : Admits prior Γ) (full : Admits ds Ξ) (inc : ∀ d ∈ prior, d ∈ ds) :
    Agreement Γ.1 Γ.2 Ξ.1 Ξ.2 (HasType Γ) := by
  have back := (K.Projection.of_subset inc).agreement full old
  have p := placed old
  have q := placed full
  have lift {P : Declaration → Prop} : (∃ d ∈ prior, P d) → ∃ d ∈ ds, P d :=
    fun ⟨d, mem, h⟩ => ⟨d, inc d mem, h⟩
  exact {
    kind := fun c h => (back.kind c h).symm
    natOpClass := fun c h => (back.natOpClass c h).symm
    eliminator := fun c h => (back.eliminator c h).symm
    eagerReduce := fun c h => (back.eagerReduce c h).symm
    natAddress := fun c h => (back.natAddress c h).symm
    natCtorAddress := fun c h => (back.natCtorAddress c h).symm
    boolCtorAddress := fun c h => (back.boolCtorAddress c h).symm
    stringAddress := fun c h => (back.stringAddress c h).symm
    quotAddress := fun c h => (back.quotAddress c h).symm
    slotType := fun c h => (back.slotType c h).symm
    slotPrivate := fun c h => (back.slotPrivate c h).symm
    universeCount := fun c h => (back.universeCount c h).symm
    isInd := fun c h => (back.isInd c h).symm
    exprPrivate := fun e h => (back.exprPrivate e h).symm
    constType := fun _ _ _ _ _ h => (q.constType ..).mpr (lift ((p.constType ..).mp h))
    constValue := fun _ _ _ _ h => (q.constValue ..).mpr (lift ((p.constValue ..).mp h))
    recData := fun _ _ _ _ _ h => (q.recData ..).mpr (lift ((p.recData ..).mp h))
    ctorOf := fun _ _ _ _ _ h => (q.ctorOf ..).mpr (lift ((p.ctorOf ..).mp h))
    indData := fun _ _ _ _ _ _ h => (q.indData ..).mpr (lift ((p.indData ..).mp h))
    ctorData := fun _ _ _ _ _ h => (q.ctorData ..).mpr (lift ((p.ctorData ..).mp h))
    recK := fun _ _ _ _ h => (q.recK ..).mpr (lift ((p.recK ..).mp h))
    recItem := fun _ _ _ _ _ _ _ h => (q.recItem ..).mpr (lift ((p.recItem ..).mp h)) }

/-- What the prefix and the selected context share. -/
structure Shared (Γ Δ : Context) : Prop where
  agree : Agreement Γ.1 Γ.2 Δ.1 Δ.2 fun i => HasType Γ i ∧ HasType Δ i
  /-- An equation needs only its recursor to be common. -/
  recItem : ∀ r j nf k body, HasType Δ r → Γ.2.recItem r j nf k body → Δ.2.recItem r j nf k body
  exprPrivate : ∀ e, Δ.2.exprPrivate e = Γ.2.exprPrivate e
  parents : ∀ k c j, Γ.2.ctorOf k c j → (HasType Δ k ↔ HasType Δ c)
  /-- The facts of the prefix concern only its typed slots. -/
  value : ∀ c v q, Γ.1.constValue c v q → HasType Γ c
  recData : ∀ c np ni q, Γ.1.recData c np ni q → HasType Γ c
  ctorOf : ∀ k c j, Γ.2.ctorOf k c j → HasType Γ k ∧ HasType Γ c
  indData : ∀ c np ni nc rf, Γ.2.indData c np ni nc rf → HasType Γ c
  ctorData : ∀ k np nf q, Γ.2.ctorData k np nf q → HasType Γ k
  recK : ∀ r n q, Γ.2.recK r n q → HasType Γ r
  items : ∀ r j nf k body, Γ.2.recItem r j nf k body → HasType Γ r
  source : K.History.Closure.TermsKept Γ
  target : K.History.Closure.TermsKept Δ

theorem shared (old : Admits prior Γ) (full : Admits ds Ξ) (inc : ∀ d ∈ prior, d ∈ ds)
    (sel : K.Projection ds kept) (small : Admits kept Δ) : Shared Γ Δ := by
  have up := forward old full inc
  have down := sel.agreement full small
  have p := placed old
  have owns {P : Declaration → Prop} {i : Nat} (within : ∀ d, P d → K.History.Projection.Owns d i) :
      (∃ d ∈ prior, P d) → HasType Γ i :=
    fun ⟨d, mem, h⟩ => (typed_iff old i).mpr ⟨d, mem, within d h⟩
  have items : ∀ r j nf k body, Γ.2.recItem r j nf k body → HasType Γ r := fun r j nf k body h =>
    owns (fun d => (own_scoped d).recItem r j nf k body) ((p.recItem ..).mp h)
  have family : ∀ k c j, Γ.2.ctorOf k c j → HasType Γ k ∧ HasType Γ c := fun k c j h =>
    ⟨owns (fun d f => ((own_scoped d).ctorOf k c j f).1) ((p.ctorOf ..).mp h),
      owns (fun d f => ((own_scoped d).ctorOf k c j f).2) ((p.ctorOf ..).mp h)⟩
  have lifted : ∀ r j nf k body, Γ.2.recItem r j nf k body → Ξ.2.recItem r j nf k body :=
    fun r j nf k body h => ((placed full).recItem ..).mpr
      (have ⟨d, mem, f⟩ := (p.recItem ..).mp h; ⟨d, inc d mem, f⟩)
  refine ⟨?_, fun r j nf k body h f => sel.recItem full small r j nf k body h (lifted _ _ _ _ _ f),
    fun e => ((placed small).exprPrivate e).trans (p.exprPrivate e).symm,
    fun k c j h => sel.ctorOf full small k c j (up.ctorOf k c j (family k c j h).1 (family k c j h).2 h),
    fun c v q h => owns (fun d => (own_scoped d).constValue c v q) ((p.constValue ..).mp h),
    fun c np ni q h => owns (fun d => (own_scoped d).recData c np ni q) ((p.recData ..).mp h),
    family,
    fun c np ni nc rf h => owns (fun d => (own_scoped d).indData c np ni nc rf) ((p.indData ..).mp h),
    fun k np nf q h => owns (fun d => (own_scoped d).ctorData k np nf q) ((p.ctorData ..).mp h),
    fun r n q h => owns (fun d => (own_scoped d).recK r n q) ((p.recK ..).mp h),
    items, termsKept old, termsKept small⟩
  exact {
    kind := fun c h => (down.kind c h.2).trans (up.kind c h.1)
    natOpClass := fun c h => (down.natOpClass c h.2).trans (up.natOpClass c h.1)
    eliminator := fun c h => (down.eliminator c h.2).trans (up.eliminator c h.1)
    eagerReduce := fun c h => (down.eagerReduce c h.2).trans (up.eagerReduce c h.1)
    natAddress := fun c h => (down.natAddress c h.2).trans (up.natAddress c h.1)
    natCtorAddress := fun c h => (down.natCtorAddress c h.2).trans (up.natCtorAddress c h.1)
    boolCtorAddress := fun c h => (down.boolCtorAddress c h.2).trans (up.boolCtorAddress c h.1)
    stringAddress := fun c h => (down.stringAddress c h.2).trans (up.stringAddress c h.1)
    quotAddress := fun c h => (down.quotAddress c h.2).trans (up.quotAddress c h.1)
    slotType := fun c h => (down.slotType c h.2).trans (up.slotType c h.1)
    slotPrivate := fun c h => (down.slotPrivate c h.2).trans (up.slotPrivate c h.1)
    universeCount := fun c h => (down.universeCount c h.2).trans (up.universeCount c h.1)
    isInd := fun c h => (down.isInd c h.2).trans (up.isInd c h.1)
    exprPrivate := fun e _ => ((placed small).exprPrivate e).trans (p.exprPrivate e).symm
    constType := fun _ _ _ _ k h => down.constType _ _ _ _ k.2 (up.constType _ _ _ _ k.1 h)
    constValue := fun _ _ _ k h => down.constValue _ _ _ k.2 (up.constValue _ _ _ k.1 h)
    recData := fun _ _ _ _ k h => down.recData _ _ _ _ k.2 (up.recData _ _ _ _ k.1 h)
    ctorOf := fun _ _ _ k c h => down.ctorOf _ _ _ k.2 c.2 (up.ctorOf _ _ _ k.1 c.1 h)
    indData := fun _ _ _ _ _ k h => down.indData _ _ _ _ _ k.2 (up.indData _ _ _ _ _ k.1 h)
    ctorData := fun _ _ _ _ k h => down.ctorData _ _ _ _ k.2 (up.ctorData _ _ _ _ k.1 h)
    recK := fun _ _ _ k h => down.recK _ _ _ k.2 (up.recK _ _ _ k.1 h)
    recItem := fun r _ _ _ _ k _ h => sel.recItem full small r _ _ _ _ k.2 (lifted _ _ _ _ _ h) }

/-- A common slot that is typed in the prefix is typed in the selected
context, because the entries of the block are fresh in the prefix. -/
theorem Common.selected (fresh : ∀ e ∈ B.entries, Fresh Γ e.constant.index) {i : Nat}
    (common : Common Γ Δ B i) (typed : HasType Γ i) : HasType Γ i ∧ HasType Δ i := by
  refine common.resolve_right ?_
  rintro ⟨e, he, rfl⟩
  obtain ⟨n, t, q, h⟩ := typed
  exact fresh e he n t q h

variable (S : Shared Γ Δ) (fresh : ∀ e ∈ B.entries, Fresh Γ e.constant.index)
  (mask : ∀ i, allow i = true ↔ Scope Δ B i)
include S fresh

include mask in
theorem agree (es : List Entry) :
    let source := withTypes (masked (base Γ ids params log arity) allow) B roles es
    let target := withTypes Δ B roles es
    Agreement source.1 source.2 target.1 target.2 (Common Γ Δ B) := by
  intro source target
  have split : ∀ i, Common Γ Δ B i →
      ((HasType Γ i ∧ HasType Δ i) ∧ allow i = true ∧
        B.entries.find? (fun x => x.constant.index == i) = none) ∨
      ∃ e, B.entries.find? (fun x => x.constant.index == i) = some e := by
    intro i common
    by_cases new : ∃ e ∈ B.entries, e.constant.index = i
    · obtain ⟨e, _, found⟩ := K.History.Projection.entry_found new
      exact .inr ⟨e, found⟩
    · have both := common.resolve_right new
      exact .inl ⟨both, (mask i).mpr (.inl both.2), K.History.Projection.entry_missing new⟩
  have A := S.agree
  constructor
  case exprPrivate => exact fun e _ => S.exprPrivate e
  case constType =>
    exact fun c n t q k h => h.imp_left fun h => A.constType c n t q (k.selected fresh ⟨_, _, _, h⟩) h
  case constValue => exact fun c v q k h => A.constValue c v q (k.selected fresh (S.value _ _ _ h)) h
  case recData => exact fun c np ni q k h => A.recData c np ni q (k.selected fresh (S.recData _ _ _ _ h)) h
  case ctorOf =>
    exact fun k c j hk hc h => A.ctorOf k c j (hk.selected fresh (S.ctorOf _ _ _ h).1)
      (hc.selected fresh (S.ctorOf _ _ _ h).2) h
  case indData =>
    exact fun c np ni nc rf k h => A.indData c np ni nc rf (k.selected fresh (S.indData _ _ _ _ _ h)) h
  case ctorData => exact fun k np nf q hk h => A.ctorData k np nf q (hk.selected fresh (S.ctorData _ _ _ _ h)) h
  case recK => exact fun r n q k h => A.recK r n q (k.selected fresh (S.recK _ _ _ h)) h
  case recItem =>
    exact fun r j nf k body hr _ h => S.recItem r j nf k body (hr.selected fresh (S.items _ _ _ _ _ h)).2 h
  all_goals
    intro i hi
    rcases split i hi with ⟨both, yes, missing⟩ | ⟨e, found⟩
    · simp only [source, target, withTypes, missing, Option.map_none, Option.getD_none, base,
        K.History.temporary, CoreSoundness.Locality.pinSource, ite_eq_left both.1, yes, ite_true, Bool.true_and]
      first
        | exact A.kind i both | exact A.natOpClass i both | exact A.eliminator i both
        | exact A.eagerReduce i both | exact A.natAddress i both | exact A.natCtorAddress i both
        | exact A.boolCtorAddress i both | exact A.stringAddress i both | exact A.quotAddress i both
        | exact A.slotType i both | exact A.slotPrivate i both | exact A.universeCount i both
        | exact A.isInd i both
    · simp only [source, target, withTypes, found, Option.map_some, Option.getD_some]

include mask in
theorem closed (es : List Entry) (inside : ∀ e ∈ es, e ∈ B.entries)
    (members : ∀ m ∈ B.members, MemberKept (Common Γ Δ B) m) :
    let source := withTypes (masked (base Γ ids params log arity) allow) B roles es
    Closed source.1 source.2 (Common Γ Δ B) := by
  intro source
  have both {i : Nat} (common : Common Γ Δ B i) (typed : HasType Γ i) := common.selected fresh typed
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rintro i n t q common (old | ⟨e, he, _, _, rfl⟩)
    · have old : Γ.1.constType i n t q := old
      have typed := both common ⟨_, _, _, old⟩
      exact keptBoth (fun _ l r => .inl ⟨l, r⟩) (S.source.type _ _ _ _ old)
        (S.target.type _ _ _ _ (S.agree.constType _ _ _ _ typed old))
    · obtain ⟨m, hm, eq | eq | ⟨c, hc, eq⟩⟩ := entryMember (inside e he)
      · exact eq ▸ (members m hm).former
      · exact eq ▸ (members m hm).recursor
      · rw [eq]; exact ((members m hm).ctors c hc).1
  · intro i v q common h
    exact keptBoth (fun _ l r => .inl ⟨l, r⟩) (S.source.value _ _ _ h)
      (S.target.value _ _ _ (S.agree.constValue _ _ _ (both common (S.value _ _ _ h)) h))
  · rintro i n t q pin (old | ⟨e, he, eq, _⟩)
    · by_cases new : ∃ e ∈ B.entries, e.constant.index = i
      · exact .inr new
      have pin : CoreSoundness.Locality.ImplicitPin
          (masked (base Γ ids params log arity) allow).1 i n := by
        simpa only [source, CoreSoundness.Locality.ImplicitPin, withTypes,
          K.History.Projection.entry_missing new, Option.map_none, Option.getD_none] using pin
      exact .inl ⟨⟨_, _, _, old⟩, ((mask i).mp (pinTest.mp pin).1).resolve_right new⟩
    · exact .inr ⟨e, inside e he, eq⟩
  · intro k c j h
    obtain ⟨hk, hc⟩ := S.ctorOf k c j h
    have same := S.parents k c j h
    exact ⟨fun common => .inl ⟨hc, same.mp (both common hk).2⟩,
      fun common => .inl ⟨hk, same.mpr (both common hc).2⟩⟩
  · intro r j nf k body common h
    exact keptBoth (fun _ l r => .inl ⟨l, r⟩) (S.source.rhs _ _ _ _ _ h)
      (S.target.rhs _ _ _ _ _ (S.recItem _ _ _ _ _ (both common (S.items _ _ _ _ _ h)).2 h))

include mask in
/-- The replay of the step, for any two contexts with shared facts. -/
theorem replay (keptTerms : ∀ m ∈ B.members, MemberKept (Scope Δ B) m)
    (step : FamilyStep roles ann (masked (base Γ ids params log arity) allow) B after) :
    FamilyStep roles ann Δ B (published roles Δ B) := by
  have members := membersCommon step keptTerms
  have move (es : List Entry) (inside : ∀ e ∈ es, e ∈ B.entries) :
      Transfer (Common Γ Δ B) (withTypes (masked (base Γ ids params log arity) allow) B roles es)
        (withTypes Δ B roles es) :=
    ⟨closed S fresh mask es inside members, agree S fresh mask es⟩
  refine K.History.Locality.familyStep_of_kept (K := Common Γ Δ B)
    (fun e he => .inr ⟨e, he, rfl⟩) members ⟨?_, ?_, ?_⟩ step
  · simpa only [emptyStage] using move [] (by simp)
  · rw [columnsStage, columnsStage]
    exact move B.formers fun e he => List.mem_append_left _ (List.mem_append_left _ he)
  · rw [columnsStage, columnsStage]
    exact move B.entries fun _ h => h

end VLean.EndToEnd.Selection.FamilyTransfer
