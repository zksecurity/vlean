import Proof.K.History.Stage.Context
import Proof.K.History.RankReads
import Proof.K.History.Reuse.Block

/-! A fresh family's entries replace the total slot observations at their
own indices. Their roles and universe counts are fixed by the same slot
records that supplied those observations before the stage. -/
set_option autoImplicit false
namespace VLean.K.History.Stage
open Swirl Core Core.Families Core.Admission TermAdmission
open private RoleRead Batch.role_read from Proof.K.History.PackageKinds

variable {key : OracleCircuit} {params : Array F} {log : J0.Log} {ids : Assignment}
  {ds : List Declaration} {Γ : Context} {arity : Nat → Nat} {B : Core.Families.Block}
  {roles : Roles} {es : List Core.Families.Entry}

local notation "prior" => (base Γ ids params log arity)
local notation "context" => (withTypes prior B roles es)

private theorem absent (fresh : ∀ e ∈ B.entries, Fresh Γ e.constant.index)
    {i : Nat} (old : HasType Γ i) :
    B.entries.find? (fun e => e.constant.index == i) = none := by
  obtain ⟨_, _, _, read⟩ := old
  apply List.find?_eq_none.mpr
  intro e he
  simp only [beq_iff_eq]
  rintro rfl
  exact fresh e he _ _ _ read

theorem agrees (fresh : ∀ e ∈ B.entries, Fresh Γ e.constant.index) :
    Agrees Γ context := by
  constructor
  all_goals try first | (intros; rfl) | (intros; assumption) | (intros; exact .inl ‹_›)
  all_goals
    intro i hi
    simp only [withTypes, absent fresh hi, Option.map_none, Option.getD_none, base, temporary,
      ite_eq_left hi]

theorem slot_type (ok : Admits ds Γ) (fresh : ∀ e ∈ B.entries, Fresh Γ e.constant.index)
    (indices : (B.entries.map (·.constant.index)).Nodup) (inside : ∀ e ∈ es, e ∈ B.entries) :
    ∀ i u t q, context.1.constType i u t q → context.1.slotType i = t := by
  rintro i u t q (old | ⟨e, mem, rfl, rfl, rfl⟩)
  · exact ((agrees (ids := ids) (params := params) (log := log) (arity := arity)
      (roles := roles) (es := es) fresh).slotType _ ⟨u,t,q,old⟩).trans
      (FamilySoundness.NestedPublicContextFold.admits_slotType ok i u t q old)
  have found : B.entries.find? (fun x => x.constant.index == e.constant.index) = some e := by
    cases h : B.entries.find? (fun x => x.constant.index == e.constant.index) with
    | none => exact absurd (List.find?_eq_none.mp h e (inside e mem)) (by simp)
    | some x =>
      have same := beq_iff_eq.mp (List.find?_some (p := fun c : Core.Families.Entry => c.constant.index == e.constant.index) h)
      rw [List.inj_on_of_nodup_map indices (List.mem_of_find?_eq_some h) (inside e mem) same]
  simp [withTypes, found]

theorem eager {i : Nat} (on_ : context.1.eagerReduce i = true) : Γ.1.eagerReduce i = true := by
  cases h : B.entries.find? (fun e => e.constant.index == i) <;>
    simp [withTypes, h, base, temporary] at on_
  exact on_

structure Columns (before after : Context) : Prop where
  kind : after.1.kind = before.1.kind
  elim : after.1.eliminator = before.1.eliminator
  privateSlot : after.1.slotPrivate = before.1.slotPrivate
  quotient : after.1.quotAddress = before.1.quotAddress
  arities : after.2.universeCount = before.2.universeCount
  former : after.2.isInd = before.2.isInd

theorem columns (b : Batch key params log) (layout : Layout key) (setup : Setup params log)
    (ok : Admitted ids log ds Γ) (injective : Function.Injective (b.localReader ids).slot)
    (bound : Point.BoundFamily log (Judgment.references log ids.slot) B)
    (slots : Reuse.Slots b ids ⟨B, []⟩) (fresh : ∀ e ∈ B.entries, Fresh Γ e.constant.index)
    (roles : Roles) (es : List Core.Families.Entry) :
    let obs := base Γ ids params log (b.counts ids)
    Columns obs (withTypes obs B roles es) := by
  intro obs
  have info (e : Core.Families.Entry) (he : e ∈ B.entries) :
      ¬HasType Γ e.constant.index ∧
      codeAt log (ids.address e.constant.index) = 4 + Point.familyRole e ∧
      b.counts ids e.constant.index = e.universes := by
    obtain ⟨id, k, u, t, v, hv, ax, q, tail, _, _, read, index, ar, _⟩ := slots.entries e he
    have role := bound e he
    rw [← index] at role ⊢
    refine ⟨?_, (b.code_at_index layout setup ids read).trans ?_,
      (b.count_of_slot ids injective read).trans ar⟩
    · rw [index]
      rintro ⟨_, _, _, ty⟩
      exact fresh e he _ _ _ ty
    · exact Batch.role_read b layout setup ids read role (by decide)
  constructor
  all_goals
    funext i
    cases found : B.entries.find? (fun x => x.constant.index == i) with
    | none => simp [withTypes, found]
    | some e =>
      have same := beq_iff_eq.mp (List.find?_some (p := fun c : Core.Families.Entry => c.constant.index == i) found)
      obtain ⟨untyped, code, count⟩ := info e (List.mem_of_find?_eq_some found)
      subst i
      cases pos : e.position <;>
        simp [withTypes, found, obs, base, temporary, untyped, code, count, Point.familyRole,
          Core.Families.Entry.kind, pos, (public_history ok.reaches).1, slotMeaning, slotEliminator,
          show (4 : F) + 1 = 5 by decide, show (4 : F) + 2 = 6 by decide]

end VLean.K.History.Stage
