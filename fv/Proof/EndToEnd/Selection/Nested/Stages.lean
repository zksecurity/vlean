import Proof.EndToEnd.Selection.Nested.Context
import Proof.EndToEnd.Selection.Nested.Sources
import Proof.K.History.Projection.Published

/-! The three checking stages of a nested block preserve the observations
made by inert heads. A stage assigns every column of the block's own entries,
and it reads the previous context elsewhere. A type fact at an unassigned slot
is a fact of the previous context. The names of the block are not protected,
so its entries have no reserved role, whatever the two histories are. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Selection.Nested
open Core Core.Families Core.Families.Nested Core.Families.Nested.PublicCheck
open Core.Admission TermAdmission

variable {Q : ConLeche.Name → Prop} {Γ Δ : Context} {p : PublicBlock} {h h' : Reserved.History}

/-- The selected context types the retained slots of the prefix. -/
theorem before_move (shared : FamilyTransfer.Shared Γ Δ)
    (here : ∀ i, Q (indexNames.constant i) → HasType Γ i → HasType Δ i) : StageMoves Q Γ Δ where
  type i _ _ _ keep typed :=
    shared.agree.constType _ _ _ _ ⟨⟨_, _, _, typed⟩, here i keep ⟨_, _, _, typed⟩⟩ typed
  columns i _ _ _ keep typed :=
    have both := ⟨⟨_, _, _, typed⟩, here i keep ⟨_, _, _, typed⟩⟩
    ⟨shared.agree.isInd _ both, shared.agree.kind _ both,
      shared.agree.eliminator _ both, shared.agree.natOpClass _ both⟩

/-- An entry with an unprotected name has the same role in every history. -/
theorem roles_same {b : Families.Block} (free : ∀ e ∈ b.entries, e.constant.name ∉ Reserved.protectedNames)
    {e : Entry} (mem : e ∈ b.entries) :
    Reserved.roles h' b e.position = Reserved.roles h b e.position :=
  (K.History.Projection.roles_agree (fun e mem bad => (free e mem bad).elim) mem).trans
    (K.History.Projection.roles_agree (fun e mem bad => (free e mem bad).elim) mem).symm

/-- The step common to the three stages: some entries of a block get their type. -/
theorem StageMoves.withTypes {b : Families.Block} {es : List Entry} (move : StageMoves Q Γ Δ)
    (free : ∀ e ∈ b.entries, e.constant.name ∉ Reserved.protectedNames)
    (inside : ∀ e ∈ es, e ∈ b.entries) :
    StageMoves Q (Families.withTypes Γ b (Reserved.roles h) es)
      (Families.withTypes Δ b (Reserved.roles h') es) where
  type i u t q keep typed := typed.imp_left (move.type i u t q keep)
  columns i u t q keep typed := by
    cases found : b.entries.find? (fun e => e.constant.index == i) with
    | some e =>
      simp only [Families.withTypes, found, Option.map_some, Option.getD_some,
        roles_same (h := h) (h' := h') free (List.mem_of_find?_eq_some found), and_self]
    | none =>
      have old : Γ.1.constType i u t q := by
        refine typed.resolve_right ?_
        rintro ⟨e, mem, same, _⟩
        simpa [same] using List.find?_eq_none.mp found e (inside e mem)
      simpa only [Families.withTypes, found, Option.map_none, Option.getD_none]
        using move.columns i u t q keep old

/-- The auxiliary recursors get constant observations. -/
theorem StageMoves.auxTypes (move : StageMoves Q Γ Δ) :
    StageMoves Q (p.auxTypes Γ true) (p.auxTypes Δ true) where
  type i u t q keep typed := typed.imp_left (move.type i u t q keep)
  columns i u t q keep typed := by
    cases found : p.auxiliary.find? (fun r => r.constant.index == i) with
    | some r => simp only [PublicBlock.auxTypes, found, Option.map_some, Option.getD_some, and_self]
    | none =>
      have old : Γ.1.constType i u t q := by
        refine typed.resolve_right ?_
        rintro ⟨_, r, mem, same, _⟩
        simpa [same] using List.find?_eq_none.mp found r mem
      simpa only [PublicBlock.auxTypes, found, Option.map_none, Option.getD_none]
        using move.columns i u t q keep old

private theorem entries_free (free : ∀ c ∈ p.constants, c.name ∉ Reserved.protectedNames) :
    ∀ e ∈ p.original.entries, e.constant.name ∉ Reserved.protectedNames :=
  fun _ mem => free _ (List.mem_append_left _ (List.mem_map_of_mem mem))

theorem StageMoves.formers (move : StageMoves Q Γ Δ)
    (free : ∀ c ∈ p.constants, c.name ∉ Reserved.protectedNames) :
    StageMoves Q (formerStage Γ p (Reserved.roles h)) (formerStage Δ p (Reserved.roles h')) :=
  move.withTypes (entries_free free)
    fun _ mem => List.mem_append_left _ (List.mem_append_left _ mem)

theorem StageMoves.ctors (move : StageMoves Q Γ Δ)
    (free : ∀ c ∈ p.constants, c.name ∉ Reserved.protectedNames) :
    StageMoves Q (ctorStage Γ p (Reserved.roles h)) (ctorStage Δ p (Reserved.roles h')) :=
  move.withTypes (entries_free free) fun _ mem => List.mem_append_left _ mem

theorem StageMoves.rules (move : StageMoves Q Γ Δ)
    (free : ∀ c ∈ p.constants, c.name ∉ Reserved.protectedNames) :
    StageMoves Q (ruleStage Γ p (Reserved.roles h)) (ruleStage Δ p (Reserved.roles h')) :=
  (move.withTypes (entries_free free) fun _ mem => mem).auxTypes

end VLean.EndToEnd.Selection.Nested

#print axioms VLean.EndToEnd.Selection.Nested.before_move
#print axioms VLean.EndToEnd.Selection.Nested.StageMoves.formers
#print axioms VLean.EndToEnd.Selection.Nested.StageMoves.ctors
#print axioms VLean.EndToEnd.Selection.Nested.StageMoves.rules
