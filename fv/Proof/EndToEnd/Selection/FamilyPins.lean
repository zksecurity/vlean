import Proof.EndToEnd.Selection.FamilyPins.Direct
import Proof.EndToEnd.Selection.FamilyPins.Successor
import Proof.K.AxiomSets.Prior.Staged.Types
import Proof.K.History.Stage.Admissions

/-! The literal addresses that a family can use while its own judgments are
replayed. The mask keeps the slots typed in the retained history and the
entries of the block. A row with the empty axiom set pays for each address
that it reads below the last rank of the block: its slot is complete before
this rank, or it is an entry. `Nat.zero` and `Nat.succ` are either both in the
retained history or both in the block. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Selection
open Swirl Core Core.Families Core.Admission TermAdmission
open K.History K.AxiomSets K.Judgment
open ConLeche (natZeroName natSuccName)

variable {key : OracleCircuit} {params : Array F} {log : J0.Log} {ids : Assignment}
  {ds kept : List Declaration} {Δ : Context} {b : Batch key params log}
  {bound : List J0.Digest} {allow : Nat → Bool}

namespace FamilyPins

theorem allows {B : Core.Families.Block} (small : Admitted ids log kept Δ)
    (on_ : ∀ i, allow i = true ↔ Stage.Scope Δ B i)
    (labels : ∀ e ∈ B.entries, ids.name e.constant.index = e.constant.name)
    (suffix : ∀ m ∈ B.members, m.recursor.name = .str m.former.name "rec")
    (auth : Batch.Authentic ds B) : Allows ids Δ allow where
  old i h := (on_ i).mpr (.inl h)
  succ i j zero succ visible := by
    apply (on_ j).mpr
    rcases (on_ i).mp visible with old | ⟨e, mem, rfl⟩
    · exact .inl (mask_eq.mp ((mask_allows small).succ _ _ zero succ (mask_eq.mpr old)))
    · have name := (labels e mem).symm.trans zero
      obtain ⟨f, inside, named⟩ := successor_entry suffix
        (auth e mem (name ▸ (by decide : natZeroName ∈ Reserved.protectedNames))) mem name
      exact .inr ⟨f, inside, ids.labels ((labels f inside).trans (named.trans succ.symm))⟩

/-- Both rules of eligibility for a block, given where the types read below
the last rank come from. -/
theorem eligible_of_known {B : Core.Families.Block} {n : Nat}
    (env : SelectionSetup key params log ids) (small : Admitted ids log kept Δ)
    (past : Available b ids bound Δ n) (logged : K.AxiomSets.SetupLogged params log)
    (on_ : ∀ i, allow i = true ↔ Stage.Scope Δ B i)
    (known : ∀ {i u ty rank : F}, ((24, [i, u, ty, rank]), (1 : F)) ∈ b.events → rank.val < n →
      Prior b ids n ((b.localReader ids).slot i) ∨
        ∃ e ∈ B.entries, e.constant.index = (b.localReader ids).slot i)
    (labels : ∀ e ∈ B.entries, ids.name e.constant.index = e.constant.name)
    (suffix : ∀ m ∈ B.members, m.recursor.name = .str m.former.name "rec")
    (auth : Batch.Authentic ds B) :
    Eligible params b.events (b.localReader ids) allow n := by
  have store := b.store ids env.layout env.setup
  have atSlot {i : F} {d : J0.Digest} (sent : ((28, i :: d), (1 : F)) ∈ b.events) :
      ids.slot d = (b.localReader ids).slot i := store.external.address sent
  constructor
  · intro i kind u ty v hv ax last tail rank len flag start slot addr tp lt read j other
    rw [on_, ← atSlot other, atSlot addr]
    refine (known tp lt).imp_left fun prior => past _ prior ?_
    exact ⟨i, kind, ax, ⟨_, _, _, _, _, _, slot⟩, rfl,
      ⟨len, flag, _, [], read, logged.empty, .nil, List.nil_subset _⟩⟩
  · intro i addr visible j target
    have zero : ids.name (ids.slot (K.ExportCore.paramDigest params 560)) = natZeroName :=
      env.rules.named ⟨1, by decide⟩
    have succ : ids.name (ids.slot (K.ExportCore.paramDigest params 592)) = natSuccName :=
      env.rules.named ⟨2, by decide⟩
    rw [← atSlot addr] at visible
    rw [← atSlot target]
    exact (allows small on_ labels suffix auth).succ _ _ zero succ visible

end FamilyPins

/-- **A direct or an empty block.** -/
theorem direct_eligible (env : SelectionSetup key params log ids) (small : Admitted ids log kept Δ)
    (s : Direct.Decoded b ids) (past : Available b ids bound Δ s.last.val)
    (logged : K.AxiomSets.SetupLogged params log) (auth : Batch.Authentic ds s.block)
    (on_ : ∀ i, allow i = true ↔ Stage.Scope Δ s.block i) :
    Eligible params b.events (b.localReader ids) allow s.last.val :=
  have checks := env.rules.packages
  FamilyPins.eligible_of_known env small past logged on_
    (FamilyPins.direct_known_of_type env.layout env.setup checks s) s.labels
    (Recursors.Direct.suffix_of_links env.layout env.setup checks.direct checks.directHeader
      env.rules.linked s) auth

/-- **A staged block.** -/
theorem staged_eligible (env : SelectionSetup key params log ids) (small : Admitted ids log kept Δ)
    {i : Nat} {r : Frame} {es : List K.Family.Seal.Entry}
    (row : K.Family.Seal.Row key params b.w.publicValues b.w.traces b.events K.Family.Seal.group i r)
    (sealed : K.Family.Seal.Block key params b.w.publicValues (b.localReader ids) b.w.traces b.events
      r es)
    (past : Available b ids bound Δ (cell r.cur 90).val)
    (logged : K.AxiomSets.SetupLogged params log)
    (auth : Batch.Authentic ds (b.familyBlock ids r es))
    (on_ : ∀ i, allow i = true ↔ Stage.Scope Δ (b.familyBlock ids r es) i) :
    Eligible params b.events (b.localReader ids) allow (cell r.cur 90).val :=
  have checks := env.rules.packages
  FamilyPins.eligible_of_known env small past logged on_
    (Prior.Staged.known_of_type env.layout env.setup checks env.rules.providers row sealed)
    (b.family_labels ids)
    (b.staged_suffix ids env.layout env.setup
      ⟨checks.stagedHeader, checks.staged.assembly.seal_, checks.interfaces.inventory⟩
      env.rules.linked sealed) auth

end VLean.EndToEnd.Selection

#print axioms VLean.EndToEnd.Selection.direct_eligible
#print axioms VLean.EndToEnd.Selection.staged_eligible
