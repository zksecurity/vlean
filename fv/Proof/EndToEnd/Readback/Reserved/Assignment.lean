import Proof.EndToEnd.Readback.Reserved.Address
import Proof.EndToEnd.Readback.Reserved.Names
import Proof.EndToEnd.Readback.Recursors.Assignment
import Proof.K.History.Evidence.Retention

/-! Give the declarations referred to by the reserved records their setup names.
The missing constructor of Lean.Syntax is named only if its address is present. -/
set_option autoImplicit false
namespace VLean.EndToEnd.ReservedNames
open Swirl J0 K Core.Admission Encoder Recursors
open K.History (Assignment Setup Retains)
open K.Slot.Reserved (addressPin addressNode pinDigests_of_replay)
open K.Expressions (blocks blocks_of_absorb)
open ConLeche (Name)
open private stem suffix_prefix from Proof.EndToEnd.Readback.Recursors.Assignment

abbrev missingName := Reserved.leanSyntaxName.str "missing"

def Missing (arena : Nat → Vector F 8) (log : Log) (d : J0.Digest) : Prop :=
  Absorb log J0.zero [[54,1,0,0,0,0,0,0],(arena 9638).toList] d

def Wants (arena : Nat → Vector F 8) (log : Log) (d : J0.Digest) (a : Name) : Prop :=
  (∃ i : Nat, (i,a) ∈ dependencies ∧ d = (arena i).toList) ∨ (Missing arena log d ∧ a = missingName)

def Readable (arena : Nat → Vector F 8) (log : Log) : Prop :=
  ∀ d a, Wants arena log d a → addressName log d = a ∧
    ((blocks log d).headD []).take 2 ≠ [54,2]

set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

private theorem covers : ∀ i : Pins.Index, (addressNode i, Pins.label i) ∈ dependencies := by
  decide

private theorem simple : dependencies.all (fun e => stem e.2 && e.2 != missingName) := by
  decide

private theorem different : dependencies.Pairwise (fun a b => a.2 ≠ b.2) := by
  decide

private theorem determines {xs : List (Nat × Name)} {i j : Nat} {a : Name}
    (pairs : xs.Pairwise (fun v w => v.2 ≠ w.2))
    (left : (i,a) ∈ xs) (right : (j,a) ∈ xs) : i = j := by
  induction xs with
  | nil => cases left
  | cons h t ih =>
    obtain ⟨avoid, pairs⟩ := List.pairwise_cons.mp pairs
    rcases List.mem_cons.mp left with e|l <;> rcases List.mem_cons.mp right with f|r
    · exact congrArg Prod.fst (e.trans f.symm)
    · subst h
      exact (avoid _ r rfl).elim
    · subst h
      exact (avoid _ l rfl).elim
    · exact ih pairs l r

variable {arena : Nat → Vector F 8} {params : Array F} {log : Log}
  {d d' : J0.Digest} {a : Name}

theorem Wants.stem_of (w : Wants arena log d a) : stem a := by
  rcases w with ⟨i, mem, _⟩ | ⟨_, rfl⟩
  · exact (Bool.and_eq_true_iff.mp (List.all_eq_true.mp simple _ mem)).1
  · decide

theorem Wants.unique (functional : Functional log) (w : Wants arena log d a)
    (w' : Wants arena log d' a) : d = d' := by
  rcases w with ⟨i, hi, rfl⟩|⟨h, rfl⟩ <;> rcases w' with ⟨j, hj, rfl⟩|⟨g, eq⟩
  · rw [determines different hi hj]
  · subst a
    have ne := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp simple _ hi)).2
    simp at ne
  · have ne := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp simple _ hj)).2
    simp at ne
  · exact Slot.CtorPositions.absorb_functional functional h g

noncomputable def initial (arena : Nat → Vector F 8) (log : Log) (k : Nat) : Name := by
  classical
  exact if h : ∃ a d, Wants arena log d a ∧ addressSlot d = k then
    h.choose else .num .anonymous k

theorem initial_cases (arena : Nat → Vector F 8) (log : Log) (k : Nat) :
    initial arena log k = .num .anonymous k ∨
    ∃ d, Wants arena log d (initial arena log k) ∧ addressSlot d = k := by
  unfold initial
  split
  · rename_i h
    exact .inr h.choose_spec
  · exact .inl rfl

theorem initial_injective (arena : Nat → Vector F 8) (functional : Functional log) :
    Function.Injective (initial arena log) := by
  intro i j eq
  rcases initial_cases arena log i with left|⟨d, left, hi⟩ <;>
    rcases initial_cases arena log j with right|⟨e, right, hj⟩
  · exact (Name.num.inj (left.symm.trans (eq.trans right))).2
  · have stem' := right.stem_of
    rw [← eq, left] at stem'
    cases stem'
  · have stem' := left.stem_of
    rw [eq, right] at stem'
    cases stem'
  · rw [eq] at left
    exact hi.symm.trans ((congrArg addressSlot (left.unique functional right)).trans hj)

noncomputable def base (arena : Nat → Vector F 8) (functional : Functional log) : Base where
  name := initial arena log
  injective := initial_injective arena functional
  apart := by
    intro i j n eq
    rcases initial_cases arena log i with left|⟨_, left, _⟩
    · rw [left] at eq
      cases eq
    · have h := left.stem_of
      rw [eq, stem, suffix_prefix n] at h
      cases h

theorem wanted (setup : K.History.Setup params log) (reads : Readable arena log)
    (w : Wants arena log d a) :
    (base arena setup.functional).nameAt log (addressSlot d) = a := by
  have bare : ∀ p c n, Link log p c n → addressSlot c = addressSlot d → False := by
    intro p c n h eq
    cases addressSlot_injective eq
    obtain ⟨_, _, _, _, _, _, _, child⟩ := h
    apply (reads _ _ w).2
    rw [blocks_of_absorb setup.good child]
    rfl
  rw [Base.normal _ bare]
  change initial arena log (addressSlot d) = a
  have yes : ∃ a' d', Wants arena log d' a' ∧ addressSlot d' = addressSlot d := ⟨a, d, w, rfl⟩
  unfold initial
  rw [dite_eq_left yes]
  obtain ⟨e, h, eq⟩ := yes.choose_spec
  cases addressSlot_injective eq
  exact (reads _ _ h).1.symm.trans (reads _ _ w).1

def Extended (arena : Nat → Vector F 8) (log : Log) (ids : Assignment) : Prop :=
  Labels arena ids ∧ ∀ d, Missing arena log d → ids.name (ids.slot d) = missingName

theorem assign (key : OracleCircuit) (setup : K.History.Setup params log)
    (replay : ExportCore.SetupReplay arena params log) (reads : Readable arena log) :
    ∃ ids : Assignment, ids.slot = addressSlot ∧ Retains key params ids log ∧
      Pins.Named params ids ∧ Linked log ids ∧ Extended arena log ids := by
  let root := base arena setup.functional
  let seed : Assignment := ⟨addressSlot, root.nameAt log, addressSlot_injective,
    root.injective_nameAt setup.good setup.functional, fun _ _ => True⟩
  let keep := fun ds (_ : Core.Families.Context) =>
    History.Evidence seed log ds ∧ History.Fields seed log ds ∧
    History.RuleHistory key params log seed ds ∧ History.Reuse.Placements key params log seed ds
  refine ⟨{ seed with keep := keep }, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun _ _ => ⟨And.imp (History.Evidence.transport rfl)
      (And.imp (History.Fields.transport rfl)
        (And.imp (History.RuleHistory.transport rfl) (History.Reuse.Placements.transport rfl))),
      And.imp (History.Evidence.transport rfl)
      (And.imp (History.Fields.transport rfl)
        (And.imp (History.RuleHistory.transport rfl) (History.Reuse.Placements.transport rfl)))⟩
  · intro i
    exact wanted setup reads (.inl ⟨_, covers i, (pinDigests_of_replay replay i.isLt).2⟩)
  · exact fun _ _ _ h => root.recursor setup.good setup.functional h
  · exact fun n _ h => wanted setup reads (.inl ⟨n, h, rfl⟩)
  · exact fun _ h => wanted setup reads (.inr ⟨h, rfl⟩)

theorem readable_of_setup (replay : ExportCore.SetupReplay arena params log) (good : ¬Bad log) :
    Readable arena log := by
  intro d a h
  rcases h with ⟨i, mem, rfl⟩|⟨opened, rfl⟩
  · exact read replay good i a mem
  · exact syntax_missing replay good opened

theorem assignment_of_setup (key : OracleCircuit) (setup : K.History.Setup params log)
    (replay : ExportCore.SetupReplay arena params log) :
    ∃ ids : Assignment, ids.slot = addressSlot ∧ Retains key params ids log ∧
      Pins.Named params ids ∧ Linked log ids ∧ Extended arena log ids :=
  assign key setup replay (readable_of_setup replay setup.good)

end VLean.EndToEnd.ReservedNames
