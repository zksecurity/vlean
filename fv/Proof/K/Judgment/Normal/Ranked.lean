import Proof.K.Judgment.Normal.Premises

/-! During staged formation a type may be available before its recursion
data. Interpret each declaration read only below the current rank cut. -/
set_option autoImplicit false
namespace VLean.K.Judgment
open Swirl Core Expressions

def EarlierCtor (events : List Event) (limit : Nat) (i : F) : Prop :=
  ∃ np nf rank : F, ((85, [i, np, nf, rank]), (1 : F)) ∈ events ∧ rank.val < limit

def EarlierRec (events : List Event) (limit : Nat) (i : F) : Prop :=
  ∃ pre ni rank : F, ((81, [i, pre, ni, rank]), (1 : F)) ∈ events ∧ rank.val < limit

variable {events : List Event} {i : F} {m n : Nat}

theorem EarlierCtor.mono (h : EarlierCtor events m i) (le : m ≤ n) : EarlierCtor events n i := by
  obtain ⟨_, _, _, read, lt⟩ := h
  exact ⟨_, _, _, read, lt.trans_le le⟩

theorem EarlierRec.mono (h : EarlierRec events m i) (le : m ≤ n) : EarlierRec events n i := by
  obtain ⟨_, _, _, read, lt⟩ := h
  exact ⟨_, _, _, read, lt.trans_le le⟩

namespace Normal

def RankedRecData (env : Environment) (d : Decoders) (events : List Event) (limit : Nat) : Prop :=
  ∀ {i nparams indices rank : F}, ((81, [i, nparams, indices, rank]), (1 : F)) ∈ events →
    rank.val < 2 ^ 28 ∧ (rank.val < limit → env.recData (d.slot i) nparams.val indices.val rank.val)

theorem RankedRecData.mono {env : Environment} {d : Decoders}
    (h : RankedRecData env d events n) (le : m ≤ n) : RankedRecData env d events m :=
  fun sent => ⟨(h sent).1, fun lt => (h sent).2 (lt.trans_le le)⟩

end Normal
end VLean.K.Judgment
