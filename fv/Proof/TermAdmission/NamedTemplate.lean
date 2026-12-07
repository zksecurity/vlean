import Proof.TermAdmission.ListReplayShape

set_option autoImplicit false
namespace VLean.TermAdmission.NamedTemplate
open Core Core.Admission Core.Families CoreSoundness

private def parameter : ConLeche.Name → Option Nat
  | .num .anonymous i => some i
  | _ => none

private def readLevel : ConLeche.Level → Option Level
  | .zero => some .zero
  | .param n => (parameter n).map .param
  | .succ u => (readLevel u).map .succ
  | .max u v => (readLevel u).bind fun a => (readLevel v).map (.max a)
  | .imax u v => (readLevel u).bind fun a => (readLevel v).map (.imax a)

private def readLevels : List ConLeche.Level → Option (List Level)
  | [] => some []
  | u :: us => (readLevel u).bind fun a => (readLevels us).map (a :: ·)

/-- Read the first-order family identity types back at chosen indices.
Only the syntax of the pinned family types is needed. -/
def read (index : ConLeche.Name → Option Nat) : ConLeche.Expr → Option Expr
  | .bvar i => some (.bvar i)
  | .sort u => (readLevel u).map .sort
  | .lit (.natVal n) => some (.natLit n)
  | .lit (.strVal s) => some (.strLit s)
  | .const n us => (index n).bind fun i => (readLevels us).map (.const i)
  | .app f a => (read index f).bind fun e => (read index a).map (.app e)
  | .forallE a b => (read index a).bind fun e => (read index b).map (.pi e)
  | _ => none

private abbrev names (h : Reserved.History) (arity : Nat) : Names :=
  ⟨fun i => (h i).getD .anonymous,fun i => (familyFormals arity)[i]?.getD .anonymous⟩

private theorem levelReadBack (h : Reserved.History) (arity : Nat) {u v : Level}
    (hit : readLevel (level (names h arity) u) = some v) : u = v := by
  induction u generalizing v with
  | zero => exact Option.some.inj hit
  | param i =>
    change (parameter ((familyFormals arity)[i]?.getD .anonymous)).map Level.param = some v at hit
    by_cases inside : i < arity
    · have eq : (familyFormals arity)[i]? = some (.num .anonymous i) := by
        simp [familyFormals,inside]
      simp [eq,parameter] at hit
      exact hit
    · have eq : (familyFormals arity)[i]? = none := by
        apply List.getElem?_eq_none
        simp [familyFormals]; omega
      simp [eq,parameter] at hit
  | succ a ih =>
    obtain ⟨v',eq,rfl⟩ := Option.map_eq_some_iff.mp hit
    rw [ih eq]
  | max a b ih kh | imax a b ih kh =>
    simp only [level,readLevel,Option.bind_eq_some_iff,Option.map_eq_some_iff] at hit
    obtain ⟨a',ea,b',eb,rfl⟩ := hit
    rw [ih ea,kh eb]

private theorem levelListReadBack (h : Reserved.History) (arity : Nat) {us vs : List Level}
    (hit : readLevels (us.map (level (names h arity))) = some vs) : us = vs := by
  induction us generalizing vs with
  | nil => exact Option.some.inj hit
  | cons u us ih =>
    simp only [List.map_cons,readLevels,Option.bind_eq_some_iff,Option.map_eq_some_iff] at hit
    obtain ⟨u',eu,us',eus,rfl⟩ := hit
    rw [levelReadBack h arity eu,ih eus]

theorem readBack (h : Reserved.History) (arity : Nat) (index : ConLeche.Name → Option Nat)
    (left : ∀ i j, index ((h i).getD .anonymous) = some j → i = j) {s t : Expr}
    (hit : read index (Reserved.namedTerm h (familyFormals arity) s) = some t) : s = t := by
  change read index (term (names h arity) id s) = some t at hit
  induction s generalizing t with
  | bvar i => exact Option.some.inj hit
  | natLit n => exact Option.some.inj hit
  | strLit s => exact Option.some.inj hit
  | sort u =>
    obtain ⟨v,ev,rfl⟩ := Option.map_eq_some_iff.mp hit
    rw [levelReadBack h arity ev]
  | const i us =>
    simp only [term,read,Option.bind_eq_some_iff,Option.map_eq_some_iff] at hit
    obtain ⟨j,ej,vs,ev,rfl⟩ := hit
    change index ((h i).getD .anonymous) = some j at ej
    rw [left _ _ ej,levelListReadBack h arity ev]
  | app a b ih kh | pi a b ih kh =>
    simp only [term,read,Option.bind_eq_some_iff,Option.map_eq_some_iff] at hit
    obtain ⟨a',ea,b',eb,rfl⟩ := hit
    rw [ih ea,kh eb]
  | _ => contradiction

end VLean.TermAdmission.NamedTemplate
