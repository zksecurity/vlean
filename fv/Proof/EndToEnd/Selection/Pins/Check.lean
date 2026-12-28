import Proof.EndToEnd.Selection.Pins.Declaration
import Proof.EndToEnd.Readback.Reserved.Points.Graph

/-! Compare a symbolic address to the setup by following compression edges.
A named leaf must be a dependency of this declaration and have its own
entry in the table. The other leaves are compared word for word. -/

set_option autoImplicit false
set_option maxRecDepth 3500
namespace VLean.EndToEnd.Encoder.Pin
open Swirl ConLeche K ReservedPoints
open private declNames declDeps from Proof.EndToEnd.Encoder

/-- Position in the canonical exports, constant name, and node of the setup. -/
abbrev Row := Nat × Name × Nat

def edge (rows : List Row) (n : Name) (i : Nat) : Bool :=
  rows.any fun r => Nat.beq i r.2.2 && n == r.2.1

def checkCode (rows : List Row) (deps : List Name) : Code → Nat → Bool
  | .invalid, _ => false
  | .word w, i => (SetupData.literals[i]?).any fun v => decide (v.toList = w)
  | .external n, i => deps.contains n && edge rows n i
  | .pair a b, i =>
    if Nat.ble 459 i && Nat.blt (i - 459) stepCount then
      let p := unpackStep packed (i - 459)
      force p.1 fun l => force p.2 fun r => checkCode rows deps a l && checkCode rows deps b r
    else false

def checkRow (rows : List Row) (r : Row) : Bool :=
  match canonicalDeclarations[r.1]? with
  | none => false
  | some d => (declNames d).contains r.2.1 &&
    ((addresses d).lookup r.2.1).any fun x => checkCode rows (declDeps d) x r.2.2

variable {rows : List Row} {deps : List Name} {arena : Nat → Vector F 8} {params : Array F}
  {log : J0.Log} {h : Hash} {names : Table} {c : Code} {i : Nat} {n : Name}

theorem checkCode_sound (setup : ExportCore.SetupReplay arena params log) (faithful : Faithful log h)
    (earlier : ∀ n ∈ deps, ∀ j, edge rows n j = true → names n = (arena j).toList)
    (ok : checkCode rows deps c i = true) :
    c.good = true ∧ c.value h names = (arena i).toList := by
  induction c generalizing i with
  | invalid => cases ok
  | word w =>
    rw [checkCode] at ok
    obtain ⟨v, at_, eq⟩ := (Option.any_eq_true _ _).mp ok
    rw [setup.literal i v at_]
    exact ⟨rfl, (of_decide_eq_true eq).symm⟩
  | external n =>
    rw [checkCode] at ok
    obtain ⟨mem, value⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨rfl, earlier n (List.contains_iff_mem.mp mem) _ value⟩
  | pair a b left right =>
    rw [checkCode] at ok
    split at ok
    · next bound =>
      simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at bound
      dsimp only at ok
      rw [force_eq, force_eq] at ok
      obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨ag, av⟩ := left p
      obtain ⟨bg, bv⟩ := right q
      refine ⟨by simp [Code.good, ag, bg], ?_⟩
      rw [Code.value, av, bv]
      have call := setup.step (i - 459) _ _ (packed_step bound.2)
      rw [show SetupData.literals.size = 459 by rfl, Nat.add_sub_of_le bound.1] at call
      exact faithful _ _ _ (.step call .done)
    · cases ok

theorem checked_entry (verified : rows.all (checkRow rows) = true)
    (unique : (canonicalDeclarations.flatMap declNames).Nodup)
    {d : ConLeche.Declaration} (mem : d ∈ canonicalDeclarations) (owns : n ∈ declNames d)
    (used : edge rows n i = true) :
    ∃ c, (n,c) ∈ addresses d ∧ checkCode rows (declDeps d) c i = true := by
  obtain ⟨r, hr, hit⟩ := List.any_eq_true.mp used
  have ok := List.all_eq_true.mp verified r hr
  simp only [Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at hit
  rw [hit.1, hit.2]
  rw [hit.2] at owns
  unfold checkRow at ok
  split at ok
  · cases ok
  · next e at_ =>
    obtain ⟨decl, ok⟩ := Bool.and_eq_true_iff.mp ok
    obtain rfl := canonical_owner_unique unique mem (List.mem_of_getElem? at_) owns
      (List.contains_iff_mem.mp decl)
    obtain ⟨x, hit, eq⟩ := (Option.any_eq_true _ _).mp ok
    obtain ⟨pre, post, split_, _⟩ := List.lookup_eq_some_iff.mp hit
    exact ⟨x, split_.symm ▸ List.mem_append_right _ List.mem_cons_self, eq⟩

end VLean.EndToEnd.Encoder.Pin
