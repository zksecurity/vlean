import Proof.EndToEnd.Readback.Reserved.Points.Graph
import Proof.EndToEnd.Readback.Wrappers.Decode
import Proof.TermAdmission.PublicSupport
import Spec.TermAdmission.Reserved

/-! Compare a term of the setup graph with a con-leche term.

`matchesExpr` walks both terms together. When it succeeds, the shared log
assigns a term to the node, and the naming of a history translates this term
to the con-leche term, provided that the history knows every slot the term
mentions. Names of constants are taken from a table of address nodes. -/

set_option autoImplicit false
namespace VLean.EndToEnd.ReservedPoints
open Swirl K J0 Core.Admission
open K.Expressions (blocks)
open CoreSoundness (level term)
open TermAdmission (References)
open Pins (headAt head_limbs)

abbrev NameTable := List (Nat × ConLeche.Name)

/-- Enough for the preimage of any term node, which absorbs at most four blocks. -/
def opening (n : Nat) : Option (List Nat) := preimage 8 n []

/-- The number packed into a single literal block. -/
def natAt (h : Nat) : Option Nat :=
  (SetupData.literals[h]?).map fun v =>
    Core.Arithmetic.decode (K.Literals.natDigits (K.Literals.payload (v.toList[1]?.getD 0) [v.toList]))

variable {arena : Nat → Vector F 8} {params : Array F} {log : J0.Log}

theorem opening_blocks (replay : ExportCore.SetupReplay arena params log) (good : ¬J0.Bad log)
    {n : Nat} {xs : List Nat} (found : opening n = some xs) :
    blocks log (arena n).toList = xs.map fun i => (arena i).toList :=
  preimage_blocks replay good found

theorem natAt_reads (replay : ExportCore.SetupReplay arena params log) {n h m : Nat}
    (opened : blocks log (arena n).toList = [(arena h).toList]) (value : natAt h = some m) :
    K.Literals.natReference log (arena n).toList = m := by
  obtain ⟨v, at_, rfl⟩ := Option.map_eq_some_iff.mp value
  rw [K.Literals.natReference, opened, replay.literal h v at_]
  rfl

-- Keep the literal table and the packed graph folded while Lean derives equations.
attribute [local irreducible] headAt opening natAt

def matchesLevel (ps : List ConLeche.Name) : Nat → Nat → ConLeche.Level → Bool
  | 0, _, _ => false
  | k + 1, n, u =>
    match opening n with
    | some (h :: xs) =>
      match headAt h, xs, u with
      | some (1, _), [], .zero => true
      | some (2, _), [x], .succ a => matchesLevel ps k x a
      | some (3, _), [x, y], .max a b => matchesLevel ps k x a && matchesLevel ps k y b
      | some (4, _), [x, y], .imax a b => matchesLevel ps k x a && matchesLevel ps k y b
      | some (5, i), [], .param p => decide (ps[i]?.getD .anonymous = p)
      | _, _, _ => false
    | _ => false

def matchesAll (ps : List ConLeche.Name) (k : Nat) : List Nat → List ConLeche.Level → Bool
  | [], [] => true
  | x :: xs, u :: us => matchesLevel ps k x u && matchesAll ps k xs us
  | _, _ => false

def matchesLevels (ps : List ConLeche.Name) (k n : Nat) (us : List ConLeche.Level) : Bool :=
  match opening n with
  | some (_ :: xs) => matchesAll ps k xs us
  | _ => false

def matchesExpr (names : NameTable) (ps : List ConLeche.Name) : Nat → Nat → ConLeche.Expr → Bool
  | 0, _, _ => false
  | k + 1, n, e =>
    let next := matchesExpr names ps k
    match opening n with
    | some (h :: xs) =>
      match headAt h, xs, e with
      | some (16, i), [], .bvar j => Nat.beq i j
      | some (17, _), [x], .sort u => matchesLevel ps k x u
      | some (18, _), [x, y], .const c us =>
        decide (names.lookup x = some c) && matchesLevels ps k y us
      | some (19, _), [x, y], .app a b => next x a && next y b
      | some (20, _), [x, y], .lam a b => next x a && next y b
      | some (21, _), [x, y], .forallE a b => next x a && next y b
      | some (22, _), [x, y, z], .letE a b c => next x a && next y b && next z c
      | some (23, i), [x, y], .proj c j a =>
        decide (names.lookup x = some c) && Nat.beq i j && next y a
      | some (24, _), [], .lit (.natVal m) => decide (natAt h = some m)
      | _, _, _ => false
    | _ => false

private theorem level_step {d : J0.Digest} {bs : List J0.Digest} {u : Level} (opened : blocks log d = bs)
    (eventually : ∃ m, ∀ n ≥ m, LevelHash.interpret (LevelHash.readDepth log n) bs = u) :
    LevelHash.Reads log d u := by
  obtain ⟨m, hm⟩ := eventually
  refine ⟨m + 1, ?_⟩
  rintro (_ | n) le
  · omega
  rw [LevelHash.readDepth, opened]
  exact hm n (Nat.le_of_succ_le_succ le)

private theorem expr_step {refs : Expressions.References} {d : J0.Digest} {bs : List J0.Digest}
    {e : VLean.Expr} (opened : blocks log d = bs)
    (eventually : ∃ m, ∀ n ≥ m,
      Expressions.interpret refs (Expressions.readDepth log refs n) d bs = e) :
    Expressions.Reads log refs d e := by
  obtain ⟨m, hm⟩ := eventually
  refine ⟨m + 1, ?_⟩
  rintro (_ | n) le
  · omega
  rw [Expressions.readDepth, opened]
  exact hm n (Nat.le_of_succ_le_succ le)

/-- How the reserved check names the constants and the parameters of a term. -/
abbrev namesOf (h : Reserved.History) (ps : List ConLeche.Name) : CoreSoundness.Names :=
  ⟨fun i => (h i).getD .anonymous, fun i => ps[i]?.getD .anonymous⟩

section
variable (replay : ExportCore.SetupReplay arena params log) (good : ¬J0.Bad log)
include replay good

theorem matchesLevel_reads (h : Reserved.History) {ps : List ConLeche.Name} {k n : Nat}
    {v : ConLeche.Level} (ok : matchesLevel ps k n v = true) :
    ∃ u, LevelHash.Reads log (arena n).toList u ∧ level (namesOf h ps) u = v := by
  induction k generalizing n v with
  | zero => cases ok
  | succ k ih =>
    rw [matchesLevel] at ok
    split at ok
    case h_2 => cases ok
    case h_1 hd xs found =>
      have opened := opening_blocks replay good found
      split at ok
      case h_6 => cases ok
      · next head =>
        obtain ⟨tag, _⟩ := head_limbs replay head
        exact ⟨.zero, level_step opened ⟨0, fun _ _ => by
          simp only [LevelHash.interpret, List.map_cons, List.headD_cons, tag]⟩, rfl⟩
      · next x a head =>
        obtain ⟨tag, _⟩ := head_limbs replay head
        obtain ⟨u, ⟨i, hi⟩, rfl⟩ := ih ok
        exact ⟨.succ u, level_step opened ⟨i, fun n le => by
          simp only [LevelHash.interpret, List.map_cons, List.headD_cons, tag]
          exact congrArg Level.succ (hi n le)⟩, rfl⟩
      · next x y a b head =>
        obtain ⟨tag, _⟩ := head_limbs replay head
        obtain ⟨left, right⟩ := Bool.and_eq_true_iff.mp ok
        obtain ⟨u, ⟨i, hi⟩, rfl⟩ := ih left
        obtain ⟨w, ⟨j, hj⟩, rfl⟩ := ih right
        exact ⟨.max u w, level_step opened ⟨i + j, fun n le => by
          simp only [LevelHash.interpret, List.map_cons, List.headD_cons, tag]
          exact congrArg₂ Level.max (hi n (by omega)) (hj n (by omega))⟩, rfl⟩
      · next x y a b head =>
        obtain ⟨tag, _⟩ := head_limbs replay head
        obtain ⟨left, right⟩ := Bool.and_eq_true_iff.mp ok
        obtain ⟨u, ⟨i, hi⟩, rfl⟩ := ih left
        obtain ⟨w, ⟨j, hj⟩, rfl⟩ := ih right
        exact ⟨.imax u w, level_step opened ⟨i + j, fun n le => by
          simp only [LevelHash.interpret, List.map_cons, List.headD_cons, tag]
          exact congrArg₂ Level.imax (hi n (by omega)) (hj n (by omega))⟩, rfl⟩
      · next i p head =>
        obtain ⟨tag, scalar⟩ := head_limbs replay head
        exact ⟨.param i, level_step opened ⟨0, fun _ _ => by
          simp only [LevelHash.interpret, List.map_cons, List.headD_cons, tag, scalar]⟩,
          congrArg ConLeche.Level.param (of_decide_eq_true ok)⟩

private theorem matchesAll_reads (h : Reserved.History) {ps : List ConLeche.Name} {k : Nat}
    {xs : List Nat} {vs : List ConLeche.Level} (ok : matchesAll ps k xs vs = true) :
    (xs.map fun i => LevelHash.readLevel log (arena i).toList).map (level (namesOf h ps)) = vs := by
  induction xs generalizing vs with
  | nil => cases vs with
    | nil => rfl
    | cons => cases ok
  | cons x xs ih => cases vs with
    | nil => cases ok
    | cons v vs =>
      obtain ⟨first, rest⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨u, reads, eq⟩ := matchesLevel_reads replay good h first
      rw [List.map_cons, List.map_cons, ih rest, reads.eq, eq]

theorem matchesLevels_reads (h : Reserved.History) {ps : List ConLeche.Name} {k n : Nat}
    {vs : List ConLeche.Level} (ok : matchesLevels ps k n vs = true) :
    (LevelHash.readLevels log (arena n).toList).map (level (namesOf h ps)) = vs := by
  rw [matchesLevels] at ok
  split at ok
  case h_2 => cases ok
  case h_1 hd xs found =>
    rw [LevelHash.readLevels, opening_blocks replay good found, List.map_cons, List.drop_succ_cons,
      List.drop_zero, List.map_map]
    simpa only [List.map_map, Function.comp_def] using matchesAll_reads replay good h ok

/-- **A successful comparison names the term read at the node.** The history
only has to know the slots that this term mentions. -/
theorem matchesExpr_reads (h : Reserved.History) {slot : J0.Digest → Nat} {name : Nat → ConLeche.Name}
    {names : NameTable} (labels : ∀ i c, (i, c) ∈ names → name (slot (arena i).toList) = c)
    {ps : List ConLeche.Name} {k n : Nat} {v : ConLeche.Expr}
    (ok : matchesExpr names ps k n v = true) :
    ∃ e, Expressions.Reads log (Judgment.references log slot) (arena n).toList e ∧
      (References (fun i => h i = some (name i)) e → term (namesOf h ps) id e = v) := by
  have known {x : Nat} {c : ConLeche.Name} (found : names.lookup x = some c)
      (at_ : h (slot (arena x).toList) = some (name (slot (arena x).toList))) :
      (namesOf h ps).constant (slot (arena x).toList) = c := by
    obtain ⟨before, after, eq, _⟩ := List.lookup_eq_some_iff.mp found
    change (h _).getD _ = _
    rw [at_, labels x c (by rw [eq]; simp)]
    rfl
  induction k generalizing n v with
  | zero => cases ok
  | succ k ih =>
    rw [matchesExpr] at ok
    split at ok
    case h_2 => cases ok
    case h_1 hd xs found =>
      have opened := opening_blocks replay good found
      split at ok
      case h_10 => cases ok
      · next i j head =>
        obtain ⟨tag, scalar⟩ := head_limbs replay head
        obtain rfl := Nat.eq_of_beq_eq_true ok
        exact ⟨.bvar i, expr_step opened ⟨0, fun _ _ => by
          simp only [Expressions.interpret, List.map_cons, List.headD_cons, tag, scalar]⟩, fun _ => rfl⟩
      · next x u head =>
        obtain ⟨tag, _⟩ := head_limbs replay head
        obtain ⟨l, reads, rfl⟩ := matchesLevel_reads replay good h ok
        exact ⟨.sort l, expr_step opened ⟨0, fun _ _ => by
          simp only [Expressions.interpret, List.map_cons, List.headD_cons, tag]
          exact congrArg VLean.Expr.sort reads.eq⟩, fun _ => rfl⟩
      · next x y c us head =>
        obtain ⟨tag, _⟩ := head_limbs replay head
        obtain ⟨at_, levels⟩ := Bool.and_eq_true_iff.mp ok
        refine ⟨.const (slot (arena x).toList) (LevelHash.readLevels log (arena y).toList),
          expr_step opened ⟨0, fun _ _ => by
            simp only [Expressions.interpret, List.map_cons, List.headD_cons, tag]
            rfl⟩, fun refs => ?_⟩
        exact congrArg₂ ConLeche.Expr.const (known (of_decide_eq_true at_) refs)
          (matchesLevels_reads replay good h levels)
      · next x y a b head =>
        obtain ⟨tag, _⟩ := head_limbs replay head
        obtain ⟨left, right⟩ := Bool.and_eq_true_iff.mp ok
        obtain ⟨p, ⟨i, hi⟩, ep⟩ := ih left
        obtain ⟨q, ⟨j, hj⟩, eq⟩ := ih right
        exact ⟨.app p q, expr_step opened ⟨i + j, fun n le => by
          simp only [Expressions.interpret, List.map_cons, List.headD_cons, tag]
          exact congrArg₂ VLean.Expr.app (hi n (by omega)) (hj n (by omega))⟩,
          fun refs => congrArg₂ ConLeche.Expr.app (ep refs.1) (eq refs.2)⟩
      · next x y a b head =>
        obtain ⟨tag, _⟩ := head_limbs replay head
        obtain ⟨left, right⟩ := Bool.and_eq_true_iff.mp ok
        obtain ⟨p, ⟨i, hi⟩, ep⟩ := ih left
        obtain ⟨q, ⟨j, hj⟩, eq⟩ := ih right
        exact ⟨.lam p q, expr_step opened ⟨i + j, fun n le => by
          simp only [Expressions.interpret, List.map_cons, List.headD_cons, tag]
          exact congrArg₂ VLean.Expr.lam (hi n (by omega)) (hj n (by omega))⟩,
          fun refs => congrArg₂ ConLeche.Expr.lam (ep refs.1) (eq refs.2)⟩
      · next x y a b head =>
        obtain ⟨tag, _⟩ := head_limbs replay head
        obtain ⟨left, right⟩ := Bool.and_eq_true_iff.mp ok
        obtain ⟨p, ⟨i, hi⟩, ep⟩ := ih left
        obtain ⟨q, ⟨j, hj⟩, eq⟩ := ih right
        exact ⟨.pi p q, expr_step opened ⟨i + j, fun n le => by
          simp only [Expressions.interpret, List.map_cons, List.headD_cons, tag]
          exact congrArg₂ VLean.Expr.pi (hi n (by omega)) (hj n (by omega))⟩,
          fun refs => congrArg₂ ConLeche.Expr.forallE (ep refs.1) (eq refs.2)⟩
      · next x y z a b c head =>
        obtain ⟨tag, _⟩ := head_limbs replay head
        obtain ⟨front, last⟩ := Bool.and_eq_true_iff.mp ok
        obtain ⟨left, right⟩ := Bool.and_eq_true_iff.mp front
        obtain ⟨p, ⟨i, hi⟩, ep⟩ := ih left
        obtain ⟨q, ⟨j, hj⟩, eq⟩ := ih right
        obtain ⟨r, ⟨l, hl⟩, er⟩ := ih last
        exact ⟨.letE p q r, expr_step opened ⟨i + j + l, fun n le => by
          simp only [Expressions.interpret, List.map_cons, List.headD_cons, tag]
          exact congr (congrArg₂ VLean.Expr.letE (hi n (by omega)) (hj n (by omega))) (hl n (by omega))⟩,
          fun refs => congr (congrArg₂ ConLeche.Expr.letE (ep refs.1) (eq refs.2.1)) (er refs.2.2)⟩
      · next i x y c j a head =>
        obtain ⟨tag, scalar⟩ := head_limbs replay head
        obtain ⟨front, child⟩ := Bool.and_eq_true_iff.mp ok
        obtain ⟨at_, same⟩ := Bool.and_eq_true_iff.mp front
        obtain rfl := Nat.eq_of_beq_eq_true same
        obtain ⟨p, ⟨l, hl⟩, ep⟩ := ih child
        refine ⟨.proj (slot (arena x).toList) i p, expr_step opened ⟨l, fun n le => ?_⟩, fun refs => ?_⟩
        · simp only [Expressions.interpret, List.map_cons, List.headD_cons, tag, scalar]
          exact congrArg (VLean.Expr.proj _ i) (hl n le)
        · exact congrArg₂ (fun c e => ConLeche.Expr.proj c i e)
            (known (of_decide_eq_true at_) refs.1) (ep refs.2)
      · next s m head =>
        obtain ⟨tag, _⟩ := head_limbs replay head
        have value := natAt_reads replay opened (of_decide_eq_true ok)
        exact ⟨.natLit m, expr_step opened ⟨0, fun _ _ => by
          simp only [Expressions.interpret, List.map_cons, List.headD_cons, tag]
          exact congrArg VLean.Expr.natLit value⟩, fun _ => rfl⟩

end
end VLean.EndToEnd.ReservedPoints
