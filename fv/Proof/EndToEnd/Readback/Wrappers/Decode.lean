import Proof.EndToEnd.Readback.Pins.Paths
import Proof.K.Judgment.Batch

/-! Read small closed terms from the setup graph.

`Traced` says that a table of node numbers lists the actual preimages in the
log. `levelAt`, `levelsAt` and `exprAt` decode a node through such a table by
evaluation. The theorems below show that a successful decoding is what the
digest readers of the shared log return at that node.

Constants and projections are supported: their address stays a node number and
only the assignment `slot` interprets it. Natural and string literals are not
decoded, so the result at such a node is `none`. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Pins
open Swirl K J0
open K.Expressions (blocks)

abbrev Table := List (Nat × List Nat)

def Traced (arena : Nat → Vector F 8) (log : J0.Log) (table : Table) : Prop :=
  ∀ n xs, table.lookup n = some xs →
    blocks log (arena n).toList = xs.map fun i => (arena i).toList

/-- The tag and the first scalar of a literal header block. -/
def headAt (h : Nat) : Option (Nat × Nat) :=
  (SetupData.literals[h]?).map fun v => (v[0].val, v[1].val)

/-- The tag and the first field of a literal declaration header, after the scope words. -/
def declarationAt (h : Nat) : Option (Nat × Nat) :=
  (SetupData.literals[h]?).map fun v => (v[0].val, v[5].val)

variable {arena : Nat → Vector F 8} {params : Array F} {log : J0.Log} {table : Table}

theorem head_limbs (replay : ExportCore.SetupReplay arena params log) {h t s : Nat}
    (head : headAt h = some (t, s)) :
    ((arena h).toList.headD 0).val = t ∧ (((arena h).toList)[1]?.getD 0).val = s := by
  obtain ⟨v, atLiteral, eq⟩ := Option.map_eq_some_iff.mp head
  rw [replay.literal h v atLiteral]
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
  constructor
  · rw [List.headD_eq_head?_getD, List.head?_eq_getElem?]
    simp
  · simp

theorem declaration_limbs (replay : ExportCore.SetupReplay arena params log) {h t s : Nat}
    (head : declarationAt h = some (t, s)) :
    ((arena h).toList.headD 0).val = t ∧ (((arena h).toList)[5]?.getD 0).val = s := by
  obtain ⟨v, atLiteral, eq⟩ := Option.map_eq_some_iff.mp head
  rw [replay.literal h v atLiteral]
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
  constructor
  · rw [List.headD_eq_head?_getD, List.head?_eq_getElem?]
    simp
  · simp

-- Keep the literal table folded while Lean derives the equations below.
attribute [local irreducible] headAt declarationAt

def levelAt (table : Table) : Nat → Nat → Option Level
  | 0, _ => none
  | k + 1, n =>
    match table.lookup n with
    | some (h :: xs) =>
      match headAt h, xs with
      | some (1, _), [] => some .zero
      | some (2, _), [x] => (levelAt table k x).map .succ
      | some (3, _), [x, y] => (levelAt table k x).bind fun u => (levelAt table k y).map (.max u)
      | some (4, _), [x, y] => (levelAt table k x).bind fun u => (levelAt table k y).map (.imax u)
      | some (5, i), [] => some (.param i)
      | _, _ => none
    | _ => none

/-- The header of a level list carries its length, which the reader ignores. -/
def levelsAt (table : Table) (k n : Nat) : Option (List Level) :=
  match table.lookup n with
  | some (_ :: xs) => xs.mapM (levelAt table k)
  | _ => none

def exprAt (slot : Nat → Nat) (table : Table) : Nat → Nat → Option VLean.Expr
  | 0, _ => none
  | k + 1, n =>
    let next := exprAt slot table k
    match table.lookup n with
    | some (h :: xs) =>
      match headAt h, xs with
      | some (16, i), [] => some (.bvar i)
      | some (17, _), [x] => (levelAt table k x).map .sort
      | some (18, _), [x, y] => (levelsAt table k y).map (.const (slot x))
      | some (19, _), [x, y] => (next x).bind fun a => (next y).map (.app a)
      | some (20, _), [x, y] => (next x).bind fun a => (next y).map (.lam a)
      | some (21, _), [x, y] => (next x).bind fun a => (next y).map (.pi a)
      | some (22, _), [x, y, z] =>
        (next x).bind fun a => (next y).bind fun b => (next z).map (.letE a b)
      | some (23, i), [x, y] => (next y).map (.proj (slot x) i)
      | some (27, i), [x] => (next x).map (.fvar i)
      | _, _ => none
    | _ => none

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

theorem levelAt_reads (replay : ExportCore.SetupReplay arena params log)
    (traced : Traced arena log table) {k n : Nat} {u : Level}
    (decoded : levelAt table k n = some u) : LevelHash.Reads log (arena n).toList u := by
  induction k generalizing n u with
  | zero => simp [levelAt] at decoded
  | succ k ih =>
    rw [levelAt] at decoded
    split at decoded
    case h_2 => cases decoded
    case h_1 h xs found =>
      have opened := traced n _ found
      split at decoded
      all_goals try cases decoded
      · next head =>
        obtain ⟨tag, _⟩ := head_limbs replay head
        exact level_step opened ⟨0, fun _ _ => by simp only [LevelHash.interpret, List.map_cons, List.headD_cons, tag]⟩
      · next x head =>
        obtain ⟨tag, _⟩ := head_limbs replay head
        obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp decoded
        obtain ⟨i, hi⟩ := ih ha
        exact level_step opened ⟨i, fun n le => by
          simp only [LevelHash.interpret, List.map_cons, List.headD_cons, tag]
          exact congrArg Level.succ (hi n le)⟩
      · next x y head =>
        obtain ⟨tag, _⟩ := head_limbs replay head
        obtain ⟨a, ha, rest⟩ := Option.bind_eq_some_iff.mp decoded
        obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp rest
        obtain ⟨i, hi⟩ := ih ha
        obtain ⟨j, hj⟩ := ih hb
        exact level_step opened ⟨i + j, fun n le => by
          simp only [LevelHash.interpret, List.map_cons, List.headD_cons, tag]
          exact congrArg₂ Level.max (hi n (by omega)) (hj n (by omega))⟩
      · next x y head =>
        obtain ⟨tag, _⟩ := head_limbs replay head
        obtain ⟨a, ha, rest⟩ := Option.bind_eq_some_iff.mp decoded
        obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp rest
        obtain ⟨i, hi⟩ := ih ha
        obtain ⟨j, hj⟩ := ih hb
        exact level_step opened ⟨i + j, fun n le => by
          simp only [LevelHash.interpret, List.map_cons, List.headD_cons, tag]
          exact congrArg₂ Level.imax (hi n (by omega)) (hj n (by omega))⟩
      · next i head =>
        obtain ⟨tag, scalar⟩ := head_limbs replay head
        exact level_step opened ⟨0, fun _ _ => by
          simp only [LevelHash.interpret, List.map_cons, List.headD_cons, tag, scalar]⟩

theorem levelsAt_reads (replay : ExportCore.SetupReplay arena params log)
    (traced : Traced arena log table) {k n : Nat} {us : List Level}
    (decoded : levelsAt table k n = some us) :
    LevelHash.readLevels log (arena n).toList = us := by
  rw [levelsAt] at decoded
  split at decoded
  case h_2 => cases decoded
  case h_1 h xs found =>
    rw [LevelHash.readLevels, traced n _ found, List.map_cons, List.drop_succ_cons, List.drop_zero,
      List.map_map]
    clear found
    induction xs generalizing us with
    | nil => cases decoded; rfl
    | cons x xs ih =>
      rw [List.mapM_cons] at decoded
      obtain ⟨u, first, rest⟩ := Option.bind_eq_some_iff.mp decoded
      obtain ⟨tail, others, eq⟩ := Option.bind_eq_some_iff.mp rest
      cases eq
      rw [List.map_cons, ih others]
      exact congrArg (· :: tail) (levelAt_reads replay traced first).eq

/-- A successful decoding is the term that the shared log assigns to the node. -/
theorem exprAt_reads (replay : ExportCore.SetupReplay arena params log)
    (traced : Traced arena log table) {slot : J0.Digest → Nat} {k n : Nat} {e : VLean.Expr}
    (decoded : exprAt (fun i => slot (arena i).toList) table k n = some e) :
    Expressions.Reads log (Judgment.references log slot) (arena n).toList e := by
  induction k generalizing n e with
  | zero => simp [exprAt] at decoded
  | succ k ih =>
    rw [exprAt] at decoded
    split at decoded
    case h_2 => cases decoded
    case h_1 h xs found =>
      have opened := traced n _ found
      split at decoded
      all_goals try cases decoded
      · next i head =>
        obtain ⟨tag, scalar⟩ := head_limbs replay head
        exact expr_step opened ⟨0, fun _ _ => by
          simp only [Expressions.interpret, List.map_cons, List.headD_cons, tag, scalar]⟩
      · next x head =>
        obtain ⟨tag, _⟩ := head_limbs replay head
        obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp decoded
        have level := (levelAt_reads replay traced hu).eq
        exact expr_step opened ⟨0, fun _ _ => by
          simp only [Expressions.interpret, List.map_cons, List.headD_cons, tag]
          exact congrArg VLean.Expr.sort level⟩
      · next x y head =>
        obtain ⟨tag, _⟩ := head_limbs replay head
        obtain ⟨us, hus, rfl⟩ := Option.map_eq_some_iff.mp decoded
        have levels := levelsAt_reads replay traced hus
        exact expr_step opened ⟨0, fun _ _ => by
          simp only [Expressions.interpret, List.map_cons, List.headD_cons, tag]
          exact congrArg (VLean.Expr.const _) levels⟩
      · next x y head =>
        obtain ⟨tag, _⟩ := head_limbs replay head
        obtain ⟨a, ha, rest⟩ := Option.bind_eq_some_iff.mp decoded
        obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp rest
        obtain ⟨i, hi⟩ := ih ha
        obtain ⟨j, hj⟩ := ih hb
        exact expr_step opened ⟨i + j, fun n le => by
          simp only [Expressions.interpret, List.map_cons, List.headD_cons, tag]
          exact congrArg₂ VLean.Expr.app (hi n (by omega)) (hj n (by omega))⟩
      · next x y head =>
        obtain ⟨tag, _⟩ := head_limbs replay head
        obtain ⟨a, ha, rest⟩ := Option.bind_eq_some_iff.mp decoded
        obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp rest
        obtain ⟨i, hi⟩ := ih ha
        obtain ⟨j, hj⟩ := ih hb
        exact expr_step opened ⟨i + j, fun n le => by
          simp only [Expressions.interpret, List.map_cons, List.headD_cons, tag]
          exact congrArg₂ VLean.Expr.lam (hi n (by omega)) (hj n (by omega))⟩
      · next x y head =>
        obtain ⟨tag, _⟩ := head_limbs replay head
        obtain ⟨a, ha, rest⟩ := Option.bind_eq_some_iff.mp decoded
        obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp rest
        obtain ⟨i, hi⟩ := ih ha
        obtain ⟨j, hj⟩ := ih hb
        exact expr_step opened ⟨i + j, fun n le => by
          simp only [Expressions.interpret, List.map_cons, List.headD_cons, tag]
          exact congrArg₂ VLean.Expr.pi (hi n (by omega)) (hj n (by omega))⟩
      · next x y z head =>
        obtain ⟨tag, _⟩ := head_limbs replay head
        obtain ⟨a, ha, rest⟩ := Option.bind_eq_some_iff.mp decoded
        obtain ⟨b, hb, rest⟩ := Option.bind_eq_some_iff.mp rest
        obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp rest
        obtain ⟨i, hi⟩ := ih ha
        obtain ⟨j, hj⟩ := ih hb
        obtain ⟨l, hl⟩ := ih hc
        exact expr_step opened ⟨i + j + l, fun n le => by
          simp only [Expressions.interpret, List.map_cons, List.headD_cons, tag]
          exact congr (congrArg₂ VLean.Expr.letE (hi n (by omega)) (hj n (by omega))) (hl n (by omega))⟩
      · next i x y head =>
        obtain ⟨tag, scalar⟩ := head_limbs replay head
        obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp decoded
        obtain ⟨j, hj⟩ := ih ha
        refine expr_step opened ⟨j, fun n le => ?_⟩
        simp only [Expressions.interpret, List.map_cons, List.headD_cons, tag, scalar]
        exact congrArg (VLean.Expr.proj _ i) (hj n le)
      · next i x head =>
        obtain ⟨tag, scalar⟩ := head_limbs replay head
        obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp decoded
        obtain ⟨j, hj⟩ := ih ha
        refine expr_step opened ⟨j, fun n le => ?_⟩
        simp only [Expressions.interpret, List.map_cons, List.headD_cons, tag, scalar]
        exact congrArg (VLean.Expr.fvar i) (hj n le)

end VLean.EndToEnd.Pins
