import Proof.K.Arrays.Rows
import Proof.K.Levels
import Proof.K.Expressions.Read

/-! The maximum over the universe parameters of a list is the value
stored by AIR 10. This supplies both level inputs of the expression reader. -/

set_option autoImplicit false
namespace VLean.K.Arrays
open Swirl Stores Expressions
local notation "c" => Swirl.Expr.cur
local infixl:65 " +ₑ " => Swirl.Expr.add

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}

theorem levels (batch : Batch key params pvs heights traces events) (level : Levels.checkAir key = true) :
    Levels.Interprets traces (Levels.read traces) := by
  obtain ⟨_, balance, ext⟩ := batch.balance
  exact Levels.read_interprets batch.decoded batch.stores level batch.evaluation balance ext

theorem level_lpb (batch : Batch key params pvs heights traces events)
    (level : Levels.checkAir key = true) {trace : Trace} {j : Nat} {id kind x y lpb zero pos : F}
    (found : ReadAt traces .level trace j id [kind, x, y, lpb, zero, pos]) :
    Core.lpb (Levels.read traces id) = lpb.val ∧ lpb.val < 2 ^ 28 := by
  have eq := (Levels.record_of_read found).2
  simp only [List.cons.injEq, and_true] at eq
  rw [eq.2.2.2.1]
  exact ⟨(levels batch level _ _ _ _ found).lpb.symm,
    (Levels.bounds_of_read level batch.evaluation batch.bounds found).2⟩

theorem level_succ (batch : Batch key params pvs heights traces events)
    (level : Levels.checkAir key = true) {id x y lpb zero pos : F}
    (sent : ((4, [id, 2, x, y, lpb, zero, pos]), (1 : F)) ∈ events) :
    Levels.read traces id = .succ (Levels.read traces x) := by
  obtain ⟨_, balance, ext⟩ := batch.balance
  obtain ⟨row, _, eq, den⟩ := (levels batch level).lookup batch.decoded batch.stores
    batch.evaluation balance ext sent
  simp only [List.cons.injEq, and_true] at eq
  rw [eq.2.1]
  have kind := eq.1.symm
  cases den.constructor with
  | succ _ _ _ eq => exact eq
  | _ => grind

theorem fold_max_snoc {α : Type} (attr : α → Nat) (xs : List α) (x : α) :
    (xs ++ [x]).foldr (fun y b => max (attr y) b) 0 =
      max (xs.foldr (fun y b => max (attr y) b) 0) (attr x) := by
  induction xs with
  | nil => simp
  | cons _ _ ih => simp only [List.cons_append, List.foldr_cons, ih, Nat.max_assoc]

noncomputable def readLevels (traces : List (Option Trace)) (id : F) :=
  (Kind.level.read traces id).map (Levels.read traces)

theorem levels_lpb (batch : Batch key params pvs heights traces events)
    (level : Levels.checkAir key = true) (inv : checkInventory key = true)
    {id snoc prior entry len lpb : F}
    (sent : ((6, [id, snoc, prior, entry, len, lpb]), (1 : F)) ∈ events) :
    (readLevels traces id).foldr (fun u b => max (Core.lpb u) b) 0 = lpb.val ∧ lpb.val < 2 ^ 28 := by
  induction rank : id.val using Nat.strong_induction_on generalizing id snoc prior entry len lpb with
  | ind _ ih =>
    obtain ⟨trace, j, found⟩ := lookup (b := .level) batch sent
    let r := frameAt trace #[] j
    have h : Checked events Kind.level.reqs r := checked batch inv found
    have eq : [snoc, prior, entry, len, lpb] =
        [cell r.cur 7, cell r.cur 8, cell r.cur 9, cell r.cur 10, cell r.cur 11] := found.fieldsEq
    simp only [List.cons.injEq, and_true] at eq
    rw [eq.2.2.2.2]
    rcases tag_bit h with off | on
    · have z : cell r.cur 11 = 0 := h.gatedZero (gate := Kind.level.nilGate) (poly := c 11)
        (by simp [Kind.reqs, Kind.common]) (nil_gate h off)
      rw [readLevels, read_nil batch found off, z]
      exact ⟨rfl, by decide⟩
    · have prev : ((6, [cell r.cur 8, cell r.cur 17, cell r.cur 18, cell r.cur 19,
          cell r.cur 20, cell r.cur 21]), (1 : F)) ∈ events := prefix_request h on
      have lt := prefix_lt batch found h on
      have earlier := ih _ (rank ▸ lt) prev rfl
      have active : cell r.cur 12 = 1 := (gate_eq h).trans on
      have unit := h.requestAt (gate := c 12) (cols := 9 :: List.range' 22 6) (bus := 4)
        (by simp [Kind.reqs]) active
      obtain ⟨s, t, i, bus, sentLevel⟩ := batch.lookup (.inr rfl) unit
      have isLevel : s = .level := by cases s <;> simp [Store.bus] at bus ⊢
      subst s
      have last := level_lpb (id := cell r.cur 9) (kind := cell r.cur 22)
        (x := cell r.cur 23) (y := cell r.cur 24) (lpb := cell r.cur 25)
        (zero := cell r.cur 26) (pos := cell r.cur 27) batch level sentLevel
      have maximum := h.maximumColsAt (gate := c 12) (left := 21) (right := 25)
        (bit := 28) (product := 29) (lo := 30) (hi := 31)
        (by intro req mem; simp [Kind.reqs, mem]) active earlier.2 last.2
      have sum : cell r.cur 11 = cell r.cur 25 + cell r.cur 29 :=
        h.equalAt (gate := 12) (rhs := c 25 +ₑ c 29) (by simp [Kind.reqs]) active
      rw [sum, maximum]
      refine ⟨?_, max_lt earlier.2 last.2⟩
      rw [readLevels, read_snoc batch found h on, List.map_append, List.map_singleton,
        fold_max_snoc Core.lpb, last.1]
      exact congrArg (fun x => max x _) earlier.1

/-- Only the level readers are set here. Slot allocation and literal payloads
remain external to the two array stores. -/
noncomputable def withLevels (d : Decoders) (traces : List (Option Trace)) : Decoders :=
  { d with readLevel := Levels.read traces, readLevels := readLevels traces }

theorem agrees (batch : Batch key params pvs heights traces events)
    (level : Levels.checkAir key = true) (inv : checkInventory key = true) (d : Decoders) :
    (withLevels d traces).Agrees traces events where
  level _ _ _ _ _ _ _ _ _ found := (level_lpb batch level found).1
  levels _ _ _ _ _ _ sent := (levels_lpb batch level inv sent).1

end VLean.K.Arrays
