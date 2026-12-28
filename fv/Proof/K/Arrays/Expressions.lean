import Proof.K.Arrays.Levels
import Proof.K.Expressions

/-! Interpretation of expression arrays for the rules on lists of terms. -/

set_option autoImplicit false
namespace VLean.K.Arrays
open Swirl Stores Expressions
local notation "c" => Swirl.Expr.cur
local infixl:65 " +ₑ " => Swirl.Expr.add

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders}

noncomputable def readArray (d : Decoders) (traces : List (Option Trace)) (id : F) :=
  (Kind.expr.read traces id).map (readExpr d traces)

structure Attributes (terms : List VLean.Expr) (lbr fvb : F) : Prop where
  lbr_eq : Core.arrayLbr terms = lbr.val
  fvb_eq : terms.foldr (fun x b => max x.fvb b) 0 = fvb.val
  lbr_lt : lbr.val < 2 ^ 28
  fvb_lt : fvb.val < 2 ^ 28

theorem entry_bounds (batch : Batch key params pvs heights traces events)
    (expr : Expressions.checkInventory key = true) {id kind x y z lbr fvb lpb ax : F}
    (unit : ((3, [id, kind, x, y, z, lbr, fvb, lpb, ax]), (1 : F)) ∈ events) :
    lbr.val < 2 ^ 28 ∧ fvb.val < 2 ^ 28 := by
  obtain ⟨_, _, _, found⟩ := batch.lookupExpr unit
  have eq := fields_eq found
  simp only [List.cons.injEq, and_true] at eq
  obtain ⟨_, _, _, _, hlbr, hfvb, _, _⟩ := eq
  rw [hlbr, hfvb]
  have bounds := (batch.checkedRow expr found).attributesBound
  exact ⟨bounds.1, bounds.2.1⟩

theorem attributes (batch : Batch key params pvs heights traces events)
    (expr : Expressions.checkInventory key = true) (inv : checkInventory key = true)
    (agree : d.Agrees traces events) {id snoc prior entry len lbr fvb : F}
    (sent : ((5, [id, snoc, prior, entry, len, lbr, fvb]), (1 : F)) ∈ events) :
    Attributes (readArray d traces id) lbr fvb := by
  induction rank : id.val using Nat.strong_induction_on generalizing id snoc prior entry len lbr fvb with
  | ind _ ih =>
    obtain ⟨trace, j, found⟩ := lookup (b := .expr) batch sent
    let r := frameAt trace #[] j
    have h : Checked events Kind.expr.reqs r := checked batch inv found
    have eq : [snoc, prior, entry, len, lbr, fvb] =
        [cell r.cur 7, cell r.cur 8, cell r.cur 9, cell r.cur 10, cell r.cur 11, cell r.cur 12] :=
      found.fieldsEq
    simp only [List.cons.injEq, and_true] at eq
    rw [eq.2.2.2.2.1, eq.2.2.2.2.2]
    rcases tag_bit h with off | on
    · have l : cell r.cur 11 = 0 := h.gatedZero (gate := Kind.expr.nilGate) (poly := c 11)
        (by simp [Kind.reqs, Kind.common]) (nil_gate h off)
      have f : cell r.cur 12 = 0 := h.gatedZero (gate := Kind.expr.nilGate) (poly := c 12)
        (by simp [Kind.reqs]) (nil_gate h off)
      rw [readArray, read_nil batch found off, l, f]
      exact ⟨rfl, rfl, by decide, by decide⟩
    · have prev : ((5, [cell r.cur 8, cell r.cur 18, cell r.cur 19, cell r.cur 20,
          cell r.cur 21, cell r.cur 22, cell r.cur 23]), (1 : F)) ∈ events := prefix_request h on
      have earlier := ih _ (rank ▸ prefix_lt batch found h on) prev rfl
      have active : cell r.cur 13 = 1 := (gate_eq h).trans on
      have unit : ((3, [cell r.cur 9, cell r.cur 24, cell r.cur 25, cell r.cur 26,
          cell r.cur 27, cell r.cur 28, cell r.cur 29, cell r.cur 30, cell r.cur 31]), (1 : F)) ∈ events :=
        h.requestAt (gate := c 13) (cols := 9 :: List.range' 24 8) (bus := 3)
          (by simp [Kind.reqs]) active
      have last := batch.unit_attributes expr agree unit
      have bounds := entry_bounds batch expr unit
      have lmax := h.maximumColsAt (gate := c 13) (left := 22) (right := 28)
        (bit := 32) (product := 33) (lo := 34) (hi := 35)
        (by intro req mem; simp [Kind.reqs, mem]) active earlier.lbr_lt bounds.1
      have fmax := h.maximumColsAt (gate := c 13) (left := 23) (right := 29)
        (bit := 36) (product := 37) (lo := 38) (hi := 39)
        (by intro req mem; simp [Kind.reqs, mem]) active earlier.fvb_lt bounds.2
      have l : cell r.cur 11 = cell r.cur 28 + cell r.cur 33 :=
        h.equalAt (gate := 13) (rhs := c 28 +ₑ c 33) (by simp [Kind.reqs]) active
      have f : cell r.cur 12 = cell r.cur 29 + cell r.cur 37 :=
        h.equalAt (gate := 13) (rhs := c 29 +ₑ c 37) (by simp [Kind.reqs]) active
      rw [readArray, read_snoc batch found h on, List.map_append, List.map_singleton, l, f]
      constructor
      · rw [Core.arrayLbr, fold_max_snoc VLean.Expr.lbr, last.1, lmax]
        exact congrArg (fun x => max x _) earlier.lbr_eq
      · rw [fold_max_snoc VLean.Expr.fvb, last.2.1, fmax]
        exact congrArg (fun x => max x _) earlier.fvb_eq
      · rw [lmax]; exact max_lt earlier.lbr_lt bounds.1
      · rw [fmax]; exact max_lt earlier.fvb_lt bounds.2

theorem expression_array (batch : Batch key params pvs heights traces events)
    (expr : Expressions.checkInventory key = true) (inv : checkInventory key = true)
    (agree : d.Agrees traces events) {id snoc prior entry len lbr fvb : F}
    (sent : ((5, [id, snoc, prior, entry, len, lbr, fvb]), (1 : F)) ∈ events) :
    let read := readArray d traces
    (read id).length = len.val ∧ len.val < 2 ^ 28 ∧ Attributes (read id) lbr fvb ∧
      ((snoc = 0 ∧ read id = []) ∨ (snoc = 1 ∧ prior.val < id.val ∧
        read id = read prior ++ [readExpr d traces entry])) := by
  have v := view (b := .expr) batch inv sent
  refine ⟨by simp [readArray, v.length], v.bound, attributes batch expr inv agree sent, ?_⟩
  rcases v.cases with ⟨off, nil⟩ | ⟨on, lt, step⟩
  · exact .inl ⟨off, by simp [readArray, nil]⟩
  · exact .inr ⟨on, lt, by simp [readArray, step]⟩

end VLean.K.Arrays
