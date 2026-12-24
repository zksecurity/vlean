import Proof.K.Judgment.StringRules.Constants
import Proof.K.Judgment.StringRules.Literal

/-! Interpretation of the StringList requests on bus 116. Their providers
are `string-list-nil` and `string-list-cons` of AIR 233. A cons row requests
the tail at a strictly smaller rank, so the list is read by induction on the
rank. Every ConstType premise lies below the rank of its row. -/

set_option autoImplicit false
namespace VLean.K.Judgment.StringRules
open Swirl Core Expressions JudgmentRouting
open Core.Families (Context)
open Application (Store)
open LevelNorm (Member Split on eq need natural)
open Normal (Active)
open Stuck (complement)
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub

/-- What the rows of the group read from the stores and the declarations:
the expression and array stores with their level readers, the ranks of the
ConstType providers, the literal reads and the pinned string constants. -/
structure Reads (key : OracleCircuit) (params : Array F) (pvs : List (Array F))
    (heights : List (Option Nat)) (traces : List (Option Trace)) (events : List Event)
    (d : Decoders) (Γ : Context) : Prop where
  store : Store key params pvs heights traces events d
  levels : Levels.checkAir key = true
  reader : d.readLevel = Levels.read traces
  arrays : ∀ i, d.readLevels i = (Arrays.Kind.level.read traces i).map d.readLevel
  ranks : Constants.checkDeclarationRanks key = true
  literals : ReadsLiterals d traces events
  strings : ReadsStrings params d Γ.1 traces events

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {Γ : Context} {r : Frame}

theorem listBus (inventory : checkInventory key = true) :
    Normal.checkBus key 116 [listNil, listCons] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp inventory).1).1

/-- The rank of a StringList request is a 28-bit natural. -/
theorem listRank (batch : Batch key params pvs heights traces events)
    (inventory : checkInventory key = true) {s i xs rank : F}
    (sent : ((116, [s, i, xs, rank]), (1 : F)) ∈ events) : rank.val < 2 ^ 28 := by
  obtain ⟨m, hm, r, h, payload⟩ :=
    Normal.provider_of_request batch (listBus inventory) (by decide) sent
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl <;>
    simp only [listNil, listCons, List.map_cons, List.map_nil, total, List.cons.injEq,
      and_true] at payload <;>
    obtain ⟨_, _, _, rfl⟩ := payload <;>
    exact h.natBound (by decide)

/-- The record in column 9 of either row is the string literal. -/
private theorem literal_at {m : Member} (h : Active params events m r)
    (record : Normal.record m.selector 3 9 9 ∈ m.reads)
    (tag : eq m.selector 10 (k 10) ∈ m.zeros) :
    ((3, [cell r.cur 9, 10, cell r.cur 11, cell r.cur 12, cell r.cur 13, cell r.cur 14,
      cell r.cur 15, cell r.cur 16, cell r.cur 17]), (1 : F)) ∈ events := by
  have sent := (h.expr record).fields
  rwa [show cell r.cur (9 + 1) = 10 from h.column (rhs := k 10) tag] at sent

/-- `string-list-nil`: the index is the scalar count of the literal, and
the list is `List.nil` at the zero level applied to `Char`. -/
theorem nil_row (h : Active params events listNil r)
    (reads : Reads key params pvs heights traces events d Γ)
    (decl : Constants.ReadsConstType key params pvs traces events d Γ (cell r.cur 27).val)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ (cell r.cur 27).val) :
    readExpr d traces (cell r.cur 9) = .strLit (stringAt d traces (cell r.cur 9)) ∧
      StringList Γ.1 (stringAt d traces (cell r.cur 9)) (cell r.cur 6).val
        (readExpr d traces (cell r.cur 18)) := by
  obtain ⟨str, length⟩ := string_of_record reads.store (literal_at h (by decide) (by decide))
  have index : cell r.cur 6 = cell r.cur 11 := h.column (rhs := c 11) (by decide)
  have app : readExpr d traces (cell r.cur 18) =
      .app (readExpr d traces (cell r.cur 20)) (readExpr d traces (cell r.cur 21)) :=
    app_record h reads.store (start := 18) (by decide) (by decide)
  have head : readExpr d traces (cell r.cur 20) = .const (d.slot (cell r.cur 33)) [.zero] :=
    nilHead.shape h (parent := 27) (by decide) reads.store reads.levels reads.reader reads.arrays
  have char : readExpr d traces (cell r.cur 21) = .const (d.slot (cell r.cur 88)) [] :=
    nilChar.shape h (parent := 27) (by decide) reads.store reads.levels reads.reader reads.arrays
  have nilDecl : stringConstant Γ.1 (d.slot (cell r.cur 33)) .listNil 1 (cell r.cur 84).val :=
    nilHead.declared h (parent := 27) (by decide) reads.store reads.ranks decl
      reads.strings.types ih reads.strings.pins.listNil
  have charDecl : stringConstant Γ.1 (d.slot (cell r.cur 88)) .charType 0 (cell r.cur 133).val :=
    nilChar.declared h (parent := 27) (by decide) reads.store reads.ranks decl
      reads.strings.types ih reads.strings.char
  refine ⟨str, ?_⟩
  rw [app, head, char]
  exact .string_list_nil _ _ _ _ _ (by rw [index, length]) nilDecl charDecl

/-- The natural literal of a cons row is the code of the scalar: it has no
limb when the scalar is zero and the scalar as its only limb otherwise. -/
private theorem scalar_literal (h : Active params events listCons r)
    (reads : Reads key params pvs heights traces events d Γ) :
    readExpr d traces (cell r.cur 169) = .natLit (cell r.cur 18).val := by
  have live : cell r.cur 1 = 1 := h.live
  have record : ((3, [cell r.cur 169, 9, cell r.cur 227, cell r.cur 228, cell r.cur 229,
      cell r.cur 230, cell r.cur 231, cell r.cur 232, cell r.cur 233]), (1 : F)) ∈ events := by
    have sent : ((3, [cell r.cur 169, cell r.cur 226, cell r.cur 227, cell r.cur 228,
        cell r.cur 229, cell r.cur 230, cell r.cur 231, cell r.cur 232, cell r.cur 233]),
        (1 : F)) ∈ events := fields h (start := 226) (width := 8) (by decide)
    rwa [show cell r.cur 226 = 9 from h.column (rhs := k 9) (by decide)] at sent
  obtain ⟨expr, length⟩ := nat_of_record reads.store record
  have indicator := h.test (value := c 18) (bit := 224) (inverse := 225) (by decide)
  have count : cell r.cur 227 = 1 + cell r.cur 224 * -1 :=
    h.column (rhs := complement 224) (by decide)
  rw [expr]
  apply literal_value
  by_cases zero : cell r.cur 18 = 0
  · have bit : cell r.cur 224 = 1 := by simpa only [total, zero, ite_true] using indicator
    rw [count, bit] at length
    exact .inl ⟨length.trans (by decide), by rw [zero]; rfl⟩
  · have bit : cell r.cur 224 = 0 := by simpa only [total, zero, ite_false] using indicator
    have gate : cell r.cur 234 = 1 := by
      have z := h.poly (e := complement 224 -ₑ c 234) (by decide)
      simp only [complement, total, bit] at z
      grind
    have sent : ((95, [cell r.cur 169, 0, cell r.cur 18]), (1 : F)) ∈ events := by
      simpa only [scalarDigit, emit, List.map_cons, List.map_nil, total, live, gate,
        Fin.one_mul] using h.send (it := scalarDigit) (by decide)
    rw [count, bit] at length
    exact .inr ⟨length.trans (by decide), reads.literals.limb record sent⟩

/-- `string-list-cons`: the list applies `List.cons` at the zero level to
`Char`, to `Char.ofNat` of the code of the scalar at the index, and to the
tail read at the next index. -/
theorem cons_row (h : Active params events listCons r)
    (reads : Reads key params pvs heights traces events d Γ)
    (decl : Constants.ReadsConstType key params pvs traces events d Γ (cell r.cur 39).val)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ (cell r.cur 39).val)
    (rest : StringList Γ.1 (stringAt d traces (cell r.cur 9)) ((cell r.cur 6).val + 1)
      (readExpr d traces (cell r.cur 33))) :
    readExpr d traces (cell r.cur 9) = .strLit (stringAt d traces (cell r.cur 9)) ∧
      StringList Γ.1 (stringAt d traces (cell r.cur 9)) (cell r.cur 6).val
        (readExpr d traces (cell r.cur 30)) := by
  have literal := literal_at h (by decide) (by decide)
  obtain ⟨str, _⟩ := string_of_record reads.store literal
  have scalarSent : ((115, [cell r.cur 9, cell r.cur 6, cell r.cur 18]), (1 : F)) ∈ events := by
    simpa only [List.map_cons, List.map_nil, total] using
      h.request (bus := 115) (message := [c 9, c 6, c 18]) (by decide)
  obtain ⟨scalar, valid⟩ := reads.literals.scalar literal scalarSent
  have xs : readExpr d traces (cell r.cur 30) =
      .app (readExpr d traces (cell r.cur 32)) (readExpr d traces (cell r.cur 33)) :=
    app_record h reads.store (start := 30) (by decide) (by decide)
  have fn : readExpr d traces (cell r.cur 32) =
      .app (readExpr d traces (cell r.cur 48)) (readExpr d traces (cell r.cur 49)) :=
    app_at h reads.store (start := 47) (by decide) (by decide)
  have partialCons : readExpr d traces (cell r.cur 48) =
      .app (readExpr d traces (cell r.cur 56)) (readExpr d traces (cell r.cur 57)) :=
    app_at h reads.store (start := 55) (by decide) (by decide)
  have character : readExpr d traces (cell r.cur 49) =
      .app (readExpr d traces (cell r.cur 168)) (readExpr d traces (cell r.cur 169)) :=
    app_at h reads.store (start := 167) (by decide) (by decide)
  have cons : readExpr d traces (cell r.cur 56) = .const (d.slot (cell r.cur 64)) [.zero] :=
    consHead.shape h (parent := 39) (by decide) reads.store reads.levels reads.reader reads.arrays
  have char : readExpr d traces (cell r.cur 57) = .const (d.slot (cell r.cur 119)) [] :=
    consChar.shape h (parent := 39) (by decide) reads.store reads.levels reads.reader reads.arrays
  have ofNat : readExpr d traces (cell r.cur 168) = .const (d.slot (cell r.cur 176)) [] :=
    consOfNat.shape h (parent := 39) (by decide) reads.store reads.levels reads.reader reads.arrays
  have consDecl : stringConstant Γ.1 (d.slot (cell r.cur 64)) .listCons 1 (cell r.cur 115).val :=
    consHead.declared h (parent := 39) (by decide) reads.store reads.ranks decl
      reads.strings.types ih reads.strings.pins.listCons
  have charDecl : stringConstant Γ.1 (d.slot (cell r.cur 119)) .charType 0 (cell r.cur 164).val :=
    consChar.declared h (parent := 39) (by decide) reads.store reads.ranks decl
      reads.strings.types ih reads.strings.char
  have ofNatDecl : stringConstant Γ.1 (d.slot (cell r.cur 176)) .charOfNat 0
      (cell r.cur 221).val :=
    consOfNat.declared h (parent := 39) (by decide) reads.store reads.ranks decl
      reads.strings.types ih reads.strings.pins.charOfNat
  refine ⟨str, ?_⟩
  rw [xs, fn, partialCons, cons, char, character, ofNat, scalar_literal h reads, ← valid]
  exact .string_list_cons _ _ _ _ _ _ _ _ _ rest consDecl charDecl ofNatDecl scalar

/-- A unit StringList request reads the characters of its string literal
from the requested index. The judgments and declarations are used only
below the rank of the request. -/
theorem list_of_request (inventory : checkInventory key = true)
    (reads : Reads key params pvs heights traces events d Γ) {limit : Nat}
    (decl : Constants.ReadsConstType key params pvs traces events d Γ limit)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ limit)
    {s i xs rank : F} (sent : ((116, [s, i, xs, rank]), (1 : F)) ∈ events)
    (le : rank.val ≤ limit) :
    readExpr d traces s = .strLit (stringAt d traces s) ∧
      StringList Γ.1 (stringAt d traces s) i.val (readExpr d traces xs) := by
  induction n : rank.val using Nat.strong_induction_on generalizing s i xs rank with
  | ind _ step =>
    obtain ⟨m, hm, r, h, payload⟩ :=
      Normal.provider_of_request reads.store.batch (listBus inventory) (by decide) sent
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · simp only [listNil, List.map_cons, List.map_nil, total, List.cons.injEq,
        and_true] at payload
      obtain ⟨rfl, rfl, rfl, rfl⟩ := payload
      exact nil_row h reads (decl.mono le) (below_mono ih le)
    · simp only [listCons, List.map_cons, List.map_nil, total, List.cons.injEq,
        and_true] at payload
      obtain ⟨rfl, rfl, rfl, rfl⟩ := payload
      have tail : ((116, [cell r.cur 9, 1 + cell r.cur 6, cell r.cur 33, cell r.cur 44]),
          (1 : F)) ∈ events := by
        simpa only [List.map_cons, List.map_nil, total] using
          h.request (bus := 116) (message := [c 9, k 1 +ₑ c 6, c 33, c 44]) (by decide)
      have lt : (cell r.cur 44).val < (cell r.cur 39).val :=
        Stuck.smaller h (gate := c 1) (parent := 39) (rank := 44) (by decide) (by decide) h.live
          (listRank reads.store.batch inventory tail)
      have rest := (step _ (n ▸ lt) tail (lt.le.trans le) rfl).2
      rw [succ_val (h.natBound (col := 6) (by decide))] at rest
      exact cons_row h reads (decl.mono le) (below_mono ih le) rest

end VLean.K.Judgment.StringRules
