import Proof.K.Range.Counts

/-! The rows that provide RecData (bus 81) and RecK (bus 83). There are seven
sites in five groups: an imported recursor (AIR 56), an ordinary family
(AIR 212), the empty and the two direct rules (AIR 213) and the original and
auxiliary recursors of a nested block (AIR 242). For each site this file
lists the exact messages, the slot request (bus 7) of the same row and the
constraints that connect them. Every other interaction on the two buses has
to be a request with a bit count. -/

set_option autoImplicit false
namespace VLean.K.Family.RecData
open Swirl

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

/-- A kind of row that provides recursor data. -/
inductive Provider where
  | imported
  | ordinary
  | empty
  | positive
  | prop
  | original
  | auxiliary
  deriving DecidableEq, Repr

def Provider.all : List Provider :=
  [.imported, .ordinary, .empty, .positive, .prop, .original, .auxiliary]

theorem Provider.mem_all (p : Provider) : p ∈ Provider.all := by cases p <;> decide

def Provider.air : Provider → Nat
  | .imported => 56
  | .ordinary => 212
  | .empty | .positive | .prop => 213
  | .original | .auxiliary => 242

/-- The column that selects the row. -/
def Provider.gate : Provider → Nat
  | .imported | .ordinary | .empty => 0
  | .positive => 1
  | .prop => 2
  | .original => 52
  | .auxiliary => 53

/-- The first of the 24 columns of the slot record. -/
def Provider.slot : Provider → Nat
  | .imported => 1
  | .ordinary => 233
  | .empty => 35
  | .positive | .prop => 48
  | .original => 184
  | .auxiliary => 176

/-- The number of parameters of the block. -/
def Provider.numParams : Provider → Expr
  | .imported => c 68
  | .ordinary => c 223
  | .empty | .positive | .prop => k 0
  | .original => c 142
  | .auxiliary => c 131

def Provider.numMotives : Provider → Expr
  | .imported => c 74
  | .ordinary => c 26
  | .empty | .positive | .prop => k 1
  | .original => c 136
  | .auxiliary => c 125

def Provider.numMinors : Provider → Expr
  | .imported => c 77
  | .ordinary => c 163
  | .empty => k 0
  | .positive | .prop => c 36
  | .original => c 139
  | .auxiliary => c 128

/-- The first field of a RecData message after the identifier. It is the
position of the first index in the type of the recursor. -/
def Provider.recPrefix : Provider → Expr
  | .imported => (c 68 +ₑ c 74) +ₑ c 77
  | .ordinary => (c 26 +ₑ c 163) +ₑ c 223
  | .empty => k 1
  | .positive | .prop => k 1 +ₑ c 36
  | .original => c 220
  | .auxiliary => c 218

def Provider.numIndices : Provider → Expr
  | .imported => c 71
  | .ordinary => c 114
  | .empty | .positive | .prop => k 0
  | .original => c 178
  | .auxiliary => c 167

/-- The K flag of the recursor. A nested block has none. -/
def Provider.isK : Provider → Expr
  | .imported => c 80
  | .ordinary => c 86
  | .empty | .positive | .original | .auxiliary => k 0
  | .prop => c 207

def Provider.rank : Provider → Expr
  | .imported => k 0
  | .ordinary => c 372
  | .empty => c 68
  | .positive | .prop => c 97
  | .original => c 236
  | .auxiliary => c 234

/-- The multiplicity column of the RecData message. -/
def Provider.dataMult : Provider → Nat
  | .imported => 92
  | .ordinary => 766
  | .empty => 432
  | .positive => 447
  | .prop => 463
  | .original => 601
  | .auxiliary => 613

/-- The multiplicity column of the RecK message, and the column that has to
be 1 when that multiplicity is not zero. -/
def Provider.kMult : Provider → Option (Nat × Nat)
  | .imported => some (94, 93)
  | .ordinary => some (768, 587)
  | .empty => some (433, 265)
  | .positive => some (448, 271)
  | .prop => some (464, 274)
  | .original | .auxiliary => none

def Provider.dataMessage (p : Provider) : List Expr := [c p.slot, p.recPrefix, p.numIndices, p.rank]

def Provider.kMessage (p : Provider) : List Expr := [c p.slot, p.numParams, p.rank]

def Provider.dataProvides (p : Provider) : Interaction := ⟨81, p.dataMessage, .neg (c p.dataMult), 0⟩

def Provider.kProvides (p : Provider) : Option Interaction :=
  p.kMult.map fun m => ⟨83, p.kMessage, .neg (c m.1), 0⟩

/-- The slot request of the row. -/
def Provider.slotRequest (p : Provider) : Interaction :=
  ⟨7, (List.range 24).map fun i => c (p.slot + i), c p.gate, 1⟩

/-- An inactive row provides no RecData, the slot has kind 6 and the rank of
the message, and the prefix counts parameters, motives and minor premises. -/
def Provider.zeros : Provider → List Expr
  | .imported => [(k 1 +ₑ c 0 *ₑ k (-1)) *ₑ c 92, c 0 *ₑ (c 2 -ₑ k 6), c 0 *ₑ c 8]
  | .ordinary => [(k 1 -ₑ c 0) *ₑ c 766, c 0 *ₑ (c 234 -ₑ k 6), c 0 *ₑ (c 240 -ₑ c 372)]
  | .empty => [(k 1 -ₑ c 0) *ₑ c 432, c 0 *ₑ (c 36 -ₑ k 6), c 0 *ₑ (c 42 -ₑ c 68)]
  | .positive => [(k 1 -ₑ c 1) *ₑ c 447, c 1 *ₑ (c 49 -ₑ k 6), c 1 *ₑ (c 55 -ₑ c 97)]
  | .prop => [(k 1 -ₑ c 2) *ₑ c 463, c 2 *ₑ (c 49 -ₑ k 6), c 2 *ₑ (c 55 -ₑ c 97)]
  | .original => [(k 1 -ₑ c 52) *ₑ c 601, c 52 *ₑ (c 185 -ₑ k 6), c 52 *ₑ (c 191 -ₑ c 236),
      c 52 *ₑ (((c 136 +ₑ c 139) +ₑ c 142) -ₑ c 220)]
  | .auxiliary => [(k 1 -ₑ c 53) *ₑ c 613, c 53 *ₑ (c 177 -ₑ k 6), c 53 *ₑ (c 183 -ₑ c 234),
      c 53 *ₑ (((c 125 +ₑ c 128) +ₑ c 131) -ₑ c 218)]

/-- The constraints of the RecK multiplicity. Those of the empty rule and of
the positive direct rule set the gated column to zero. -/
def Provider.kZeros : Provider → List Expr
  | .imported => [(k 1 +ₑ c 93 *ₑ k (-1)) *ₑ c 94, (c 0 *ₑ c 80) -ₑ c 93,
      c 0 *ₑ (c 80 *ₑ (k (-1) +ₑ c 80))]
  | .ordinary => [(k 1 -ₑ c 0) *ₑ c 768, (c 0 *ₑ (k 1 +ₑ c 587 *ₑ k (-1))) *ₑ c 768,
      c 0 *ₑ (c 86 -ₑ c 587)]
  | .empty => [(k 1 -ₑ c 0) *ₑ c 433, (c 0 *ₑ (k 1 +ₑ c 265 *ₑ k (-1))) *ₑ c 433,
      c 0 *ₑ (k 0 -ₑ c 265)]
  | .positive => [(k 1 -ₑ c 1) *ₑ c 448, (c 1 *ₑ (k 1 +ₑ c 271 *ₑ k (-1))) *ₑ c 448,
      c 1 *ₑ (k 0 -ₑ c 271)]
  | .prop => [(k 1 -ₑ c 2) *ₑ c 464, (c 2 *ₑ (k 1 +ₑ c 274 *ₑ k (-1))) *ₑ c 464,
      c 2 *ₑ (c 207 -ₑ c 274), c 2 *ₑ ((c 104 *ₑ (k 1 +ₑ c 206 *ₑ k (-1))) -ₑ c 207),
      c 2 *ₑ ((k (-1) +ₑ c 36) *ₑ c 104),
      c 2 *ₑ (((k (-1) +ₑ c 36) *ₑ c 105) -ₑ (k 1 +ₑ c 104 *ₑ k (-1)))]
  | .original | .auxiliary => []

/-- The site has its slot request and its constraints. -/
def siteMatches (a : Air) (p : Provider) : Bool :=
  a.id == p.air && a.interactions.contains p.slotRequest && p.zeros.all a.zeros.contains

def interactionMatches (a : Air) (i : Interaction) : Bool :=
  (i.bus != 81 || Range.requestCountBit a.zeros i.count ||
    Provider.all.any fun p => i == p.dataProvides && siteMatches a p) &&
  (i.bus != 83 || Range.requestCountBit a.zeros i.count ||
    Provider.all.any fun p => some i == p.kProvides && siteMatches a p && p.kZeros.all a.zeros.contains)

def checkInventory (key : OracleCircuit) : Bool :=
  key.circuit.airs.all fun a => a.interactions.all (interactionMatches a)

variable {params : Array F} {r : Frame}

/-- The columns of a selected row at a site. -/
structure Provider.Columns (params : Array F) (r : Frame) (p : Provider) : Prop where
  live : cell r.cur p.gate = 1
  kind : cell r.cur (p.slot + 1) = 6
  rank : cell r.cur (p.slot + 7) = total params r p.rank
  recPrefix : total params r p.recPrefix =
    total params r p.numParams + total params r p.numMotives + total params r p.numMinors

private theorem holds {zeros : List Expr} {a : Air} (checked : zeros.all a.zeros.contains = true)
    (satisfied : ∀ z ∈ a.zeros, total params r z = 0) : ∀ z ∈ zeros, total params r z = 0 :=
  fun z mem => satisfied z (List.contains_iff_mem.mp (List.all_eq_true.mp checked z mem))

private theorem cancel {x y : F} (product : x * y = 0) (live : y ≠ 0) : x = 0 :=
  ((babyBear_mul_eq_zero _ _).mp product).resolve_right live

private theorem columns_of_live {p : Provider} (zeros : ∀ z ∈ p.zeros, total params r z = 0)
    (live : cell r.cur p.gate = 1) : p.Columns params r := by
  refine ⟨live, ?_, ?_, ?_⟩ <;> cases p <;>
    simp only [Provider.zeros, Provider.gate, Provider.slot, Provider.rank, Provider.recPrefix,
      Provider.numParams, Provider.numMotives, Provider.numMinors, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq_or_imp, forall_eq, total] at zeros live ⊢ <;> grind

/-- A row whose RecData multiplicity is not zero is selected. -/
theorem dataColumns {a : Air} {p : Provider} (checked : siteMatches a p = true)
    (satisfied : ∀ z ∈ a.zeros, total params r z = 0) (live : cell r.cur p.dataMult ≠ 0) :
    p.Columns params r := by
  have zeros := holds (Bool.and_eq_true_iff.mp checked).2 satisfied
  refine columns_of_live zeros ?_
  cases p <;>
    simp only [Provider.zeros, Provider.gate, Provider.dataMult, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq_or_imp, forall_eq, total] at zeros live ⊢ <;>
    have on := cancel zeros.1 live <;> grind

/-- The columns of a row that provides RecK. Only three sites can. -/
inductive Provider.KColumns (r : Frame) : Provider → Prop
  | imported (flag : cell r.cur 80 = 1) : KColumns r .imported
  | ordinary (flag : cell r.cur 86 = 1) : KColumns r .ordinary
  | prop (flag : cell r.cur 207 = 1) (single : cell r.cur 36 = 1) (one : cell r.cur 104 = 1)
      (nullary : cell r.cur 206 = 0) : KColumns r .prop

theorem Provider.KColumns.isK {p : Provider} (h : p.KColumns r) : total params r p.isK = 1 := by
  cases h <;> assumption

/-- A row whose RecK multiplicity is not zero is selected and has K = 1. -/
theorem kColumns {a : Air} {p : Provider} {mult flag : Nat} (checked : siteMatches a p = true)
    (gated : p.kZeros.all a.zeros.contains = true) (column : p.kMult = some (mult, flag))
    (satisfied : ∀ z ∈ a.zeros, total params r z = 0) (live : cell r.cur mult ≠ 0) :
    p.Columns params r ∧ p.KColumns r := by
  have zeros := holds (Bool.and_eq_true_iff.mp checked).2 satisfied
  have gates := holds gated satisfied
  have both : cell r.cur p.gate = 1 ∧ p.KColumns r := by
    cases p <;>
      simp only [Provider.kMult, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at column <;>
      obtain ⟨rfl, rfl⟩ := column <;>
      simp only [Provider.kZeros, Provider.gate, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, total] at gates ⊢
    · obtain ⟨on, flag, bit⟩ := gates
      have on := cancel on live
      have product : cell r.cur 0 * cell r.cur 80 = 1 := by grind
      have flag : cell r.cur 80 = 1 := by grind
      rw [flag] at product
      exact ⟨by grind, .imported flag⟩
    · obtain ⟨on, flag, tie⟩ := gates
      have on : cell r.cur 0 = 1 := by have := cancel on live; grind
      have flag := cancel flag live
      rw [on] at flag tie
      exact ⟨on, .ordinary (by grind)⟩
    · obtain ⟨on, flag, tie⟩ := gates
      have on : cell r.cur 0 = 1 := by have := cancel on live; grind
      have flag := cancel flag live
      rw [on] at flag tie
      exact absurd (show (1 : F) = 0 by grind) (by decide)
    · obtain ⟨on, flag, tie⟩ := gates
      have on : cell r.cur 1 = 1 := by have := cancel on live; grind
      have flag := cancel flag live
      rw [on] at flag tie
      exact absurd (show (1 : F) = 0 by grind) (by decide)
    · obtain ⟨on, flag, tie, product, single, exact_⟩ := gates
      have on : cell r.cur 2 = 1 := by have := cancel on live; grind
      have flag := cancel flag live
      rw [on] at flag tie product single exact_
      have kFlag : cell r.cur 207 = 1 := by grind
      have oneCtor : cell r.cur 104 ≠ 0 := by
        intro zero
        rw [zero] at product
        exact absurd (show (1 : F) = 0 by grind) (by decide)
      have count : cell r.cur 36 = 1 := by have := cancel ((Fin.one_mul _).symm.trans single) oneCtor; grind
      rw [count] at exact_
      have one : cell r.cur 104 = 1 := by grind
      rw [one] at product
      exact ⟨on, .prop kFlag count one (by grind)⟩
  exact ⟨columns_of_live zeros both.1, both.2⟩

end VLean.K.Family.RecData
