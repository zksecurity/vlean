import Proof.K.Judgment.InferCheck
import Proof.K.Judgment.CheckLeaves

/-! Local constraints for the three application AIRs, exported from
`Rule::typing` and `Rule::not_eager` in vlean-circuit. -/

set_option autoImplicit false
namespace VLean.K.Judgment.Application
open Swirl JudgmentRouting
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

inductive Variant where
  | check | checkOpen | infer
  deriving DecidableEq

namespace Variant

def air : Variant → Nat
  | .check => 138
  | .checkOpen => 139
  | .infer => 148

def route : Variant → Route
  | .check => ⟨138, 28, 18, [c 71, c 46, c 96], 119, .standalone 0⟩
  | .checkOpen => ⟨139, 31, 18, [c 71, c 46, c 96], 176, .standalone 0⟩
  | .infer => ⟨148, 21, 19, [c 62, c 37, c 87], 101, .standalone 0⟩

def col (v : Variant) (check infer : Nat) := if v = .infer then infer else check
def app (v : Variant) := v.col 71 62
def result (v : Variant) := v.col 46 37
def fn (v : Variant) := v.col 80 71
def arg (v : Variant) := v.col 55 46
def fnType (v : Variant) := v.col 28 19
def pi (v : Variant) := v.col 37 28
def body (v : Variant) := v.col 19 10
def args (v : Variant) := v.col 64 55
def nil (v : Variant) := v.col 89 80
def rank (v : Variant) := v.col 96 87
def mode (v : Variant) : Bool := v != .checkOpen

end Variant

structure RankSite where
  gate : Nat
  rank : Nat
  lo : Nat
  hi : Nat
  bus : Nat
  operands : List Swirl.Expr
  deriving DecidableEq

def RankSite.request (s : RankSite) : Interaction :=
  ⟨s.bus, s.operands ++ [c s.rank], c s.gate, 1⟩

def functionSite (v : Variant) : RankSite :=
  ⟨0, v.col 101 92, v.col 102 93, v.col 103 94, v.route.bus, [c v.fn, c v.fnType]⟩

def reductionSite (v : Variant) : RankSite :=
  ⟨v.col 106 97, v.col 107 98, v.col 108 99, v.col 109 100, 20, [c v.fnType, c v.pi]⟩

def argumentSite : RankSite := ⟨0, 110, 111, 112, 18, [c 55, c 10]⟩

def conversionSite (v : Variant) : RankSite :=
  ⟨115, 116, 117, 118, 21, [c 10, c 1, k (if v.mode then 1 else 0)]⟩

def rankSites (v : Variant) : List RankSite :=
  [functionSite v, reductionSite v] ++
    if v = .infer then [] else [argumentSite, conversionSite v]

def difference (child parent : Nat) : Swirl.Expr :=
  k (-1) +ₑ c parent +ₑ c child *ₑ k (-1)

def equalWhen (gate col : Nat) (rhs : Swirl.Expr) : Swirl.Expr :=
  c gate *ₑ (if rhs = k 0 then c col else c col -ₑ rhs)

def testZeros (gate : Nat) (value : Swirl.Expr) (bit inverse : Nat) : List Swirl.Expr :=
  [c gate *ₑ (value *ₑ c bit),
   c gate *ₑ (value *ₑ c inverse -ₑ (k 1 +ₑ c bit *ₑ k (-1)))]

def selectZeros (gate : Nat) (value : Swirl.Expr) (bit inverse next : Nat) : List Swirl.Expr :=
  testZeros gate value bit inverse ++ [c gate *ₑ c bit -ₑ c next]

def eagerGate (i : Nat) : Nat :=
  if i = 0 then 143 else 151 + 3*i

def eagerLimbZeros (i : Nat) : List Swirl.Expr :=
  selectZeros (eagerGate i) (.param (913 + 2*i) +ₑ c (144 + i))
    (152 + 3*i) (153 + 3*i) (154 + 3*i)

def eagerZeros : List Swirl.Expr :=
  selectZeros 0 (k (-4) +ₑ c 56) 119 120 121 ++
  selectZeros 121 (k (-4) +ₑ c 122) 130 131 132 ++
  selectZeros 132 (k (-3) +ₑ c 133) 141 142 143 ++
  (List.range 8).flatMap eagerLimbZeros ++ [equalWhen 0 175 (k 0)]

def zeros (v : Variant) : List Swirl.Expr :=
  [equalWhen 0 (v.app+1) (k 4), equalWhen 0 (v.app+2) (c v.fn),
   equalWhen 0 (v.app+3) (c v.arg), equalWhen 0 (v.pi+1) (k 6),
   equalWhen 0 (v.pi+2) (c 1), equalWhen 0 (v.pi+3) (c v.body),
   equalWhen 0 (v.nil+1) (k 0), equalWhen 0 (v.args+1) (k 1),
   equalWhen 0 (v.args+2) (c v.nil), equalWhen 0 (v.args+3) (c v.arg),
   equalWhen 0 (v.app+5) (k 0), equalWhen 0 (v.result+5) (k 0)] ++
  Point.optionalZeros v.fnType v.pi (v.col 104 95) (v.col 105 96) (reductionSite v).gate ++
  (if v = .infer then [] else Point.optionalZeros 10 1 113 114 115) ++
  (if v = .checkOpen then eagerZeros else [])

def request (bus : Nat) (msg : List Swirl.Expr) (gate : Nat := 0) : Interaction :=
  ⟨bus, msg, c gate, 1⟩

def requests (v : Variant) : List Interaction :=
  [Point.record 3 v.app 9, Point.record 3 v.pi 9, Point.record 3 v.result 9,
   Point.record 5 v.nil 7, Point.record 5 v.args 7,
   request 10 [c v.body, c v.args, k 0, c v.result]] ++
  (rankSites v).map RankSite.request ++
  (if v = .checkOpen then
    [Point.record 3 55 9,
     request 3 (c 57 :: (List.range' 122 8).map c) 121,
     request 3 (c 123 :: (List.range' 133 8).map c) 132,
     request 28 (c 134 :: (List.range' 144 8).map c) 143] else [])

def checkInventory (key : OracleCircuit) : Bool :=
  ([.check, .checkOpen, .infer] : List Variant).all fun v =>
    (key.circuit.airs[v.air]?).any fun a =>
      (zeros v).all a.zeros.contains &&
      (requests v).all (fun it => decide (it ∈ a.interactions)) &&
      (rankSites v).all fun s =>
        Range.splitMatches a (c s.gate) (difference s.rank v.rank) (c s.lo) (c s.hi)

#guard Generated.candidateCircuit.any checkInventory

structure Active (v : Variant) (params : Array F) (r : Frame) (events : List Event) : Prop where
  live : cell r.cur 0 = 1
  zero : ∀ poly ∈ zeros v, total params r poly = 0
  send : ∀ it ∈ requests v, emit params r it ∈ events
  split : ∀ s ∈ rankSites v, cell r.cur s.gate = 1 →
    (total params r (difference s.rank v.rank)).val < 2 ^ 28

theorem Active.of_row {v : Variant} {key : OracleCircuit} {a : Air} {params : Array F}
    {r : Frame} {out events : List Event}
    (inventory : checkInventory key = true) (airAt : key.circuit.airs[v.air]? = some a)
    (bounds : Range.LookupBounds events) (accepted : row a params r = some out)
    (included : ∀ e ∈ out, e ∈ events) (live : cell r.cur 0 = 1) :
    Active v params r events := by
  have sites := List.all_eq_true.mp inventory v (by cases v <;> decide)
  simp only [airAt, Option.any_some, Bool.and_eq_true] at sites
  exact ⟨live,
    fun poly mem => L.row_zero accepted (List.contains_iff_mem.mp (List.all_eq_true.mp sites.1.1 poly mem)),
    fun it mem => included _ (L.row_emit accepted (of_decide_eq_true (List.all_eq_true.mp sites.1.2 it mem))),
    fun s mem on => (Range.split_of_row bounds accepted included (List.all_eq_true.mp sites.2 s mem) on).2⟩

variable {v : Variant} {params : Array F} {r : Frame} {events : List Event}

theorem Active.column (h : Active v params r events) {gate col : Nat} {rhs : Swirl.Expr}
    (mem : equalWhen gate col rhs ∈ zeros v) (on : cell r.cur gate = 1) :
    cell r.cur col = total params r rhs := by
  have eq := h.zero _ mem
  by_cases z : rhs = k 0
  · subst rhs
    simpa [equalWhen, total, on, Fin.one_mul] using eq
  · simp only [equalWhen, z, ite_false, total, on, Fin.one_mul] at eq
    grind

theorem Active.recordAt (h : Active v params r events) {bus start width : Nat}
    (mem : Point.record bus start width ∈ requests v) :
    ((bus, L.cols r.cur start width), (1 : F)) ∈ events := by
  simpa only [emit, Point.record, List.map_map, Function.comp_def, total, h.live, L.cols] using
    h.send _ mem

theorem Active.requestAt (h : Active v params r events) {bus gate : Nat} {msg : List Swirl.Expr}
    (mem : request bus msg gate ∈ requests v) (on : cell r.cur gate = 1) :
    ((bus, msg.map (total params r)), (1 : F)) ∈ events := by
  simpa only [emit, request, total, on] using h.send _ mem

theorem Active.test_one (h : Active v params r events) {gate bit inverse : Nat}
    {value : Swirl.Expr} (mem : ∀ e ∈ testZeros gate value bit inverse, e ∈ zeros v)
    (on : cell r.cur gate = 1) (eq : total params r value = 0) :
    cell r.cur bit = 1 := by
  have z := h.zero _ (mem (c gate *ₑ (value *ₑ c inverse -ₑ (k 1 +ₑ c bit *ₑ k (-1))))
    (by simp [testZeros]))
  change cell r.cur gate * (total params r value * cell r.cur inverse -
    (1 + cell r.cur bit * (-1))) = 0 at z
  rw [on, eq] at z
  grind

theorem Active.select_one (h : Active v params r events) {gate bit inverse next : Nat}
    {value : Swirl.Expr} (mem : ∀ e ∈ selectZeros gate value bit inverse next, e ∈ zeros v)
    (on : cell r.cur gate = 1) (eq : total params r value = 0) :
    cell r.cur next = 1 := by
  have bitOn := h.test_one (fun e he => mem e (List.mem_append_left _ he)) on eq
  have product := h.zero _ (mem (c gate *ₑ c bit -ₑ c next) (by simp [selectZeros]))
  simp only [total, on, bitOn] at product
  grind

theorem Active.optional_one (h : Active v params r events) {left right bit inverse gate : Nat}
    (mem : ∀ e ∈ Point.optionalZeros left right bit inverse gate, e ∈ zeros v)
    (ne : cell r.cur left ≠ cell r.cur right) : cell r.cur gate = 1 := by
  have z := h.zero _ (mem _ List.mem_cons_self)
  have product := h.zero _ (mem (c 0 *ₑ (k 1 +ₑ c bit *ₑ k (-1)) -ₑ c gate)
    (by simp [Point.optionalZeros]))
  simp only [Point.guardedZero, total, h.live, Fin.one_mul] at z
  simp only [total, h.live] at product
  have diff : cell r.cur left + cell r.cur right * (-1) ≠ 0 := by
    intro eq
    apply ne
    grind
  have bitOff := ((babyBear_mul_eq_zero _ _).mp z).resolve_left diff
  grind

theorem Active.ranked (h : Active v params r events) {key : OracleCircuit}
    {pvs : List (Array F)} {traces : List (Option Trace)} (routing : Routing key params pvs traces events)
    {s : RankSite} (mem : s ∈ rankSites v) (on : cell r.cur s.gate = 1)
    (onBus : IsJudgmentBus s.bus) (parent : (cell r.cur v.rank).val < 2 ^ 28) :
    (cell r.cur s.rank).val < (cell r.cur v.rank).val ∧
      HasProvider key params pvs traces events s.bus
        (s.operands.map (total params r) ++ [cell r.cur s.rank]) := by
  have reg : s.request ∈ requests v := by
    unfold requests
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem mem))
  have sent := h.requestAt reg on
  simp only [List.map_append, List.map_singleton, total] at sent
  obtain ⟨bound, provider⟩ := routing.ranked onBus sent
  have eq : total params r (difference s.rank v.rank) = cell r.cur v.rank - cell r.cur s.rank - 1 :=
    Range.strictDifferenceMatches_sound (left := c s.rank) (right := c v.rank) (by
      simp [Range.strictDifferenceMatches, difference])
  exact ⟨(Range.lt28 bound parent (h.split s mem on) eq).1, provider⟩

end VLean.K.Judgment.Application
