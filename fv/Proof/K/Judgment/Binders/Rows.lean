import Proof.K.Judgment.Application.Rows

/-! The binder sites in the four standalone typing AIRs emitted by
`Rule::typing` and `Rule::fresh` in vlean-circuit. -/

set_option autoImplicit false
namespace VLean.K.Judgment.Binders
open Swirl JudgmentRouting
open Application (RankSite difference equalWhen request)
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

inductive Variant where
  | checkLam | checkPi | inferLam | inferPi
  deriving DecidableEq

namespace Variant

def air : Variant → Nat
  | .checkLam => 140
  | .checkPi => 142
  | .inferLam => 149
  | .inferPi => 151

def bus : Variant → Nat
  | .checkLam | .checkPi => 18
  | .inferLam | .inferPi => 19

def lam : Variant → Bool
  | .checkLam | .inferLam => true
  | .checkPi | .inferPi => false

def col (v : Variant) (checkLam other : Nat) : Nat :=
  if v = .checkLam then checkLam else other

def subject (v : Variant) := v.col 74 65
def body (v : Variant) := v.col 53 44
def opened (v : Variant) := v.col 62 53
def args (v : Variant) := v.col 46 37
def nil : Variant → Nat
  | .checkLam => 83
  | .inferLam => 74
  | .checkPi | .inferPi => 81

def fvar : Variant → Nat
  | .checkLam => 106
  | .inferLam => 81
  | .checkPi | .inferPi => 120

def depth (v : Variant) := v.col 71 62

def rank : Variant → Nat
  | .checkLam => 115
  | .inferLam => 90
  | .checkPi | .inferPi => 129

def result : Nat := 28

def route (v : Variant) : Route :=
  ⟨v.air, (match v with | .checkLam => 34 | .inferLam => 25 | _ => 37),
    v.bus, [c v.subject, c result, c v.rank],
    (match v with | .checkLam => 136 | .inferLam => 102 | _ => 154), .standalone 0⟩

end Variant

def domainSite (v : Variant) : RankSite :=
  ⟨0, v.col 122 136, v.col 123 137, v.col 124 138, v.bus, [c 1, c (v.col 37 10)]⟩

def bodySite (v : Variant) : RankSite :=
  match v with
  | .checkLam => ⟨0, 131, 132, 133, 18, [c v.opened, c 19]⟩
  | .inferLam => ⟨0, 97, 98, 99, 19, [c v.opened, c 19]⟩
  | .checkPi | .inferPi => ⟨0, 145, 146, 147, v.bus, [c v.opened, c 19]⟩

structure SortSite where
  input : Nat
  sort : Nat
  level : Nat
  bit : Nat
  inverse : Nat
  gate : Nat
  rank : Nat
  lo : Nat
  hi : Nat
  deriving DecidableEq

def SortSite.child (s : SortSite) : RankSite :=
  ⟨s.gate, s.rank, s.lo, s.hi, 20, [c s.input, c s.sort]⟩

def SortSite.zeros (s : SortSite) : List Swirl.Expr :=
  [equalWhen 0 (s.sort+1) (k 2), equalWhen 0 (s.sort+2) (c s.level)] ++
    Point.optionalZeros s.input s.sort s.bit s.inverse s.gate

def domainSort (v : Variant) : SortSite :=
  if v = .checkLam then ⟨37, 90, 99, 125, 126, 127, 128, 129, 130⟩
  else ⟨10, 88, 106, 139, 140, 141, 142, 143, 144⟩

def bodySort : SortSite := ⟨19, 97, 113, 148, 149, 150, 151, 152, 153⟩

def sortSites (v : Variant) : List SortSite :=
  match v with
  | .checkLam => [domainSort v]
  | .inferLam => []
  | .checkPi | .inferPi => [domainSort v, bodySort]

def rankSites (v : Variant) : List RankSite :=
  [bodySite v] ++ (if v = .inferLam then [] else [domainSite v]) ++
    (sortSites v).map SortSite.child

structure BoundSite where
  term : Nat
  lo : Nat
  hi : Nat
  deriving DecidableEq

def BoundSite.delta (s : BoundSite) (v : Variant) : Swirl.Expr :=
  .add (c v.depth) (.mul (c (s.term+6)) (k (-1)))

def freshSite (v : Variant) : BoundSite := ⟨v.subject, v.col 120 (if v.lam then 95 else 134),
  v.col 121 (if v.lam then 96 else 135)⟩

def resultBodySite (v : Variant) : BoundSite := ⟨10, v.col 134 100, v.col 135 101⟩

def boundSites (v : Variant) : List BoundSite :=
  [freshSite v] ++ if v.lam then [resultBodySite v] else []

def zeros (v : Variant) : List Swirl.Expr :=
  [equalWhen 0 (v.subject+1) (k (if v.lam then 5 else 6)),
   equalWhen 0 (v.subject+2) (c 1), equalWhen 0 (v.subject+3) (c v.body),
   equalWhen 0 (v.fvar+1) (k 1), equalWhen 0 (v.fvar+2) (c v.depth),
   equalWhen 0 (v.fvar+3) (c 1), equalWhen 0 (v.nil+1) (k 0),
   equalWhen 0 (v.args+1) (k 1), equalWhen 0 (v.args+2) (c v.nil),
   equalWhen 0 (v.args+3) (c v.fvar),
   equalWhen 0 (v.subject+5) (k 0), equalWhen 0 (Variant.result+5) (k 0)] ++
  (if v.lam then
    [equalWhen 0 29 (k 6), equalWhen 0 30 (c 1), equalWhen 0 31 (c 10)]
   else [equalWhen 0 29 (k 2), equalWhen 0 30 (c 74)]) ++
  (sortSites v).flatMap SortSite.zeros

def absRequest (v : Variant) : Interaction := request 11 [c 19, c v.args, c v.depth, k 0, c 10]
def imaxRequest (v : Variant) : Interaction := request 114 [c (domainSort v).level, c bodySort.level, c 74]
def instRequest (v : Variant) : Interaction := request 10 [c v.body, c v.args, k 0, c v.opened]

def requests (v : Variant) : List Interaction :=
  [Point.record 3 v.subject 9, Point.record 3 Variant.result 9, Point.record 3 v.fvar 9,
   Point.record 5 v.nil 7, Point.record 5 v.args 7, instRequest v] ++
  (if v.lam then [Point.record 3 10 9, absRequest v] else [imaxRequest v]) ++
  (sortSites v).map (fun s => Point.record 3 s.sort 9) ++ (rankSites v).map RankSite.request

def variants : List Variant := [.checkLam, .checkPi, .inferLam, .inferPi]

def checkInventory (key : OracleCircuit) : Bool :=
  variants.all fun v =>
    (key.circuit.airs[v.air]?).any fun a =>
      (zeros v).all a.zeros.contains &&
      (requests v).all (fun it => decide (it ∈ a.interactions)) &&
      (rankSites v).all (fun s =>
        Range.splitMatches a (c s.gate) (difference s.rank v.rank) (c s.lo) (c s.hi)) &&
      (boundSites v).all (fun s => Range.splitMatches a (c 0) (s.delta v) (c s.lo) (c s.hi)) &&
      decide (a.interactions[v.route.register]? = some v.route.provider)

#guard Generated.candidateCircuit.any checkInventory

structure Active (v : Variant) (params : Array F) (r : Frame) (events : List Event) : Prop where
  live : cell r.cur 0 = 1
  zero : ∀ poly ∈ zeros v, total params r poly = 0
  send : ∀ it ∈ requests v, emit params r it ∈ events
  rankSplit : ∀ s ∈ rankSites v, cell r.cur s.gate = 1 →
    (total params r (difference s.rank v.rank)).val < 2 ^ 28
  boundSplit : ∀ s ∈ boundSites v, (total params r (s.delta v)).val < 2 ^ 28

theorem Active.of_row {v : Variant} {key : OracleCircuit} {a : Air} {params : Array F}
    {r : Frame} {out events : List Event}
    (inventory : checkInventory key = true) (airAt : key.circuit.airs[v.air]? = some a)
    (bounds : Range.LookupBounds events) (accepted : row a params r = some out)
    (included : ∀ e ∈ out, e ∈ events) (live : cell r.cur 0 = 1) :
    Active v params r events := by
  have sites := List.all_eq_true.mp inventory v (by cases v <;> decide)
  simp only [airAt, Option.any_some, Bool.and_eq_true] at sites
  obtain ⟨sites, _⟩ := sites
  exact ⟨live,
    fun poly mem => L.row_zero accepted (List.contains_iff_mem.mp (List.all_eq_true.mp sites.1.1.1 poly mem)),
    fun it mem => included _ (L.row_emit accepted (of_decide_eq_true (List.all_eq_true.mp sites.1.1.2 it mem))),
    fun s mem on => (Range.split_of_row bounds accepted included (List.all_eq_true.mp sites.1.2 s mem) on).2,
    fun s mem => (Range.split_of_row bounds accepted included (List.all_eq_true.mp sites.2 s mem) live).2⟩

variable {v : Variant} {params : Array F} {r : Frame} {events : List Event}

theorem Active.column (h : Active v params r events) {col : Nat} {rhs : Swirl.Expr}
    (mem : equalWhen 0 col rhs ∈ zeros v) :
    cell r.cur col = total params r rhs := by
  have eq := h.zero _ mem
  by_cases z : rhs = k 0
  · subst rhs
    simpa [equalWhen, total, h.live, Fin.one_mul] using eq
  · simp only [equalWhen, z, ite_false, total, h.live, Fin.one_mul] at eq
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

theorem Active.sortGate (h : Active v params r events) {s : SortSite}
    (mem : s ∈ sortSites v) (ne : cell r.cur s.input ≠ cell r.cur s.sort) :
    cell r.cur s.gate = 1 := by
  have contains {e : Swirl.Expr} (he : e ∈ Point.optionalZeros s.input s.sort s.bit s.inverse s.gate) :
      e ∈ zeros v :=
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨s, mem, List.mem_append_right _ he⟩)
  have z := h.zero _ (contains List.mem_cons_self)
  have product := h.zero (.sub (.mul (c 0) (.add (k 1) (.mul (c s.bit) (k (-1))))) (c s.gate))
    (contains (by simp [Point.optionalZeros]))
  simp only [Point.guardedZero, total, h.live, Fin.one_mul] at z
  simp only [total, h.live] at product
  have diff : cell r.cur s.input + cell r.cur s.sort * (-1) ≠ 0 := by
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
  have reg : s.request ∈ requests v := List.mem_append_right _ (List.mem_map_of_mem mem)
  have sent := h.requestAt reg on
  simp only [List.map_append, List.map_singleton, total] at sent
  obtain ⟨bound, provider⟩ := routing.ranked onBus sent
  have eq : total params r (difference s.rank v.rank) = cell r.cur v.rank - cell r.cur s.rank - 1 :=
    Range.strictDifferenceMatches_sound (left := c s.rank) (right := c v.rank) (by
      simp [Range.strictDifferenceMatches, difference])
  exact ⟨(Range.lt28 bound parent (h.rankSplit s mem on) eq).1, provider⟩

theorem of_provider {v : Variant} {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
    {traces : List (Option Trace)} {events : List Event} {route : Route} {a : Air}
    {trace : Trace} {pv : Array F} {j : Nat} {out : List Event} {x y rank : F}
    (inventory : checkInventory key = true) (routing : Routing key params pvs traces events)
    (provider : ProviderRow key route a params pvs traces trace pv j out events v.bus [x,y,rank])
    (selected : route.air = v.air) :
    let r := frameAt trace pv j
    Active v params r events ∧ x = cell r.cur v.subject ∧ y = cell r.cur Variant.result ∧
      rank = cell r.cur v.rank ∧ rank.val < 2 ^ 28 := by
  have found : route ∈ routes.filter (fun t => t.air == v.air) :=
    List.mem_filter.mpr ⟨provider.listed, beq_iff_eq.mpr selected⟩
  have same : route = v.route := by
    cases v <;> exact List.mem_singleton.mp found
  subst route
  let r := frameAt trace pv j
  have live : cell r.cur 0 = 1 := by cases v <;> exact provider.live
  obtain ⟨_, _, _, eq⟩ := provider.received
  have msg := congrArg (fun e : Event => e.1.2) eq
  have payload : [cell r.cur v.subject, cell r.cur Variant.result, cell r.cur v.rank] = [x, y, rank] := by
    cases v <;> exact msg
  simp only [List.cons.injEq, and_true] at payload
  obtain ⟨eqX, eqY, eqRank⟩ := payload
  have self : HasProvider key params pvs traces events v.bus [x,y,rank] :=
    ⟨_, _, _, _, _, _, provider⟩
  have bound := Ranks.MatchedProvider.rank_lt (bus := v.bus) (pre := [x,y]) (rank := rank)
    routing.ranks (by cases v <;> decide) routing.range self.matched
  exact ⟨Active.of_row inventory (by cases v <;> exact provider.airAt)
    routing.range provider.accepted provider.included live, eqX.symm, eqY.symm, eqRank.symm, bound⟩

end VLean.K.Judgment.Binders
