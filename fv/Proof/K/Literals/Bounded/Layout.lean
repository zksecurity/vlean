import Proof.K.Literals

/-! Exact AIR 86 constraints used to interpret the natural literal size.
The thresholds are literals in the decoded key, so these checks hold for every
parameter array, including the one obtained from K's setup replay. -/

set_option autoImplicit false
namespace VLean.K.Literals.Bounded
open Swirl Expressions
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

def provider : Interaction := ⟨102, [c 1], .neg (c 48), 0⟩

def topRequest : Interaction := request 95 [c 1, k (-1) +ₑ c 3, c 18] (c 17)

def padding : Swirl.Expr :=
  k 2 +ₑ c 31 *ₑ k 8 +ₑ c 3 *ₑ k (-3) +ₑ c 15 *ₑ k (-3) +ₑ
    c 19 *ₑ k (-1) +ₑ c 25 *ₑ k (-1)

def paddingDiff : Swirl.Expr :=
  k 5 +ₑ c 31 *ₑ k (-8) +ₑ c 3 *ₑ k 3 +ₑ c 15 *ₑ k 3 +ₑ c 19 +ₑ c 25

def naturalGate : Swirl.Expr := c 0 *ₑ c 10 -ₑ c 14
def nonemptyGate : Swirl.Expr := c 14 *ₑ minus (k 1) (c 15) -ₑ c 17
def emptyTop : Swirl.Expr := minus (c 14) (c 17) *ₑ c 18
def fitsGate (col : Nat) : Swirl.Expr := c 14 *ₑ c 41 -ₑ c col
def providerOff : Swirl.Expr := minus (k 1) (c 47) *ₑ c 48

def comparison (threshold : F) (bit : Nat) : List Requirement :=
  [.zero (c 14 *ₑ (c bit *ₑ (k (-1) +ₑ c bit))),
    .zero (c 14 *ₑ c bit -ₑ c (bit + 1)),
    .split (c (bit + 1)) (k (-threshold - 1) +ₑ c 18) (bit + 2) (bit + 3),
    .split (minus (c 14) (c (bit + 1))) (minus (k threshold) (c 18)) (bit + 4) (bit + 5)]

def requirements : List Requirement :=
  [.zero naturalGate, .zero nonemptyGate, .zero emptyTop, .zero (fitsGate 42),
    .zero (fitsGate 47), .zero providerOff,
    .split (c 14) (c 31) 32 33,
    .split (c 14) (minus (k 134217727) (c 31)) 34 35,
    .split (c 14) padding 36 37, .split (c 14) paddingDiff 38 39,
    .split (c 42) (minus (k 16777216) (c 31)) 43 44] ++
  Expressions.zeroTest (c 14) (c 3) 15 16 ++ comparison 255 19 ++ comparison 65535 25

def checkHeader (a : Air) : Bool :=
  requirements.all (Requirement.matches a) && a.interactions.contains topRequest &&
    a.interactions.contains provider

def checkInventory (key : OracleCircuit) : Bool :=
  (key.circuit.airs.all fun a => a.interactions.all fun i => i.bus != 102 ||
    (if i.weight == 1 then Range.requestCountBit a.zeros i.count
     else a.id == Site.header.air && i == provider)) &&
  (key.circuit.airs[Site.header.air]?).any checkHeader

theorem header_check {key : OracleCircuit} {a : Air} (checked : checkInventory key = true)
    (airAt : key.circuit.airs[Site.header.air]? = some a) : checkHeader a = true := by
  simpa only [airAt, Option.any_some] using (Bool.and_eq_true_iff.mp checked).2

theorem zero_at {params : Array F} {a : Air} {r : Frame} {out : List Event}
    (shape : checkHeader a = true) (accepted : row a params r = some out)
    {poly : Swirl.Expr} (mem : Requirement.zero poly ∈ requirements) :
    total params r poly = 0 :=
  (row_total accepted).1 _ (of_decide_eq_true (List.all_eq_true.mp
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp shape).1).1 _ mem))

theorem split_at {params : Array F} {a : Air} {r : Frame} {out events : List Event}
    (shape : checkHeader a = true) (accepted : row a params r = some out)
    (included : ∀ e ∈ out, e ∈ events) (bounds : Range.LookupBounds events)
    {gate value : Swirl.Expr} {lo hi : Nat}
    (mem : Requirement.split gate value lo hi ∈ requirements)
    (enabled : total params r gate = 1) :
    (total params r value).val < 2 ^ 28 :=
  (Range.split_of_row bounds accepted included
    (List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp shape).1).1 _ mem)
    enabled).2

private theorem route_at {key : OracleCircuit} {a : Air} {i : Interaction}
    (checked : checkInventory key = true)
    (airMem : a ∈ key.circuit.airs) (registered : i ∈ a.interactions) (bus : i.bus = 102) :
    Range.requestCountBit a.zeros i.count = true ∨
      a.id = Site.header.air ∧ i = provider := by
  have route := List.all_eq_true.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked).1 a airMem)
    i registered
  simp only [bus, bne_self_eq_false, Bool.false_or] at route
  split at route
  · exact .inl route
  · exact .inr (by simpa only [Bool.and_eq_true, beq_iff_eq] using route)

/-- Balance locates the actual bounded literal header and its enabled fits gate. -/
theorem header_of_request {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
    {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event} {id : F}
    (batch : Batch key params pvs heights traces events) (checked : checkInventory key = true)
    (literals : Literals.checkInventory key = true)
    (sent : ((102, [id]), (1 : F)) ∈ events) :
    ∃ a r out, Active key params events .header a r out ∧
      cell r.cur 1 = id ∧ cell r.cur 2 = 9 ∧ cell r.cur 14 = 1 ∧ cell r.cur 42 = 1 := by
  have layout := (Generated.decodeCheckedKernel_iff.mp batch.decoded).1
  have cover := (Generated.decodeCircuitChecked_iff.mp layout).2
  obtain ⟨boundary, balanced, boundaryBus⟩ := batch.balance
  obtain ⟨m, hm, nonzero, notOne⟩ := Stores.match_local balanced
    (Generated.event_bound layout batch.evaluation) boundaryBus (by decide : 102 ≠ 2) sent
  obtain ⟨index, a, trace, pv, j, out, it, airAt, traceAt, pvAt, hj, accepted, reg, eq⟩ :=
    Stores.event_origin batch.evaluation hm
  rcases route_at checked (List.mem_of_getElem? airAt) reg
    (congrArg (fun e : Event => e.1.1) eq) with bit | ⟨airId, rfl⟩
  · have count := Range.requestCountBit_sound bit (row_total accepted).1
    rw [show total params (frameAt trace pv j) it.count = m from congrArg Prod.snd eq] at count
    exact (count.elim nonzero notOne).elim
  · have indexEq := (HeightLimit.covers_at cover airAt).1.symm.trans airId
    subst index
    let r := frameAt trace pv j
    have shape := header_check checked airAt
    have count : -cell r.cur 48 = m := congrArg Prod.snd eq
    have mult : cell r.cur 48 ≠ 0 := by
      intro off
      rw [off] at count
      exact nonzero count.symm
    have off := zero_at shape accepted (poly := providerOff) (by simp [requirements])
    simp only [providerOff, total_minus, total] at off
    have on47 := ((babyBear_mul_eq_zero _ _).mp off).resolve_right mult
    have f47 := zero_at shape accepted (poly := fitsGate 47) (by simp [requirements])
    have f42 := zero_at shape accepted (poly := fitsGate 42) (by simp [requirements])
    have ng := zero_at shape accepted (poly := naturalGate) (by simp [requirements])
    simp only [fitsGate, naturalGate, total] at f47 f42 ng
    have live : cell r.cur 0 = 1 := active_at (row_check literals airAt) accepted (by
      intro dead
      rw [dead, Fin.zero_mul] at ng
      have off14 : cell r.cur 14 = 0 := by grind
      rw [off14, Fin.zero_mul] at f47
      grind)
    obtain ⟨out', accepted', included⟩ :=
      Range.evaluated_row batch.evaluation airAt traceAt pvAt hj
    have same := Option.some.inj (accepted'.symm.trans accepted)
    subst out'
    have h : Active key params events .header a r out := ⟨airAt, accepted, included, live⟩
    have tag : cell r.cur 2 = 9 := by
      rcases h.kind literals with nat | str
      · exact nat.1
      · rw [str.2.1, Fin.mul_zero] at ng
        have off14 : cell r.cur 14 = 0 := by grind
        rw [off14, Fin.zero_mul] at f47
        grind
    have nat10 : cell r.cur 10 = 1 := by
      rcases h.kind literals with nat | str
      · exact nat.2.1
      · rw [tag] at str
        exact (by decide : (9 : F) ≠ 10) str.1 |>.elim
    have nat14 : cell r.cur 14 = 1 := by rw [live, nat10] at ng; grind
    have message : [cell r.cur 1] = [id] := congrArg (fun e : Event => e.1.2) eq
    exact ⟨a, r, out, h, (List.cons.inj message).1, tag, nat14, by grind⟩

end VLean.K.Literals.Bounded
