import Proof.K.Judgment.NatAdd.Literal

/-! AIR 224 contains the empty and successor branches of
`Rule::natural_addition`. Its two provider registers are the only
non-unit contributions allowed on bus 96. -/

set_option autoImplicit false
namespace VLean.K.Judgment.NatAdd
open Swirl Expressions
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

def nilProvider : Interaction := ⟨96, [c 2, c 11, c 20, k 0, k 0], .neg (c 68), 0⟩
def stepProvider : Interaction := ⟨96, [c 2, c 11, c 38, k 1 +ₑ c 32, c 35], .neg (c 69), 0⟩

def nilRequirements : List Requirement :=
  [.zero (c 0 *ₑ (c 0 -ₑ k 1)), .zero ((k 1 -ₑ c 0) *ₑ c 68)]

structure DigitRead where
  id : Nat
  value : Nat
  bit : Nat
  lower : Swirl.Expr
  upper : Swirl.Expr

def DigitRead.requirements (d : DigitRead) : List Requirement :=
  [.zero (c 1 *ₑ (c d.bit *ₑ (k (-1) +ₑ c d.bit))),
   .split (c 1 *ₑ c (d.bit+1)) d.lower (d.bit+2) (d.bit+3),
   .zero (c 1 *ₑ (c d.bit -ₑ c (d.bit+1))),
   .split (c 1 *ₑ (k 1 +ₑ c (d.bit+1) *ₑ k (-1))) d.upper (d.bit+4) (d.bit+5),
   .zero (c 1 *ₑ (c d.bit -ₑ c (d.bit+6))),
   .request 95 [d.id,32,d.value] (c 1 *ₑ c (d.bit+6)),
   .zero ((c 1 *ₑ (k 1 +ₑ c (d.bit+6) *ₑ k (-1))) *ₑ c d.value)]

def digitA : DigitRead :=
  ⟨2,23,47,k (-1) +ₑ c 4 +ₑ c 32 *ₑ k (-1), c 4 *ₑ k (-1) +ₑ c 32⟩
def digitB : DigitRead :=
  ⟨11,26,54,k (-1) +ₑ c 13 +ₑ c 32 *ₑ k (-1), c 13 *ₑ k (-1) +ₑ c 32⟩
def digitSum : DigitRead :=
  ⟨38,29,61,k (-1) +ₑ c 32 *ₑ k (-1) +ₑ c 40, c 32 +ₑ c 40 *ₑ k (-1)⟩

def carryEquation : Swirl.Expr :=
  c 20 +ₑ c 23 +ₑ c 26 -ₑ (c 29 +ₑ c 35 *ₑ k 16777216)

def stepRequirements : List Requirement :=
  [.zero (c 1 *ₑ (c 1 -ₑ k 1)), .zero ((k 1 -ₑ c 1) *ₑ c 69),
   .split (c 1) (c 32) 33 34,
   .request 3 (List.range' 2 9) (c 1), .request 3 (List.range' 11 9) (c 1),
   .request 3 (List.range' 38 9) (c 1),
   equalWhen 1 3 (k 9), equalWhen 1 12 (k 9), equalWhen 1 39 (k 9),
   .request 96 [2,11,38,32,20] (c 1),
   .zero (c 1 *ₑ (c 20 *ₑ (k (-1) +ₑ c 20))),
   .zero (c 1 *ₑ (c 35 *ₑ (k (-1) +ₑ c 35))),
   .zero (c 1 *ₑ carryEquation)] ++
    digitA.requirements ++ digitB.requirements ++ digitSum.requirements

def chainRequirements : List Requirement := nilRequirements ++ stepRequirements

def checkChain (key : OracleCircuit) : Bool :=
  ((key.circuit.airs[224]?).any fun a =>
    chainRequirements.all (Requirement.matches a) &&
    decide (a.interactions[3]? = some nilProvider) &&
    decide (a.interactions[35]? = some stepProvider)) &&
  key.circuit.airs.all fun a => a.interactions.all fun it =>
    it.bus != 96 ||
    (it.weight == 1 && Range.requestCountBit a.zeros it.count) ||
    (a.id == 224 && (it == nilProvider || it == stepProvider))

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}

structure ChainRow (events : List Event) (r : Frame) : Prop where
  zeroAt : ∀ {poly}, .zero poly ∈ chainRequirements → total #[] r poly = 0
  splitAt : ∀ {gate value lo hi}, .split gate value lo hi ∈ chainRequirements →
    total #[] r gate = 1 → (total #[] r value).val < 2 ^ 28
  requestAt : ∀ {bus cols gate}, .request bus cols gate ∈ chainRequirements →
    total #[] r gate = 1 → ((bus, cols.map (cell r.cur)), (1 : F)) ∈ events

private theorem chainRow {a : Air} {r : Frame} {out : List Event}
    (bounds : Range.LookupBounds events) (accepted : row a params r = some out)
    (included : ∀ e ∈ out, e ∈ events)
    (sites : chainRequirements.all (Requirement.matches a) = true) : ChainRow events r := by
  have current {req : Requirement} (mem : req ∈ chainRequirements) : req.current = true :=
    List.all_eq_true.mp (by decide : chainRequirements.all Requirement.current = true) req mem
  constructor
  · intro poly mem
    rw [currentOnly_total (current mem) #[] params r r rfl]
    exact (row_total accepted).1 _ (of_decide_eq_true (List.all_eq_true.mp sites _ mem))
  · intro gate value lo hi mem on
    have cur := current mem
    simp only [Requirement.current, Bool.and_eq_true] at cur
    rw [currentOnly_total cur.2 #[] params r r rfl]
    rw [currentOnly_total cur.1 #[] params r r rfl] at on
    exact (Range.split_of_row bounds accepted included (List.all_eq_true.mp sites _ mem) on).2
  · intro bus cols gate mem on
    obtain ⟨it, registered, hit⟩ := List.any_eq_true.mp (List.all_eq_true.mp sites _ mem)
    simp only [Bool.and_eq_true, beq_iff_eq] at hit
    rw [currentOnly_total (current mem) #[] params r r rfl] at on
    have sent := included _ (L.row_emit accepted registered)
    simpa only [emit, hit.1.1, hit.1.2, hit.2, on, List.map_map,
      Function.comp_def, total] using sent

theorem chain_origin (batch : Batch key params pvs heights traces events)
    (inventory : checkChain key = true) {message : List F}
    (sent : ((96, message), (1 : F)) ∈ events) :
    ∃ r : Frame, ChainRow events r ∧
      (cell r.cur 0 = 1 ∧ message = [cell r.cur 2, cell r.cur 11, cell r.cur 20, 0, 0] ∨
       cell r.cur 1 = 1 ∧ message =
         [cell r.cur 2, cell r.cur 11, cell r.cur 38, 1 + cell r.cur 32, cell r.cur 35]) := by
  obtain ⟨localCheck, allRoutes⟩ := Bool.and_eq_true_iff.mp inventory
  have decoded := (Generated.decodeCheckedKernel_iff.mp batch.decoded).1
  have cover := (Generated.decodeCircuitChecked_iff.mp decoded).2
  obtain ⟨_, balance, boundary⟩ := batch.balance
  obtain ⟨m, hm, nonzero, notOne⟩ := Stores.match_local balance
    (Generated.event_bound decoded batch.evaluation) boundary (by decide) sent
  obtain ⟨index, a, trace, pv, j, out, it, airAt, traceAt, pvAt, hj, accepted, reg, eq⟩ :=
    Stores.event_origin batch.evaluation hm
  have bus : it.bus = 96 := congrArg (fun e : Event => e.1.1) eq
  have checked := List.all_eq_true.mp (List.all_eq_true.mp allRoutes a (List.mem_of_getElem? airAt)) it reg
  simp only [bus, bne_self_eq_false, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq] at checked
  rcases checked with ⟨_, bit⟩ | ⟨airId, hit⟩
  · have count := Range.requestCountBit_sound bit (row_total accepted).1
    rw [show total params (frameAt trace pv j) it.count = m from congrArg Prod.snd eq] at count
    exact (count.elim nonzero notOne).elim
  · have indexEq := (HeightLimit.covers_at cover airAt).1.symm.trans airId
    subst index
    simp only [airAt, Option.any_some, Bool.and_eq_true] at localCheck
    obtain ⟨out', accepted', included⟩ :=
      Range.evaluated_row batch.evaluation airAt traceAt pvAt hj
    have same := Option.some.inj (accepted'.symm.trans accepted)
    subst out'
    let r := frameAt trace pv j
    have rows : ChainRow events r := chainRow batch.bounds accepted included localCheck.1.1
    refine ⟨r, rows, ?_⟩
    rcases hit with rfl | rfl
    · have off := rows.zeroAt (poly := (k 1 -ₑ c 0) *ₑ c 68) (by decide)
      have count : -cell r.cur 68 = m := congrArg Prod.snd eq
      have nz : cell r.cur 68 ≠ 0 := by intro z; simp [z] at count; exact nonzero count.symm
      have on : cell r.cur 0 = 1 := by
        simp only [total] at off
        grind [babyBear_mul_eq_zero]
      exact .inl ⟨on, (congrArg (fun e : Event => e.1.2) eq).symm⟩
    · have off := rows.zeroAt (poly := (k 1 -ₑ c 1) *ₑ c 69) (by decide)
      have count : -cell r.cur 69 = m := congrArg Prod.snd eq
      have nz : cell r.cur 69 ≠ 0 := by intro z; simp [z] at count; exact nonzero count.symm
      have on : cell r.cur 1 = 1 := by
        simp only [total] at off
        grind [babyBear_mul_eq_zero]
      exact .inr ⟨on, (congrArg (fun e : Event => e.1.2) eq).symm⟩

end VLean.K.Judgment.NatAdd
