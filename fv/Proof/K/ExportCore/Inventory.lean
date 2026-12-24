import Proof.K.Compression.Counts
import Proof.K.CandidateSlots

/-! The local providers of ExportCore (45) and JudgmentExport (120).
The guard compares their signed counts, message columns, inactive-row
constraints, and the CORE compression registers to the decoded AIRs. -/

set_option autoImplicit false
namespace VLean.K.ExportCore
open Swirl Expr

inductive Limbs where
  | row (start : Nat)
  | params (start : Nat)

def Limbs.exprs : Limbs → List Expr
  | .row start => (List.range 8).map (fun i => cur (start + i))
  | .params start => (List.range 8).map (fun i => param (start + 2 * i))

inductive Computation where
  /-- Three consecutive compression registers, and the first intermediate state.
  The second state and result follow at intervals of eight columns. -/
  | chain (firstReg : Nat) (address info axiomSet : Limbs) (firstState : Nat)
  /-- Quotient providers read the precomputed CORE at this signed parameter offset. -/
  | quotient (coreSlot : Nat)

structure Route where
  air : Nat
  register : Nat
  bus : Nat
  occurrence : Nat
  countCol : Nat
  gateCol : Nat
  computation : Computation

def Route.output (route : Route) : Limbs :=
  match route.computation with
  | .chain _ _ _ _ firstState => .row (firstState + 16)
  | .quotient coreSlot => .params coreSlot

def Route.provider (route : Route) : Interaction :=
  ⟨route.bus, cur route.occurrence :: route.output.exprs, neg (cur route.countCol), 0⟩

def Route.inactive (route : Route) : Expr :=
  let gate := cur route.gateCol
  let off := if route.air < 211 then add (lit 1) (mul gate (lit (-1))) else sub (lit 1) gate
  mul off (cur route.countCol)

def Route.seedStep (route : Route) (seed : Nat) (address : Limbs) (firstState : Nat) : Interaction :=
  ⟨2, (Limbs.params seed).exprs ++ address.exprs ++
    (List.range 8).map (fun i => add (param (seed + 1 + 2 * i)) (cur (firstState + i))),
    cur route.gateCol, 1⟩

def Route.headerStep (route : Route) (address : Limbs) (firstState : Nat) : Interaction :=
  route.seedStep 384 address firstState

def Route.rowStep (route : Route) (left : Nat) (right : Limbs) : Interaction :=
  let raw := (List.range 8).map fun i =>
    let out := cur (left + 8 + i)
    let negative := mul (cur (left + i)) (lit (-1))
    if route.air < 211 then add out negative else add negative out
  ⟨2, (Limbs.row left).exprs ++ right.exprs ++ raw, cur route.gateCol, 1⟩

def Route.compressions (route : Route) : List (Nat × Interaction) :=
  match route.computation with
  | .chain reg address info axiomSet state =>
    [(reg, route.headerStep address state),
      (reg + 1, route.rowStep state info),
      (reg + 2, route.rowStep (state + 8) axiomSet)]
  | .quotient _ => []

/-- AIR and register numbers are the positions in the exported candidate key.
Judgment providers use the setup INFO_FACT and empty axiom-set slots. -/
def routes : List Route :=
  [37, 39, 41, 43].map (fun air =>
    ⟨air, 20, 120, 1, 95, 0, .chain 15 (.row 63) (.params 304) (.params 352) 71⟩) ++
  [⟨45, 19, 120, 1, 87, 0, .chain 14 (.row 55) (.params 304) (.params 352) 63⟩,
   ⟨201, 33, 45, 21, 179, 0, .chain 30 (.row 119) (.row 135) (.row 146) 155⟩,
   ⟨202, 44, 45, 30, 237, 0, .chain 41 (.row 153) (.row 177) (.row 204) 213⟩,
   ⟨203, 41, 45, 30, 213, 0, .chain 38 (.row 137) (.row 153) (.row 180) 189⟩,
   ⟨204, 44, 45, 30, 237, 0, .chain 41 (.row 153) (.row 177) (.row 204) 213⟩,
   ⟨211, 21, 45, 19, 286, 0, .quotient 1744⟩,
   ⟨211, 45, 45, 19, 290, 1, .quotient 1824⟩,
   ⟨211, 74, 45, 19, 294, 2, .quotient 1904⟩,
   ⟨211, 98, 45, 19, 298, 3, .quotient 1984⟩,
   ⟨212, 141, 45, 29, 771, 0, .chain 138 (.row 648) (.row 579) (.row 598) 656⟩,
   ⟨212, 159, 45, 233, 776, 0, .chain 156 (.row 732) (.row 417) (.row 690) 740⟩,
   ⟨212, 320, 45, 166, 788, 1, .chain 317 (.row 663) (.row 595) (.row 613) 671⟩,
   ⟨213, 60, 45, 8, 436, 0, .chain 57 (.row 320) (.row 256) (.row 268) 328⟩,
   ⟨213, 74, 45, 35, 441, 0, .chain 71 (.row 388) (.row 215) (.row 354) 396⟩,
   ⟨213, 142, 45, 8, 451, 1, .chain 139 (.row 326) (.row 262) (.row 274) 334⟩,
   ⟨213, 156, 45, 48, 456, 1, .chain 153 (.row 394) (.row 213) (.row 360) 402⟩,
   ⟨213, 225, 45, 8, 467, 2, .chain 222 (.row 329) (.row 265) (.row 277) 337⟩,
   ⟨213, 239, 45, 48, 472, 2, .chain 236 (.row 397) (.row 216) (.row 363) 405⟩,
   ⟨214, 55, 45, 13, 553, 0, .chain 52 (.row 403) (.row 333) (.row 343) 411⟩,
   ⟨214, 128, 45, 13, 562, 1, .chain 125 (.row 515) (.row 445) (.row 455) 523⟩,
   ⟨214, 202, 45, 13, 571, 2, .chain 199 (.row 489) (.row 419) (.row 429) 497⟩,
   ⟨242, 1905, 45, 184, 604, 52, .chain 1902 (.row 399) (.row 321) (.row 349) 407⟩,
   ⟨242, 1930, 45, 74, 610, 52, .chain 1927 (.row 516) (.row 456) (.row 474) 524⟩,
   ⟨242, 2039, 45, 176, 616, 53, .chain 2036 (.row 392) (.row 303) (.row 342) 400⟩,
   ⟨242, 2148, 45, 74, 623, 54, .chain 2145 (.row 431) (.row 363) (.row 381) 439⟩]

private def checkProvider (a : Air) (index : Nat) (it : Interaction) (route : Route) : Bool :=
  a.id == route.air && index == route.register && decide (it = route.provider) &&
  a.zeros.contains route.inactive &&
  route.compressions.all (fun (i, request) => decide (a.interactions[i]? = some request))

def checkInventory (key : OracleCircuit) : Bool :=
  key.circuit.airs.all fun a =>
    a.interactions.zipIdx.all fun (it, index) =>
      if it.bus == 45 || it.bus == 120 then
        if a.id == 4 then Compression.countBit a.zeros it.count
        else routes.any (checkProvider a index it)
      else true

/-- At every register on an export-core bus the guard checks either the leaf
request's bit count, or the exact provider and its local dependencies. -/
theorem inventory_at {key : OracleCircuit} {a : Air} {i : Nat} {it : Interaction}
    (checked : checkInventory key = true) (airMem : a ∈ key.circuit.airs)
    (atRegister : a.interactions[i]? = some it) (bus : it.bus = 45 ∨ it.bus = 120) :
    (a.id = 4 ∧ Compression.countBit a.zeros it.count = true) ∨
    ∃ route ∈ routes, a.id = route.air ∧ i = route.register ∧ it = route.provider ∧
      route.inactive ∈ a.zeros ∧
      ∀ reg ∈ route.compressions, a.interactions[reg.1]? = some reg.2 := by
  have ha := List.all_eq_true.mp checked a airMem
  have hi := List.all_eq_true.mp ha (it, i) (List.mk_mem_zipIdx_iff_getElem?.mpr atRegister)
  have hb : (it.bus == 45 || it.bus == 120) = true := by rcases bus with h | h <;> simp [h]
  simp only [hb, ite_true] at hi
  by_cases leaf : a.id = 4
  · exact .inl ⟨leaf, by simpa [leaf] using hi⟩
  · simp only [beq_eq_false_iff_ne.mpr leaf, Bool.false_eq_true, ite_false] at hi
    obtain ⟨route, hm, hc⟩ := List.any_eq_true.mp hi
    simp only [checkProvider, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
      List.contains_iff_mem] at hc
    exact .inr ⟨route, hm, hc.1.1.1.1, hc.1.1.1.2, hc.1.1.2, hc.1.2,
      fun reg hreg => decide_eq_true_eq.mp (List.all_eq_true.mp hc.2 reg hreg)⟩

end VLean.K.ExportCore
