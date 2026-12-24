import Proof.K.CandidateSlots
import Proof.K.Range.Counts

/-! The Check, Infer, Red and DefEq provider registers in the exported K circuit.
The standalone and grouped constraints follow `Spec::provide` and `Group`
in `crates/vlean-circuit/src/air.rs` and `crates/vlean-circuit/src/air/group.rs`. -/

set_option autoImplicit false
namespace VLean.K.JudgmentRouting

open Swirl

def IsJudgmentBus (bus : Nat) : Prop :=
  bus = 18 ∨ bus = 19 ∨ bus = 20 ∨ bus = 21

instance (bus : Nat) : Decidable (IsJudgmentBus bus) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _))

inductive Gate where
  | standalone (col : Nat)
  | grouped (selector : Nat)
  | groupedStrict (selector strict : Nat)

def Gate.Live (gate : Gate) (r : Frame) : Prop :=
  match gate with
  | .standalone col | .grouped col => cell r.cur col = 1
  | .groupedStrict selector strict => cell r.cur selector = 1 ∧ cell r.cur strict = 1

private def standaloneOff (col : Nat) : Expr :=
  .add (.lit 1) (.mul (.cur col) (.lit (-1)))

private def groupedOff (selector : Nat) : Expr :=
  .sub (.lit 1) (.cur selector)

def Gate.zeros (gate : Gate) (mult : Nat) : List Expr :=
  match gate with
  | .standalone col => [.mul (standaloneOff col) (.cur mult)]
  | .grouped selector => [.mul (groupedOff selector) (.cur mult)]
  | .groupedStrict selector strict =>
    [.mul (groupedOff selector) (.cur mult),
      .mul (.mul (.cur selector) (standaloneOff strict)) (.cur mult)]

structure Route where
  air : Nat
  register : Nat
  bus : Nat
  message : List Expr
  multiplicity : Nat
  gate : Gate

def Route.provider (route : Route) : Interaction :=
  ⟨route.bus, route.message, .neg (.cur route.multiplicity), 0⟩

/-- Provider locations in the candidate key. The first five registers are
imports with literal rank zero, including both DefEq modes on AIR 42.
The strict standalone DefEq registers use the column for the strict enable
flag. Their grouped counterparts need both the member selector and strict flag. -/
def routes : List Route := [
  ⟨36, 16, 18, [.cur 2, .cur 3, .lit 0], 90, .standalone 0⟩,
  ⟨38, 16, 19, [.cur 2, .cur 3, .lit 0], 90, .standalone 0⟩,
  ⟨40, 16, 20, [.cur 2, .cur 3, .lit 0], 90, .standalone 0⟩,
  ⟨42, 8, 21, [.cur 2, .cur 3, .lit 0, .lit 0], 42, .standalone 0⟩,
  ⟨42, 17, 21, [.cur 2, .cur 3, .lit 1, .lit 0], 91, .standalone 0⟩,
  ⟨133, 8, 18, [.cur 13, .cur 1, .cur 22], 27, .standalone 0⟩,
  ⟨134, 51, 18, [.cur 58, .cur 1, .cur 202], 298, .standalone 0⟩,
  ⟨135, 27, 18, [.cur 34, .cur 1, .cur 106], 150, .standalone 0⟩,
  ⟨136, 8, 18, [.cur 10, .cur 1, .cur 33], 38, .standalone 0⟩,
  ⟨137, 15, 18, [.cur 34, .cur 1, .cur 61], 69, .standalone 0⟩,
  ⟨138, 28, 18, [.cur 71, .cur 46, .cur 96], 119, .standalone 0⟩,
  ⟨139, 31, 18, [.cur 71, .cur 46, .cur 96], 176, .standalone 0⟩,
  ⟨140, 34, 18, [.cur 74, .cur 28, .cur 115], 136, .standalone 0⟩,
  ⟨141, 32, 18, [.cur 62, .cur 19, .cur 103], 129, .standalone 0⟩,
  ⟨142, 37, 18, [.cur 65, .cur 28, .cur 129], 154, .standalone 0⟩,
  ⟨153, 59, 18, [.cur 59, .cur 10, .cur 174], 208, .standalone 0⟩,
  ⟨143, 8, 19, [.cur 13, .cur 1, .cur 22], 27, .standalone 0⟩,
  ⟨144, 51, 19, [.cur 58, .cur 1, .cur 202], 298, .standalone 0⟩,
  ⟨145, 27, 19, [.cur 34, .cur 1, .cur 106], 150, .standalone 0⟩,
  ⟨146, 8, 19, [.cur 10, .cur 1, .cur 33], 38, .standalone 0⟩,
  ⟨147, 15, 19, [.cur 34, .cur 1, .cur 61], 69, .standalone 0⟩,
  ⟨148, 21, 19, [.cur 62, .cur 37, .cur 87], 101, .standalone 0⟩,
  ⟨149, 25, 19, [.cur 65, .cur 28, .cur 90], 102, .standalone 0⟩,
  ⟨150, 16, 19, [.cur 44, .cur 10, .cur 69], 77, .standalone 0⟩,
  ⟨151, 37, 19, [.cur 65, .cur 28, .cur 129], 154, .standalone 0⟩,
  ⟨152, 9, 19, [.cur 10, .cur 1, .cur 19], 27, .standalone 0⟩,
  ⟨154, 59, 19, [.cur 59, .cur 10, .cur 174], 208, .standalone 0⟩,
  ⟨161, 44, 20, [.cur 79, .cur 88, .cur 124], 169, .standalone 0⟩,
  ⟨162, 37, 20, [.cur 32, .cur 41, .cur 116], 140, .standalone 0⟩,
  ⟨163, 13, 20, [.cur 35, .cur 44, .cur 69], 74, .standalone 0⟩,
  ⟨164, 12, 20, [.cur 26, .cur 35, .cur 60], 65, .standalone 0⟩,
  ⟨165, 20, 20, [.cur 25, .cur 34, .cur 70], 81, .standalone 0⟩,
  ⟨166, 75, 20, [.cur 41, .cur 50, .cur 250], 324, .standalone 0⟩,
  ⟨167, 79, 20, [.cur 41, .cur 50, .cur 259], 333, .standalone 0⟩,
  ⟨168, 89, 20, [.cur 38, .cur 47, .cur 310], 393, .standalone 0⟩,
  ⟨169, 12, 20, [.cur 10, .cur 19, .cur 46], 54, .standalone 0⟩,
  ⟨170, 13, 20, [.cur 1, .cur 19, .cur 28], 39, .standalone 0⟩,
  ⟨171, 11, 21, [.cur 1, .cur 10, .lit 0, .cur 22], 31, .standalone 0⟩,
  ⟨171, 12, 21, [.cur 1, .cur 10, .lit 1, .cur 22], 32, .standalone 27⟩,
  ⟨172, 16, 21, [.cur 1, .cur 19, .lit 0, .cur 31], 46, .standalone 0⟩,
  ⟨172, 17, 21, [.cur 1, .cur 19, .lit 1, .cur 31], 47, .standalone 36⟩,
  ⟨173, 20, 21, [.cur 1, .cur 10, .lit 0, .cur 58], 76, .standalone 0⟩,
  ⟨173, 21, 21, [.cur 1, .cur 10, .lit 1, .cur 58], 77, .standalone 63⟩,
  ⟨174, 42, 21, [.cur 37, .cur 53, .lit 0, .cur 120], 154, .standalone 0⟩,
  ⟨174, 43, 21, [.cur 37, .cur 53, .lit 1, .cur 120], 155, .standalone 125⟩,
  ⟨175, 31, 21, [.cur 19, .cur 35, .lit 0, .cur 102], 124, .standalone 0⟩,
  ⟨175, 32, 21, [.cur 19, .cur 35, .lit 1, .cur 102], 125, .standalone 107⟩,
  ⟨176, 13, 21, [.cur 1, .cur 10, .lit 0, .cur 43], 49, .standalone 0⟩,
  ⟨176, 14, 21, [.cur 1, .cur 10, .lit 1, .cur 43], 50, .standalone 48⟩,
  ⟨177, 14, 21, [.cur 1, .cur 10, .lit 0, .cur 58], 73, .standalone 0⟩,
  ⟨177, 15, 21, [.cur 1, .cur 10, .lit 1, .cur 58], 74, .standalone 63⟩,
  ⟨178, 54, 21, [.cur 64, .cur 83, .lit 0, .cur 154], 229, .standalone 0⟩,
  ⟨178, 55, 21, [.cur 64, .cur 83, .lit 1, .cur 154], 230, .standalone 159⟩,
  ⟨179, 34, 21, [.cur 28, .cur 37, .lit 0, .cur 65], 106, .standalone 0⟩,
  ⟨179, 35, 21, [.cur 28, .cur 37, .lit 1, .cur 65], 107, .standalone 70⟩,
  ⟨180, 22, 21, [.cur 1, .cur 10, .lit 0, .cur 67], 85, .standalone 0⟩,
  ⟨180, 23, 21, [.cur 1, .cur 10, .lit 1, .cur 67], 86, .standalone 72⟩,
  ⟨197, 62, 21, [.cur 19, .cur 51, .lit 0, .cur 171], 249, .standalone 0⟩,
  ⟨197, 63, 21, [.cur 19, .cur 51, .lit 1, .cur 171], 250, .standalone 176⟩,
  ⟨200, 55, 21, [.cur 28, .cur 53, .lit 0, .cur 148], 258, .standalone 0⟩,
  ⟨200, 56, 21, [.cur 28, .cur 53, .lit 1, .cur 148], 259, .standalone 153⟩,
  ⟨211, 168, 20, [.cur 87, .cur 96, .cur 234], 301, .grouped 4⟩,
  ⟨211, 225, 20, [.cur 84, .cur 93, .cur 222], 302, .grouped 5⟩,
  ⟨221, 52, 20, [.cur 83, .cur 92, .cur 170], 235, .grouped 0⟩,
  ⟨221, 107, 20, [.cur 83, .cur 92, .cur 170], 236, .grouped 1⟩,
  ⟨221, 123, 20, [.cur 29, .cur 38, .cur 56], 237, .grouped 2⟩,
  ⟨221, 153, 20, [.cur 29, .cur 38, .cur 83], 238, .grouped 3⟩,
  ⟨221, 196, 20, [.cur 47, .cur 56, .cur 125], 239, .grouped 4⟩,
  ⟨222, 44, 20, [.cur 90, .cur 99, .cur 135], 262, .grouped 0⟩,
  ⟨222, 93, 20, [.cur 90, .cur 99, .cur 144], 263, .grouped 1⟩,
  ⟨222, 138, 20, [.cur 90, .cur 99, .cur 168], 264, .grouped 2⟩,
  ⟨222, 193, 20, [.cur 90, .cur 99, .cur 177], 265, .grouped 3⟩,
  ⟨222, 283, 20, [.cur 93, .cur 102, .cur 153], 266, .grouped 4⟩,
  ⟨222, 358, 20, [.cur 93, .cur 102, .cur 150], 267, .grouped 5⟩,
  ⟨222, 398, 20, [.cur 90, .cur 99, .cur 135], 268, .grouped 6⟩,
  ⟨222, 468, 20, [.cur 93, .cur 102, .cur 144], 269, .grouped 7⟩,
  ⟨222, 513, 20, [.cur 90, .cur 99, .cur 135], 270, .grouped 8⟩,
  ⟨222, 558, 20, [.cur 90, .cur 99, .cur 135], 271, .grouped 9⟩,
  ⟨222, 603, 20, [.cur 90, .cur 99, .cur 135], 272, .grouped 10⟩,
  ⟨222, 658, 20, [.cur 90, .cur 99, .cur 177], 273, .grouped 11⟩,
  ⟨223, 231, 20, [.cur 96, .cur 105, .cur 141], 274, .grouped 6⟩,
  ⟨223, 359, 20, [.cur 96, .cur 105, .cur 150], 278, .grouped 10⟩,
  ⟨223, 429, 20, [.cur 99, .cur 108, .cur 150], 279, .grouped 11⟩,
  ⟨223, 484, 20, [.cur 96, .cur 105, .cur 195], 280, .grouped 12⟩,
  ⟨223, 539, 20, [.cur 96, .cur 105, .cur 195], 281, .grouped 13⟩,
  ⟨223, 600, 20, [.cur 96, .cur 105, .cur 177], 282, .grouped 14⟩,
  ⟨223, 661, 20, [.cur 96, .cur 105, .cur 177], 283, .grouped 15⟩,
  ⟨223, 701, 20, [.cur 96, .cur 105, .cur 141], 284, .grouped 16⟩,
  ⟨223, 740, 20, [.cur 96, .cur 105, .cur 141], 285, .grouped 17⟩,
  ⟨233, 121, 21, [.cur 6, .cur 15, .lit 0, .cur 45], 354, .grouped 3⟩,
  ⟨233, 122, 21, [.cur 6, .cur 15, .lit 1, .cur 45], 355, .groupedStrict 3 50⟩,
  ⟨233, 168, 20, [.cur 37, .cur 46, .cur 139], 356, .grouped 4⟩,
  ⟨233, 251, 20, [.cur 46, .cur 55, .cur 273], 357, .grouped 5⟩,
  ⟨234, 36, 20, [.cur 56, .cur 65, .cur 131], 347, .grouped 0⟩,
  ⟨234, 82, 20, [.cur 74, .cur 83, .cur 149], 348, .grouped 1⟩,
  ⟨234, 399, 21, [.cur 32, .cur 50, .lit 0, .cur 102], 357, .grouped 10⟩,
  ⟨234, 400, 21, [.cur 32, .cur 50, .lit 1, .cur 102], 358, .groupedStrict 10 107⟩,
  ⟨234, 443, 21, [.cur 14, .cur 35, .lit 0, .cur 95], 359, .grouped 11⟩,
  ⟨234, 444, 21, [.cur 14, .cur 35, .lit 1, .cur 95], 360, .groupedStrict 11 100⟩,
  ⟨234, 496, 21, [.cur 14, .cur 39, .lit 0, .cur 123], 361, .grouped 12⟩,
  ⟨234, 497, 21, [.cur 14, .cur 39, .lit 1, .cur 123], 362, .groupedStrict 12 128⟩,
  ⟨234, 579, 20, [.cur 54, .cur 63, .cur 272], 363, .grouped 13⟩]

private def checkProvider (a : Air) (index : Nat) (it : Interaction) (route : Route) : Bool :=
  a.id == route.air && index == route.register && decide (it = route.provider) &&
    (route.gate.zeros route.multiplicity).all a.zeros.contains

private def routePresent (key : OracleCircuit) (route : Route) : Bool :=
  match key.circuit.airs[route.air]? with
  | none => false
  | some a =>
    match a.interactions[route.register]? with
    | none => false
    | some it => checkProvider a route.register it route

/-- Check each interaction on the four buses. Weight-one requests must have
bit counts, and each other interaction must be a listed provider with its
exact signed count, message and gate constraints. Check that the listed
provider registers are present as well. -/
def checkInventory (key : OracleCircuit) : Bool :=
  (key.circuit.airs.all fun a =>
    a.interactions.zipIdx.all fun (it, index) =>
      if IsJudgmentBus it.bus then
        if it.weight == 1 then Range.requestCountBit a.zeros it.count
        else routes.any (checkProvider a index it)
      else true) &&
  routes.all (routePresent key)

theorem inventory_at {key : OracleCircuit} {a : Air} {i : Nat} {it : Interaction}
    (checked : checkInventory key = true) (airMem : a ∈ key.circuit.airs)
    (atRegister : a.interactions[i]? = some it) (bus : IsJudgmentBus it.bus) :
    (it.weight = 1 ∧ Range.requestCountBit a.zeros it.count = true) ∨
    ∃ route ∈ routes, a.id = route.air ∧ i = route.register ∧ it = route.provider ∧
      ∀ e ∈ route.gate.zeros route.multiplicity, e ∈ a.zeros := by
  have ha := List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked).1 a airMem
  have hi := List.all_eq_true.mp ha (it, i) (List.mk_mem_zipIdx_iff_getElem?.mpr atRegister)
  simp only [bus, ite_true] at hi
  by_cases request : it.weight = 1
  · exact .inl ⟨request, by simpa [request] using hi⟩
  · simp only [beq_eq_false_iff_ne.mpr request, Bool.false_eq_true, ite_false] at hi
    obtain ⟨route, listed, hc⟩ := List.any_eq_true.mp hi
    simp only [checkProvider, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    exact .inr ⟨route, listed, hc.1.1.1, hc.1.1.2, hc.1.2, fun e he =>
      List.contains_iff_mem.mp (List.all_eq_true.mp hc.2 e he)⟩

theorem provider_live {a : Air} {params : Array F} {r : Frame} {out : List Event}
    {route : Route} (accepted : row a params r = some out)
    (gates : ∀ e ∈ route.gate.zeros route.multiplicity, e ∈ a.zeros)
    (nonzero : (emit params r route.provider).2 ≠ 0) : route.gate.Live r := by
  have nz : cell r.cur route.multiplicity ≠ 0 := by
    intro z
    apply nonzero
    change -cell r.cur route.multiplicity = 0
    rw [z]
    rfl
  have off (e : Expr) (mem : .mul e (.cur route.multiplicity) ∈
      route.gate.zeros route.multiplicity) : total params r e = 0 :=
    ((babyBear_mul_eq_zero _ _).mp ((row_total accepted).1 _ (gates _ mem))).resolve_right nz
  cases gate : route.gate with
  | standalone col =>
    have zero := off (standaloneOff col) (by simp [gate, Gate.zeros])
    simp only [standaloneOff, total] at zero
    change cell r.cur col = 1
    grind
  | grouped selector =>
    have zero := off (groupedOff selector) (by simp [gate, Gate.zeros])
    simp only [groupedOff, total] at zero
    change cell r.cur selector = 1
    grind
  | groupedStrict selector strict =>
    have zero := off (groupedOff selector) (by simp [gate, Gate.zeros])
    simp only [groupedOff, total] at zero
    have live : cell r.cur selector = 1 := by grind
    have strictZero := off (.mul (.cur selector) (standaloneOff strict))
      (by simp [gate, Gate.zeros])
    simp only [standaloneOff, total, live, Fin.one_mul] at strictZero
    exact ⟨live, by grind⟩

end VLean.K.JudgmentRouting
