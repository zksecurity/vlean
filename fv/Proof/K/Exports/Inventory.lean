import Proof.K.Bounds
import Proof.K.CandidateSlots

/-! The export AIRs from the K verifier-key export, with candidate setup slots.
The inventory check compares all constraints and interactions of AIRs 3–5
and scans the remaining local AIRs for interactions on ExportTree. -/

set_option autoImplicit false
namespace VLean.K.Exports
open Swirl Expr

private def limbs (column : Nat → Expr) (start : Nat) : List Expr :=
  (List.range 8).map fun i => column (start + i)

private abbrev minusOne : Expr := lit (-1)

private def rangeCheck (value : Expr) (lo : Nat) : Expr :=
  mul (cur 0) (sub value (add (cur lo) (mul (cur (lo + 1)) (lit 65536))))

private def rangeLookups (lo : Nat) : List Interaction :=
  [⟨0, [cur lo], cur 0, 1⟩, ⟨124, [cur (lo + 1)], cur 0, 1⟩]

private def guardBit : Expr := mul (cur 0) (add minusOne (cur 0))

private def inactive (col : Nat) : Expr :=
  mul (add (lit 1) (mul (cur 0) minusOne)) (cur col)

private def nodeParameter (i : Nat) : Nat := 400 + 2 * i
private def nodeNegativeParameter (i : Nat) : Nat := 401 + 2 * i
private def emptyParameter (i : Nat) : Nat := 416 + 2 * i

def air3 : Air :=
  let openCount := add (cur 0) (mul (cur 8) minusOne)
  ⟨3,
    [guardBit,
      mul first (sub (cur 0) (lit 1)),
      mul transition (next 0),
      mul (cur 0) (mul (cur 1) (add minusOne (cur 1))),
      inactive 2,
      rangeCheck (cur 3) 4,
      mul (cur 0) (mul (cur 3) (cur 6)),
      mul (cur 0) (sub (mul (cur 3) (cur 7)) (add (lit 1) (mul (cur 6) minusOne))),
      sub (mul (cur 0) (cur 6)) (cur 8)] ++
    ((List.range 8).map fun i => mul (cur 8) (sub (pv i) (param (emptyParameter i)))) ++
    [mul openCount (add (add minusOne (cur 0)) (mul (cur 8) minusOne))],
    [⟨121, [cur 1], neg (cur 2), 0⟩] ++ rangeLookups 4 ++
    [⟨44, [lit 0, cur 3] ++ limbs pv 0, openCount, 1⟩]⟩

def air4 : Air :=
  let decl := add (cur 0) (mul (cur 6) minusOne)
  let core := limbs cur 7
  ⟨4,
    [guardBit,
      rangeCheck (cur 1) 2,
      mul (cur 0) (mul (cur 5) (add minusOne (cur 5))),
      sub (mul (cur 0) (cur 5)) (cur 6),
      mul decl (add (add minusOne (cur 0)) (mul (cur 6) minusOne)),
      mul (cur 6) (add minusOne (cur 6)),
      inactive 15],
    rangeLookups 2 ++
    [⟨123, [cur 4], decl, 1⟩,
      ⟨45, cur 4 :: core, decl, 1⟩,
      ⟨120, cur 1 :: core, cur 6, 1⟩,
      ⟨44, [cur 1, lit 1] ++ core, neg (cur 15), 0⟩]⟩

def air5 : Air :=
  let rightStart := add (cur 1) (cur 3)
  let rightCount := add (cur 2) (mul (cur 3) minusOne)
  let left := limbs cur 16
  let right := limbs cur 24
  let mid := limbs cur 32
  ⟨5,
    [guardBit,
      rangeCheck (cur 1) 4,
      rangeCheck (cur 2) 6,
      rangeCheck (cur 3) 8,
      rangeCheck (add (cur 1) (cur 2)) 10,
      rangeCheck (add (add minusOne (cur 2)) (mul (cur 3) minusOne)) 12,
      rangeCheck (add (add (cur 3) (mul (cur 2) minusOne)) (cur 3)) 14,
      inactive 48],
    rangeLookups 4 ++ rangeLookups 6 ++ rangeLookups 8 ++ rangeLookups 10 ++
    [⟨43, [cur 3], cur 0, 1⟩] ++ rangeLookups 12 ++ rangeLookups 14 ++
    [⟨44, [cur 1, cur 3] ++ left, cur 0, 1⟩,
      ⟨44, [rightStart, rightCount] ++ right, cur 0, 1⟩,
      ⟨2, ((List.range 8).map fun i => param (nodeParameter i)) ++ left ++
          ((List.range 8).map fun i => add (param (nodeNegativeParameter i)) (cur (32 + i))),
        cur 0, 1⟩,
      ⟨2, mid ++ right ++ ((List.range 8).map fun i => add (cur (40 + i)) (mul (cur (32 + i)) minusOne)),
        cur 0, 1⟩,
      ⟨44, [cur 1, cur 2] ++ limbs cur 40, neg (cur 48), 0⟩]⟩

private def signature (a : Air) : Nat × List Expr × List Interaction :=
  (a.id, a.zeros, a.interactions)

private def hasTree (a : Air) : Bool := a.interactions.any fun it => it.bus == 44

/-- Check the exact export AIRs at their VK positions, all local ExportTree
participants, and the height budget used to match requests to providers. -/
def checkInventory (key : OracleCircuit) : Bool :=
  let airs := key.circuit.airs
  decide (airs[3]?.map signature = some (signature air3)) &&
  decide (airs[4]?.map signature = some (signature air4)) &&
  decide (airs[5]?.map signature = some (signature air5)) &&
  decide ((airs.filter hasTree).map signature = [signature air3, signature air4, signature air5]) &&
  Generated.heightLimit.covers airs

private theorem eq_of_signature {a b : Air} (h : signature a = signature b) : a = b := by
  cases a
  cases b
  simp only [signature, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  rfl

theorem inventory {key : OracleCircuit} (h : checkInventory key = true) :
    key.circuit.airs[3]? = some air3 ∧ key.circuit.airs[4]? = some air4 ∧
    key.circuit.airs[5]? = some air5 ∧
    (∀ a ∈ key.circuit.airs, ∀ it ∈ a.interactions, it.bus = 44 →
      a = air3 ∨ a = air4 ∨ a = air5) ∧
    Generated.heightLimit.covers key.circuit.airs = true := by
  simp only [checkInventory, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h3, h4⟩, h5⟩, hbus⟩, hheight⟩ := h
  have atAir {a : Air} {entry : Option Air} (he : entry.map signature = some (signature a)) :
      entry = some a := by
    cases entry with
    | none => contradiction
    | some actual => exact congrArg some (eq_of_signature (Option.some.inj he))
  refine ⟨atAir h3, atAir h4, atAir h5, ?_, hheight⟩
  intro a ha it hit hb
  have hh : hasTree a = true := List.any_eq_true.mpr ⟨it, hit, by simp [hb]⟩
  have hm : signature a ∈ (key.circuit.airs.filter hasTree).map signature :=
    List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨ha, hh⟩, rfl⟩
  rw [hbus] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with he | he | he
  · exact .inl (eq_of_signature he)
  · exact .inr (.inl (eq_of_signature he))
  · exact .inr (.inr (eq_of_signature he))

end VLean.K.Exports
