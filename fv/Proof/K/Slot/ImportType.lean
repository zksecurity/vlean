import Proof.K.Slot.Availability

/-! The declaration source for a slot need not be the row that answers
a ConstType lookup. A rank-zero answer must bind the type on the answering
row, even when other import rows for that slot leave it unopened. -/

set_option autoImplicit false
namespace VLean.K.Slot
open Swirl Expressions ExportCore
open private enablesRank active_rank_gate from Proof.K.Ranks.Provider

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

/-- All local type providers check the 28-bit split of rank minus one.
This includes the types made available during a staged admission. -/
def positiveType (a : Air) (it : Interaction) : Bool :=
  match it.count, it.message with
  | .neg (.cur mult), [_,_,_,.cur q] =>
    a.interactions.any fun slot =>
      slot.bus == 7 && enablesRank a slot.count mult &&
        Range.splitMatches a slot.count (.add (k (-1)) (c q)) (c (q + 3)) (c (q + 4))
  | _, _ => false

/-- The standalone AIRs use a product column for the bind flag.
The grouped quotient AIR wires the product directly to the lookup. -/
def bindsType (a : Air) (gate : Swirl.Expr) (mult : Nat) (count : Swirl.Expr) : Bool :=
  enablesRank a gate mult &&
    (enablesRank a count mult ||
      (count == .mul gate (c 102) &&
       a.zeros.contains (.mul (.mul gate (.add (k 1) (.mul (c 102) (k (-1))))) (c mult))))

def importTypeGate (route : Route) : Swirl.Expr :=
  if route.air == 211 then .mul (c route.gateCol) (c 102) else c (route.countCol + 2)

def importTypeDigest (route : Route) : Limbs :=
  .row (route.occurrence + 25)

def responds (a : Air) (it : Interaction) (route : Route) : Bool :=
  let id := route.occurrence
  let gate := c route.gateCol
  let hash := importTypeGate route
  match it.count with
  | .neg (.cur mult) =>
    a.id == route.air &&
    it.message == [c id,c (id + 24),c (id + 3),k 0] &&
    bindsType a gate mult hash &&
    a.interactions.contains ⟨29, c (id + 3) :: (importTypeDigest route).exprs, hash, 1⟩ &&
    a.interactions.contains (importRequest route) &&
    route.compressions.all (fun reg => decide (a.interactions[reg.1]? = some reg.2)) &&
    a.interactions.any (tiesSlot a route)
  | _ => false

def checkImportTypes (key : OracleCircuit) : Bool :=
  key.circuit.airs.all fun a => a.interactions.all fun it =>
    it.bus != 24 || (if it.weight == 1 then Range.requestCountBit a.zeros it.count
      else positiveType a it || importRoutes.any (responds a it))

variable {a : Air} {r : Frame} {params : Array F} {events out : List Event}
  {key : OracleCircuit} {pvs : List (Array F)} {heights : List (Option Nat)}
  {traces : List (Option Trace)} {id arity ty : F} {route : Route} {it : Interaction} {m : F}
  {arena : Nat → Vector F 8} {log : J0.Log} {valid : Entry → Prop}

private theorem positive_ne_zero
    (accepted : row a params r = some out) (included : ∀ e ∈ out, e ∈ events)
    (bounds : Range.LookupBounds events) (positive : positiveType a it = true)
    (eq : emit params r it = ((24, [id,arity,ty,0]), m)) (nz : m ≠ 0) : False := by
  unfold positiveType at positive
  split at positive
  · rename_i mult _ _ _ q count message
    obtain ⟨slot, _, checks⟩ := List.any_eq_true.mp positive
    simp only [Bool.and_eq_true] at checks
    have mass : total params r it.count = m := congrArg Prod.snd eq
    rw [count] at mass
    have on := active_rank_gate checks.1.2 accepted (fun h => nz (mass.symm.trans h))
    have same := congrArg (fun event : Event => event.1.2) eq
    simp only [emit, message, List.map_cons, List.map_nil, List.cons.injEq, and_true] at same
    have bound := (Range.split_of_row bounds accepted included checks.2 on).2
    rw [total, same.2.2.2, Fin.add_zero] at bound
    exact (by decide : ¬((-1 : F)).val < 2 ^ 28) bound
  · contradiction

private theorem type_live {mult : Nat} {gate count : Swirl.Expr}
    (accepted : row a params r = some out)
    (checked : bindsType a gate mult count = true) (nz : -cell r.cur mult ≠ 0) :
    total params r gate = 1 ∧ total params r count = 1 := by
  simp only [bindsType, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    List.contains_iff_mem] at checked
  have on := active_rank_gate checked.1 accepted nz
  refine ⟨on, ?_⟩
  rcases checked.2 with direct | ⟨rfl, mask⟩
  · exact active_rank_gate direct accepted nz
  · have zero := (row_total accepted).1 _ mask
    simp only [total, on, Fin.one_mul] at zero ⊢
    have active : cell r.cur mult ≠ 0 := by
      intro h
      rw [h] at nz
      exact nz rfl
    have one := ((babyBear_mul_eq_zero _ _).mp zero).resolve_right active
    grind

end VLean.K.Slot
