import Proof.K.Range.Counts

/-! Every row that provides IndData (bus 84) or CtorData (bus 85) also
requests the slot record (bus 7) of the same identifier. Its constraints
fix the kind of that record to 4 or 5 and its last field to the rank in
the provided message. In the production key the providers are the imported
rows (AIRs 54 and 55), the ordinary families (AIR 212), the fixed
quotient, equality and empty families (AIRs 213 and 214) and the nested
block (AIR 242). -/

set_option autoImplicit false
namespace VLean.K.Family.DataRank
open Swirl

/-- The buses carrying the numeric data of a type former or constructor. -/
def dataBus (bus : Nat) : Bool := bus == 84 || bus == 85

/-- The slot kind of the declarations that a data bus describes. -/
def kindOf (bus : Nat) : F := if bus = 84 then 4 else 5

/-- A row with a zero gate provides nothing. The exporter writes the
complement of the gate in two ways. -/
def inactive (zeros : List Expr) (gate : Expr) (mult : Nat) : Bool :=
  zeros.contains (.mul (.sub (.lit 1) gate) (.cur mult)) ||
    zeros.contains (.mul (.add (.lit 1) (.mul gate (.lit (-1)))) (.cur mult))

/-- The constraints force the two expressions to agree under the gate. -/
def fixed (zeros : List Expr) (gate x y : Expr) : Bool :=
  x == y || zeros.contains (.mul gate (.sub x y)) ||
    (y == .lit 0 && zeros.contains (.mul gate x))

/-- A slot request of the row for this identifier, kind and rank. -/
def slotRequest (a : Air) (mult : Nat) (id kind rank : Expr) (j : Interaction) : Bool :=
  j.bus == 7 && inactive a.zeros j.count mult &&
    match j.message with
    | id' :: k :: _ :: _ :: _ :: _ :: _ :: rank' :: _ =>
      id' == id && fixed a.zeros j.count k kind && fixed a.zeros j.count rank' rank
    | _ => false

/-- Requests have a bit count. A provider has a signed multiplicity column
and one of the slot requests of its own row. -/
def interactionMatches (a : Air) (i : Interaction) : Bool :=
  match i.count with
  | .neg (.cur mult) =>
    match i.message.head?, i.message.getLast? with
    | some id, some rank => a.interactions.any (slotRequest a mult id (.lit (kindOf i.bus)) rank)
    | _, _ => false
  | count => Range.requestCountBit a.zeros count

def checkInventory (key : OracleCircuit) : Bool :=
  key.circuit.airs.all fun a => a.interactions.all fun i => !dataBus i.bus || interactionMatches a i

variable {zeros : List Expr} {params : Array F} {r : Frame} {gate x y : Expr} {mult : Nat}

theorem inactive_sound (checked : inactive zeros gate mult = true)
    (satisfied : ∀ z ∈ zeros, total params r z = 0) (live : cell r.cur mult ≠ 0) :
    total params r gate = 1 := by
  simp only [inactive, Bool.or_eq_true, List.contains_iff_mem] at checked
  rcases checked with h | h
  all_goals
    have z := satisfied _ h
    simp only [total] at z
    have := ((babyBear_mul_eq_zero _ _).mp z).resolve_right live
    grind

theorem fixed_sound (checked : fixed zeros gate x y = true)
    (satisfied : ∀ z ∈ zeros, total params r z = 0) (on : total params r gate = 1) :
    total params r x = total params r y := by
  simp only [fixed, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at checked
  rcases checked with (rfl | h) | ⟨rfl, h⟩
  · rfl
  · have z := satisfied _ h
    simp only [total, on, Fin.one_mul] at z
    grind
  · have z := satisfied _ h
    simpa only [total, on, Fin.one_mul] using z

/-- The slot request sent by the row of a matched provider. -/
theorem slotRequest_sound {a : Air} {id kind rank : Expr} {j : Interaction}
    (checked : slotRequest a mult id kind rank j = true)
    (satisfied : ∀ z ∈ a.zeros, total params r z = 0) (live : cell r.cur mult ≠ 0) :
    ∃ u ty v hv ax tail, emit params r j = ((7, total params r id :: total params r kind ::
      u :: ty :: v :: hv :: ax :: total params r rank :: tail), (1 : F)) := by
  obtain ⟨bus, message, count, weight⟩ := j
  simp only [slotRequest, Bool.and_eq_true, beq_iff_eq] at checked
  obtain ⟨⟨rfl, off⟩, shape⟩ := checked
  have on := inactive_sound off satisfied live
  split at shape
  · simp only [Bool.and_eq_true, beq_iff_eq] at shape
    obtain ⟨⟨rfl, kindOK⟩, rankOK⟩ := shape
    rw [← fixed_sound kindOK satisfied on, ← fixed_sound rankOK satisfied on]
    exact ⟨_, _, _, _, _, _, Prod.ext rfl on⟩
  · contradiction

end VLean.K.Family.DataRank
