import Proof.K.Expressions.Read
import Proof.K.Range.Counts

/-! Address lookups return the address of the unique slot record.
Providers include both pinned parameters and digests computed on a row.
The register check follows each provider's own selector to a slot lookup
and the eight gated limb equalities. -/

set_option autoImplicit false
namespace VLean.K.Address
open Swirl Stores Expressions
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

def tied (a : Air) (gate : Swirl.Expr) : List Swirl.Expr → List Swirl.Expr → Bool
  | [], [] => true
  | x :: xs, y :: ys =>
    (a.zeros.contains (gate *ₑ (x -ₑ y)) || a.zeros.contains (gate *ₑ (y -ₑ x))) &&
      tied a gate xs ys
  | _, _ => false

def matchesSlot (a : Air) (provider slot : Interaction) : Bool :=
  match provider.count, provider.message, slot.message with
  | .neg mult, id :: digest, ix :: payload =>
    slot.bus == 7 && id == ix && payload.length == 23 &&
    (a.zeros.contains ((k 1 -ₑ slot.count) *ₑ mult) ||
      a.zeros.contains ((k 1 +ₑ slot.count *ₑ k (-1)) *ₑ mult)) &&
    tied a slot.count digest (payload.drop 15)
  | _, _, _ => false

def checkRegister (a : Air) (it : Interaction) : Bool :=
  it.bus != 28 || (if it.weight == 1 then Range.requestCountBit a.zeros it.count
    else a.interactions.any (matchesSlot a it))

def checkInventory (key : OracleCircuit) : Bool :=
  key.circuit.airs.all fun a => a.interactions.all (checkRegister a)

variable {a : Air} {r : Frame} {params : Array F} {events out : List Event}
  {key : OracleCircuit} {pvs : List (Array F)} {heights : List (Option Nat)}
  {traces : List (Option Trace)} {id : F} {digest : List F}

theorem tied_sound {gate : Swirl.Expr} {xs ys : List Swirl.Expr}
    (zeros : ∀ poly ∈ a.zeros, total params r poly = 0)
    (on : total params r gate = 1) (checked : tied a gate xs ys = true) :
    xs.map (total params r) = ys.map (total params r) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all only [tied, List.map_nil, Bool.false_eq_true]
  | cons x xs ih =>
    cases ys with
    | nil => simp [tied] at checked
    | cons y ys =>
      simp only [tied, Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem] at checked
      have tail := ih checked.2
      have head : total params r x = total params r y := by
        rcases checked.1 with h | h <;> have z := zeros _ h <;>
          simp only [total, on, Fin.one_mul] at z <;> grind
      rw [List.map_cons, List.map_cons, tail, head]

theorem slot_of_match {provider slot : Interaction} {m : F}
    (accepted : row a params r = some out) (registered : slot ∈ a.interactions)
    (check : matchesSlot a provider slot = true) (nonzero : m ≠ 0)
    (matched : emit params r provider = ((28, id :: digest), m)) :
    ∃ payload, ((7, id :: payload), (1 : F)) ∈ out ∧ payload.length = 23 ∧
      digest = payload.drop 15 := by
  unfold matchesSlot at check
  split at check
  · next mult ix xs iy ys count message slotMessage =>
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, List.contains_iff_mem] at check
    obtain ⟨⟨⟨⟨bus, rfl⟩, width⟩, off⟩, link⟩ := check
    have zeros := (row_total accepted).1
    have active : total params r mult ≠ 0 := by
      have multEq := congrArg Prod.snd matched
      simp only [emit, count, total] at multEq
      intro z
      rw [z] at multEq
      exact nonzero multEq.symm
    have on : total params r slot.count = 1 := by
      rcases off with eq | eq <;> have z := zeros _ eq <;>
        simp only [total, babyBear_mul_eq_zero] at z <;> grind
    have same := congrArg (fun e : Event => e.1.2) matched
    simp only [emit, message, List.map_cons, List.cons.injEq] at same
    have sent := L.row_emit accepted registered
    simp only [emit, bus, slotMessage, on, List.map_cons, same.1] at sent
    refine ⟨ys.map (total params r), sent, by rwa [List.length_map], ?_⟩
    rw [← same.2, tied_sound zeros on link, List.map_drop]
  · contradiction

/-- All 35 providers expose an address already bound by a real Slot request. -/
theorem slot_of_request (batch : Batch key params pvs heights traces events)
    (inv : checkInventory key = true)
    (sent : ((28, id :: digest), (1 : F)) ∈ events) :
    ∃ payload, ((7, id :: payload), (1 : F)) ∈ events ∧ payload.length = 23 ∧
      digest = payload.drop 15 := by
  have layout := (Generated.decodeCheckedKernel_iff.mp batch.decoded).1
  obtain ⟨_, balanced, boundaryBus⟩ := batch.balance
  obtain ⟨m, hm, notZero, notOne⟩ :=
    Stores.match_local balanced (Generated.event_bound layout batch.evaluation)
      boundaryBus (by decide : 28 ≠ 2) sent
  obtain ⟨_, a, trace, pv, j, out, it, airAt, traceAt, pvAt, hj, accepted, registered, eq⟩ :=
    Stores.event_origin batch.evaluation hm
  have chk := List.all_eq_true.mp (List.all_eq_true.mp inv a (List.mem_of_getElem? airAt))
    it registered
  have actual : it.bus = 28 := congrArg (fun e : Event => e.1.1) eq
  simp only [checkRegister, actual, bne_self_eq_false, Bool.false_or] at chk
  split at chk
  · have bit := Range.requestCountBit_sound chk (row_total accepted).1
    rw [show total params (frameAt trace pv j) it.count = m from congrArg Prod.snd eq] at bit
    exact (bit.elim notZero notOne).elim
  obtain ⟨slot, mem, check⟩ := List.any_eq_true.mp chk
  obtain ⟨out', accepted', included⟩ :=
    Range.evaluated_row batch.evaluation airAt traceAt pvAt hj
  have same := Option.some.inj (accepted'.symm.trans accepted)
  subst out'
  obtain ⟨payload, request, facts⟩ := slot_of_match accepted mem check notZero eq
  exact ⟨payload, included _ request, facts⟩

/-- At a missing slot use its index as a singleton. This keeps missing
indices distinct from one another and disjoint from all eight-limb addresses.
Every actual slot lookup is interpreted by `read_slot`. -/
noncomputable def read (traces : List (Option Trace)) (id : F) : List F := by
  classical
  exact if h : ∃ fields, ∃ t j, ReadAt traces .slot t j id fields then
    (Classical.choose h).drop 15 else [id]

theorem read_slot (batch : Batch key params pvs heights traces events)
    {fields : List F} (sent : ((7, id :: fields), (1 : F)) ∈ events) :
    read traces id = fields.drop 15 := by
  obtain ⟨_, balance, ext⟩ := batch.balance
  obtain ⟨s, t, j, bus, found⟩ := lookup_of_evaluate batch.decoded batch.stores
    batch.evaluation balance ext (by decide : 7 ∈ storeBuses) sent
  have slot : s = .slot := by cases s <;> simp [Store.bus] at bus ⊢
  subst s
  have existsRow : ∃ payload, ∃ trace i, ReadAt traces .slot trace i id payload :=
    ⟨fields, t, j, found⟩
  rw [read, dite_eq_left existsRow]
  obtain ⟨_, _, choice⟩ := Classical.choose_spec existsRow
  exact congrArg (List.drop 15) (choice.unique batch.stores batch.evaluation batch.bounds rfl found).2.2.2

theorem read_address (batch : Batch key params pvs heights traces events)
    (inv : checkInventory key = true)
    (sent : ((28, id :: digest), (1 : F)) ∈ events) : read traces id = digest := by
  obtain ⟨_, slot, _, eq⟩ := slot_of_request batch inv sent
  exact (read_slot batch slot).trans eq.symm

end VLean.K.Address
