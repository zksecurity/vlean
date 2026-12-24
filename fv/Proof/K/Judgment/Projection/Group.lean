import Proof.K.Structural
import Proof.K.Judgment.Rule

/-! Providers inside grouped AIRs. A grouped AIR holds several rules, each
with its own selector column, and the multiplicity of a provider vanishes
unless the selector of its rule is one. Every listed variant has to be
present, and every register on the bus must be either a checked request
bit or one of the listed providers. -/

set_option autoImplicit false
namespace VLean.K.Judgment.Projection
open Swirl Stores Expressions

structure Variant where
  air : Nat
  selector : Nat
  mult : Nat
  message : List Swirl.Expr
  reqs : List Requirement
  sends : List Interaction := []

def Variant.provider (v : Variant) (bus : Nat) : Interaction :=
  ⟨bus, v.message, .neg (.cur v.mult), 0⟩

/-- The multiplicity of the provider vanishes unless the selector is one. -/
def Variant.inactive (v : Variant) : Swirl.Expr :=
  .mul (.sub (.lit 1) (.cur v.selector)) (.cur v.mult)

def Variant.matches (v : Variant) (bus : Nat) (a : Air) : Bool :=
  a.id == v.air && a.interactions.contains (v.provider bus) &&
  a.zeros.contains v.inactive && v.reqs.all Requirement.current &&
  v.reqs.all (Requirement.matches a) && v.sends.all a.interactions.contains

def checkVariants (key : OracleCircuit) (bus : Nat) (variants : List Variant) : Bool :=
  (key.circuit.airs.all fun a => a.interactions.all fun i => i.bus != bus ||
    (if i.weight == 1 then Range.requestCountBit a.zeros i.count
     else variants.any fun v => a.id == v.air && i == v.provider bus)) &&
  variants.all fun v => (key.circuit.airs[v.air]?).any (v.matches bus)

/-- The provider row found for a unit request: its selector is one, and
its requirements hold under their own gates. -/
structure Selected (params : Array F) (events : List Event) (v : Variant) (message : List F)
    (r : Frame) : Prop where
  on : cell r.cur v.selector = 1
  zero : ∀ poly, .zero poly ∈ v.reqs → total #[] r poly = 0
  split : ∀ gate value lo hi, .split gate value lo hi ∈ v.reqs →
    total #[] r gate = 1 → (total #[] r value).val < 2 ^ 28
  request : ∀ bus cols gate, .request bus cols gate ∈ v.reqs →
    total #[] r gate = 1 → ((bus, cols.map (cell r.cur)), (1 : F)) ∈ events
  sends : ∀ it ∈ v.sends, emit params r it ∈ events
  message : message = v.message.map (total params r)

theorem Selected.equalAt {params : Array F} {events : List Event} {v : Variant}
    {message : List F} {r : Frame} (h : Selected params events v message r) {gate col : Nat}
    {rhs : Swirl.Expr} (mem : equalWhen gate col rhs ∈ v.reqs) (active : cell r.cur gate = 1) :
    cell r.cur col = total #[] r rhs := by
  by_cases z : rhs = .lit 0
  · subst rhs
    have zero := h.zero (.mul (.cur gate) (.cur col)) (by simpa [equalWhen] using mem)
    simpa only [total, active, Fin.one_mul] using zero
  · have zero := h.zero (.mul (.cur gate) (.sub (.cur col) rhs))
      (by simpa [equalWhen, z] using mem)
    simp only [total, active] at zero
    grind

theorem select {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
    {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
    {bus : Nat} {variants : List Variant} {message : List F}
    (batch : Batch key params pvs heights traces events)
    (localBus : bus ≠ 2) (inv : checkVariants key bus variants = true)
    (sent : ((bus, message), (1 : F)) ∈ events) :
    ∃ v ∈ variants, ∃ r, Selected params events v message r := by
  have layout := (Generated.decodeCheckedKernel_iff.mp batch.decoded).1
  have cover := (Generated.decodeCircuitChecked_iff.mp layout).2
  obtain ⟨_, balanced, boundaryBus⟩ := batch.balance
  obtain ⟨count, hm, notZero, notOne⟩ :=
    Stores.match_local balanced (Generated.event_bound layout batch.evaluation)
      boundaryBus localBus sent
  obtain ⟨index, a, trace, pv, j, out, it, airAt, traceAt, pvAt, hj, accepted, registered, eq⟩ :=
    Stores.event_origin batch.evaluation hm
  obtain ⟨all, complete⟩ := Bool.and_eq_true_iff.mp inv
  have guardIt := List.all_eq_true.mp (List.all_eq_true.mp all a (List.mem_of_getElem? airAt))
    it registered
  have actual : it.bus = bus := congrArg (fun e : Event => e.1.1) eq
  simp only [actual, bne_self_eq_false, Bool.false_or] at guardIt
  split at guardIt
  · have bit := Range.requestCountBit_sound guardIt (row_total accepted).1
    rw [show total params (frameAt trace pv j) it.count = count from congrArg Prod.snd eq] at bit
    exact (bit.elim notZero notOne).elim
  obtain ⟨v, mem, isVariant⟩ := List.any_eq_true.mp guardIt
  simp only [Bool.and_eq_true, beq_iff_eq] at isVariant
  obtain ⟨idAt, rfl⟩ := isVariant
  have indexEq := (HeightLimit.covers_at cover airAt).1.symm.trans idAt
  subst index
  obtain ⟨out', accepted', included⟩ :=
    Range.evaluated_row batch.evaluation airAt traceAt pvAt hj
  have same := Option.some.inj (accepted'.symm.trans accepted)
  subst out'
  have checked := List.all_eq_true.mp complete v mem
  simp only [airAt, Option.any_some, Variant.matches, Bool.and_eq_true,
    List.contains_iff_mem] at checked
  obtain ⟨⟨⟨⟨⟨_, _⟩, off⟩, currentRows⟩, sites⟩, listed⟩ := checked
  have nonzero : cell (frameAt trace pv j).cur v.mult ≠ 0 := by
    intro z
    apply notZero
    have negated : -cell (frameAt trace pv j).cur v.mult = count := congrArg Prod.snd eq
    rw [z] at negated
    exact negated.symm
  have on : cell (frameAt trace pv j).cur v.selector = 1 := by
    have zero := (row_total accepted).1 _ off
    simp only [Variant.inactive, total] at zero
    have factor := ((babyBear_mul_eq_zero _ _).mp zero).resolve_right nonzero
    grind
  have current {req : Requirement} (h : req ∈ v.reqs) :=
    List.all_eq_true.mp currentRows req h
  refine ⟨v, mem, frameAt trace pv j, ⟨on, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro poly isListed
    rw [currentOnly_total (current isListed) #[] params _ _ rfl]
    exact (row_total accepted).1 _ (of_decide_eq_true (List.all_eq_true.mp sites _ isListed))
  · intro gate value lo hi isListed active
    have cur := current isListed
    simp only [Requirement.current, Bool.and_eq_true] at cur
    rw [currentOnly_total cur.2 #[] params _ _ rfl]
    rw [currentOnly_total cur.1 #[] params _ _ rfl] at active
    exact (Range.split_of_row batch.bounds accepted included
      (List.all_eq_true.mp sites _ isListed) active).2
  · intro target cols gate isListed active
    obtain ⟨request, isRegistered, hit⟩ :=
      List.any_eq_true.mp (List.all_eq_true.mp sites _ isListed)
    simp only [Bool.and_eq_true, beq_iff_eq] at hit
    rw [currentOnly_total (current isListed) #[] params _ _ rfl] at active
    have emitted := included _ (L.row_emit accepted isRegistered)
    simpa only [emit, hit.1.1, hit.1.2, hit.2, active, List.map_map, Function.comp_def, total]
      using emitted
  · intro request isListed
    exact included _ (L.row_emit accepted
      (List.contains_iff_mem.mp (List.all_eq_true.mp listed request isListed)))
  · exact (congrArg (fun e : Event => e.1.2) eq).symm

end VLean.K.Judgment.Projection
