import Proof.K.Structural

/-! Providers of the unranked level buses of K. A provider is either a
standalone rule AIR, whose live flag is column 0, or one member of a selector
group, whose live flag is its selector column
(`crates/vlean-circuit/src/air/group.rs`). Its message may hold literals and
sums, unlike the column-only providers of `Structural`. Every register on the
bus must be a checked request bit or one of the listed providers, and every
listed constraint, request and range split must be present in the provider's AIR. -/

set_option autoImplicit false
namespace VLean.K.LevelMax
open Swirl Stores Expressions

/-- A value reconstructed from a 16-bit and a 12-bit limb under one gate. -/
structure Split where
  gate : Swirl.Expr
  value : Swirl.Expr
  lo : Nat
  hi : Nat

/-- One rule row: its AIR, live flag, multiplicity column and provider
message, with the constraints, unit requests and range splits used by the proof. -/
structure Member where
  air : Nat
  grouped : Bool
  selector : Nat
  mult : Nat
  message : List Swirl.Expr
  zeros : List Swirl.Expr
  requests : List Interaction
  splits : List Split

/-- `Spec::provide` emits `(1 - valid) * mult`, which the exporter prints with
a product by minus one. `Group` emits `(1 - selector) * mult`. -/
def Member.guard (m : Member) : Swirl.Expr :=
  .mul (if m.grouped then .sub (.lit 1) (.cur m.selector)
    else .add (.lit 1) (.mul (.cur m.selector) (.lit (-1)))) (.cur m.mult)

def Member.provider (m : Member) (bus : Nat) : Interaction :=
  ⟨bus, m.message, .neg (.cur m.mult), 0⟩

def Member.matches (m : Member) (bus : Nat) (a : Air) : Bool :=
  a.id == m.air && a.interactions.contains (m.provider bus) && a.zeros.contains m.guard &&
  m.zeros.all a.zeros.contains && m.requests.all a.interactions.contains &&
  m.splits.all fun s => Range.splitMatches a s.gate s.value (.cur s.lo) (.cur s.hi)

/-- Every weight-one register on the bus has a bit count, every other register
on the bus is the provider of a listed member in that member's AIR, and every
listed member is present with all its sites. -/
def checkBus (key : OracleCircuit) (bus : Nat) (members : List Member) : Bool :=
  (key.circuit.airs.all fun a => a.interactions.all fun i => i.bus != bus ||
    (if i.weight == 1 then Range.requestCountBit a.zeros i.count
     else members.any fun m => a.id == m.air && i == m.provider bus)) &&
  members.all fun m => (key.circuit.airs[m.air]?).any (m.matches bus)

/-- The facts of one evaluated row on which the member is live. -/
structure Live (events : List Event) (m : Member) (params : Array F) (r : Frame) : Prop where
  selected : cell r.cur m.selector = 1
  zero : ∀ poly ∈ m.zeros, total params r poly = 0
  send : ∀ it ∈ m.requests, emit params r it ∈ events
  split : ∀ s ∈ m.splits, total params r s.gate = 1 → (total params r s.value).val < 2 ^ 28

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}

/-- A unit request on a checked bus is answered by a live row of a listed
member, whose provider message is the requested one. -/
theorem receive {bus : Nat} {members : List Member} {message : List F}
    (batch : Batch key params pvs heights traces events)
    (localBus : bus ≠ 2) (inv : checkBus key bus members = true)
    (sent : ((bus, message), (1 : F)) ∈ events) :
    ∃ m ∈ members, ∃ r, Live events m params r ∧ message = m.message.map (total params r) := by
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
  obtain ⟨m, mem, isMember⟩ := List.any_eq_true.mp guardIt
  simp only [Bool.and_eq_true, beq_iff_eq] at isMember
  obtain ⟨idAt, rfl⟩ := isMember
  have indexEq := (HeightLimit.covers_at cover airAt).1.symm.trans idAt
  subst index
  obtain ⟨out', accepted', included⟩ :=
    Range.evaluated_row batch.evaluation airAt traceAt pvAt hj
  have same := Option.some.inj (accepted'.symm.trans accepted)
  subst out'
  have checked := List.all_eq_true.mp complete m mem
  simp only [airAt, Option.any_some, Member.matches, Bool.and_eq_true,
    List.contains_iff_mem] at checked
  obtain ⟨⟨⟨⟨⟨_, _⟩, guarded⟩, zeros⟩, requests⟩, splits⟩ := checked
  have nonzero : cell (frameAt trace pv j).cur m.mult ≠ 0 := by
    intro z
    apply notZero
    have value : -cell (frameAt trace pv j).cur m.mult = count := congrArg Prod.snd eq
    rw [z] at value
    exact value.symm
  have off := (row_total accepted).1 _ guarded
  have selected : cell (frameAt trace pv j).cur m.selector = 1 := by
    unfold Member.guard at off
    cases grouped : m.grouped <;>
      simp only [grouped, Bool.false_eq_true, ite_true, ite_false, total] at off <;>
      have zero := ((babyBear_mul_eq_zero _ _).mp off).resolve_right nonzero <;> grind
  refine ⟨m, mem, frameAt trace pv j, ⟨selected, ?_, ?_, ?_⟩, ?_⟩
  · intro poly listed
    exact (row_total accepted).1 _ (List.contains_iff_mem.mp (List.all_eq_true.mp zeros poly listed))
  · intro request listed
    exact included _ (L.row_emit accepted
      (List.contains_iff_mem.mp (List.all_eq_true.mp requests request listed)))
  · intro s listed active
    exact (Range.split_of_row batch.bounds accepted included
      (List.all_eq_true.mp splits s listed) active).2
  · exact (congrArg (fun e : Event => e.1.2) eq).symm

variable {m : Member} {r : Frame}

/-- An active unit request of a live member is an event of the batch. -/
theorem Live.request (h : Live events m params r) {bus : Nat} {message : List Swirl.Expr}
    {count : Swirl.Expr} (listed : (⟨bus, message, count, 1⟩ : Interaction) ∈ m.requests)
    (active : total params r count = 1) :
    ((bus, message.map (total params r)), (1 : F)) ∈ events := by
  have sent := h.send _ listed
  simpa only [emit, active] using sent

/-- A constraint gated by the live flag alone. -/
theorem Live.gated (h : Live events m params r) {poly : Swirl.Expr}
    (listed : Swirl.Expr.mul (.cur m.selector) poly ∈ m.zeros) : total params r poly = 0 := by
  have zero := h.zero _ listed
  simpa only [total, h.selected, Fin.one_mul] using zero

/-- A constraint gated by the live flag and one further gate column. -/
theorem Live.gatedBy (h : Live events m params r) {gate : Nat} {poly : Swirl.Expr}
    (listed : Swirl.Expr.mul (.mul (.cur m.selector) (.cur gate)) poly ∈ m.zeros)
    (active : cell r.cur gate = 1) : total params r poly = 0 := by
  have zero := h.zero _ listed
  simpa only [total, h.selected, active, Fin.one_mul] using zero

theorem Live.bound (h : Live events m params r) {value : Swirl.Expr} {lo hi : Nat}
    (listed : (⟨.cur m.selector, value, lo, hi⟩ : Split) ∈ m.splits) :
    (total params r value).val < 2 ^ 28 :=
  h.split _ listed h.selected

end VLean.K.LevelMax
