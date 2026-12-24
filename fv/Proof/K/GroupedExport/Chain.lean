import Proof.K.GroupedExport.Opening
import Proof.K.Slot.RecChain
import Proof.K.Arrays.Rows

/-! A recursor's interface continues after its type with one digest per
rule. The grouped AIRs pass the running state along a bus. Each message
is provided either by the row that computed the head, or by a row that
requested the previous message and absorbed one rule. A field of the
message is smaller in the request, so the walk back to the head ends. -/

set_option autoImplicit false
namespace VLean.K.GroupedExport
open Swirl J0 Expressions ExportCore

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

/-- A provider of a chain bus, the selector of its row, and the check of
the other registers that this selector enables. -/
structure Site where
  air : Nat
  gate : Nat
  provider : Interaction
  check : Air → Bool

/-- A nonzero provider count needs the selector. The count is the negated
selector, or the negation of a multiplicity that other rows set to zero. -/
def liveWhen (a : Air) (gate : Nat) : Swirl.Expr → Bool
  | .neg (.cur m) => (m == gate && Compression.countBit a.zeros (c gate)) ||
      a.zeros.contains (.mul (.sub (k 1) (c gate)) (c m))
  | _ => false

/-- Every interaction on the bus is a request with a bit count, or the
provider of a listed site. -/
def checkBus (bus : Nat) (sites : List Site) (key : OracleCircuit) : Bool :=
  key.circuit.airs.all fun a => a.interactions.all fun it => it.bus != bus ||
    Range.requestCountBit a.zeros it.count ||
    sites.any fun s => a.id == s.air && it == s.provider && liveWhen a s.gate it.count && s.check a

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event} {log : Log}
  {a : Air} {r : Frame} {out : List Event}

theorem liveWhen_sound {gate : Nat} {count : Swirl.Expr} (checked : liveWhen a gate count = true)
    (accepted : row a params r = some out) (nonzero : total params r count ≠ 0) :
    cell r.cur gate = 1 := by
  unfold liveWhen at checked
  split at checked
  · rename_i m
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at checked
    have nz : cell r.cur m ≠ 0 := by
      intro h
      apply nonzero
      change -cell r.cur m = 0
      rw [h]
      rfl
    rcases checked with ⟨rfl, bit⟩ | zero
    · rcases Compression.countBit_sound bit (row_total accepted).1 with off | on
      · exact (nz off).elim
      · exact on
    · have z := (row_total accepted).1 _ zero
      simp only [total] at z
      have off := ((babyBear_mul_eq_zero _ _).mp z).resolve_right nz
      grind
  · contradiction

/-- An enabled row of the site's AIR in this evaluation. -/
structure Answer (key : OracleCircuit) (params : Array F) (events : List Event) (s : Site)
    (a : Air) (r : Frame) (out : List Event) : Prop where
  member : a ∈ key.circuit.airs
  airId : a.id = s.air
  accepted : row a params r = some out
  included : ∀ e ∈ out, e ∈ events
  live : cell r.cur s.gate = 1
  checked : s.check a = true

/-- A unit request on a chain bus is answered by a listed site, on a row
whose provider message is the requested one. -/
theorem site_of_request {bus : Nat} {sites : List Site} {message : List F}
    (batch : Batch key params pvs heights traces events)
    (guard : checkBus bus sites key = true) (internal : bus ≠ 2)
    (sent : ((bus, message), (1 : F)) ∈ events) :
    ∃ s ∈ sites, ∃ a r out, Answer key params events s a r out ∧
      s.provider.message.map (total params r) = message := by
  obtain ⟨_, balanced, boundaryBus⟩ := batch.balance
  have bound := Generated.event_bound (Generated.decodeCheckedKernel_iff.mp batch.decoded).1
    batch.evaluation
  obtain ⟨m, hm, nz, no⟩ := Stores.match_local balanced bound boundaryBus internal sent
  obtain ⟨_, a, trace, pv, j, out, it, airAt, traceAt, pvAt, hj, accepted, reg, eq⟩ :=
    Stores.event_origin batch.evaluation hm
  obtain ⟨out', accepted', included⟩ := Range.evaluated_row batch.evaluation airAt traceAt pvAt hj
  cases Option.some.inj (accepted'.symm.trans accepted)
  have member := List.mem_of_getElem? airAt
  have inv := List.all_eq_true.mp (List.all_eq_true.mp guard _ member) it reg
  have busEq : it.bus = bus := congrArg (fun e : Event => e.1.1) eq
  have mass : total params (frameAt trace pv j) it.count = m := congrArg Prod.snd eq
  simp only [busEq, bne_self_eq_false, Bool.false_or, Bool.or_eq_true] at inv
  rcases inv with bit | site
  · have active := Range.requestCountBit_sound bit (row_total accepted).1
    rw [mass] at active
    exact (active.elim nz no).elim
  obtain ⟨s, listed, fits⟩ := List.any_eq_true.mp site
  simp only [Bool.and_eq_true, beq_iff_eq] at fits
  obtain ⟨⟨⟨airId, rfl⟩, live⟩, checked⟩ := fits
  exact ⟨s, listed, a, _, out, ⟨member, airId, accepted, included,
    liveWhen_sound live accepted (mass ▸ nz), checked⟩, congrArg (fun e : Event => e.1.2) eq⟩

/-- The first message of a chain: the provider message of a head row. -/
def Origin (key : OracleCircuit) (params : Array F) (events : List Event) (s : Site)
    (message : List F) : Prop :=
  ∃ a r out, Answer key params events s a r out ∧
    s.provider.message.map (total params r) = message

/-- Walk a chain back to its first message. Every other message follows
a requested one of smaller rank by one logged compression. -/
theorem chain_of_local {bus : Nat} (rank : List F → Nat) (fixed : List F → List F)
    (state : List F → Digest) (First : List F → Prop)
    (step : ∀ message, ((bus, message), (1 : F)) ∈ events → First message ∨
      ∃ prior rule, ((bus, prior), (1 : F)) ∈ events ∧ rank prior < rank message ∧
        fixed prior = fixed message ∧ (⟨state prior, rule, state message⟩ : Call) ∈ log)
    {message : List F} (sent : ((bus, message), (1 : F)) ∈ events) :
    ∃ origin rules, First origin ∧ fixed origin = fixed message ∧
      Absorb log (state origin) rules (state message) := by
  generalize size : rank message = n
  induction n using Nat.strong_induction_on generalizing message with
  | ind n ih =>
    rcases step message sent with first | ⟨prior, rule, earlier, smaller, same, call⟩
    · exact ⟨message, [], first, rfl, .done⟩
    · obtain ⟨origin, rules, first, unchanged, chain⟩ := ih _ (size ▸ smaller) earlier rfl
      exact ⟨origin, rules ++ [rule], first, unchanged.trans same,
        Literals.absorb_snoc chain call⟩

/-- A step row requests the previous message and compresses its state
with the digest of one rule. -/
def stepRegisters (a : Air) (request : Interaction) (gate left rule out : Nat) : Bool :=
  request.count == c gate && a.interactions.contains request &&
    a.interactions.contains (compressStep gate left rule out)

theorem step_of_row {request : Interaction} {gate left rule out' : Nat}
    (checked : stepRegisters a request gate left rule out' = true)
    (accepted : row a params r = some out) (included : ∀ e ∈ out, e ∈ events)
    (live : cell r.cur gate = 1) (compress : UnitCompressLogged log events) :
    ((request.bus, request.message.map (total params r)), (1 : F)) ∈ events ∧
    (⟨rowDigest r left, rowDigest r rule, rowDigest r out'⟩ : Call) ∈ log := by
  simp only [stepRegisters, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at checked
  obtain ⟨⟨count, asked⟩, call⟩ := checked
  refine ⟨?_, logged_compressStep compress live (included _ (L.row_emit accepted call))⟩
  have sent := included _ (L.row_emit accepted asked)
  simpa only [emit, count, total, live] using sent

/-- The provider row of a recursor requests the state after its last
rule. This state is the INFO digest of the export. -/
def closes (a : Air) (route : Route) (request : Interaction) (stateAt : Nat) : Bool :=
  a.interactions.contains request && request.count == c route.gateCol &&
  match route.computation with
  | .chain _ _ (.row info) _ _ => request.message.drop stateAt == (Limbs.row info).exprs
  | .chain _ _ (.params _) _ _ => false
  | .quotient _ => false

theorem closing_of_row {route : Route} {request : Interaction} {stateAt : Nat}
    (checked : closes a route request stateAt = true)
    (accepted : row a params r = some out) (included : ∀ e ∈ out, e ∈ events)
    (live : cell r.cur route.gateCol = 1) :
    ((request.bus, request.message.map (total params r)), (1 : F)) ∈ events ∧
    (request.message.map (total params r)).drop stateAt = (route.entry params r).info := by
  unfold closes at checked
  simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at checked
  obtain ⟨⟨asked, count⟩, info⟩ := checked
  constructor
  · have sent := included _ (L.row_emit accepted asked)
    simpa only [emit, count, total, live] using sent
  · unfold Route.entry
    split at info
    · rename_i reg address limbs axiomSet state computation
      simp only [computation]
      rw [← List.map_drop, beq_iff_eq.mp info]
      rfl
    · contradiction
    · contradiction

/-- The array at `id` is the array at `prior` with one more entry. -/
def snocRequest (gate id first : Nat) : Interaction :=
  ⟨5, [c id, c first, c (first + 1), c (first + 2), c (first + 3), c (first + 4), c (first + 5)],
    c gate, 1⟩

def checkSnoc (a : Air) (gate id first prior : Nat) : Bool :=
  a.interactions.contains (snocRequest gate id first) &&
  a.zeros.contains (.mul (c gate) (.sub (c first) (k 1))) &&
  a.zeros.contains (.mul (c gate) (.sub (c (first + 1)) (c prior)))

/-- Array indices grow with each appended entry. -/
theorem snoc_lt {gate id first prior : Nat} (batch : Batch key params pvs heights traces events)
    (arrays : Arrays.checkInventory key = true)
    (checked : checkSnoc a gate id first prior = true)
    (accepted : row a params r = some out) (included : ∀ e ∈ out, e ∈ events)
    (live : cell r.cur gate = 1) : (cell r.cur prior).val < (cell r.cur id).val := by
  simp only [checkSnoc, Bool.and_eq_true, List.contains_iff_mem] at checked
  obtain ⟨⟨asked, tag⟩, link⟩ := checked
  have one := L.row_zero accepted tag
  have same := L.row_zero accepted link
  simp only [total, live, Fin.one_mul] at one same
  have sent := included _ (L.row_emit accepted asked)
  simp only [emit, snocRequest, List.map_cons, List.map_nil, total, live] at sent
  have view := Arrays.view (b := .expr) batch arrays sent
  rcases view.cases with ⟨off, _⟩ | ⟨_, lt, _⟩
  · have : cell r.cur first = 1 := by grind
    rw [this] at off
    exact absurd off (by decide)
  · have : cell r.cur (first + 1) = cell r.cur prior := by grind
    rwa [this] at lt

end VLean.K.GroupedExport
