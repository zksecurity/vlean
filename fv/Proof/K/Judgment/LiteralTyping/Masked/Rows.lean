import Proof.K.Judgment.Eligible
import Proof.K.Slot.Type

/-! `Rule::implicit_pin` in the literal typing AIRs 134, 135, 144 and 145.
Every pinned declaration reads the axiom set of its own slot record and
equates its digest with the signed setup digest at parameter 352. The base
layout in `LiteralTyping.Rows` does not list these reads. They pay for the
address of the pin when the eligible slots are restricted. -/

set_option autoImplicit false
namespace VLean.K.Judgment.LiteralTyping
open Swirl Core Core.Families Expressions JudgmentRouting
local notation "c" => Swirl.Expr.cur

/-- The AXSET request of a member. Its set is the axiom field of the slot
record. The length, open flag and digest precede the rank of the premise. -/
def Member.axiomRead (m : Member) : Interaction :=
  AxiomSets.setRead (m.slot + 6) (m.rank - 10) (m.rank - 9) (m.rank - 8)

/-- The digest in the AXSET request is the digest of the empty set. -/
def Member.emptySet (m : Member) : List Swirl.Expr :=
  AxiomSets.equalWords (c 0) (m.rank - 8) fun i => .param (352 + 2 * i)

def Member.checksEmpty (m : Member) (a : Air) : Bool :=
  a.interactions.contains m.axiomRead && m.emptySet.all a.zeros.contains

def Shape.checksEmpty (s : Shape) (key : OracleCircuit) (air : Nat) : Bool :=
  (key.circuit.airs[air]?).any fun a => s.members.all (·.checksEmpty a)

/-- All members of the four literal typing rows have the empty axiom set. -/
def checkEmptySets (key : OracleCircuit) : Bool :=
  stringShape.checksEmpty key 134 && natShape.checksEmpty key 135 &&
  stringShape.checksEmpty key 144 && natShape.checksEmpty key 145

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events out : List Event}
  {d : Decoders} {allow : Nat → Bool} {r : Frame} {l : Rule.Layout} {m : Member} {a : Air}

theorem Member.empty_of_row (checked : m.checksEmpty a = true)
    (accepted : row a params r = some out) (included : ∀ e ∈ out, e ∈ events)
    (live : cell r.cur 0 = 1) :
    AxiomSets.Reads events (cell r.cur (m.slot + 6)) (cell r.cur (m.rank - 10))
      (cell r.cur (m.rank - 9)) (ExportCore.paramDigest params 352) := by
  simp only [Member.checksEmpty, Bool.and_eq_true, List.contains_iff_mem, List.all_eq_true]
    at checked
  have sent := included _ (L.row_emit accepted checked.1)
  have digest : ExportCore.rowDigest r (m.rank - 8) = ExportCore.paramDigest params 352 :=
    AxiomSets.equalWords_sound (params := params) (gate := c 0) live fun poly mem =>
      L.row_zero accepted (checked.2 poly mem)
  rw [← digest]
  simpa only [AxiomSets.Reads, emit, Member.axiomRead, AxiomSets.setRead, List.map_cons, total,
    AxiomSets.words_eval, live] using sent

/-- The slot record, address, type premise and empty set of a member on one
row satisfy the premises of `Eligible.paid` below the rank of the row. The
type provider of the matching request supplies the arity and type of the
record, which the row itself does not compare. -/
theorem Member.Active.enabled (h : m.Active l params events r)
    (batch : Batch key params pvs heights traces events)
    (ranks : Constants.checkDeclarationRanks key = true) (types : Slot.checkTypes key = true)
    (empty : AxiomSets.Reads events (cell r.cur (m.slot + 6)) (cell r.cur (m.rank - 10))
      (cell r.cur (m.rank - 9)) (ExportCore.paramDigest params 352))
    (eligible : Eligible params events d allow (cell r.cur l.rank).val) :
    Enabled params events d allow m.pin := by
  obtain ⟨sent, lt, provider⟩ := h.premise batch ranks
  obtain ⟨_, _, _, ax, _, _, record, _⟩ := Slot.type_of_provider batch types provider
  obtain ⟨_, balance, boundary⟩ := batch.balance
  have same := Stores.lookup_agree batch.decoded batch.stores batch.evaluation balance boundary
    (by decide) h.record record
  have own : cell r.cur (m.slot + 6) = ax := by
    simp only [L.cols, List.range'_succ, List.map_cons, List.cons.injEq] at same
    exact same.2.2.2.2.2.1
  rw [own] at empty
  intro _
  exact eligible.paid record h.address sent lt empty

/-- Every member of a provider row of this shape enables its own pin. -/
theorem Shape.enabled {s : Shape} {route : Route} {trace : Trace} {pv : Array F} {j : Nat}
    {bus air : Nat} {message : List F} (empty : s.checksEmpty key air = true)
    (ranks : Constants.checkDeclarationRanks key = true) (types : Slot.checkTypes key = true)
    (batch : Batch key params pvs heights traces events)
    (provider : ProviderRow key route a params pvs traces trace pv j out events bus message)
    (selected : route.air = air)
    (active : Rule.Active (s.layout air) params events (frameAt trace pv j))
    (eligible : Eligible params events d allow (cell (frameAt trace pv j).cur s.rank).val)
    (member : m ∈ s.members) : Enabled params events d allow m.pin := by
  have airAt := provider.airAt
  rw [selected] at airAt
  simp only [Shape.checksEmpty, airAt, Option.any_some, List.all_eq_true] at empty
  intro _
  exact (Shape.member active member).enabled batch ranks types
    (Member.empty_of_row (empty m member) provider.accepted provider.included
      active.checked.live) eligible

end VLean.K.Judgment.LiteralTyping
