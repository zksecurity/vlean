import Proof.K.AxiomSets.Expression.Layout

/-! One evaluated expression row. A bound on the opening of the row's own
AXSET passes to the set copied by a free variable, a constant or a projection,
and to the three inputs of a union request. The constant and the projection
also expose the unit Slot record they read. -/

set_option autoImplicit false
namespace VLean.K.AxiomSets.Expression

open Swirl Stores Expressions ExportCore

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

/-- The unit Slot record of an identifier, with its kind and AXSET fields. -/
def SlotRecord (events : List Event) (id kind ax : F) : Prop :=
  ∃ universes ty value hasValue rank tail,
    ((7, id :: kind :: universes :: ty :: value :: hasValue :: ax :: rank :: tail), (1 : F)) ∈ events

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {log : J0.Log} {bound : List J0.Digest}

theorem below_mono {id : F} {small : List J0.Digest}
    (below : Union.OpensBelow events log id small) (sub : small ⊆ bound) :
    Union.OpensBelow events log id bound := by
  obtain ⟨len, flag, digest, addresses, read, opening, sorted, inside⟩ := below
  exact ⟨len, flag, digest, addresses, read, opening, sorted, fun _ h => sub (inside h)⟩

/-- The child record at `start` occupies columns 9–16 of the row that
answers its lookup. Offset 7 is the AXSET field. -/
theorem record_cell {a : Array F} {start : Nat} {arity : Fin 4} {trace : Trace}
    {j offset : Nat} {id : F}
    (found : ReadAt traces (.expr arity) trace j id (L.cols a start 8)) (lt : offset < 8) :
    cell a (start + offset) = cell (frameAt trace #[] j).cur (9 + offset) := by
  have indexed := fields_cell found lt
  simpa [L.cols, List.getElem?_map, List.getElem?_range' lt, Store.payload] using indexed

/-- An AXSET equation carries a bound on the row's own set to the copied set.
Both store records are joined to the supplied opening by their identifiers. -/
theorem Row.copied {arity : Fin 4} {r : Frame} {e : Equation}
    (row : Row events arity r) (batch : Batch key params pvs heights traces events)
    (inventory : AxiomSets.checkInventory key = true) (order : checkStoreOrder key = true)
    (zeros : ∀ poly ∈ e.zeros, poly ∈ (sites arity).zeros)
    (requests : ∀ it ∈ e.requests, it ∈ (sites arity).requests)
    (active : total #[] r e.gate = 1)
    (below : Union.OpensBelow events log (cell r.cur 16) bound) :
    Union.OpensBelow events log (total #[] r e.set) bound := by
  have own : Reads events (cell r.cur 16) (cell r.cur e.own) (cell r.cur (e.own + 1))
      (rowDigest r (e.own + 2)) := by
    have sent := row.send _ (requests _ List.mem_cons_self)
    simpa only [Reads, emit, setRecord, List.map_cons, total, words_eval, active] using sent
  have other : Reads events (total #[] r e.set) (cell r.cur e.other) (cell r.cur (e.other + 1))
      (rowDigest r (e.other + 2)) := by
    have sent := row.send _ (requests _ (List.mem_cons_of_mem _ List.mem_cons_self))
    simpa only [Reads, emit, setRecord, List.map_cons, total, words_eval, active] using sent
  have same : rowDigest r (e.own + 2) = rowDigest r (e.other + 2) :=
    equalWords_sound (params := #[]) (rhs := fun i => c (e.other + 2 + i)) active
      (fun poly mem => row.zero poly (zeros poly mem))
  obtain ⟨len, flag, digest, addresses, read, opening, sorted, inside⟩ := below
  have eq := (reads_agree batch inventory order read own).2.2
  exact ⟨_, _, _, addresses, other, (eq.trans same) ▸ opening, sorted, inside⟩

/-- A union request carries a bound on its output to each of its inputs. -/
theorem below_of_union {out a b d : F}
    (batch : Batch key params pvs heights traces events)
    (inventory : AxiomSets.checkInventory key = true) (order : checkStoreOrder key = true)
    (prefixOrder : Union.checkPrefixOrder key = true)
    (requests : Union.checkRequests key = true)
    (setup : AxiomSets.SetupLogged params log) (signed : Union.EmptySigned params)
    (compress : UnitCompressLogged log events) (good : ¬J0.Bad log)
    (sent : Union.AxiomUnion events out a b d)
    (below : Union.OpensBelow events log out bound) :
    Union.OpensBelow events log a bound ∧ Union.OpensBelow events log b bound ∧
      Union.OpensBelow events log d bound := by
  obtain ⟨len, flag, digest, addresses, read, opening, sorted, inside⟩ := below
  obtain ⟨ha, hb, hd⟩ := Union.union_of_request batch inventory order prefixOrder requests
    setup signed compress good sent read opening sorted
  exact ⟨below_mono ha inside, below_mono hb inside, below_mono hd inside⟩

/-- The slot named by column 10, read into the 23 columns from `base`. -/
theorem Row.slot {arity : Fin 4} {r : Frame} {gate : Swirl.Expr} {base : Nat}
    (row : Row events arity r) (listed : slotRecord gate base ∈ (sites arity).requests)
    (active : total #[] r gate = 1) :
    SlotRecord events (cell r.cur 10) (cell r.cur base) (cell r.cur (base + 5)) := by
  have sent := row.send _ listed
  simp only [emit, slotRecord, active] at sent
  exact ⟨cell r.cur (base + 1), cell r.cur (base + 2), cell r.cur (base + 3),
    cell r.cur (base + 4), cell r.cur (base + 6), L.cols r.cur (base + 7) 16, sent⟩

variable {r : Frame}

/-- FVAR: the type record's set opens inside the bound. -/
theorem Row.fvar (row : Row events 2 r) (batch : Batch key params pvs heights traces events)
    (inventory : AxiomSets.checkInventory key = true) (order : checkStoreOrder key = true)
    (on : cell r.cur 25 = 1) (below : Union.OpensBelow events log (cell r.cur 16) bound) :
    Union.OpensBelow events log (cell r.cur 37) bound :=
  row.copied (e := fvarSet) batch inventory order (by decide) (by decide) on below

/-- CONST: the slot record read by the row, and its AXSET field inside the bound. -/
theorem Row.const (row : Row events 2 r) (batch : Batch key params pvs heights traces events)
    (inventory : AxiomSets.checkInventory key = true) (order : checkStoreOrder key = true)
    (on : cell r.cur 62 = 1) (below : Union.OpensBelow events log (cell r.cur 16) bound) :
    SlotRecord events (cell r.cur 10) (cell r.cur 63) (cell r.cur 68) ∧
      Union.OpensBelow events log (cell r.cur 68) bound :=
  ⟨row.slot (gate := c 62) (base := 63) (by decide) on,
    row.copied (e := constSet) batch inventory order (by decide) (by decide) on below⟩

/-- APP, LAM and PI: both child records' sets open inside the bound. -/
theorem Row.binary (row : Row events 2 r) (batch : Batch key params pvs heights traces events)
    (inventory : AxiomSets.checkInventory key = true) (order : checkStoreOrder key = true)
    (prefixOrder : Union.checkPrefixOrder key = true)
    (requests : Union.checkRequests key = true)
    (setup : AxiomSets.SetupLogged params log) (signed : Union.EmptySigned params)
    (compress : UnitCompressLogged log events) (good : ¬J0.Bad log)
    (on : total #[] r binaryGate = 1)
    (below : Union.OpensBelow events log (cell r.cur 16) bound) :
    Union.OpensBelow events log (cell r.cur 131) bound ∧
      Union.OpensBelow events log (cell r.cur 139) bound := by
  have sent : Union.AxiomUnion events (cell r.cur 16) (cell r.cur 131) (cell r.cur 139) 0 := by
    have request := row.send (union binaryGate (c 131) (c 139) (k 0)) (by decide)
    simpa only [Union.AxiomUnion, emit, union, List.map_cons, List.map_nil, total, on] using request
  obtain ⟨left, right, _⟩ := below_of_union batch inventory order prefixOrder requests setup
    signed compress good sent below
  exact ⟨left, right⟩

/-- LET: the type, value and body records' sets open inside the bound. -/
theorem Row.letE (row : Row events 3 r) (batch : Batch key params pvs heights traces events)
    (inventory : AxiomSets.checkInventory key = true) (order : checkStoreOrder key = true)
    (prefixOrder : Union.checkPrefixOrder key = true)
    (requests : Union.checkRequests key = true)
    (setup : AxiomSets.SetupLogged params log) (signed : Union.EmptySigned params)
    (compress : UnitCompressLogged log events) (good : ¬J0.Bad log)
    (on : cell r.cur 25 = 1) (below : Union.OpensBelow events log (cell r.cur 16) bound) :
    Union.OpensBelow events log (cell r.cur 37) bound ∧
      Union.OpensBelow events log (cell r.cur 45) bound ∧
      Union.OpensBelow events log (cell r.cur 55) bound := by
  have sent : Union.AxiomUnion events (cell r.cur 16) (cell r.cur 37) (cell r.cur 45)
      (cell r.cur 55) := by
    have request := row.send (union (c 25) (c 37) (c 45) (c 55)) (by decide)
    simpa only [Union.AxiomUnion, emit, union, List.map_cons, List.map_nil, total, on] using request
  exact below_of_union batch inventory order prefixOrder requests setup signed compress good
    sent below

/-- PROJ: the owner's slot record has the inductive kind, and the target
record's set opens inside the bound. The owner's AXSET field, column 90, is
in no constraint or request of the row besides this record. -/
theorem Row.proj (row : Row events 3 r) (batch : Batch key params pvs heights traces events)
    (inventory : AxiomSets.checkInventory key = true) (order : checkStoreOrder key = true)
    (on : cell r.cur 84 = 1) (below : Union.OpensBelow events log (cell r.cur 16) bound) :
    SlotRecord events (cell r.cur 10) 4 (cell r.cur 90) ∧
      Union.OpensBelow events log (cell r.cur 119) bound := by
  have kind : cell r.cur 85 = 4 := by
    have zero := row.zero ownerKind (by decide)
    simp only [ownerKind, total, on, Fin.one_mul] at zero
    grind
  have slot := row.slot (gate := c 84) (base := 85) (by decide) on
  rw [kind] at slot
  exact ⟨slot, row.copied (e := projSet) batch inventory order (by decide) (by decide) on below⟩

end VLean.K.AxiomSets.Expression
