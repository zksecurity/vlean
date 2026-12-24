import Proof.K.Slot.RecChain
import Proof.K.Slot.BoundOpening

/-! The declaration kind of a rank-zero slot is tied to the INFO
header of its import. This holds even with the bind-type flag clear.
The quotient selectors also tie the address directly to a setup pin. -/

set_option autoImplicit false
namespace VLean.K.Slot.Kind
open Swirl J0 Expressions ExportCore
open private import_layout from Proof.K.Slot.BoundOpening
local notation "c" => Swirl.Expr.cur

noncomputable def tag (log : Log) (d : Digest) : F :=
  ((blocks log d).headD []).headD 0

def code (route : Route) : F :=
  if route.air == 211 then ofNat (route.gateCol + 1) else ofNat (route.air - 50)

def record (route : Route) : Interaction :=
  ⟨7, (List.range' route.occurrence 24).map c, c route.gateCol, 1⟩

def kindConstraint (route : Route) : Swirl.Expr :=
  let v := c (route.occurrence + 1)
  .mul (c route.gateCol) (if code route == 0 then v else .sub v (.lit (code route)))

def checkImports (key : OracleCircuit) : Bool :=
  key.circuit.airs.all fun a => importRoutes.all fun route =>
    a.id != route.air ||
      (a.interactions.contains (record route) && a.zeros.contains (kindConstraint route) &&
        (a.id != 211 || Address.tied a (c route.gateCol) (Limbs.row 43).exprs
          (Limbs.params (1392 + 32 * (route.gateCol - 6))).exprs))

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events out : List Event}
  {a : Air} {r : Frame} {id kind : F} {tail : List F} {route : Route}
  {log : Log} {arena : Nat → Vector F 8}

private theorem slot_request (source : SourceRow key params events 27 id [] route a r out)
    (inv : checkImports key = true) :
    (∃ fields, ((7, id :: code route :: fields), (1 : F)) ∈ events) ∧
      (route.air = 211 → (Limbs.row 43).read params r =
        paramDigest params (1392 + 32 * (route.gateCol - 6))) := by
  have inv := List.all_eq_true.mp (List.all_eq_true.mp inv a source.member) route
    (show route ∈ importRoutes from source.listed)
  simp only [source.airId, bne_self_eq_false, Bool.false_or, Bool.and_eq_true,
    List.contains_iff_mem] at inv
  obtain ⟨⟨read, zero⟩, quot⟩ := inv
  have k := L.row_zero source.accepted zero
  have value : cell r.cur (route.occurrence + 1) = code route := by
    unfold kindConstraint at k
    simp only [beq_iff_eq] at k
    split at k <;> simp only [total, source.live, Fin.one_mul] at k <;> grind
  refine ⟨⟨L.cols r.cur (route.occurrence + 2) 22, ?_⟩, ?_⟩
  · have sent := source.included _ (L.row_emit source.accepted read)
    simp only [emit, record, List.map_map, Function.comp_def, total, source.live] at sent
    rw [← source.slot, ← value]
    exact sent
  · intro h
    rw [h, bne_self_eq_false, Bool.false_or] at quot
    rw [← read_params params r]
    exact Address.tied_sound (row_total source.accepted).1
      (show total params r (c route.gateCol) = 1 from source.live) quot

private theorem plan_tag {p : Interface.Plan} (listed : route ∈ importRoutes)
    (plan : Interface.plan route.air = some p) : p.tag = code route + 64 := by
  simp only [importRoutes, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map, List.mem_range] at listed
  rcases listed with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ⟨i, hi, rfl⟩
  all_goals simp [Interface.plan] at plan
  all_goals subst p; decide

theorem import_kind (batch : Batch key params pvs heights traces events)
    (inv : checkImports key = true) (headers : Interface.checkInventory key = true)
    (compress : UnitCompressLogged log events) (good : ¬Bad log)
    (chain : Interface.RecChain log events)
    (source : SourceRow key params events 27 id [] route a r out)
    (slot : ((7, id :: kind :: tail), (1 : F)) ∈ events) :
    (kind.val ≤ 6 ∧ tag log (route.entry params r).info = kind + 64) ∨
    (∃ i : Fin 4, (route.entry params r).address = paramDigest params (1392 + 32 * i.val) ∧
      kind = ofNat (7 + i.val)) := by
  obtain ⟨⟨_, actual⟩, addr⟩ := slot_request source inv
  obtain ⟨_, balance, ext⟩ := batch.balance
  have same := Stores.lookup_agree batch.decoded batch.stores batch.evaluation balance ext
    (by decide) slot actual
  rw [(List.cons.inj same).1]
  have listed : route ∈ importRoutes := source.listed
  rcases import_layout (params := params) (r := r) listed with
    ⟨_, gate, eq, p, plan⟩ | ⟨air, _, _, i, hi, gate⟩
  · left
    have layout := List.all_eq_true.mp headers _ source.member
    rw [source.airId, plan] at layout
    have on := source.live
    rw [gate] at on
    obtain ⟨_, _, opened, _⟩ := p.opening_tagged layout compress source.accepted
      source.included on chain
    rw [eq, read_row, tag]
    change (code route).val ≤ 6 ∧ ((blocks log (Point.digest r 50)).headD []).headD 0 = _
    rw [blocks_of_absorb good opened]
    refine ⟨?_, plan_tag listed plan⟩
    simp only [importRoutes, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map, List.mem_range] at listed
    rcases listed with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ⟨i, hi, rfl⟩ <;>
      first | decide | simp [Interface.plan] at plan
  · right
    refine ⟨⟨i, hi⟩, ?_, ?_⟩
    · have eq : (route.entry params r).address = (Limbs.row 43).read params r := by
        simp only [importRoutes, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          List.mem_map, List.mem_range] at listed
        rcases listed with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ⟨j, hj, rfl⟩ <;>
          first | contradiction | rfl
      rw [eq, addr air, gate, Nat.add_sub_cancel_left]
    · simp [code, air, gate, Nat.add_comm, Nat.add_left_comm]

end VLean.K.Slot.Kind
