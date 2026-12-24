import Proof.K.History.Batch
import Proof.K.Slot.PublicNames
import Proof.K.Slot.Reserved

/-! AIR 211 admits and imports each of the four quotient declarations.
Both sets of selectors bind the slot's full name to the same setup pin.
Public name uniqueness therefore identifies their local slot numbers. -/

set_option autoImplicit false
namespace VLean.K.Slot.QuotientNames
open Swirl Expressions ExportCore
open private slot_request from Proof.K.Slot.Kind.Import
open private cases_of_listed from Proof.K.Slot.Kind.Address
open private not_fact from Proof.K.Slot.Kind.Point
open private valid_of_read from Proof.K.Slot.Reserved

local notation "c" => Swirl.Expr.cur

def part (route : Route) := route.gateCol % 6

def kindZero (route : Route) : Swirl.Expr :=
  .mul (c route.gateCol) (.sub (c (route.occurrence + 1)) (.lit (ofNat (7 + part route))))

def checkSelector (a : Air) (route : Route) : Bool :=
  route.air != 211 || (decide (part route < 4) &&
    a.interactions.contains (Kind.record route) && a.zeros.contains (kindZero route) &&
    Address.tied a (c route.gateCol) (Limbs.row (route.occurrence + 8)).exprs
      (Limbs.params (Reserved.nameSlot (27 + part route))).exprs)

def checkInventory (key : OracleCircuit) : Bool :=
  key.circuit.airs.all fun a => a.id != 211 ||
    (sources 26 ++ sources 27).all (checkSelector a)

/-- Remove each of the eight name limbs, kind checks, and Slot requests
in turn on every admission and import selector. -/
def checkMutations (key : OracleCircuit) : Bool :=
  match key.circuit.airs[211]? with
  | none => false
  | some a =>
    let rows := (sources 26 ++ sources 27).filter (fun t => t.air == 211)
    rows.length == 8 && rows.all fun t =>
      let erase (z : Swirl.Expr) := !checkSelector {a with zeros := a.zeros.filter (· != z)} t
      erase (kindZero t) &&
      !checkSelector {a with interactions := a.interactions.filter (· != Kind.record t)} t &&
      (List.range 8).all fun j => erase (.mul (c t.gateCol)
        (.sub (c (t.occurrence + 8 + j)) (.param (Reserved.nameSlot (27 + part t) + 2 * j))))

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events out : List Event}
  {a : Air} {r : Frame} {route : Route} {id other kind : F} {tail rest : List F}
  {log : J0.Log}

private theorem from_selector (batch : Batch key params pvs heights traces events)
    (inv : checkInventory key = true) {bus : Nat} {suffix : List F}
    (src : SourceRow key params events bus id suffix route a r out)
    (listed : route ∈ sources 26 ++ sources 27) (quot : route.air = 211)
    (sent : ((7, id :: kind :: tail), (1 : F)) ∈ events) :
    kind.val < 11 ∧ ((kind :: tail).drop 7).take 8 =
      Reserved.namePin params (27 + (kind.val - 7)) := by
  have checked := List.all_eq_true.mp inv a src.member
  rw [src.airId, quot, bne_self_eq_false, Bool.false_or] at checked
  have sel := List.all_eq_true.mp checked _ listed
  simp only [checkSelector, quot, bne_self_eq_false, Bool.false_or, Bool.and_eq_true,
    decide_eq_true_eq, List.contains_iff_mem] at sel
  obtain ⟨⟨⟨small, record⟩, zero⟩, tie⟩ := sel
  have raw := src.included _ (L.row_emit src.accepted record)
  simp only [emit, Kind.record, List.map_map, Function.comp_def, total, src.live] at raw
  have sent' : ((7, id :: L.cols r.cur (route.occurrence + 1) 23), (1 : F)) ∈ events := by
    rw [← src.slot]
    exact raw
  obtain ⟨_, balance, ext⟩ := batch.balance
  have same := Stores.lookup_agree batch.decoded batch.stores batch.evaluation balance ext
    (by decide) sent sent'
  have k : kind = cell r.cur (route.occurrence + 1) := (List.cons.inj same).1
  have constrained := L.row_zero src.accepted zero
  simp only [kindZero, total, src.live, Fin.one_mul, sub_eq_zero] at constrained
  have val : kind.val = 7 + part route := by
    rw [k, constrained]
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨by omega, ?_⟩
  rw [show kind.val - 7 = part route by omega, same]
  change rowDigest r (route.occurrence + 8) = paramDigest params (Reserved.nameSlot (27 + part route))
  rw [← read_row params, ← read_params params r]
  exact Address.tied_sound (row_total src.accepted).1
    (show total params r (c route.gateCol) = 1 from src.live) tie

theorem name_of_request (batch : Batch key params pvs heights traces events)
    (layout : History.Layout key) (setup : History.Setup params log)
    (inv : checkInventory key = true)
    (compress : UnitCompressLogged log events)
    (imports : ImportsBacked log (Produced key params log) events)
    (sent : ((7, id :: kind :: tail), (1 : F)) ∈ events) (high : 6 < kind.val) :
    kind.val < 11 ∧ ((kind :: tail).drop 7).take 8 =
      Reserved.namePin params (27 + (kind.val - 7)) := by
  obtain ⟨_, replay⟩ := setup.replay
  obtain ⟨_, _, owner⟩ := Kind.owner batch layout.judgments.declarations.owner sent
  obtain ⟨route, a, r, out, _, _, origin⟩ :=
    owner.source batch layout.judgments.declarations.sources replay compress setup.good imports
  obtain ⟨_, balance, ext⟩ := batch.balance
  rcases origin with ⟨_, src, _⟩ | ⟨_, src⟩
  · apply from_selector batch inv src (List.mem_append_right _ src.listed) _ sent
    by_contra otherAir
    obtain ⟨⟨_, actual⟩, _⟩ := slot_request src layout.importKinds
    have same := Stores.lookup_agree batch.decoded batch.stores batch.evaluation balance ext
      (by decide) sent actual
    have low : (sources 27).all (fun t => t.air == 211 || decide ((Kind.code t).val ≤ 6)) = true := by
      decide
    have lt := List.all_eq_true.mp low route src.listed
    simp only [beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq] at lt
    rw [(List.cons.inj same).1] at high
    exact (Nat.not_le.mpr high) (lt.resolve_left otherAir)
  · rcases cases_of_listed src.active.listed with fact | single | quot | block
    · exact (not_fact src.listed fact).elim
    · obtain ⟨_, _, _, _, _, actual, value, _⟩ :=
        (Point.slot_fields layout.points batch src.member src.active single).record
      rw [src.slot] at actual
      have same := Stores.lookup_agree batch.decoded batch.stores batch.evaluation balance ext
        (by decide) sent actual
      rw [(List.cons.inj same).1, value] at high
      simp only [List.mem_cons, List.not_mem_nil, or_false] at single
      rcases single with h | h | h | h <;> rw [h] at high <;> exact absurd high (by decide)
    · exact from_selector batch inv src (List.mem_append_left _ src.listed) quot sent
    · rw [← src.slot] at sent
      rw [Kind.grouped_slot_kind batch layout.groupedSlots src.member src.active block sent] at high
      have low : routes.all (fun t => decide (((4 : F) + Kind.groupedRole t).val ≤ 6)) = true := by
        decide
      exact absurd (of_decide_eq_true (List.all_eq_true.mp low _ src.active.listed)) (Nat.not_le.mpr high)

theorem public_of_pin (batch : Batch key params pvs heights traces events)
    (reserved : Reserved.checkInventory key = true) (pins : Reserved.Pins params)
    (sent : ((7, id :: tail), (1 : F)) ∈ events) {n : Nat} (small : n < Reserved.pinCount)
    (eq : (tail.drop 7).take 8 = Reserved.namePin params n) :
    PublicNames.PublicRead traces id tail := by
  obtain ⟨_, balance, ext⟩ := batch.balance
  obtain ⟨s, t, j, bus, found⟩ := Stores.lookup_of_evaluate batch.decoded batch.stores
    batch.evaluation balance ext (by decide : 7 ∈ Stores.storeBuses) sent
  have slot : s = .slot := by cases s <;> simp [Stores.Store.bus] at bus ⊢
  subst s
  obtain ⟨pv, valid⟩ := valid_of_read batch reserved found
  rw [found.fieldsEq] at eq
  exact ⟨t, j, found, (valid.address_and_public pins small eq).2⟩

theorem same_id (batch : Batch key params pvs heights traces events)
    (layout : History.Layout key) (setup : History.Setup params log)
    (inv : checkInventory key = true) (reserved : Reserved.checkInventory key = true)
    (pins : Reserved.Pins params) (names : PublicNames.checkInventory key = true)
    (compress : UnitCompressLogged log events)
    (imports : ImportsBacked log (Produced key params log) events)
    (left : ((7, id :: kind :: tail), (1 : F)) ∈ events)
    (right : ((7, other :: kind :: rest), (1 : F)) ∈ events) (high : 6 < kind.val) :
    id = other := by
  obtain ⟨small, h⟩ := name_of_request batch layout setup inv compress imports left high
  have pin : 27 + (kind.val - 7) < Reserved.pinCount := by unfold Reserved.pinCount; omega
  have h' := (name_of_request batch layout setup inv compress imports right high).2
  exact PublicNames.public_reads_same_id batch names (public_of_pin batch reserved pins left pin h)
    (public_of_pin batch reserved pins right pin h') (h.trans h'.symm)

end VLean.K.Slot.QuotientNames
