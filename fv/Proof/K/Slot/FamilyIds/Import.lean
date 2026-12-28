import Proof.K.Slot.FamilyIds.Export
import Proof.K.History.Addresses

/-! An imported member is public, and its address names its slot.

The import opens the interface of the member with the name in the slot. The
batch that exported the interface opened it with the name of the member that
it declared, and the address names that member. -/

set_option autoImplicit false
namespace VLean.K.Slot.FamilyIds
open Swirl J0 Expressions ExportCore
open History (codeAt)
open private initial_logged from Proof.K.Slot.Interface
open private row_logged from Proof.K.Point.Opening
open private slot_request from Proof.K.Slot.Kind.Import
open private import_layout from Proof.K.Slot.BoundOpening
open private cases_of_listed from Proof.K.Slot.Kind.Address

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

/-- A private slot has a positive rank. -/
def privateRequirements : List Requirement :=
  [.zero (.mul (c 38) (.add (k (-1)) (c 38))), .split (c 38) (.add (k (-1)) (c 13)) 39 40]

def checkPrivate (key : OracleCircuit) : Bool :=
  (key.circuit.airs[Stores.Store.slot.air]?).any fun a =>
    privateRequirements.all (Requirement.matches a)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events out : List Event}
  {a : Air} {r : Frame} {route : Route} {id kind : F} {tail : List F}
  {log : Log} {arena : Nat → Vector F 8} {e : Entry}

/-- A slot of rank zero is public. -/
theorem import_public (batch : Batch key params pvs heights traces events)
    (checked : checkPrivate key = true) {universes ty value hasValue ax : F}
    (sent : ((7, id :: kind :: universes :: ty :: value :: hasValue :: ax :: 0 :: tail), (1 : F)) ∈ events) :
    PublicNames.PublicRead traces id (kind :: universes :: ty :: value :: hasValue :: ax :: 0 :: tail) := by
  obtain ⟨_, balance, ext⟩ := batch.balance
  obtain ⟨s, t, j, bus, found⟩ := Stores.lookup_of_evaluate batch.decoded batch.stores
    batch.evaluation balance ext (by decide : 7 ∈ Stores.storeBuses) sent
  have slot : s = .slot := by cases s <;> simp [Stores.Store.bus] at bus ⊢
  subst s
  refine ⟨t, j, found, ?_⟩
  have h := batch.checkedStore (reqs := privateRequirements) (by decide) checked found
  have fields := found.fieldsEq
  change _ :: _ :: _ :: _ :: _ :: _ :: _ :: tail = cell (frameAt t #[] j).cur 7 :: cell (frameAt t #[] j).cur 8 ::
    cell (frameAt t #[] j).cur 9 :: cell (frameAt t #[] j).cur 10 :: cell (frameAt t #[] j).cur 11 ::
    cell (frameAt t #[] j).cur 12 :: cell (frameAt t #[] j).cur 13 :: L.cols (frameAt t #[] j).cur 14 16 at fields
  simp only [List.cons.injEq] at fields
  have rank := fields.2.2.2.2.2.2.1
  have bit := h.zero (.mul (c 38) (.add (k (-1)) (c 38))) (by decide) #[]
  rcases Compression.countBit_sound (count := c 38) (zeros := [.mul (c 38) (.add (k (-1)) (c 38))])
    (by decide) (fun _ mem => List.mem_singleton.mp mem ▸ bit) with off | on
  · exact off
  · have small := h.splitAt (gate := c 38) (value := .add (k (-1)) (c 13)) (lo := 39) (hi := 40)
      (by decide) on
    simp only [total, ← rank] at small
    exact absurd small (by decide)

/-- The declarations with the code of a member come from the grouped rows. -/
theorem grouped_of_code (layout : History.Layout key) (replay : SetupReplay arena params log)
    (good : ¬Bad log) (active : ActiveRow route a params r out events) (mem : a ∈ key.circuit.airs)
    (compress : UnitCompressLogged log events) (declares : route.air ∉ [37, 39, 41, 43, 45])
    (code : codeAt log (route.entry params r).address ∈ ([4, 5, 6] : List F)) :
    route.air ∈ [212, 213, 214, 242] := by
  rcases cases_of_listed active.listed with fact | single | quot | grouped
  · exact (declares fact).elim
  · rw [codeAt, Slot.Kind.point_address_tag compress good layout.addresses mem active single] at code
    simp only [List.mem_cons, List.not_mem_nil, or_false] at single
    rcases single with eq | eq | eq | eq <;> rw [eq] at code <;>
      rw [ite_eq_left (by decide)] at code <;> exact absurd code (by decide)
  · obtain ⟨i, rfl⟩ := Point.Quotient.route_cases active.listed quot
    rw [Point.Quotient.entry_address, ← Point.Quotient.member_address replay] at code
    unfold Point.Quotient.memberPin Point.Quotient.formerPin at code
    rw [codeAt, Slot.Kind.quotient_tag replay good, ite_eq_right (by decide), Slot.Kind.quotient_kind replay good] at code
    revert code
    fin_cases i <;> decide
  · exact grouped

/-- The address of an exported member opens to an interface with the universe
count and the name that the exported interface has. -/
theorem export_signed (layout : History.Layout key) (checked : checkInventory key = true)
    (heads : checkHeads key = true) (sealed : Family.Seal.checkInventory key = true)
    (replay : SetupReplay arena params log) (good : ¬Bad log) (functional : Functional log)
    (producer : Produced key params log e) (code : codeAt log e.address ∈ ([4, 5, 6] : List F))
    (declares : Slot.Kind.tag log e.info ≠ 73) :
    ∃ info u name type, Exposes log e.address info ∧ Signed log info u name ∧
      Named log e.info name ∧ TypeOpening log e.info u type := by
  obtain ⟨_, _, route, _, r, _, _, _, _, batch, compress, mem, provider, rfl⟩ := producer
  have grouped := grouped_of_code layout replay good provider.active mem compress
    (fun fact => declares (Slot.Kind.fact_interface replay good provider fact)) code
  have cols := GroupedExport.columns_of_grouped provider.listed grouped
  obtain ⟨kind, rest, sent, _⟩ := GroupedExport.slot_of_grouped layout.groupedExports mem provider cols
  have own : HasRecord _ (cell r.cur route.occurrence) _ _ := ⟨_, _, sent, rfl⟩
  obtain ⟨type, typed, _⟩ := (GroupedExport.member_of_grouped batch layout.groupedExports layout.points.arrays
    layout.judgments.get mem provider cols compress functional).typeOpening
  obtain ⟨info, opened, signed⟩ := (route_signed batch checked layout.judgments.get sealed layout.privacy
    replay compress provider.listed grouped mem provider.airId provider.accepted provider.included
    provider.live).2 own
  exact ⟨info, _, _, type, opened, signed, export_named batch heads layout.groupedExports
    layout.points.arrays layout.judgments.get mem provider grouped compress functional own.hasName, typed⟩

/-- The address of an exported member names the slot that its interface names. -/
theorem export_names (layout : History.Layout key) (checked : checkInventory key = true)
    (heads : checkHeads key = true) (sealed : Family.Seal.checkInventory key = true)
    (replay : SetupReplay arena params log) (good : ¬Bad log) (functional : Functional log)
    (producer : Produced key params log e) (code : codeAt log e.address ∈ ([4, 5, 6] : List F))
    (declares : Slot.Kind.tag log e.info ≠ 73) {name : Digest} (named : Named log e.info name) :
    Names log e.address name := by
  obtain ⟨info, _, _, _, opened, signed, inner, _⟩ :=
    export_signed layout checked heads sealed replay good functional producer code declares
  rw [named.eq good inner]
  exact names_iff.mpr ⟨info, opened, signed.named⟩

/-- An import of a member opens its interface with a name. -/
theorem plan_named {p : Interface.Plan} (checked : p.check a = true)
    (compress : UnitCompressLogged log events) (accepted : row a params r = some out)
    (included : ∀ e ∈ out, e ∈ events) (live : cell r.cur 0 = 1)
    (chain : Interface.RecChain log events) (member : p.tag = 68 ∨ p.tag = 69 ∨ p.tag = 70) :
    Named log (Point.digest r 50) (Point.digest r 9) := by
  simp only [Interface.Plan.check, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, List.contains_iff_mem,
    bne_iff_ne] at checked
  obtain ⟨⟨⟨⟨⟨⟨width, initial⟩, named⟩, typed⟩, _⟩, recs⟩, tied⟩ := checked
  have at_ : typeIndex p.tag = 1 := by rcases member with eq | eq | eq <;> rw [eq] <;> decide
  have value : p.tag ≠ 65 := by rcases member with eq | eq | eq <;> rw [eq] <;> decide
  have send (it : Interaction) (mem : it ∈ a.interactions) :=
    included _ (L.row_emit accepted mem)
  have first := initial_logged width compress live (send _ initial)
  have name := row_logged p.state 9 compress live (send _ (named.resolve_left (not_not.mpr at_)))
  have ty := row_logged p.typeState 26 compress live (send _ typed)
  rw [← show p.typeState = p.state + 8 from ite_eq_left at_] at name
  have eq := Address.tied_sound (row_total accepted).1 (show total params r (c 0) = 1 from live) tied
  have aligned : Point.digest r (if p.tag = 70 then 84 else p.finish) = Point.digest r 50 := by
    simpa only [Point.digest, Limbs.exprs, List.map_map, Function.comp_def, total, beq_iff_eq] using eq
  have finish : p.finish = p.typeState + 8 := ite_eq_right value
  have after : ∃ tail, Absorb log (Point.digest r (p.typeState + 8)) tail (Point.digest r 50) := by
    by_cases recursor : p.tag = 70
    · obtain ⟨last, mem⟩ := recs.resolve_left (not_not.mpr recursor)
      have suffix : ((40, [cell r.cur 1, cell r.cur 81] ++ Point.digest r 111 ++ Point.digest r 84),
          (1 : F)) ∈ events := by
        simpa only [emit, Interface.recRequest, List.map_append, List.map_cons, List.map_nil, total, live,
          Point.digest, Limbs.exprs, List.map_map, Function.comp_def] using send _ mem
      rw [ite_eq_left recursor] at aligned
      rw [← aligned, ← finish, last]
      exact chain (by simp [Point.digest]) (by simp [Point.digest]) suffix
    · rw [ite_eq_right recursor, finish] at aligned
      rw [← aligned]
      exact ⟨_, .done⟩
  obtain ⟨tail, rest⟩ := after
  exact ⟨_, _, .step first (.step name (.step ty rest))⟩

/-- The slot of an imported member holds the name in the imported interface. -/
theorem import_named (batch : Batch key params pvs heights traces events)
    (layout : History.Layout key) (compress : UnitCompressLogged log events) (good : ¬Bad log)
    (source : SourceRow key params events 27 id [] route a r out)
    (sent : ((7, id :: kind :: tail), (1 : F)) ∈ events) (code : kind ∈ ([4, 5, 6] : List F)) :
    Slot.Kind.tag log (route.entry params r).info ≠ 73 ∧
      Named log (route.entry params r).info ((tail.drop 6).take 8) := by
  have inv := layout.judgments.declarations
  have chain : Interface.RecChain log events := RecChain.recChain batch inv.chains compress
  have checks := List.all_eq_true.mp (List.all_eq_true.mp layout.importKinds a source.member) route
    (show route ∈ importRoutes from source.listed)
  simp only [source.airId, bne_self_eq_false, Bool.false_or, Bool.and_eq_true,
    List.contains_iff_mem] at checks
  have record := source.included _ (L.row_emit source.accepted checks.1.1)
  obtain ⟨⟨_, actual⟩, _⟩ := slot_request source layout.importKinds
  obtain ⟨_, balance, ext⟩ := batch.balance
  have same := Stores.lookup_agree batch.decoded batch.stores batch.evaluation balance ext
    (by decide) sent actual
  rw [(List.cons.inj same).1] at code
  have listed : route ∈ importRoutes := source.listed
  have known : importRoutes.all (fun t => !decide (Slot.Kind.code t ∈ ([4, 5, 6] : List F)) ||
      (t.occurrence == 1 && t.gateCol == 0 && (match Interface.plan t.air with
        | some p => decide (p.tag = 68 ∨ p.tag = 69 ∨ p.tag = 70)
        | none => false))) = true := by decide
  have known := List.all_eq_true.mp known route listed
  simp only [code, decide_true, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at known
  obtain ⟨⟨occurrence, gate⟩, member⟩ := known
  rcases import_layout (params := params) (r := r) listed with
    ⟨_, _, eq, p, plan⟩ | ⟨_, at10, _⟩
  · simp only [plan, decide_eq_true_eq] at member
    have check := List.all_eq_true.mp inv.interfaces _ source.member
    rw [source.airId, plan] at check
    have on := source.live
    rw [gate] at on
    have named := plan_named check compress source.accepted source.included on chain member
    obtain ⟨_, _, opened, _⟩ := p.opening_tagged check compress source.accepted source.included on chain
    rw [eq, read_row]
    constructor
    · change Slot.Kind.tag log (Point.digest r 50) ≠ 73
      rw [Slot.Kind.tag, blocks_of_absorb good opened]
      change p.tag ≠ 73
      rcases member with h | h | h <;> rw [h] <;> decide
    · have read : ((7, id :: L.cols r.cur 2 23), (1 : F)) ∈ events := by
        rw [← source.slot, occurrence]
        simp only [emit, Slot.Kind.record, List.map_map, Function.comp_def, total, occurrence, gate, on] at record
        exact record
      have fields := Stores.lookup_agree batch.decoded batch.stores batch.evaluation balance ext
        (by decide) sent read
      have name : (tail.drop 6).take 8 = Point.digest r 9 :=
        congrArg (fun l : List F => (l.drop 7).take 8) fields
      rw [name]
      exact named
  · rw [at10] at occurrence
    contradiction

end VLean.K.Slot.FamilyIds
