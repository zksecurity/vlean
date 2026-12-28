import Proof.K.Family.DataFields.Header

/-! An import row provides the fields that it opens in the INFO digest of the
imported entry. An earlier batch produced this entry. The row that exported it
hashed the same digest, so its own fields are the same, and the address of the
entry opens to an interface with the fields of that row. The interface that
the address commits to need not be the imported digest. -/

set_option autoImplicit false
namespace VLean.K.Family.DataFields
open Swirl J0 Expressions ExportCore
open History (codeAt)
open Slot.FamilyIds (Exposes grouped_of_code)
open private initial_logged from Proof.K.Slot.Interface
open private row_logged from Proof.K.Point.Opening
open private import_layout from Proof.K.Slot.BoundOpening

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

variable {key : OracleCircuit} {params : Array F} {events out : List Event} {log : Log}
  {a : Air} {r : Frame} {arena : Nat → Vector F 8} {route : Route}

/-- An entry of an inductive type or constructor that a batch exported: the
address opens to an interface with the header of the exported one. -/
theorem export_header (layout : History.Layout key) (checks : Slot.FamilyIds.Checks key)
    (replay : SetupReplay arena params log) (good : ¬Bad log) (functional : Functional log)
    {e : Entry} (producer : Produced key params log e)
    (code : codeAt log e.address ∈ ([4, 5, 6] : List F)) {tag u : F} {values : List F}
    (member : tag = 68 ∨ tag = 69) (opened : Opens log e.info (tag :: u :: values)) :
    ∃ info, Exposes log e.address info ∧ Opens log info (tag :: u :: values) := by
  obtain ⟨_, _, route, _, r, _, _, _, _, batch, compress, mem, provider, rfl⟩ := producer
  have grouped := grouped_of_code layout replay good provider.active mem compress
    (fun fact => by
      have shape := Slot.Kind.fact_interface replay good provider fact
      obtain ⟨_, opened⟩ := opened
      rw [Slot.Kind.tag, blocks_of_absorb good opened] at shape
      change tag = 73 at shape
      rcases member with rfl | rfl <;> exact absurd shape (by decide)) code
  have cols := GroupedExport.columns_of_grouped provider.listed grouped
  obtain ⟨_, _, ⟨_, _, _, blocks⟩, _⟩ := GroupedExport.tagged_of_settled batch layout.groupedExports
    layout.points.arrays mem provider cols compress
    (GroupedExport.settled_of_functional batch layout.groupedExports layout.points.arrays
      layout.judgments.get mem provider compress functional)
  have same := (List.cons.inj (opened.eq good ⟨_, blocks⟩)).1
  have table := List.all_eq_true.mp planned_places route
    (List.mem_filter.mpr ⟨provider.listed, List.contains_iff_mem.mpr grouped⟩)
  have other : (GroupedExport.interfaceTag route == 70) = false := by
    rw [← same]
    rcases member with rfl | rfl <;> decide
  rw [other, Bool.false_or] at table
  obtain ⟨q, planned, table⟩ := (Option.any_eq_true _ _).mp table
  simp only [Bool.and_eq_true, List.any_eq_true] at table
  obtain ⟨⟨closes, _⟩, p, listed, fits⟩ := table
  have inv := layout.groupedExports
  simp only [GroupedExport.checkInventory, Bool.and_eq_true] at inv
  have head := (GroupedExport.head_of_provider inv.1.1.1.1.1 mem provider planned compress).blocks
  rw [← GroupedExport.info_of_closes (params := params) (r := r) closes] at head
  obtain ⟨info, exposed, own⟩ := route_header batch checks.inventory layout.judgments.get checks.sealed
    layout.privacy replay compress listed fits mem provider.airId provider.accepted provider.included
    provider.live
  rw [opened.eq good ⟨_, head⟩]
  exact ⟨info, exposed, own⟩

/-- The values of a source on a row, as they are in the header. -/
theorem header_total {s : Source} {fields : List Swirl.Expr}
    (eq : fields = s.values ++ List.replicate (6 - s.values.length) (k 0)) (u : F) :
    tagOf s.bus :: u :: fields.map (total params r) = header s.bus u (s.values.map (total params r)) := by
  rw [eq, header, List.map_append, List.map_replicate, List.length_map]
  rfl

/-- An import row hashes its fields into the INFO digest. -/
theorem plan_opens {p : Slot.Interface.Plan} (checked : p.check a = true)
    (compress : UnitCompressLogged log events) (accepted : row a params r = some out)
    (included : ∀ e ∈ out, e ∈ events) (live : cell r.cur 0 = 1) (member : p.tag = 68 ∨ p.tag = 69) :
    Opens log (Point.digest r 50) (p.tag :: cell r.cur 25 :: p.fields.map (total params r)) := by
  simp only [Slot.Interface.Plan.check, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true,
    List.contains_iff_mem, bne_iff_ne] at checked
  obtain ⟨⟨⟨⟨⟨⟨width, initial⟩, named⟩, typed⟩, _⟩, _⟩, tied⟩ := checked
  have at_ : Slot.typeIndex p.tag = 1 := by rcases member with eq | eq <;> rw [eq] <;> decide
  have value : p.tag ≠ 65 := by rcases member with eq | eq <;> rw [eq] <;> decide
  have recursor : p.tag ≠ 70 := by rcases member with eq | eq <;> rw [eq] <;> decide
  have send (it : Interaction) (mem : it ∈ a.interactions) :=
    included _ (L.row_emit accepted mem)
  have first := initial_logged width compress live (send _ initial)
  have name := row_logged p.state 9 compress live (send _ (named.resolve_left (not_not.mpr at_)))
  have ty := row_logged p.typeState 26 compress live (send _ typed)
  rw [← show p.typeState = p.state + 8 from ite_eq_left at_] at name
  have eq := Address.tied_sound (row_total accepted).1 (show total params r (c 0) = 1 from live) tied
  have aligned : Point.digest r (if p.tag = 70 then 84 else p.finish) = Point.digest r 50 := by
    simpa only [Point.digest, Limbs.exprs, List.map_map, Function.comp_def, total, beq_iff_eq] using eq
  rw [ite_eq_right recursor, show p.finish = p.typeState + 8 from ite_eq_right value] at aligned
  rw [← aligned]
  exact ⟨_, .step first (.step name (.step ty .done))⟩

/-- The row that imports an inductive type or constructor opens its INFO digest
to the values that it can provide, and the address of its slot opens to an
interface with the same header. -/
theorem import_header (b : History.Batch key params log) (layout : History.Layout key)
    (setup : History.Setup params log) (checks : Slot.FamilyIds.Checks key)
    (checked : checkInventory key = true) {s : Source} (listed : s ∈ imports)
    (mem : a ∈ key.circuit.airs) (airId : a.id = s.air) (accepted : row a params r = some out)
    (included : ∀ e ∈ out, e ∈ b.events) (live : cell r.cur s.gate = 1) :
    ∃ info, Exposes log (Address.read b.w.traces (cell r.cur s.slot)) info ∧
      Opens log info (header s.bus (cell r.cur 25) (s.values.map (total params r))) := by
  obtain ⟨_, replay⟩ := setup.replay
  have inv := layout.judgments.declarations
  obtain ⟨route, among, fits⟩ := List.any_eq_true.mp (List.all_eq_true.mp import_routes s listed)
  simp only [Bool.and_eq_true, beq_iff_eq] at fits
  obtain ⟨⟨⟨⟨⟨air, gate⟩, gate'⟩, slot⟩, kind⟩, plan⟩ := fits
  obtain ⟨p, planned, plan⟩ := (Option.any_eq_true _ _).mp plan
  simp only [Bool.and_eq_true, beq_iff_eq] at plan
  obtain ⟨tag, fields⟩ := plan
  have here : a.id = route.air := airId.trans air.symm
  have on : cell r.cur 0 = 1 := gate' ▸ live
  have open_ : cell r.cur route.gateCol = 1 := by rwa [gate]
  -- The registers of the row.
  have content := List.all_eq_true.mp
    (List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked).2 a mem) route among
  have own : imports.any (·.air == route.air) = true :=
    List.any_eq_true.mpr ⟨s, listed, by rw [air]; exact beq_self_eq_true _⟩
  simp only [here, bne_self_eq_false, own, Bool.not_true, Bool.false_or, importRow, Bool.and_eq_true,
    List.contains_iff_mem] at content
  obtain ⟨⟨request, calls⟩, tied⟩ := content
  -- The slot is imported from an entry that a batch exported.
  have core := included _ (L.row_emit accepted request)
  simp only [emit, Slot.importRequest, List.map_cons, total, open_] at core
  have entry := Route.opens_of_row accepted included open_ rfl
    (fun reg h => decide_eq_true_eq.mp (List.all_eq_true.mp calls reg h))
    (fun _ => Slot.source_quotient (bus := 27) among) (.of_replay layout_checked replay) b.logged
  have producer : Produced key params log (route.entry params r) :=
    (b.producers.1 _ core).read setup.good entry
  have address : Address.read b.w.traces (cell r.cur s.slot) = (route.entry params r).address :=
    Slot.address_of_slot (bus := 27) b.evaluated replay among accepted included open_
      (by rw [slot]) (List.any_eq_true.mp tied)
  -- The slot has the kind of its route.
  have record := List.all_eq_true.mp (List.all_eq_true.mp layout.importKinds a mem) route among
  simp only [here, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, List.contains_iff_mem] at record
  have sent := included _ (L.row_emit accepted record.1.1)
  simp only [emit, Slot.Kind.record, List.map_map, Function.comp_def, total, open_] at sent
  have zero := L.row_zero accepted record.1.2
  have value : cell r.cur (route.occurrence + 1) = Slot.Kind.code route := by
    unfold Slot.Kind.kindConstraint at zero
    simp only [beq_iff_eq] at zero
    split at zero <;> simp only [total, open_, Fin.one_mul] at zero <;> grind
  have code := b.code_of_slot layout setup
    (id := cell r.cur route.occurrence) (kind := cell r.cur (route.occurrence + 1))
    (tail := L.cols r.cur (route.occurrence + 2) 22) sent
  rw [value, kind, slot, address] at code
  -- The row hashes the imported interface.
  have interface := List.all_eq_true.mp inv.interfaces a mem
  rw [here, planned] at interface
  have member : p.tag = 68 ∨ p.tag = 69 := by
    rw [tag, tagOf]
    split
    · exact .inl rfl
    · exact .inr rfl
  have opened := plan_opens interface b.logged accepted included on member
  rw [tag, header_total fields] at opened
  have info : (route.entry params r).info = Point.digest r 50 := by
    rcases import_layout (params := params) (r := r) among with ⟨_, _, eq, _⟩ | ⟨at211, _⟩
    · rw [eq, read_row]
      rfl
    · rw [at211] at planned
      contradiction
  rw [address]
  refine export_header layout checks replay setup.good setup.functional producer ?_ (tag ▸ member) ?_
  · rw [code, DataRank.kindOf]
    split <;> decide
  · rw [info]
    exact opened

end VLean.K.Family.DataFields
