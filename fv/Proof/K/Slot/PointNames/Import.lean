import Proof.K.Slot.PointNames.Local

/-! The three transparent-address imports absorb their slot name into ADDR.
The opaque import absorbs its slot name into INFO, which identifies the
same name in the earlier opaque export's ADDR. All four openings run on
the live gate used by the CORE request. -/

set_option autoImplicit false
namespace VLean.K.Slot.PointNames

open Swirl J0 Expressions ExportCore
open private slot_request from Proof.K.Slot.Kind.Import
open private cases_of_listed from Proof.K.Slot.Kind.Address
open private header_logged address_logged row_logged point_routes from Proof.K.Point.Opening
open private entry_info setup_info from Proof.K.Point.Quotient.Export

def importRegisters : Nat → List (Nat × Interaction)
  | 50 => [(2, Point.addressStep 48 25 68), (3, Point.rowStep 68 9), (4, Point.rowStep 76 26)]
  | 51 => [(2, Point.addressStep 49 25 76), (3, Point.rowStep 76 9), (4, Point.rowStep 84 26),
           (5, Point.rowStep 92 68)]
  | 52 => [(2, Point.addressStep 50 25 68), (3, Point.rowStep 68 9), (4, Point.rowStep 76 26)]
  | 53 => [(2, Point.headerStep 67 25 68), (3, Point.rowStep 68 9), (4, Point.rowStep 76 26)]
  | _ => []

/-- Final compression state and the column of the digest fed into CORE. -/
def importOutput : Nat → Option (Nat × Nat)
  | 50 | 52 => some (84, 34)
  | 51 => some (100, 34)
  | 53 => some (84, 50)
  | _ => none

def checkImports (key : OracleCircuit) : Bool :=
  key.circuit.airs.all fun a =>
    (importRegisters a.id).all (fun (i, request) => decide (a.interactions[i]? = some request)) &&
    (importOutput a.id).all (fun (finish, dest) =>
      Address.tied a (.cur 0) (Limbs.row finish).exprs (Limbs.row dest).exprs)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events out : List Event}
  {a : Air} {r : Frame} {route : Route} {id kind : F} {tail : List F}
  {log : Log} {arena : Nat → Vector F 8} {e : Entry}

private theorem import_air (batch : Batch key params pvs heights traces events)
    (checks : Kind.checkImports key = true)
    (source : SourceRow key params events 27 id [] route a r out)
    (read : ((7, id :: kind :: tail), (1 : F)) ∈ events)
    (point : kind ∈ ([0, 1, 2, 3] : List F)) :
    route.air ∈ [50,51,52,53] := by
  obtain ⟨⟨_, actual⟩, _⟩ := slot_request source checks
  rw [(List.cons.inj (slot_agrees batch read actual)).1] at point
  have allowed : importRoutes.all (fun t => decide
      (Kind.code t ∈ ([0,1,2,3] : List F) → t.air ∈ [50,51,52,53])) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp allowed route source.listed) point

private theorem import_routes (listed : route ∈ importRoutes)
    (point : route.air ∈ [50,51,52,53]) :
    route = ⟨50, 10, 41, 1, 134, 0, .chain 7 (.row 34) (.row 50) (.row 42) 108⟩ ∨
    route = ⟨51, 12, 41, 1, 158, 0, .chain 9 (.row 34) (.row 50) (.row 42) 132⟩ ∨
    route = ⟨52, 10, 41, 1, 134, 0, .chain 7 (.row 34) (.row 50) (.row 42) 108⟩ ∨
    route = ⟨53, 8, 41, 1, 118, 0, .chain 5 (.row 34) (.row 50) (.row 42) 92⟩ := by
  have mem : route ∈ importRoutes.filter (fun t => decide (t.air ∈ [50,51,52,53])) :=
    List.mem_filter.mpr ⟨listed, decide_eq_true point⟩
  change route ∈ [_, _, _, _] at mem
  simpa only [List.mem_cons, List.not_mem_nil, or_false] using mem

private theorem import_slot_name (batch : Batch key params pvs heights traces events)
    (checks : Kind.checkImports key = true)
    (source : SourceRow key params events 27 id [] route a r out)
    (point : route.air ∈ [50,51,52,53])
    (read : ((7, id :: kind :: tail), (1 : F)) ∈ events) :
    ((kind :: tail).drop 7).take 8 = Point.digest r 9 := by
  have check := List.all_eq_true.mp (List.all_eq_true.mp checks a source.member) route
    (show route ∈ importRoutes from source.listed)
  simp only [source.airId, bne_self_eq_false, Bool.false_or, Bool.and_eq_true,
    List.contains_iff_mem] at check
  have sent := source.included _ (L.row_emit source.accepted check.1.1)
  simp only [emit, Kind.record, List.map_map, Function.comp_def, total, source.live] at sent
  have actual : ((7, id :: L.cols r.cur 2 23), (1 : F)) ∈ events := by
    rw [← source.slot]
    rcases import_routes source.listed point with rfl | rfl | rfl | rfl <;> exact sent
  rw [slot_agrees batch read actual]
  rfl

private theorem import_opening (checked : checkImports key = true)
    (source : SourceRow key params events 27 id [] route a r out)
    (point : route.air ∈ [50,51,52,53]) (compress : UnitCompressLogged log events) :
    (∃ h suffix, Absorb log zero (h :: Point.digest r 9 :: suffix) (route.entry params r).address) ∨
    Absorb log zero [Point.header 67 (cell r.cur 25), Point.digest r 9, Point.digest r 26]
      (route.entry params r).info := by
  obtain ⟨regs, output⟩ := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp checked a source.member)
  rw [source.airId] at regs output
  have send (i : Nat) (it : Interaction) (mem : (i,it) ∈ importRegisters route.air) :
      emit params r it ∈ events :=
    source.included _ (L.row_emit source.accepted (List.mem_of_getElem?
      (of_decide_eq_true (List.all_eq_true.mp regs (i,it) mem))))
  have linked {finish dest : Nat} (atOutput : importOutput route.air = some (finish, dest))
      (on : cell r.cur 0 = 1) : Point.digest r finish = Point.digest r dest := by
    rw [atOutput] at output
    exact Address.tied_sound (row_total source.accepted).1
      (show total params r (.cur 0) = 1 from on) output
  rcases import_routes source.listed point with rfl | rfl | rfl | rfl
  · left
    change ∃ h suffix, Absorb log zero (h :: Point.digest r 9 :: suffix) (Point.digest r 34)
    rw [← linked rfl source.live]
    exact ⟨_, _, .step (address_logged 48 25 68 compress source.live (send 2 _ (by decide)))
      (.step (row_logged 68 9 compress source.live (send 3 _ (by decide)))
      (.step (row_logged 76 26 compress source.live (send 4 _ (by decide))) .done))⟩
  · left
    change ∃ h suffix, Absorb log zero (h :: Point.digest r 9 :: suffix) (Point.digest r 34)
    rw [← linked rfl source.live]
    exact ⟨_, _, .step (address_logged 49 25 76 compress source.live (send 2 _ (by decide)))
      (.step (row_logged 76 9 compress source.live (send 3 _ (by decide)))
      (.step (row_logged 84 26 compress source.live (send 4 _ (by decide)))
      (.step (row_logged 92 68 compress source.live (send 5 _ (by decide))) .done)))⟩
  · left
    change ∃ h suffix, Absorb log zero (h :: Point.digest r 9 :: suffix) (Point.digest r 34)
    rw [← linked rfl source.live]
    exact ⟨_, _, .step (address_logged 50 25 68 compress source.live (send 2 _ (by decide)))
      (.step (row_logged 68 9 compress source.live (send 3 _ (by decide)))
      (.step (row_logged 76 26 compress source.live (send 4 _ (by decide))) .done))⟩
  · right
    change Absorb log zero _ (Point.digest r 50)
    rw [← linked rfl source.live]
    exact .step (header_logged 67 25 68 compress source.live (send 2 _ (by decide)))
      (.step (row_logged 68 9 compress source.live (send 3 _ (by decide)))
      (.step (row_logged 76 26 compress source.live (send 4 _ (by decide))) .done))

private theorem opaque_name (layout : History.Layout key) (gets : Arrays.checkGet key = true)
    (replay : SetupReplay arena params log) (good : ¬Bad log) (functional : Functional log)
    (producer : Produced key params log e) {arity : F} {name ty : Digest}
    (info : Absorb log zero [Point.header 67 arity, name, ty] e.info) :
    name = (blocks log e.address).getD 1 [] := by
  have tag : Kind.tag log e.info = 67 := by
    rw [Kind.tag, blocks_of_absorb good info]
    rfl
  obtain ⟨_, _, route, _, r, _, _, _, _, batch, compress, member, provider, rfl⟩ := producer
  rcases cases_of_listed provider.listed with fact | single | quot | grouped
  · rw [Kind.fact_interface replay good provider fact] at tag
    exact absurd tag (by decide)
  · obtain ⟨code, _, _, codeEq, opened⟩ :=
      Point.info_opening layout.points.theoremRow member provider single compress
    have eq : code = 67 := by
      rwa [Kind.tag, blocks_of_absorb good opened] at tag
    have opaqueAir : route.air = 204 := by
      rw [codeEq] at eq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at single
      rcases single with h | h | h | h <;> rw [h] at eq ⊢ <;>
        exact absurd eq (by decide)
    have addr := Point.address_opening member provider.active single layout.addresses compress
    rcases point_routes provider.listed single with rfl | rfl | rfl | rfl <;> try contradiction
    have sent := Point.emit_checked layout.points.theoremRow member provider.active
    have opaqueInfo : Absorb log zero
        [Point.header 67 (cell r.cur 32), Point.digest r 38, Point.digest r 113] _ :=
      .step (header_logged 67 32 161 compress provider.live (sent 28 _ (by decide)))
        (.step (row_logged 161 38 compress provider.live (sent 29 _ (by decide)))
        (.step (row_logged 169 113 compress provider.live (sent 30 _ (by decide))) .done))
    have same := (blocks_of_absorb good info).symm.trans (blocks_of_absorb good opaqueInfo)
    rw [blocks_of_absorb good addr]
    exact (List.cons.inj (List.cons.inj same).2).1
  · obtain ⟨i, rfl⟩ := Point.Quotient.route_cases provider.listed quot
    obtain ⟨_, opened⟩ := setup_info replay i
    rw [entry_info, Kind.tag, blocks_of_absorb good opened] at tag
    change (72 : F) = 67 at tag
    exact absurd tag (by decide)
  · have settled := GroupedExport.settled_of_functional batch layout.groupedExports
      layout.points.arrays gets member provider compress functional
    obtain ⟨_, _, ⟨_, _, _, opened⟩, _⟩ := GroupedExport.tagged_of_settled batch
      layout.groupedExports layout.points.arrays member provider
      (GroupedExport.columns_of_grouped provider.listed grouped) compress settled
    rw [Kind.tag, blocks_of_absorb good opened] at tag
    have disjoint : routes.all (fun t => decide (t.air ∈ [212,213,214,242] →
        GroupedExport.interfaceTag t ≠ 67)) = true := by decide
    exact (of_decide_eq_true (List.all_eq_true.mp disjoint route provider.listed) grouped tag).elim

/-- A rank-zero point import carries the produced address's name even
when neither the type nor the value is bound to an expression lookup. -/
theorem imported_name (batch : Batch key params pvs heights traces events)
    (layout : History.Layout key) (gets : Arrays.checkGet key = true)
    (checked : checkImports key = true) (replay : SetupReplay arena params log)
    (compress : UnitCompressLogged log events) (good : ¬Bad log) (functional : Functional log)
    (source : SourceRow key params events 27 id [] route a r out)
    (producer : Produced key params log (route.entry params r))
    (read : ((7, id :: kind :: tail), (1 : F)) ∈ events)
    (point : kind ∈ ([0, 1, 2, 3] : List F)) :
    ((kind :: tail).drop 7).take 8 = (blocks log (route.entry params r).address).getD 1 [] := by
  have air := import_air batch layout.importKinds source read point
  rw [import_slot_name batch layout.importKinds source air read]
  rcases import_opening checked source air compress with ⟨_, _, opened⟩ | info
  · rw [blocks_of_absorb good opened]
    rfl
  · exact opaque_name layout gets replay good functional producer info

end VLean.K.Slot.PointNames
