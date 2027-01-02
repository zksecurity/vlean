import Proof.K.Slot.Kind.Point
import Proof.K.Slot.Kind.Grouped
import Proof.K.GroupedExport
import Proof.K.Point.Quotient.Export

/-! Binding the slot kind across a batch boundary. An ordinary family
member carries the role in the address and the kind in the interface.
A quotient part uses a distinguished address and interface. -/

set_option autoImplicit false
namespace VLean.K.Slot.Kind
open Swirl J0 Expressions ExportCore
open private cases_of_listed from Proof.K.Slot.Kind.Address
open private path8722 path8725 path8729 path8733 from Proof.EndToEnd.Readback.Pins.Address
open private entry_info setup_info from Proof.K.Point.Quotient.Export

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events out : List Event}
  {a : Air} {r : Frame} {route : Route} {e : Entry} {log : Log} {arena : Nat → Vector F 8}

noncomputable def packageKind (log : Log) (address : Digest) : F :=
  (if tag log address = 54 then 4 else 7) + ((blocks log address).headD []).getD 5 0

set_option maxRecDepth 20000 in
theorem quotient_kind (replay : SetupReplay arena params log) (good : ¬Bad log)
    (i : Fin 4) :
    packageKind log (paramDigest params (1392 + 32 * i.val)) = ofNat (7 + i.val) := by
  rw [packageKind, quotient_tag replay good, ite_eq_right (by decide)]
  fin_cases i
  · change 7 + ((blocks log (paramDigest params (16 * 87))).headD []).getD 5 0 = ofNat (7 + 0)
    rw [root_digest replay (i := 87) (node := 8722) (by rfl), path8722 replay good]; rfl
  · change 7 + ((blocks log (paramDigest params (16 * 89))).headD []).getD 5 0 = ofNat (7 + 1)
    rw [root_digest replay (i := 89) (node := 8725) (by rfl), path8725 replay good]; rfl
  · change 7 + ((blocks log (paramDigest params (16 * 91))).headD []).getD 5 0 = ofNat (7 + 2)
    rw [root_digest replay (i := 91) (node := 8729) (by rfl), path8729 replay good]; rfl
  · change 7 + ((blocks log (paramDigest params (16 * 93))).headD []).getD 5 0 = ofNat (7 + 3)
    rw [root_digest replay (i := 93) (node := 8733) (by rfl), path8733 replay good]; rfl

theorem interface_role (listed : route ∈ routes)
    (grouped : route.air ∈ [212,213,214,242]) :
    GroupedExport.interfaceTag route = 4 + groupedRole route + 64 := by
  have inv : routes.all (fun r => decide (r.air ∈ [212,213,214,242] →
      GroupedExport.interfaceTag r = 4 + groupedRole r + 64)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp inv route listed) grouped

theorem grouped_interface (batch : Batch key params pvs heights traces events)
    (addresses : checkBlockAddresses key = true)
    (interfaces : GroupedExport.checkInventory key = true)
    (arrays : Arrays.checkInventory key = true) (gets : Arrays.checkGet key = true)
    (replay : SetupReplay arena params log) (compress : UnitCompressLogged log events)
    (good : ¬Bad log) (functional : Functional log) (member : a ∈ key.circuit.airs)
    {bus : Nat} {index : F} {core : Digest}
    (provider : ExportCore.ProviderRow route a params r out events bus index core)
    (grouped : route.air ∈ [212,213,214,242]) :
    tag log (route.entry params r).info = packageKind log (route.entry params r).address + 64 := by
  have settled := GroupedExport.settled_of_functional batch interfaces arrays gets
    member provider compress functional
  obtain ⟨_, _, ⟨_, _, _, info⟩, _⟩ := GroupedExport.tagged_of_settled batch interfaces arrays
    member provider (GroupedExport.columns_of_grouped provider.listed grouped) compress settled
  obtain ⟨_, _, address⟩ :=
    grouped_address_opening addresses member provider.active grouped replay compress
  rw [packageKind, tag, tag, blocks_of_absorb good info, blocks_of_absorb good address]
  exact interface_role provider.listed grouped

theorem produced_interface (addresses : checkBlockAddresses key = true)
    (points : Point.checkAddresses key = true)
    (interfaces : GroupedExport.checkInventory key = true)
    (arrays : Arrays.checkInventory key = true) (gets : Arrays.checkGet key = true)
    (replay : SetupReplay arena params log) (good : ¬Bad log)
    (functional : Functional log) (source : Produced key params log e)
    (package : tag log e.address ∈ ([54,56] : List F)) :
    tag log e.info = packageKind log e.address + 64 ∨
      tag log e.info = 72 ∨ tag log e.info = 73 := by
  obtain ⟨_, _, route, _, r, _, _, _, _, batch, compress, member, provider, rfl⟩ := source
  rcases cases_of_listed provider.listed with fact | single | quot | block
  · exact .inr (.inr (fact_interface replay good provider fact))
  · rw [point_address_tag compress good points member provider.active single] at package
    simp at single
    rcases single with h | h | h | h <;> rw [h] at package <;> exact absurd package (by decide)
  · right; left
    obtain ⟨i, rfl⟩ := Point.Quotient.route_cases provider.listed quot
    obtain ⟨_, info⟩ := setup_info replay i
    rw [entry_info, tag, blocks_of_absorb good info]
    rfl
  · exact .inl (grouped_interface batch addresses interfaces arrays gets replay compress good
      functional member provider block)

open private not_fact from Proof.K.Slot.Kind.Point

/-- Both origins of a slot record give the same kind for a block member
or a quotient part, without requiring the import to expose its type. -/
theorem package_kind (batch : Batch key params pvs heights traces events)
    (inv : Judgment.DeclarationInventory key)
    (importChecks : checkImports key = true)
    (addresses : checkBlockAddresses key = true) (slots : checkGroupedSlots key = true)
    (points : Point.checkAddresses key = true)
    (interfaces : GroupedExport.checkInventory key = true)
    (arrays : Arrays.checkInventory key = true) (gets : Arrays.checkGet key = true)
    (quotients : Point.Quotient.checkInventory key = true)
    (ranks : Judgment.Constants.checkDeclarationRanks key = true)
    (routing : Judgment.Routing key params pvs traces events)
    (replay : SetupReplay arena params log) (compress : UnitCompressLogged log events)
    (good : ¬Bad log) (functional : Functional log)
    (imports : ImportsBacked log (Produced key params log) events)
    {id kind : F} {tail : List F}
    (slot : ((7, id :: kind :: tail), (1 : F)) ∈ events)
    (package : tag log (Address.read traces id) ∈ ([54,56] : List F)) :
    kind = packageKind log (Address.read traces id) := by
  obtain ⟨_, _, declared⟩ := owner batch inv.owner slot
  obtain ⟨route, a, r, out, addr, _, origin⟩ :=
    declared.source batch inv.sources replay compress good imports
  rw [addr] at package ⊢
  rcases origin with ⟨_, src, producer⟩ | ⟨_, src⟩
  · rcases import_kind batch importChecks inv.interfaces compress good
        (RecChain.recChain batch inv.chains compress) src slot with
      ⟨small, info⟩ | ⟨i, pin, eq⟩
    · have h := produced_interface addresses points interfaces arrays gets replay good
        functional producer package
      rw [info] at h
      rcases h with same | quot | fact
      · exact add_right_cancel same
      · have : kind = 8 := add_right_cancel (b := (64 : F)) quot
        rw [this] at small
        exact absurd small (by decide)
      · have : kind = 9 := add_right_cancel (b := (64 : F)) fact
        rw [this] at small
        exact absurd small (by decide)
    · rw [pin, quotient_kind replay good, eq]
  · rcases cases_of_listed src.active.listed with fact | single | quot | block
    · exact (not_fact src.listed fact).elim
    · rw [point_address_tag compress good points src.member src.active single] at package
      simp at single
      rcases single with h | h | h | h <;> rw [h] at package <;> exact absurd package (by decide)
    · obtain ⟨i, rfl⟩ := Point.Quotient.route_cases src.active.listed quot
      have prem := Point.Quotient.premises_of_provider quotients ranks batch routing src.member src.active
      have sent := prem.own
      have sid : cell r.cur 19 = id := src.slot
      rw [sid] at sent
      obtain ⟨_, balance, ext⟩ := batch.balance
      have same := Stores.lookup_agree batch.decoded batch.stores batch.evaluation balance ext
        (by decide) slot sent
      have eq : kind = cell r.cur 20 := (List.cons.inj same).1
      rw [eq, prem.ownKind, Point.Quotient.entry_address, ← Point.Quotient.member_address replay]
      exact (quotient_kind replay good i).symm
    · obtain ⟨_, _, opened⟩ :=
        grouped_address_opening addresses src.member src.active block replay compress
      have head : tag log (route.entry params r).address = 54 := by
        rw [tag, blocks_of_absorb good opened]; rfl
      rw [packageKind, ite_eq_left head]
      rw [← src.slot] at slot
      exact grouped_kind batch addresses slots src.member src.active block replay compress good slot

end VLean.K.Slot.Kind
