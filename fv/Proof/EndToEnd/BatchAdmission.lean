import Proof.Families.NestedPublicContextFold
import Proof.EndToEnd.PointHistory
import Proof.EndToEnd.Readback.History
import Proof.K.Point.Prefix
import Proof.K.Point.QuotientKind

/-! From the provider selected by a consumer opening to the admission
history. The type translation uses the consumer digest. The proof term
comes entirely from the checked K batch. -/

set_option autoImplicit false
namespace VLean.EndToEnd
open Core.Admission TermAdmission CoreSoundness PublicRename Swirl
open Core.Families (Context Closed)
open K.Judgment (decoder references)
open J0.Encoding (logOf)
attribute [local irreducible] K.setupParams Encoder.encode Encoder.axiomAddress

theorem StatementOpening.matched_of_batch {key : OracleCircuit}
    {params : Array F} {p : Equiv.Perm Block} {seen : Finset Block} {w : Witness}
    {imports exports : Digest} {events : List Event} {trace : Trace}
    {c : Claim} {route : K.ExportCore.Route} {air : Air}
    {r : Frame} {out : List Event} {bus : Nat} {index : F} {core : J0.Digest}
    {slot : J0.Digest → Nat}
    {Γ : Context} {prior : List Declaration} {names : ConLeche.Name → ConLeche.Name}
    (statement : StatementOpening p seen c (route.entry params r))
    (keyOk : AdmissionKey key) (inventory : K.Judgment.Inventory key)
    (batch : K.CheckedBatch key params p seen w imports exports events trace)
    (member : air ∈ key.circuit.airs)
    (provider : K.ExportCore.ProviderRow route air params r out events bus index core)
    (dynamic : route.air ∈ [201, 202, 203, 204, 212, 213, 214, 242])
    (setup : ∃ start finish, (some params, finish) ∈
      support ((simulateQ (forward p) K.setupParams).run start) ∧ finish ⊆ seen)
    (good : ¬J0.Bad (logOf p seen))
    (imported : ∀ i ∈ K.importRowIndices trace, K.Backed (logOf p seen)
      (K.Judgment.EntryMeaning Γ (references (logOf p seen) slot) (logOf p seen))
      (K.importRowCore trace i))
    (eager : ∀ {i address}, ((28, i :: address), (1 : F)) ∈ events →
      Γ.1.eagerReduce (slot address) = true → address = K.ExportCore.paramDigest params 912)
    (pins : K.Judgment.LiteralTyping.Pins params (references (logOf p seen) slot) Γ.1)
    (arithmetic : K.Judgment.Arithmetic.Pins params (references (logOf p seen) slot) Γ.1)
    (quotPins : K.Judgment.Quotient.Pins params (references (logOf p seen) slot) Γ.1)
    (primitives : K.NatOp.AddressAgrees params slot Γ.1 w.traces)
    (declarationReads : K.Judgment.Stuck.ReadsDeclarations Γ
      (decoder key params events slot w.traces) events)
    (universes : K.Judgment.RedProj.ReadsUniverseCount Γ.2.toDeclarations
      (decoder key params events slot w.traces) events)
    (ctor : ∀ {i kind tail}, ((7, i :: kind :: tail), (1 : F)) ∈ events →
      Γ.1.kind ((decoder key params events slot w.traces).slot i) = .ctorSlot → kind = 5)
    (kinds : K.Judgment.Equality.SlotKinds Γ.1 (decoder key params events slot w.traces) events)
    (recursors : K.Judgment.Iota.ReadsRules Γ (decoder key params events slot w.traces) w.traces events)
    (axioms : K.Point.Axiom.checkInventory key = true)
    (bodies : K.Point.Definition.checkInventory key = true)
    (stages : K.Slot.Staged.checkInventory key = true)
    (earlier : K.Point.InPrefix key params events
      ((decoder key params events slot w.traces).reading w.traces) prior (K.Ranks.parentRank r).val)
    (blocks : K.Judgment.LocalTypes key params w.publicValues w.traces events
      (decoder key params events slot w.traces) Γ (logOf p seen) (K.Ranks.parentRank r).val
      (fun i => i ∈ [211,212,213,214,242]))
    (published : K.Judgment.Grouped.Published (decoder key params events slot w.traces) Γ.1 events)
    (previous : Admits prior Γ) (standard : StandardAxiomsOnly prior)
    (fresh : Fresh Γ (slot (route.entry params r).address))
    (name : ∀ prev ∈ prior, ∀ old ∈ prev.constants, c.target.name ≠ old.2)
    (fixed : names c.target.name = c.target.name)
    (distinct : Function.Injective slot)
    (shared : SharedNames (logOf p seen) c slot prior names)
    (context : ∀ k ∈ ConLeche.constantsOf c.context,
      ∃ source ∈ ConLeche.constantsOf
        (translate (.point (((decoder key params events slot w.traces).reading w.traces).theoremDecl r c.target.name) :: prior)),
        ConstantMatch names source k) :
    MatchedAdmittedClaim names c := by
  obtain ⟨_, _, setupRun, le⟩ := setup
  obtain ⟨_, replay⟩ := K.ExportCore.setupReplay_of_mem_support setupRun le
  have pinLayout := K.NatOp.pins_of_mem_support setupRun
  obtain ⟨selected, columns, requests⟩ :=
    statement.admission keyOk member provider dynamic replay batch.logged good
  have evaluated := batch.expressionBatch keyOk.toKeyChecks keyOk.stores
  have store := K.Judgment.storeFacts_of_batch inventory evaluated replay batch.logged good slot
  have boundary : ∀ e ∈ w.providers.map (providerEvent p key), e.1.1 = 2 := by
    intro e he
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp he
    exact keyOk.compressBus
  have providers := requests.judgment_providers keyOk.decoded keyOk.judgments
    batch.evaluation batch.balance boundary
  have records := requests.store_rows keyOk.decoded keyOk.stores
    batch.evaluation batch.balance boundary
  have descent := (provider.active.theorem_admission_rank_descent keyOk.point keyOk.parent
    keyOk.children member selected evaluated.bounds providers.matched).2
  have address : K.Address.read w.traces (cell r.cur 30) = (route.entry params r).address := by
    have eq := K.Address.read_slot (id := cell r.cur 30) (fields := L.cols r.cur 31 23)
      evaluated requests.slot
    exact eq.trans (requests.address.symm.trans (provider.active.theorem_address selected).symm)
  rw [← address] at fresh
  have closed := requests.closed evaluated keyOk.slots keyOk.expressions store.agrees
  have types := @FamilySoundness.NestedPublicContextFold.admits_slotType _ _ previous
  have points : K.Point.Checks key :=
    ⟨axioms, bodies, keyOk.point, keyOk.parent, keyOk.slots, keyOk.expressions,
      inventory.levels, inventory.arrays, keyOk.judgments, keyOk.children⟩
  have rows := (K.Judgment.judgments_of_batch keyOk.toKeyChecks keyOk.core
    inventory evaluated replay batch.logged good
    store (batch.imported keyOk.toKeyChecks imported) eager pins arithmetic
    quotPins (K.Point.quotientKinds previous)
    ⟨decoder key params events slot w.traces, rfl⟩
    (K.Judgment.LiteralTyping.ReadsSlotType.of_published types)
    (K.NatOp.readsNatOp_of_addresses evaluated inventory.primitives pinLayout
      (fun i => congrFun store.slots i) primitives)
    (declarationReads.atCut evaluated inventory.projection) universes ctor kinds recursors.atCut
    (earlier.localTypes previous points stages evaluated rfl blocks)
    (earlier.localValues previous rfl)
    (K.Judgment.Grouped.readsPrimitive evaluated inventory.primitives pinLayout
      store.slots arithmetic published)).1
  obtain ⟨_, _, _, _, _, _, _, _, run, _, iface, _⟩ := statement
  have info := (provider.theorem_preimages keyOk.point member selected batch.logged).2
  rw [iface] at info
  have translated := shared.target_type
    (point := ((decoder key params events slot w.traces).reading w.traces).theoremDecl r c.target.name)
    run good distinct previous fresh info (store.external.closed requests.typeHash).eq
    (rows.check descent.typeCheck providers.typeCheck) closed.1.1
  exact columns.matched providers descent records (evaluated.readsSort (decoder key params events slot w.traces) store.zero)
    rows previous standard fresh name closed.1 closed.2
    fixed translated context

end VLean.EndToEnd
