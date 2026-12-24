import Proof.K.Point.Quotient.Setup
import Proof.K.Judgment.Batch

/-! Term admission for the four ExportCore providers of AIR 211.
The setup replay and the actual hash requests identify the frozen templates.
Earlier declaration observations are used only for the two ConstType
premises, with strict descent to the matched declarations. -/

set_option autoImplicit false
namespace VLean.K.Point.Quotient

open Swirl Core Core.Families Core.Admission Core.Admission.QuotientPackage
open Expressions ExportCore Judgment

/-- Only the meanings of prior declaration slots are needed. The slot-store
tag is consumed at the unit read and after the declaration is available. -/
def ReadsInductiveSlot (Γ : Context) (d : Decoders) (traces : List (Option Trace))
    (events : List Event) : Prop :=
  ∀ {id u ty : F} {tail : List F} {rank : Nat},
    ((7, id :: 4 :: u :: ty :: tail), (1 : F)) ∈ events →
    Γ.1.constType (d.slot id) 1 (readExpr d traces ty) rank →
    Γ.2.isInd (d.slot id) = true

/-- The canonical naming map comes from the declaration history. Quot and
Quot.mk in the templates are constants at the indicated setup addresses.
Only lift has a separate ConstType request for Quot.mk. -/
structure PinnedNames (params : Array F) (slot : J0.Digest → Nat)
    (canonical : Nat → Option ConLeche.Name) (i : Fin 4) : Prop where
  equality : canonical (slot (paramDigest params eqPin)) = some ConLeche.eqName
  former : part i ≠ .former →
    canonical (slot (paramDigest params formerPin)) = some ConLeche.quotName
  constructor : part i = .lift ∨ part i = .ind →
    canonical (slot (paramDigest params Judgment.Quotient.mkPin)) = some ConLeche.quotMkName

/-- The lift-only observations on the prior constructor declaration. -/
def ReadsLiftCtor (params : Array F) (Γ : Context) (d : Decoders)
    (traces : List (Option Trace)) (events : List Event) : Prop :=
  ∀ {id u ty : F} {tail : List F} {rank : Nat},
    ((28, id :: paramDigest params Judgment.Quotient.mkPin), (1 : F)) ∈ events →
    ((7, id :: 8 :: u :: ty :: tail), (1 : F)) ∈ events →
    Γ.1.constType (d.slot id) 1 (readExpr d traces ty) rank →
    Γ.1.kind (d.slot id) = .quotMkSlot ∧ Γ.1.slotType (d.slot id) = readExpr d traces ty

theorem ReadsInductiveSlot.of_declarations {Γ : Context} {d : Decoders}
    {traces : List (Option Trace)} {events : List Event}
    (reads : Stuck.ReadsDeclarations Γ d events) : ReadsInductiveSlot Γ d traces events :=
  fun record _ => reads.inductiveSlot record

theorem ReadsLiftCtor.of_pins {params : Array F} {Γ : Context} {d : Decoders}
    {traces : List (Option Trace)} {events : List Event}
    (pins : Judgment.Quotient.ReadsPins params d Γ.1 events)
    (kind : Judgment.Quotient.ReadsMkKind Γ.1)
    (types : LiteralTyping.ReadsSlotType Γ.1 d traces events) :
    ReadsLiftCtor params Γ d traces events :=
  fun address record declared =>
    ⟨kind _ (pins.constructorPin.read address declared), types record declared⟩

/-- A route's gate is its admission selector. The route case split proves
that this selector is in range for every AIR 211 ExportCore route. -/
def selector (route : Route) : Fin 4 := Fin.ofNat 4 route.gateCol

@[simp] theorem selector_route (i : Fin 4) : selector (admissionRoute i) = i :=
  Fin.ext (Nat.mod_eq_of_lt i.isLt)

/-- The row supplies the new declaration, the Eq prerequisite, and lift's
constructor lookup. Template-only references use the common address map. -/
def entry (params : Array F) (d : Decoders) (slot : J0.Digest → Nat) (i : Fin 4)
    (r : Frame) : QuotientEntry :=
  ⟨d.slot (cell r.cur 19), part i, d.slot (cell r.cur 43), slot (paramDigest params formerPin),
    if i.val = 2 then d.slot (cell r.cur 67) else slot (paramDigest params Judgment.Quotient.mkPin)⟩

private theorem part_lift_iff (i : Fin 4) : part i = .lift ↔ i.val = 2 := by
  fin_cases i <;> decide

theorem DeclarationRequest.observed {key : OracleCircuit} {params : Array F}
    {pvs : List (Array F)} {heights : List (Option Nat)} {traces : List (Option Trace)}
    {events : List Event} {d : Decoders} {Γ : Context} {limit : Nat} {id kind arity ty rank : F}
    (req : DeclarationRequest key params traces events limit id kind arity ty rank)
    (batch : Batch key params pvs heights traces events)
    (earlier : Constants.ReadsConstType key params pvs traces events d Γ limit)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ limit) :
    Γ.1.constType (d.slot id) 1 (readExpr d traces ty) rank.val := by
  obtain ⟨_, slot⟩ := req.slot
  obtain ⟨_, _, found⟩ := LiteralTyping.slotRow batch slot
  exact earlier req.request found req.matched req.earlier (ih.mono (Nat.le_of_lt req.earlier))

end VLean.K.Point.Quotient

namespace VLean.K.ExportCore

open Swirl Core Core.Families Core.Admission Core.Admission.QuotientPackage Expressions Point
open Point.Quotient (selector admissionRoute part parentRank)

/-- An actual active quotient route admits its decoded entry in the context
preceding its rank. The type is recovered from the expression hash request,
and the only Check used is the provider matched to the row's unit request. -/
theorem ActiveRow.quotient_step {key : OracleCircuit} {params : Array F}
    {pvs : List (Array F)} {heights : List (Option Nat)} {traces : List (Option Trace)}
    {route : Route} {a : Air} {r : Frame} {out events : List Event} {Γ : Context}
    {log : J0.Log} {arena : Nat → Vector F 8} {slot : J0.Digest → Nat}
    {d : Decoders} {canonical : Nat → Option ConLeche.Name}
    (inventory : Point.Quotient.checkInventory key = true)
    (judgments : JudgmentRouting.checkInventory key = true)
    (ranks : Ranks.checkProviderInventory key = true)
    (declarations : Judgment.Constants.checkDeclarationRanks key = true)
    (batch : Expressions.Batch key params pvs heights traces events)
    (member : a ∈ key.circuit.airs)
    (provider : ActiveRow route a params r out events)
    (admission : route.air = 211)
    (replay : SetupReplay arena params log) (good : ¬J0.Bad log)
    (store : Judgment.StoreFacts d (Judgment.references log slot) log traces events)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ
      (parentRank (selector route) r).val)
    (earlier : Judgment.Constants.ReadsConstType key params pvs traces events d Γ
      (parentRank (selector route) r).val)
    (inductiveSlot : Point.Quotient.ReadsInductiveSlot Γ d traces events)
    (liftCtor : part (selector route) = .lift →
      Point.Quotient.ReadsLiftCtor params Γ d traces events)
    (names : Point.Quotient.PinnedNames params slot canonical (selector route))
    (fresh : Fresh Γ (slot (route.entry params r).address)) :
    let entry := Point.Quotient.entry params d slot (selector route) r
    QuotientStep canonical Γ entry (publishQuotient Γ entry) := by
  obtain ⟨i, rfl⟩ := Point.Quotient.route_cases provider.listed admission
  simp only [Point.Quotient.selector_route] at ih earlier liftCtor names ⊢
  let entry := Point.Quotient.entry params d slot i r
  change QuotientStep canonical Γ entry (publishQuotient Γ entry)
  have premises := Point.Quotient.premises_of_provider inventory declarations batch
    (Judgment.Routing.of_batch batch judgments ranks) member provider
  have ownAddress := Address.read_slot batch premises.own
  have rowAddress : (L.cols r.cur 20 23).drop 15 = (Limbs.row 35).read params r := by
    rw [read_row]
    rfl
  have ownSlot : entry.index = slot ((admissionRoute i).entry params r).address := by
    change d.slot (cell r.cur 19) = _
    rw [congrFun store.slots, Function.comp_apply, ownAddress, rowAddress, premises.address,
      Point.Quotient.member_address replay, Point.Quotient.entry_address]
    rfl
  have eqSlot : slot (paramDigest params Point.Quotient.eqPin) = entry.eqIndex :=
    store.external.address premises.eqAddress
  have ctorSlot : i.val = 2 → slot (paramDigest params Judgment.Quotient.mkPin) = entry.ctor := by
    intro on
    simpa only [entry, Point.Quotient.entry, on, ite_true, Judgment.references] using
      store.external.address (premises.ctorAddress on)
  obtain ⟨eqPinned, typePinned⟩ := Point.Quotient.pinned_types replay good
    (Judgment.references log slot) rfl rfl i
  have eqRead := (store.external.closed premises.eqHash).unique eqPinned
  have typeRead := (store.external.closed premises.typeHash).unique typePinned
  change readExpr d traces (cell r.cur 22) = template
    (slot (paramDigest params Point.Quotient.eqPin)) entry.former
    (slot (paramDigest params Judgment.Quotient.mkPin)) entry.part at typeRead
  rw [eqSlot] at typeRead
  have templateRead : readExpr d traces (cell r.cur 22) =
      template entry.eqIndex entry.former entry.ctor entry.part := by
    by_cases on : i.val = 2
    · simpa only [ctorSlot on] using typeRead
    · simpa only [entry, Point.Quotient.entry, on, ite_false] using typeRead
  have eqDeclared := premises.equality.observed batch earlier ih
  obtain ⟨_, eqRecord⟩ := premises.equality.slot
  refine .admit (ownSlot.symm ▸ fresh) (inductiveSlot eqRecord eqDeclared)
    (eqSlot ▸ names.equality) ⟨_, eqRead ▸ eqDeclared⟩ names.former ?_ ?_ ?_
  · intro ind
    have off : i.val ≠ 2 := by
      intro on
      have lift := (Point.Quotient.part_lift_iff i).mpr on
      exact (by decide : Part.ind ≠ Part.lift) (ind.symm.trans lift)
    simpa only [entry, Point.Quotient.entry, off, ite_false] using names.constructor (.inr ind)
  · have checked := ih.check premises.typeCheck.1 premises.typeCheck.2
    change Check Γ.1 Γ.2 (readExpr d traces (cell r.cur 22))
      (readExpr d traces (cell r.cur 10)) at checked
    exact ⟨_, templateRead ▸ checked⟩
  · intro lift
    have on := (Point.Quotient.part_lift_iff i).mp lift
    have req := premises.liftCtor on
    have declared := req.observed batch earlier ih
    obtain ⟨_, record⟩ := req.slot
    obtain ⟨kind, type⟩ := liftCtor lift (premises.ctorAddress on) record declared
    have index : entry.ctor = d.slot (cell r.cur 67) := by
      simp only [entry, Point.Quotient.entry, on, ite_true]
    exact ⟨ctorSlot on ▸ names.constructor (.inl lift), index.symm ▸ kind,
      ⟨_, index.symm ▸ (type.symm ▸ declared)⟩⟩

end VLean.K.ExportCore

#print axioms VLean.K.ExportCore.ActiveRow.quotient_step
