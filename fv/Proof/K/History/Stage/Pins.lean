import Proof.K.History.Stage.Pins.Entries

/-! The setup pins at each stage of a family's formation. The fixed
columns of the block suffice, whichever types have been published. These
facts are inputs to the family step and do not assume that step.

The reserved history `h` only classifies the block. It need not be the
canonical history of the declarations admitted before. -/

set_option autoImplicit false
namespace VLean.K.History.Stage
open Swirl Core Core.Admission Core.Families TermAdmission
open EndToEnd.Pins (Named)
open PublishedPins (SlotPins slotPins_of_history)
open private SlotPins.of_columns from Proof.K.History.PublishedPins.Environment

variable {ids : Assignment} {params : Array F} {log : J0.Log} {ds : List Declaration}
  {Γ : Context} {arity : Nat → Nat} {B : Core.Families.Block} {es : List Core.Families.Entry}
  {h : Reserved.History}

local notation "Δ" => (withTypes (base Γ ids params log arity) B (Reserved.roles h) es)

private theorem unlisted {i : Nat} (fresh : ∀ e ∈ B.entries, Fresh Γ e.constant.index)
    (typed : HasType Γ i) : B.entries.find? (fun e => e.constant.index == i) = none := by
  obtain ⟨u, t, q, old⟩ := typed
  refine List.find?_eq_none.mpr fun e mem hit => ?_
  exact fresh e mem u t q (beq_iff_eq.mp hit ▸ old)

/-- The primitive classes at a stage are exactly the temporary classes. -/
theorem natOpClass (setup : Setup params log) (named : Named params ids)
    (bound : Point.BoundFamily log (Judgment.references log ids.slot) B)
    (labels : ∀ e ∈ B.entries, ids.name e.constant.index = e.constant.name)
    (auth : ∀ e ∈ B.entries, e.constant.name ∈ Reserved.protectedNames →
      Reserved.blockMatches h B = true)
    (fresh : ∀ e ∈ B.entries, Fresh Γ e.constant.index) :
    (Δ).1.natOpClass = (temporary Γ ids params log arity).1.natOpClass := by
  funext i
  cases found : B.entries.find? (fun e => e.constant.index == i) with
  | none => simp [withTypes, found, base]
  | some e =>
    have mem := List.mem_of_find?_eq_some found
    have same : e.constant.index = i :=
      beq_iff_eq.mp (List.find?_some (p := fun v : Core.Families.Entry => v.constant.index == i) found)
    have untyped : ¬HasType Γ i := by
      rintro ⟨u, t, q, old⟩
      exact fresh e mem u t q (same ▸ old)
    simp only [withTypes, found, Option.map_some, Option.getD_some, temporary, ite_eq_right untyped]
    rw [entry_class setup named bound labels auth mem, same]

/-- The assigned name of any slot typed at a stage fixes its literal,
Boolean and quotient observations. -/
theorem slotPins (setup : Setup params log) (named : Named params ids) (ok : Admitted ids log ds Γ)
    (bound : Point.BoundFamily log (Judgment.references log ids.slot) B)
    (labels : ∀ e ∈ B.entries, ids.name e.constant.index = e.constant.name)
    (auth : ∀ e ∈ B.entries, e.constant.name ∈ Reserved.protectedNames →
      Reserved.blockMatches h B = true)
    (fresh : ∀ e ∈ B.entries, Fresh Γ e.constant.index) (inside : es ⊆ B.entries)
    {i : Nat} (typed : HasType Δ i) : SlotPins (Δ).1 i (ids.name i) := by
  obtain ⟨u, t, q, old | ⟨e, mem, same, _⟩⟩ := typed
  · have known : HasType Γ i := ⟨u, t, q, old⟩
    obtain ⟨name, entry⟩ := (typeInHistory ok.reaches i).mp known
    have off := unlisted fresh known
    rw [ok.recorded.named entry]
    apply SlotPins.of_columns (slotPins_of_history ok.reaches entry) <;>
      simp [withTypes, off, base, temporary, known]
  · cases found : B.entries.find? (fun v => v.constant.index == i) with
    | none => exact absurd (List.find?_eq_none.mp found e (inside mem)) (by simp [same])
    | some v =>
      have index : v.constant.index = i :=
        beq_iff_eq.mp (List.find?_some (p := fun v : Core.Families.Entry => v.constant.index == i) found)
      rw [← index, labels v (List.mem_of_find?_eq_some found), index]
      exact entry_pins setup named bound labels auth found

private theorem publishedPin {env : Environment} {start : Nat} {name : ConLeche.Name}
    {holds : Nat → Prop}
    (pins : ∀ {i arity type rank}, env.constType i arity type rank → SlotPins env i (ids.name i))
    (pin : ids.name (ids.slot (ExportCore.paramDigest params start)) = name)
    (role : ∀ i, SlotPins env i name → holds i) :
    Judgment.LiteralTyping.PublishedPin params (Judgment.references log ids.slot) env start holds :=
  fun typed => role _ (pin ▸ pins typed)

theorem literalPins (setup : Setup params log) (named : Named params ids) (ok : Admitted ids log ds Γ)
    (bound : Point.BoundFamily log (Judgment.references log ids.slot) B)
    (labels : ∀ e ∈ B.entries, ids.name e.constant.index = e.constant.name)
    (auth : ∀ e ∈ B.entries, e.constant.name ∈ Reserved.protectedNames →
      Reserved.blockMatches h B = true)
    (fresh : ∀ e ∈ B.entries, Fresh Γ e.constant.index) (inside : es ⊆ B.entries) :
    Judgment.LiteralTyping.Pins params (Judgment.references log ids.slot) (Δ).1 := by
  let _ : NeZero Slot.Reserved.pinCount := ⟨by decide⟩
  have pins : ∀ {i u t q}, (Δ).1.constType i u t q → SlotPins (Δ).1 i (ids.name i) :=
    fun typed => slotPins setup named ok bound labels auth fresh inside ⟨_, _, _, typed⟩
  exact ⟨publishedPin pins (named 0) (fun _ facts => facts.nat rfl),
    publishedPin pins (named 1) (fun _ facts => facts.zero rfl),
    publishedPin pins (named 2) (fun _ facts => facts.succ rfl),
    publishedPin pins (named 5) (fun _ facts => facts.string rfl),
    publishedPin pins (named 6) (fun _ facts => facts.ofList rfl),
    publishedPin pins (named 7) (fun _ facts => facts.char rfl),
    publishedPin pins (named 8) (fun _ facts => facts.charOfNat rfl),
    publishedPin pins (named 9) (fun _ facts => facts.listNil rfl),
    publishedPin pins (named 10) (fun _ facts => facts.listCons rfl)⟩

theorem quotientPins (setup : Setup params log) (named : Named params ids) (ok : Admitted ids log ds Γ)
    (bound : Point.BoundFamily log (Judgment.references log ids.slot) B)
    (labels : ∀ e ∈ B.entries, ids.name e.constant.index = e.constant.name)
    (auth : ∀ e ∈ B.entries, e.constant.name ∈ Reserved.protectedNames →
      Reserved.blockMatches h B = true)
    (fresh : ∀ e ∈ B.entries, Fresh Γ e.constant.index) (inside : es ⊆ B.entries) :
    Judgment.Quotient.Pins params (Judgment.references log ids.slot) (Δ).1 := by
  let _ : NeZero Slot.Reserved.pinCount := ⟨by decide⟩
  have pins : ∀ {i u t q}, (Δ).1.constType i u t q → SlotPins (Δ).1 i (ids.name i) :=
    fun typed => slotPins setup named ok bound labels auth fresh inside ⟨_, _, _, typed⟩
  exact ⟨publishedPin pins (named 28) (fun _ facts => facts.quotMk rfl),
    publishedPin pins (named 29) (fun _ facts => facts.quotLift rfl),
    publishedPin pins (named 30) (fun _ facts => facts.quotInd rfl)⟩

theorem arithmeticPins (setup : Setup params log) (named : Named params ids) (ok : Admitted ids log ds Γ)
    (bound : Point.BoundFamily log (Judgment.references log ids.slot) B)
    (labels : ∀ e ∈ B.entries, ids.name e.constant.index = e.constant.name)
    (auth : ∀ e ∈ B.entries, e.constant.name ∈ Reserved.protectedNames →
      Reserved.blockMatches h B = true)
    (fresh : ∀ e ∈ B.entries, Fresh Γ e.constant.index) (inside : es ⊆ B.entries) :
    Judgment.Arithmetic.Pins params (Judgment.references log ids.slot) (Δ).1 := by
  let _ : NeZero Slot.Reserved.pinCount := ⟨by decide⟩
  have pins : ∀ {i u t q}, (Δ).1.constType i u t q → SlotPins (Δ).1 i (ids.name i) :=
    fun typed => slotPins setup named ok bound labels auth fresh inside ⟨_, _, _, typed⟩
  refine ⟨publishedPin pins (named 3) (fun _ facts => facts.boolTrue rfl),
    publishedPin pins (named 4) (fun _ facts => facts.boolFalse rfl), ?_⟩
  intro cls start hit _ _ _ _
  let slot := ids.slot (ExportCore.paramDigest params start)
  change (Δ).1.natOpClass slot = cls + 1
  rw [natOpClass setup named bound labels auth fresh]
  by_cases old : HasType Γ slot
  · obtain ⟨_, _, _, typed⟩ := old
    have prior := (ok.arithmetic_of_names (params := params) (named 3) (named 4)
      named.primitive).operator hit typed
    simp only [temporary, ite_eq_left (show HasType Γ slot from ⟨_, _, _, typed⟩)]
    exact prior
  · have lt : cls < 15 := (List.getElem?_eq_some_iff.mp hit).1
    simp only [temporary, ite_eq_right old]
    apply NatOp.classOf_pin setup.pins lt
    rw [ids.address_slot, NatOp.pinDigest, NatOp.pin, List.getD, hit, Option.getD_some]

end VLean.K.History.Stage
