import Proof.K.History.Batch
import Proof.K.History.PrimitiveNames.Environment
import Proof.K.History.PublishedPins.Environment

/-! The shared assignment's setup names supply the literal and quotient
pin premises of `Batch.Reads` whenever their slots have published a type. -/

set_option autoImplicit false
namespace VLean.K.History
open Swirl Core Core.Admission Core.Families TermAdmission
open PublishedPins (SlotPins slotPins_of_history)

private theorem publishedPin_of_name {ids : Assignment} {log : J0.Log} {ds : List Declaration}
    {Γ : Context} {params : Array F} {start : Nat} {name : ConLeche.Name}
    {holds : Nat → Prop} (ok : Admitted ids log ds Γ)
    (pin : ids.name (ids.slot (ExportCore.paramDigest params start)) = name)
    (role : ∀ i, SlotPins Γ.1 i name → holds i) :
    Judgment.LiteralTyping.PublishedPin params (Judgment.references log ids.slot) Γ.1 start holds := by
  intro arity type rank typed
  let i := ids.slot (ExportCore.paramDigest params start)
  change Γ.1.constType i arity type rank at typed
  obtain ⟨declared, entry⟩ := (typeInHistory ok.reaches i).mp ⟨arity, type, rank, typed⟩
  have named := (ok.recorded.named entry).symm.trans pin
  exact role i (slotPins_of_history ok.reaches (named ▸ entry))

/-- The literal typing and expansion pins in `Batch.Reads.pins`. -/
theorem Admitted.pins_of_names {ids : Assignment} {log : J0.Log} {ds : List Declaration}
    {Γ : Context} {params : Array F} (ok : Admitted ids log ds Γ)
    (nat : ids.name (ids.slot (ExportCore.paramDigest params 528)) = ConLeche.natName)
    (zero : ids.name (ids.slot (ExportCore.paramDigest params 560)) = ConLeche.natZeroName)
    (succ : ids.name (ids.slot (ExportCore.paramDigest params 592)) = ConLeche.natSuccName)
    (string : ids.name (ids.slot (ExportCore.paramDigest params 688)) = ConLeche.stringName)
    (ofList : ids.name (ids.slot (ExportCore.paramDigest params 720)) = ConLeche.stringOfListName)
    (char : ids.name (ids.slot (ExportCore.paramDigest params 752)) = ConLeche.charName)
    (charOfNat : ids.name (ids.slot (ExportCore.paramDigest params 784)) = ConLeche.charOfNatName)
    (listNil : ids.name (ids.slot (ExportCore.paramDigest params 816)) = ConLeche.listNilName)
    (listCons : ids.name (ids.slot (ExportCore.paramDigest params 848)) = ConLeche.listConsName) :
    Judgment.LiteralTyping.Pins params (Judgment.references log ids.slot) Γ.1 :=
  ⟨publishedPin_of_name ok nat (fun _ facts => facts.nat rfl),
   publishedPin_of_name ok zero (fun _ facts => facts.zero rfl),
   publishedPin_of_name ok succ (fun _ facts => facts.succ rfl),
   publishedPin_of_name ok string (fun _ facts => facts.string rfl),
   publishedPin_of_name ok ofList (fun _ facts => facts.ofList rfl),
   publishedPin_of_name ok char (fun _ facts => facts.char rfl),
   publishedPin_of_name ok charOfNat (fun _ facts => facts.charOfNat rfl),
   publishedPin_of_name ok listNil (fun _ facts => facts.listNil rfl),
   publishedPin_of_name ok listCons (fun _ facts => facts.listCons rfl)⟩

/-- The three quotient address pins in `Batch.Reads.quotPins`. -/
theorem Admitted.quotPins_of_names {ids : Assignment} {log : J0.Log} {ds : List Declaration}
    {Γ : Context} {params : Array F} (ok : Admitted ids log ds Γ)
    (mk : ids.name (ids.slot (ExportCore.paramDigest params Judgment.Quotient.mkPin)) =
      ConLeche.quotMkName)
    (lift : ids.name (ids.slot (ExportCore.paramDigest params Judgment.Quotient.liftPin)) =
      ConLeche.quotLiftName)
    (ind : ids.name (ids.slot (ExportCore.paramDigest params Judgment.Quotient.indPin)) =
      ConLeche.quotIndName) :
    Judgment.Quotient.Pins params (Judgment.references log ids.slot) Γ.1 :=
  ⟨publishedPin_of_name ok mk (fun _ facts => facts.quotMk rfl),
   publishedPin_of_name ok lift (fun _ facts => facts.quotLift rfl),
   publishedPin_of_name ok ind (fun _ facts => facts.quotInd rfl)⟩

/-- The arithmetic rules read Boolean constructors and primitive classes
after obtaining the corresponding declaration type. -/
theorem Admitted.arithmetic_of_names {ids : Assignment} {log : J0.Log} {ds : List Declaration}
    {Γ : Context} {params : Array F} (ok : Admitted ids log ds Γ)
    (yes : ids.name (ids.slot (ExportCore.paramDigest params 624)) = ConLeche.boolTrueName)
    (no : ids.name (ids.slot (ExportCore.paramDigest params 656)) = ConLeche.boolFalseName)
    (pins : ∀ n < 15, ids.name (ids.slot (NatOp.pinDigest params n)) =
      (if n = 14 then ConLeche.natSuccName else primitiveName (n + 1))) :
    Judgment.Arithmetic.Pins params (Judgment.references log ids.slot) Γ.1 := by
  refine ⟨publishedPin_of_name ok yes (fun _ facts => facts.boolTrue rfl),
    publishedPin_of_name ok no (fun _ facts => facts.boolFalse rfl), ?_⟩
  intro cls start hit arity type rank typed
  have bound : cls < 15 := (List.getElem?_eq_some_iff.mp hit).1
  let i := ids.slot (ExportCore.paramDigest params start)
  change Γ.1.constType i arity type rank at typed
  obtain ⟨name, entry⟩ := (typeInHistory ok.reaches i).mp ⟨arity, type, rank, typed⟩
  have pinned := pins cls bound
  rw [NatOp.pinDigest, NatOp.pin, List.getD, hit, Option.getD_some] at pinned
  have named := (ok.recorded.named entry).symm.trans pinned
  exact natOpClass_of_mem_historyEntries ok.reaches bound (named ▸ entry)

end VLean.K.History
