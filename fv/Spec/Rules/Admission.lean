/-
Declaration and block admission, quotient admission and admission intervals.
AdmissionTrace.lean describes the row parameters, ranks, lookups and outputs.

Point and staged rows consume AdmissionSpan. The family and nested seals publish
BlockDone for adm-family-type. That stage publishes FamilyType for adm-family
and nested-publish-type. NestedStageSlot serves nested-stage. DirectBlock is
consumed by the internal direct constructor AIRs. FamilyContext serves family-ctor
and FamilyTarget serves family-hyps-rec. FamilyChain and FamilyGroupChain
connect the constructor, member and group folds. FamilyGroup serves adm-family.
FamilySeal serves nested-map-seal. PrivateFamilyUse and NestedOuter are consumed
by adm-nested-block, and NestedOuter also by public nested member rows.
The admission rows publish Address for address-sensitive rules and ExportCore
for boundary export. Slot validation consumes Admitted. ConstType feeds typing,
reduction and declaration checks, and ConstValue feeds delta reduction. IndData,
RecData and RecK serve the projection, reduction and guard families. Interface
folds and member rows consume InterfaceAdmission, InterfaceCoordinate and
InterfaceFields. Slot kind and privacy are store observations.
The four quotient cores are independent pinned observations. The interpretation
supplies the respective package core alongside its address, name and type pins.
In the family fold, familyPrivate is the common visibility read at c and r.
The member records use each slot's own SlotPrivate lookup.

No theorem covers this file as a whole. In Spec.AdmissionExamples.Challenge,
admitAxiom and admitDefinition check two individual point admissions.
Store.Valid (in AdmissionStore.lean) states the store
invariants a future admission theorem would assume. Nothing uses it yet.
Link to Rust: mirror by inspection at 389aed5b5bdb9a10866cd2b34c4df5e8040c3b5c; no CI check of the correspondence.
-/
import Spec.Rules.AdmissionMember

set_option autoImplicit false

namespace VLean.AdmissionRules

open VLean.AdmissionSoundness

inductive Admission (s : Store) (j : Inputs s) : List Publication → Prop where
  -- rule.rs Rule::admission("axiom"), rule.rs declaration
  | adm_axiom
      (c u t S sortL l ax rank premise0Rank premise1Rank singleton : Cell)
      (declarationTypeValue : Value)
      (addrAxiomValue : Value)
      (infoAxiomValue : Value)
      (coreValue : Value) :
      s.allStored .slot [c] →
      s.allStored .expr [t, S, sortL] →
      s.allStored .level [l] →
      s.allStored .axiomSet [ax] →
      Ranged u →
      Ranged rank →
      Lt28 0 rank →
      j.read (.admissionSpan 0 0 rank rank) →
      (s.slot c).kind = 0 →
      (s.slot c).u = u →
      (s.slot c).ty = t →
      (s.slot c).axioms = ax →
      (s.slot c).rank = rank →
      (s.slot c).hasValue = 0 →
      (s.expr sortL).kind = 2 →
      (s.expr sortL).x = l →
      Lt28 premise0Rank rank →
      j.read (.check (s.slot c).ty S premise0Rank) →
      (S ≠ sortL → Lt28 premise1Rank rank) →
      (S ≠ sortL → j.read (.red S sortL premise1Rank)) →
      s.stored .expr (s.slot c).ty →
      s.termValue (s.slot c).ty = declarationTypeValue →
      addrAxiomValue = Value.record .addrAxiom [(s.slot c).u] [.name (s.slot c).name, declarationTypeValue] →
      infoAxiomValue = Value.record .infoAxiom [(s.slot c).u] [declarationTypeValue] →
      addrAxiomValue = (s.slot c).address →
      j.read (.axiomSingleton singleton addrAxiomValue) →
      s.stored .axiomSet (s.slot c).axioms →
      j.read (.axiomUnion (s.slot c).axioms (s.expr (s.slot c).ty).axioms singleton 0) →
      coreValue = Value.record .core [] [addrAxiomValue, infoAxiomValue, Value.axioms (s.axiomSet (s.slot c).axioms).members] →
      Admission s j [
        ⟨1, .free, .address c addrAxiomValue⟩,
        ⟨1, .free, .exportCore c coreValue⟩,
        ⟨1, .free, .admitted c rank⟩,
        ⟨1, .free, .constType c (s.slot c).u (s.slot c).ty rank⟩]

  -- rule.rs Rule::admission("def"), rule.rs declaration
  | adm_def
      (c u t S sortL l ax v V rank premise0Rank premise1Rank premise2Rank premise3Rank : Cell)
      (declarationTypeValue declarationValueValue : Value)
      (addrDefValue : Value)
      (infoDefValue : Value)
      (coreValue : Value) :
      s.allStored .slot [c] →
      s.allStored .expr [t, S, sortL, v, V] →
      s.allStored .level [l] →
      s.allStored .axiomSet [ax] →
      Ranged u →
      Ranged rank →
      Lt28 0 rank →
      j.read (.admissionSpan 0 0 rank rank) →
      (s.slot c).kind = 1 →
      (s.slot c).u = u →
      (s.slot c).ty = t →
      (s.slot c).axioms = ax →
      (s.slot c).rank = rank →
      (s.slot c).hasValue = 1 →
      (s.expr sortL).kind = 2 →
      (s.expr sortL).x = l →
      Lt28 premise0Rank rank →
      j.read (.check (s.slot c).ty S premise0Rank) →
      (S ≠ sortL → Lt28 premise1Rank rank) →
      (S ≠ sortL → j.read (.red S sortL premise1Rank)) →
      s.stored .expr (s.slot c).ty →
      s.termValue (s.slot c).ty = declarationTypeValue →
      s.termValue (s.slot c).value = declarationValueValue →
      addrDefValue = Value.record .addrDef [(s.slot c).u] [.name (s.slot c).name, declarationTypeValue, declarationValueValue] →
      infoDefValue = Value.record .infoDef [(s.slot c).u] [declarationTypeValue, declarationValueValue] →
      addrDefValue = (s.slot c).address →
      (s.slot c).value = v →
      Lt28 premise2Rank rank →
      j.read (.check (s.slot c).value V premise2Rank) →
      (V ≠ (s.slot c).ty → Lt28 premise3Rank rank) →
      (V ≠ (s.slot c).ty → j.read (.defEq V (s.slot c).ty 0 premise3Rank)) →
      s.stored .expr (s.slot c).value →
      s.stored .axiomSet (s.slot c).axioms →
      j.read (.axiomUnion (s.slot c).axioms (s.expr (s.slot c).ty).axioms (s.expr (s.slot c).value).axioms 0) →
      coreValue = Value.record .core [] [addrDefValue, infoDefValue, Value.axioms (s.axiomSet (s.slot c).axioms).members] →
      Admission s j [
        ⟨1, .free, .address c addrDefValue⟩,
        ⟨1, .free, .exportCore c coreValue⟩,
        ⟨1, .free, .admitted c rank⟩,
        ⟨1, .free, .constType c (s.slot c).u (s.slot c).ty rank⟩,
        ⟨1, .free, .constValue c (s.slot c).value rank⟩]

  -- rule.rs Rule::admission("thm"), rule.rs declaration
  | adm_thm
      (c u t S sortL l ax v V rank premise0Rank premise1Rank premise2Rank premise3Rank : Cell)
      (declarationTypeValue : Value)
      (addrThmValue : Value)
      (infoThmValue : Value)
      (coreValue : Value) :
      s.allStored .slot [c] →
      s.allStored .expr [t, S, sortL, v, V] →
      s.allStored .level [l] →
      s.allStored .axiomSet [ax] →
      Ranged u →
      Ranged rank →
      Lt28 0 rank →
      j.read (.admissionSpan 0 0 rank rank) →
      (s.slot c).kind = 2 →
      (s.slot c).u = u →
      (s.slot c).ty = t →
      (s.slot c).axioms = ax →
      (s.slot c).rank = rank →
      (s.slot c).hasValue = 1 →
      (s.expr sortL).kind = 2 →
      (s.expr sortL).x = l →
      Lt28 premise0Rank rank →
      j.read (.check (s.slot c).ty S premise0Rank) →
      (S ≠ sortL → Lt28 premise1Rank rank) →
      (S ≠ sortL → j.read (.red S sortL premise1Rank)) →
      s.stored .expr (s.slot c).ty →
      s.termValue (s.slot c).ty = declarationTypeValue →
      addrThmValue = Value.record .addrThm [(s.slot c).u] [.name (s.slot c).name, declarationTypeValue] →
      infoThmValue = Value.record .infoThm [(s.slot c).u] [declarationTypeValue] →
      addrThmValue = (s.slot c).address →
      (s.slot c).value = v →
      Lt28 premise2Rank rank →
      j.read (.check (s.slot c).value V premise2Rank) →
      (V ≠ (s.slot c).ty → Lt28 premise3Rank rank) →
      (V ≠ (s.slot c).ty → j.read (.defEq V (s.slot c).ty 0 premise3Rank)) →
      s.stored .expr (s.slot c).value →
      (s.level l).zero = 1 →
      s.stored .axiomSet (s.slot c).axioms →
      j.read (.axiomUnion (s.slot c).axioms (s.expr (s.slot c).ty).axioms (s.expr (s.slot c).value).axioms 0) →
      coreValue = Value.record .core [] [addrThmValue, infoThmValue, Value.axioms (s.axiomSet (s.slot c).axioms).members] →
      Admission s j [
        ⟨1, .free, .address c addrThmValue⟩,
        ⟨1, .free, .exportCore c coreValue⟩,
        ⟨1, .free, .admitted c rank⟩,
        ⟨1, .free, .constType c (s.slot c).u (s.slot c).ty rank⟩]

  -- rule.rs Rule::admission("opaque"), rule.rs declaration
  | adm_opaque
      (c u t S sortL l ax v V rank premise0Rank premise1Rank premise2Rank premise3Rank : Cell)
      (declarationTypeValue declarationValueValue : Value)
      (addrOpaqueValue : Value)
      (infoOpaqueValue : Value)
      (coreValue : Value) :
      s.allStored .slot [c] →
      s.allStored .expr [t, S, sortL, v, V] →
      s.allStored .level [l] →
      s.allStored .axiomSet [ax] →
      Ranged u →
      Ranged rank →
      Lt28 0 rank →
      j.read (.admissionSpan 0 0 rank rank) →
      (s.slot c).kind = 3 →
      (s.slot c).u = u →
      (s.slot c).ty = t →
      (s.slot c).axioms = ax →
      (s.slot c).rank = rank →
      (s.slot c).hasValue = 1 →
      (s.expr sortL).kind = 2 →
      (s.expr sortL).x = l →
      Lt28 premise0Rank rank →
      j.read (.check (s.slot c).ty S premise0Rank) →
      (S ≠ sortL → Lt28 premise1Rank rank) →
      (S ≠ sortL → j.read (.red S sortL premise1Rank)) →
      s.stored .expr (s.slot c).ty →
      s.termValue (s.slot c).ty = declarationTypeValue →
      s.termValue (s.slot c).value = declarationValueValue →
      addrOpaqueValue = Value.record .addrOpaque [(s.slot c).u] [.name (s.slot c).name, declarationTypeValue, declarationValueValue] →
      infoOpaqueValue = Value.record .infoOpaque [(s.slot c).u] [.name (s.slot c).name, declarationTypeValue] →
      addrOpaqueValue = (s.slot c).address →
      (s.slot c).value = v →
      Lt28 premise2Rank rank →
      j.read (.check (s.slot c).value V premise2Rank) →
      (V ≠ (s.slot c).ty → Lt28 premise3Rank rank) →
      (V ≠ (s.slot c).ty → j.read (.defEq V (s.slot c).ty 0 premise3Rank)) →
      s.stored .expr (s.slot c).value →
      s.stored .axiomSet (s.slot c).axioms →
      j.read (.axiomUnion (s.slot c).axioms (s.expr (s.slot c).ty).axioms (s.expr (s.slot c).value).axioms 0) →
      coreValue = Value.record .core [] [addrOpaqueValue, infoOpaqueValue, Value.axioms (s.axiomSet (s.slot c).axioms).members] →
      Admission s j [
        ⟨1, .free, .address c addrOpaqueValue⟩,
        ⟨1, .free, .exportCore c coreValue⟩,
        ⟨1, .free, .admitted c rank⟩,
        ⟨1, .free, .constType c (s.slot c).u (s.slot c).ty rank⟩]

  -- rule/inductive.rs Rule::empty_admission() for "adm-empty"
  | adm_empty
      (c r first recS rank premise0Rank inductivePrivate recursorPrivate : Cell)
      (inductiveTypeValue recursorTypeValue interfaces : Value)
      (recursorName : ConLeche.Name)
      (indSpecValue : Value)
      (infoRecValue : Value)
      (addrBlockValue : Value)
      (infoIndValue : Value)
      (inductiveBound : Value)
      (inductiveAddress : Value)
      (inductiveCore : Value)
      (recursorBound : Value)
      (recursorAddress : Value)
      (recursorCore : Value)
      (motive result major motiveSort majorLevels motiveLevel app motiveVar argumentVar : Cell)
      (inductiveMember : MemberPublication)
      (recursorMember : MemberPublication) :
      s.allStored .slot [c, r] →
      s.allStored .expr [recS] →
      Ranged first →
      Ranged rank →
      Lt28 0 rank →
      j.read (.admissionSpan 1 0 first rank) →
      -- rule/inductive.rs Rule::inductive_header
      j.read (.slotPrivate c 0) →
      j.read (.slotPrivate r 0) →
      (s.slot c).kind = 4 →
      (s.slot r).kind = 6 →
      (s.slot r).u = ((s.slot c).u + 1) →
      s.stored .expr (s.slot c).ty →
      (s.expr (s.slot c).ty).kind = 2 →
      s.stored .expr (s.slot r).ty →
      (s.expr (s.slot r).ty).kind = 6 →
      motive = (s.expr (s.slot r).ty).x →
      s.stored .expr motive →
      (s.expr motive).kind = 6 →
      major = (s.expr motive).x →
      s.stored .expr major →
      (s.expr major).kind = 3 →
      (s.expr major).x = c →
      majorLevels = (s.expr major).y →
      s.stored .levelArray majorLevels →
      (s.levelArray majorLevels).len = (s.slot c).u →
      j.read (.levelParams majorLevels 1) →
      motiveSort = (s.expr motive).y →
      s.stored .expr motiveSort →
      (s.expr motiveSort).kind = 2 →
      motiveLevel = (s.expr motiveSort).x →
      s.stored .level motiveLevel →
      (s.level motiveLevel).kind = (0 + 1) →
      (s.level motiveLevel).x = 0 →
      recursorName = (s.slot c).name.str "rec" →
      (s.slot r).name = recursorName →
      -- rule/inductive.rs Rule::check_recursor_type
      (s.expr recS).kind = 2 →
      Lt28 premise0Rank rank →
      j.read (.check (s.slot r).ty recS premise0Rank) →
      result = (s.expr (s.slot r).ty).y →
      s.stored .expr result →
      (s.expr result).kind = 6 →
      (s.expr result).x = major →
      -- rule/inductive.rs Rule::recursor_result and rule/inductive.rs Rule::motive_application
      app = (s.expr result).y →
      s.stored .expr app →
      (s.expr app).kind = 4 →
      motiveVar = (s.expr app).x →
      s.stored .expr motiveVar →
      (s.expr motiveVar).kind = 0 →
      (s.expr motiveVar).x = (0 + 1) →
      argumentVar = (s.expr app).y →
      s.stored .expr argumentVar →
      (s.expr argumentVar).kind = 0 →
      (s.expr argumentVar).x = 0 →
      s.termValue (s.slot c).ty = inductiveTypeValue →
      indSpecValue = Value.record .indSpec [0] [.name (s.slot c).name, inductiveTypeValue] →
      s.termValue (s.slot r).ty = recursorTypeValue →
      infoRecValue = Value.record .infoRec [(s.slot r).u, 0, 0, 1, 0, 0, 0] [.name (s.slot r).name, recursorTypeValue] →
      addrBlockValue = Value.record .addrBlock [(s.slot c).u, 0, 1] [indSpecValue] →
      infoIndValue = Value.record .infoInd [(s.slot c).u, 0, 0, 0, 0] [.name (s.slot c).name, inductiveTypeValue] →
      -- rule/inductive.rs Rule::publish_inductive_member
      inductiveMember = {
        slot := c, rank := rank, role := 0, memberIndex := 0, ctorIndex := 0, axioms := 0,
        isPrivate := inductivePrivate, block := addrBlockValue, interfaces := interfaces,
        bound := inductiveBound, info := infoIndValue, address := inductiveAddress, core := inductiveCore
      } →
      inductiveMember.Checks s j →
      -- rule/inductive.rs Rule::publish_inductive_member
      recursorMember = {
        slot := r, rank := rank, role := 2, memberIndex := 0, ctorIndex := 0, axioms := 0,
        isPrivate := recursorPrivate, block := addrBlockValue, interfaces := interfaces,
        bound := recursorBound, info := infoRecValue, address := recursorAddress, core := recursorCore
      } →
      recursorMember.Checks s j →
      Admission s j (
        [
        -- stage_slot
        ⟨1, .free, .nestedStageSlot 0 c first rank⟩,
        -- stage_slot
        ⟨1, .free, .nestedStageSlot 0 r first rank⟩,
        -- interface_fields
        ⟨(1 - 0), .fixed, .interfaceFields rank r 2 0 0 (s.slot r).u 0 0 1 0 0 0⟩,
        ⟨1, .fixed, .interfaceAdmission rank⟩,
        -- interface_fields
        ⟨(1 - 0), .fixed, .interfaceFields rank c 0 0 0 (s.slot c).u 0 0 0 0 0 0⟩,
        ⟨1, .free, .indData c 0 0 0 0 rank⟩,
        ⟨1, .free, .recData r (0 + 1) 0 rank⟩,
        ⟨0, .free, .recK r 0 rank⟩] ++
        inductiveMember.outputs s ++
        recursorMember.outputs s)

  -- rule/inductive.rs Rule::direct_admission(false) for "adm-direct"
  | adm_direct
      (c r ctors rules levels recConst first recS rank premise0Rank result recursive : Cell)
      (inductivePrivate recursorPrivate : Cell)
      (specChain ruleChain inductiveTypeValue interfaces : Value)
      (recursorName : ConLeche.Name)
      (addrBlockValue : Value)
      (infoIndValue : Value)
      (inductiveBound : Value)
      (inductiveAddress : Value)
      (inductiveCore : Value)
      (recursorBound : Value)
      (recursorAddress : Value)
      (recursorCore : Value)
      (motive major motiveSort majorLevels motiveLevel app motiveVar argumentVar : Cell)
      (inductiveMember : MemberPublication)
      (recursorMember : MemberPublication) :
      s.allStored .slot [c, r] →
      s.allStored .exprArray [ctors, rules] →
      s.allStored .levelArray [levels] →
      s.allStored .expr [recConst, recS] →
      Ranged first →
      Ranged rank →
      Lt28 0 rank →
      j.read (.admissionSpan 1 ctors first rank) →
      Lt28 0 (s.exprArray ctors).len →
      (s.exprArray ctors).len = (s.exprArray rules).len →
      -- rule/inductive.rs Rule::inductive_header
      j.read (.slotPrivate c 0) →
      j.read (.slotPrivate r 0) →
      (s.slot c).kind = 4 →
      (s.slot r).kind = 6 →
      (s.slot r).u = ((s.slot c).u + 1) →
      s.stored .expr (s.slot c).ty →
      (s.expr (s.slot c).ty).kind = 2 →
      s.stored .expr (s.slot r).ty →
      (s.expr (s.slot r).ty).kind = 6 →
      motive = (s.expr (s.slot r).ty).x →
      s.stored .expr motive →
      (s.expr motive).kind = 6 →
      major = (s.expr motive).x →
      s.stored .expr major →
      (s.expr major).kind = 3 →
      (s.expr major).x = c →
      majorLevels = (s.expr major).y →
      s.stored .levelArray majorLevels →
      (s.levelArray majorLevels).len = (s.slot c).u →
      j.read (.levelParams majorLevels 1) →
      motiveSort = (s.expr motive).y →
      s.stored .expr motiveSort →
      (s.expr motiveSort).kind = 2 →
      motiveLevel = (s.expr motiveSort).x →
      s.stored .level motiveLevel →
      (s.level motiveLevel).kind = (0 + 1) →
      (s.level motiveLevel).x = 0 →
      recursorName = (s.slot c).name.str "rec" →
      (s.slot r).name = recursorName →
      -- rule/inductive.rs Rule::check_recursor_type
      (s.expr recS).kind = 2 →
      Lt28 premise0Rank rank →
      j.read (.check (s.slot r).ty recS premise0Rank) →
      s.stored .expr (s.slot c).ty →
      (s.expr (s.slot c).ty).kind = 2 →
      j.read (.pos (s.expr (s.slot c).ty).x) →
      (s.levelArray levels).len = (s.slot c).u →
      j.read (.levelParams levels 0) →
      (s.expr recConst).kind = 3 →
      (s.expr recConst).x = r →
      s.stored .levelArray (s.expr recConst).y →
      (s.levelArray (s.expr recConst).y).len = (s.slot r).u →
      j.read (.levelParams (s.expr recConst).y 0) →
      s.stored .expr result →
      (s.expr result).kind = 6 →
      (s.expr result).x = major →
      -- rule/inductive.rs Rule::recursor_result and rule/inductive.rs Rule::motive_application
      app = (s.expr result).y →
      s.stored .expr app →
      (s.expr app).kind = 4 →
      motiveVar = (s.expr app).x →
      s.stored .expr motiveVar →
      (s.expr motiveVar).kind = 0 →
      (s.expr motiveVar).x = ((s.exprArray ctors).len + 1) →
      argumentVar = (s.expr app).y →
      s.stored .expr argumentVar →
      (s.expr argumentVar).kind = 0 →
      (s.expr argumentVar).x = 0 →
      IsBit recursive →
      j.read (.directPrefix c r ctors levels recConst major 0 0 ctors rules result
          recursive specChain ruleChain) →
      s.termValue (s.slot c).ty = inductiveTypeValue →
      addrBlockValue = Value.record .addrBlock [(s.slot c).u, 0, 1] [specChain] →
      infoIndValue = Value.record .infoInd [(s.slot c).u, 0, 0, (s.exprArray ctors).len, recursive] [.name (s.slot c).name,
          inductiveTypeValue] →
      -- rule/inductive.rs Rule::publish_inductive_member
      inductiveMember = {
        slot := c, rank := rank, role := 0, memberIndex := 0, ctorIndex := 0, axioms := 0,
        isPrivate := inductivePrivate, block := addrBlockValue, interfaces := interfaces,
        bound := inductiveBound, info := infoIndValue, address := inductiveAddress, core := inductiveCore
      } →
      inductiveMember.Checks s j →
      -- rule/inductive.rs Rule::publish_inductive_member
      recursorMember = {
        slot := r, rank := rank, role := 2, memberIndex := 0, ctorIndex := 0, axioms := 0,
        isPrivate := recursorPrivate, block := addrBlockValue, interfaces := interfaces,
        bound := recursorBound, info := ruleChain, address := recursorAddress, core := recursorCore
      } →
      recursorMember.Checks s j →
      Admission s j (
        [
        -- stage_slot
        ⟨1, .free, .nestedStageSlot ctors c first rank⟩,
        -- stage_slot
        ⟨1, .free, .nestedStageSlot ctors r first rank⟩,
        -- interface_fields
        ⟨(1 - 0), .fixed, .interfaceFields rank r 2 0 0 (s.slot r).u 0 0 1 (s.exprArray ctors).len 0 (s.exprArray
            ctors).len⟩,
        ⟨1, .fixed, .interfaceAdmission rank⟩,
        -- interface_fields
        ⟨(1 - 0), .fixed, .interfaceFields rank c 0 0 0 (s.slot c).u 0 0 (s.exprArray ctors).len recursive 0 0⟩,
        ⟨1, .free, .indData c 0 0 (s.exprArray ctors).len recursive rank⟩,
        ⟨1, .free, .recData r ((s.exprArray ctors).len + 1) 0 rank⟩,
        ⟨0, .free, .recK r 0 rank⟩] ++
        inductiveMember.outputs s ++
        recursorMember.outputs s ++
        [
        ⟨1, .free, .directBlock c r ctors levels recConst major 0 rank first addrBlockValue⟩])

  -- rule/inductive.rs Rule::direct_admission(true) for "adm-direct-prop"
  | adm_direct_prop
      (c r ctors rules levels recConst first recS rank premise0Rank result recursive : Cell)
      (inductivePrivate recursorPrivate : Cell)
      (specChain ruleChain inductiveTypeValue interfaces : Value)
      (recursorName : ConLeche.Name)
      (addrBlockValue : Value)
      (infoIndValue : Value)
      (inductiveBound : Value)
      (inductiveAddress : Value)
      (inductiveCore : Value)
      (recursorBound : Value)
      (recursorAddress : Value)
      (recursorCore : Value)
      (motive major motiveSort majorLevels motiveLevel app motiveVar argumentVar : Cell)
      (inductiveMember : MemberPublication)
      (recursorMember : MemberPublication) :
      s.allStored .slot [c, r] →
      s.allStored .exprArray [ctors, rules] →
      s.allStored .levelArray [levels] →
      s.allStored .expr [recConst, recS] →
      Ranged first →
      Ranged rank →
      Lt28 0 rank →
      j.read (.admissionSpan 1 ctors first rank) →
      Lt28 0 (s.exprArray ctors).len →
      (s.exprArray ctors).len = (s.exprArray rules).len →
      -- rule/inductive.rs Rule::inductive_header
      j.read (.slotPrivate c 0) →
      j.read (.slotPrivate r 0) →
      (s.slot c).kind = 4 →
      (s.slot r).kind = 6 →
      (s.slot r).u = ((s.slot c).u + (bit ((s.exprArray ctors).len = 1))) →
      s.stored .expr (s.slot c).ty →
      (s.expr (s.slot c).ty).kind = 2 →
      s.stored .expr (s.slot r).ty →
      (s.expr (s.slot r).ty).kind = 6 →
      motive = (s.expr (s.slot r).ty).x →
      s.stored .expr motive →
      (s.expr motive).kind = 6 →
      major = (s.expr motive).x →
      s.stored .expr major →
      (s.expr major).kind = 3 →
      (s.expr major).x = c →
      majorLevels = (s.expr major).y →
      s.stored .levelArray majorLevels →
      (s.levelArray majorLevels).len = (s.slot c).u →
      j.read (.levelParams majorLevels (bit ((s.exprArray ctors).len = 1))) →
      motiveSort = (s.expr motive).y →
      s.stored .expr motiveSort →
      (s.expr motiveSort).kind = 2 →
      motiveLevel = (s.expr motiveSort).x →
      s.stored .level motiveLevel →
      (s.level motiveLevel).kind = (0 + ((bit ((s.exprArray ctors).len = 1)) * 1)) →
      (s.level motiveLevel).x = 0 →
      recursorName = (s.slot c).name.str "rec" →
      (s.slot r).name = recursorName →
      -- rule/inductive.rs Rule::check_recursor_type
      (s.expr recS).kind = 2 →
      Lt28 premise0Rank rank →
      j.read (.check (s.slot r).ty recS premise0Rank) →
      s.stored .expr (s.slot c).ty →
      (s.expr (s.slot c).ty).kind = 2 →
      j.read (.zero (s.expr (s.slot c).ty).x) →
      (s.levelArray levels).len = (s.slot c).u →
      j.read (.levelParams levels 0) →
      (s.expr recConst).kind = 3 →
      (s.expr recConst).x = r →
      s.stored .levelArray (s.expr recConst).y →
      (s.levelArray (s.expr recConst).y).len = (s.slot r).u →
      j.read (.levelParams (s.expr recConst).y 0) →
      s.stored .expr result →
      (s.expr result).kind = 6 →
      (s.expr result).x = major →
      -- rule/inductive.rs Rule::recursor_result and rule/inductive.rs Rule::motive_application
      app = (s.expr result).y →
      s.stored .expr app →
      (s.expr app).kind = 4 →
      motiveVar = (s.expr app).x →
      s.stored .expr motiveVar →
      (s.expr motiveVar).kind = 0 →
      (s.expr motiveVar).x = ((s.exprArray ctors).len + 1) →
      argumentVar = (s.expr app).y →
      s.stored .expr argumentVar →
      (s.expr argumentVar).kind = 0 →
      (s.expr argumentVar).x = 0 →
      IsBit recursive →
      j.read (.directPrefix c r ctors levels recConst major 1 ((bit ((s.exprArray
          ctors).len = 1)) * (1 - recursive)) ctors rules result recursive specChain ruleChain) →
      s.termValue (s.slot c).ty = inductiveTypeValue →
      addrBlockValue = Value.record .addrBlock [(s.slot c).u, 0, 1] [specChain] →
      infoIndValue = Value.record .infoInd [(s.slot c).u, 0, 0, (s.exprArray ctors).len, recursive] [.name (s.slot c).name,
          inductiveTypeValue] →
      -- rule/inductive.rs Rule::publish_inductive_member
      inductiveMember = {
        slot := c, rank := rank, role := 0, memberIndex := 0, ctorIndex := 0, axioms := 0,
        isPrivate := inductivePrivate, block := addrBlockValue, interfaces := interfaces,
        bound := inductiveBound, info := infoIndValue, address := inductiveAddress, core := inductiveCore
      } →
      inductiveMember.Checks s j →
      -- rule/inductive.rs Rule::publish_inductive_member
      recursorMember = {
        slot := r, rank := rank, role := 2, memberIndex := 0, ctorIndex := 0, axioms := 0,
        isPrivate := recursorPrivate, block := addrBlockValue, interfaces := interfaces,
        bound := recursorBound, info := ruleChain, address := recursorAddress, core := recursorCore
      } →
      recursorMember.Checks s j →
      Admission s j (
        [
        -- stage_slot
        ⟨1, .free, .nestedStageSlot ctors c first rank⟩,
        -- stage_slot
        ⟨1, .free, .nestedStageSlot ctors r first rank⟩,
        -- interface_fields
        ⟨(1 - 0), .fixed, .interfaceFields rank r 2 0 0 (s.slot r).u 0 0 1 (s.exprArray ctors).len ((bit
            ((s.exprArray ctors).len = 1)) * (1 - recursive)) (s.exprArray ctors).len⟩,
        ⟨1, .fixed, .interfaceAdmission rank⟩,
        -- interface_fields
        ⟨(1 - 0), .fixed, .interfaceFields rank c 0 0 0 (s.slot c).u 0 0 (s.exprArray ctors).len recursive 0 0⟩,
        ⟨1, .free, .indData c 0 0 (s.exprArray ctors).len recursive rank⟩,
        ⟨1, .free, .recData r ((s.exprArray ctors).len + 1) 0 rank⟩,
        ⟨((bit ((s.exprArray ctors).len = 1)) * (1 - recursive)), .free, .recK r 0 rank⟩] ++
        inductiveMember.outputs s ++
        recursorMember.outputs s ++
        [
        ⟨1, .free, .directBlock c r ctors levels recConst major 1 rank first addrBlockValue⟩])

  -- rule/nested/publish.rs Rule::nested_seal() for "adm-nested-block"
  | adm_nested_block
      (block shadows templates publicCtors shadowCtors sourceCtors ctorRecipes aliases targets : Cell)
      (auxTypes auxCtors ctorSources shadowRecs publicRecs hidden levels shifted np u count : Cell)
      (nminors isRec large privateRank first ax rank premise0Rank premise1Rank blockAxioms : Cell)
      (premise2Rank : Cell)
      (root chain : Value)
      (addrBlockValue : Value)
      (blockContext : NestedBlockContext)
      (restore : RestoreContext)
      (maps : MapsContext)
      (sealContext : NestedSealContext) :
      blockContext = {
        block := block, shadows := shadows, templates := templates, publicCtors := publicCtors,
        levels := levels, np := np, shadowCtors := shadowCtors, sourceCtors := sourceCtors,
        ctorRecipes := ctorRecipes
      } →
      restore = {
        aliases := aliases, targets := targets, auxTypes := auxTypes,
        restoreTemplates := templates, auxCtors := auxCtors, ctorSources := ctorSources,
        restoreRecipes := ctorRecipes, shifted := shifted
      } →
      maps = {
        blockContext := blockContext, restore := restore, shadowRecs := shadowRecs,
        publicRecs := publicRecs, u := u, count := count, nminors := nminors, isRec := isRec,
        large := large, privateRank := privateRank, hidden := hidden
      } →
      sealContext = {
        maps := maps, first := first, axioms := ax, root := root, rank := rank
      } →
      s.allStored .exprArray [block, shadows, templates, publicCtors, shadowCtors, sourceCtors, ctorRecipes,
          aliases, targets, auxTypes, auxCtors, ctorSources, shadowRecs, publicRecs, hidden] →
      s.allStored .levelArray [levels, shifted] →
      s.allStored .axiomSet [ax] →
      j.read (.batchMode 0) →
      Ranged np →
      Ranged u →
      Ranged count →
      Ranged nminors →
      Ranged isRec →
      Ranged large →
      Ranged privateRank →
      Ranged first →
      Ranged rank →
      Lt28 0 rank →
      j.read (.admissionSpan 1 block first rank) →
      j.read (.privateFamilyUse shadows privateRank) →
      Lt28 privateRank first →
      Lt28 premise0Rank rank →
      j.read (.nestedMaps maps premise0Rank) →
      Lt28 premise0Rank first →
      Lt28 premise1Rank rank →
      j.read (.nestedRoot blockContext root
          blockAxioms premise1Rank) →
      Lt28 premise2Rank rank →
      j.read (.nestedTemplatesChecked templates hidden premise2Rank) →
      s.stored .axiomSet blockAxioms →
      (s.axiomSet blockAxioms).members = (s.axiomSet ax).members →
      addrBlockValue = Value.record .addrBlock [(s.levelArray levels).len, np, (s.exprArray block).len] [] →
      chain = root →
      j.read (.nestedOuter sealContext count (s.exprArray publicCtors).len nminors chain) →
      Admission s j [
        ⟨1, .fixed, .interfaceAdmission rank⟩,
        ⟨1, .fixed, .nestedOuter sealContext 0 0 0 addrBlockValue⟩,
        ⟨1, .free, .blockDone block first rank 1⟩]

  -- rule.rs admission_spans() for "admission-span"
  | admission_span
      (staged first last owner hasNext nextFirst : Cell) :
      IsBit staged →
      Ranged first →
      Ranged last →
      Lt28 0 first →
      (staged = 0 → first = last) →
      (staged = 0 → owner = 0) →
      (staged = 1 → Lt28 first last) →
      (staged = 1 → s.stored .exprArray owner) →
      (hasNext = 1 → Lt28 last nextFirst) →
      IsBit hasNext →
      s.successor .span first hasNext nextFirst →
      Admission s j [
        ⟨1, .free, .admissionSpan staged owner first last⟩]

  -- rule/family.rs Rule::family_type() for "adm-family-type"
  | adm_family_type
      (c block S sortId last entry i rank sealKind premise0Rank premise1Rank : Cell) :
      s.allStored .slot [c] →
      s.allStored .exprArray [block] →
      s.allStored .expr [S, sortId, entry] →
      Ranged last →
      Ranged i →
      Ranged rank →
      Lt28 0 rank →
      (s.slot c).kind = 4 →
      (s.slot c).rank = last →
      j.read (.get block i entry) →
      (s.expr entry).kind = 3 →
      (s.expr entry).x = c →
      s.stored .levelArray (s.expr entry).y →
      (s.levelArray (s.expr entry).y).len = 0 →
      j.read (.admissionSpan 1 block rank last) →
      IsBit sealKind →
      j.read (.blockDone block rank last sealKind) →
      j.read (.occurs (s.slot c).ty block 0) →
      (s.expr sortId).kind = 2 →
      Lt28 premise0Rank rank →
      j.read (.check (s.slot c).ty S premise0Rank) →
      (S ≠ sortId → Lt28 premise1Rank rank) →
      (S ≠ sortId → j.read (.red S sortId premise1Rank)) →
      Admission s j [
        ⟨1, .free, .constType c (s.slot c).u (s.slot c).ty rank⟩,
        ⟨1, .free, .familyType block c last rank⟩]

  -- rule/family.rs Rule::family_admission() for "adm-family"
  | adm_family
      (c r ax block params indices fullIndices majorArgs majorArray pre tShifted resultSort : Cell)
      (indConst majorType major motiveSort motiveTail motiveTy motive atMajor conclusion : Cell)
      (recBody shifted l resultLevel first hasK large recConst recApplied recLevels ctors : Cell)
      (minors rhses recEntries motives indEntry recEntry i offset sharedParams terminal domains : Cell)
      (n ready recS rank premise0Rank premise1Rank recursive erasable nullary familyPrivate : Cell)
      (groupRecursive memberAxioms groupPrevRecursive groupPrevErasable groupAxioms : Cell)
      (nextGroupAxioms premise2Rank typeAxioms inductivePrivate recursorPrivate : Cell)
      (root specChain ruleChain groupSpec indBlock recursorTypeValue inductiveTypeValue interfaces : Value)
      (nextGroupSpec : Value)
      (recursorName : ConLeche.Name)
      (indSpecValue : Value)
      (infoRecValue : Value)
      (infoIndValue : Value)
      (inductiveBound : Value)
      (inductiveAddress : Value)
      (inductiveCore : Value)
      (recursorBound : Value)
      (recursorAddress : Value)
      (recursorCore : Value)
      (family : FamilyContext)
      (group : FamilyGroupContext)
      (inductiveMember : MemberPublication)
      (recursorMember : MemberPublication) :
      family = {
        block := block, recEntries := recEntries, params := params, shifted := shifted, pre := pre,
        motives := motives, ind := c, recursor := r, i := i, offset := offset, ctors := ctors,
        minors := minors, rhses := rhses, indConst := indConst, motive := motive,
        recApplied := recApplied, recConst := recConst, level := l, large := large, axioms := ax,
        ready := ready, rank := rank, indexCount := (s.exprArray indices).len, root := root
      } →
      group = {
        block := block, recEntries := recEntries, params := params, shifted := shifted, pre := pre,
        motives := motives, minors := minors, level := l, large := large, axioms := ax,
        first := first, ready := ready, rank := rank, isPrivate := familyPrivate, root := root
      } →
      s.allStored .slot [c, r] →
      s.allStored .axiomSet [ax] →
      s.allStored .exprArray [block, params, indices, fullIndices, majorArgs, majorArray, pre, ctors, minors, rhses,
          recEntries, motives, sharedParams, domains] →
      s.allStored .expr [tShifted, resultSort, indConst, majorType, major, motiveSort, motiveTail, motiveTy, motive,
          atMajor, conclusion, recBody, recConst, recApplied, indEntry, recEntry, terminal, recS] →
      s.allStored .levelArray [shifted, recLevels] →
      s.allStored .level [l, resultLevel, n] →
      Ranged first →
      Ranged hasK →
      Ranged large →
      Ranged i →
      Ranged offset →
      Ranged ready →
      Ranged rank →
      Lt28 0 rank →
      (s.slot c).kind = 4 →
      (s.slot r).kind = 6 →
      IsBit large →
      (s.slot r).u = ((s.slot c).u + large) →
      j.read (.get block i indEntry) →
      (s.expr indEntry).kind = 3 →
      (s.expr indEntry).x = c →
      s.stored .levelArray (s.expr indEntry).y →
      (s.levelArray (s.expr indEntry).y).len = 0 →
      j.read (.get recEntries i recEntry) →
      (s.expr recEntry).kind = 3 →
      (s.expr recEntry).x = r →
      s.stored .levelArray (s.expr recEntry).y →
      (s.levelArray (s.expr recEntry).y).len = 0 →
      j.read (.get motives i motive) →
      j.read (.familyType block c rank first) →
      (s.levelArray shifted).len = (s.slot c).u →
      j.read (.levelParams shifted large) →
      j.read (.lInst (s.slot c).ty shifted tShifted) →
      (s.expr indConst).kind = 3 →
      (s.expr indConst).x = c →
      (s.expr indConst).y = shifted →
      (s.expr resultSort).kind = 2 →
      (s.expr resultSort).x = resultLevel →
      (resultLevel ≠ l → j.read (.lNorm resultLevel n)) →
      (resultLevel ≠ l → j.read (.lNorm l n)) →
      j.read (.concat params indices fullIndices) →
      j.read (.localsAfter fullIndices 0) →
      (i = 0 → (s.exprArray sharedParams).snoc = 0) →
      (i ≠ 0 → sharedParams = params) →
      Lt28 premise0Rank rank →
      j.read (.openTele tShifted block sharedParams 0 fullIndices domains terminal premise0Rank) →
      (terminal ≠ resultSort → Lt28 premise1Rank rank) →
      (terminal ≠ resultSort → j.read (.red terminal resultSort premise1Rank)) →
      -- rule/family.rs Rule::before_recursor_checks
      Le28 premise0Rank ready →
      Le28 premise1Rank ready →
      (s.exprArray ctors).len = (s.exprArray rhses).len →
      IsBit recursive →
      IsBit erasable →
      IsBit nullary →
      j.read (.slotPrivate c familyPrivate) →
      j.read (.slotPrivate r familyPrivate) →
      IsBit groupRecursive →
      j.read (.familyGroup group groupRecursive) →
      j.read (.familyChain family (s.exprArray ctors).len
          memberAxioms recursive erasable nullary specChain ruleChain) →
      IsBit groupPrevRecursive →
      IsBit groupPrevErasable →
      j.read (.familyGroupChain group i offset groupAxioms groupPrevRecursive groupPrevErasable groupSpec) →
      nextGroupSpec = Value.snoc groupSpec specChain →
      j.read (.axiomUnion nextGroupAxioms groupAxioms memberAxioms 0) →
      hasK = ((s.level l).zero * ((nullary * (bit ((s.exprArray ctors).len = 1))) * (bit ((s.exprArray block).len = 1)))) →
      (s.expr recConst).kind = 3 →
      (s.expr recConst).x = r →
      (s.expr recConst).y = recLevels →
      (s.levelArray recLevels).len = (s.slot r).u →
      j.read (.levelParams recLevels 0) →
      (s.expr motive).kind = 1 →
      (s.expr motive).y = motiveTy →
      Le28 (s.exprArray params).fvb (s.expr motive).x →
      (s.expr major).kind = 1 →
      (s.expr major).y = majorType →
      Le28 (s.exprArray pre).fvb (s.expr major).x →
      Le28 (s.exprArray fullIndices).fvb (s.expr major).x →
      j.read (.localsAfter indices (s.exprArray pre).fvb) →
      j.read (.apps indConst fullIndices majorType) →
      (s.expr motiveSort).kind = 2 →
      s.stored .level (s.expr motiveSort).x →
      (s.level (s.expr motiveSort).x).kind = (0 + (large * 1)) →
      (s.level (s.expr motiveSort).x).x = 0 →
      (s.expr motiveTail).kind = 6 →
      (s.expr motiveTail).x = majorType →
      (s.expr motiveTail).y = motiveSort →
      j.read (.closePi motiveTail indices motiveTy) →
      j.read (.apps motive indices atMajor) →
      (s.expr conclusion).kind = 4 →
      (s.expr conclusion).x = atMajor →
      (s.expr conclusion).y = major →
      (s.exprArray majorArray).snoc = 1 →
      (s.exprArray majorArray).entry = major →
      (s.exprArray majorArray).len = 1 →
      j.read (.concat indices majorArray majorArgs) →
      j.read (.closePi conclusion majorArgs recBody) →
      j.read (.closePi recBody pre (s.slot r).ty) →
      j.read (.apps recConst pre recApplied) →
      -- rule/inductive.rs Rule::check_recursor_type
      (s.expr recS).kind = 2 →
      Lt28 premise2Rank rank →
      j.read (.check (s.slot r).ty recS premise2Rank) →
      recursorName = (s.slot c).name.str "rec" →
      (s.slot r).name = recursorName →
      s.blockTermValue block (s.slot c).ty = some indBlock →
      indSpecValue = Value.record .indSpec [(s.exprArray ctors).len] [.name (s.slot c).name, indBlock] →
      s.termValue (s.slot r).ty = recursorTypeValue →
      infoRecValue = Value.record .infoRec [(s.slot r).u, (s.exprArray params).len, (s.exprArray indices).len,
          (s.exprArray block).len, (s.exprArray minors).len, hasK, (s.exprArray ctors).len] [.name (s.slot r).name,
          recursorTypeValue] →
      j.read (.blockAxioms block (s.slot c).ty typeAxioms) →
      s.termValue (s.slot c).ty = inductiveTypeValue →
      infoIndValue = Value.record .infoInd [(s.slot c).u, (s.exprArray params).len, (s.exprArray indices).len,
          (s.exprArray ctors).len, groupRecursive] [.name (s.slot c).name, inductiveTypeValue] →
      -- rule/family.rs Rule::publish_family_member and rule/family.rs Rule::family_expression_axioms
      s.stored .expr (s.slot c).ty →
      j.read (.axiomUnion ax ax (s.expr (s.slot c).ty).axioms 0) →
      j.read (.familyName block c (s.slot c).name) →
      -- rule/inductive.rs Rule::publish_inductive_member
      inductiveMember = {
        slot := c, rank := rank, role := 0, memberIndex := i, ctorIndex := 0, axioms := ax,
        isPrivate := inductivePrivate, block := root, interfaces := interfaces,
        bound := inductiveBound, info := infoIndValue, address := inductiveAddress, core := inductiveCore
      } →
      inductiveMember.Checks s j →
      -- rule/family.rs Rule::publish_family_member and rule/family.rs Rule::family_expression_axioms
      s.stored .expr (s.slot r).ty →
      j.read (.axiomUnion ax ax (s.expr (s.slot r).ty).axioms 0) →
      j.read (.familyName block r (s.slot r).name) →
      -- rule/inductive.rs Rule::publish_inductive_member
      recursorMember = {
        slot := r, rank := rank, role := 2, memberIndex := i, ctorIndex := 0, axioms := ax,
        isPrivate := recursorPrivate, block := root, interfaces := interfaces,
        bound := recursorBound, info := ruleChain, address := recursorAddress, core := recursorCore
      } →
      recursorMember.Checks s j →
      Admission s j (
        [
        ⟨1, .fixed, .familyGroupChain group (i + 1) (offset + (s.exprArray ctors).len) nextGroupAxioms (bitOr
            groupPrevRecursive recursive) (groupPrevErasable * erasable) nextGroupSpec⟩,
        -- stage_slot
        ⟨1, .free, .nestedStageSlot block r ready rank⟩,
        ⟨1, .free, .familyChain family 0 typeAxioms 0 1 1
            indSpecValue infoRecValue⟩,
        -- interface_fields
        ⟨(1 - familyPrivate), .fixed, .interfaceFields rank c 0 i 0 (s.slot c).u (s.exprArray params).len
            (s.exprArray indices).len (s.exprArray ctors).len groupRecursive 0 0⟩,
        -- interface_fields
        ⟨(1 - familyPrivate), .fixed, .interfaceFields rank r 2 i 0 (s.slot r).u (s.exprArray params).len
            (s.exprArray indices).len (s.exprArray block).len (s.exprArray minors).len hasK (s.exprArray
            ctors).len⟩,
        ⟨1, .free, .recData r (((s.exprArray params).len + (s.exprArray block).len) + (s.exprArray minors).len)
            (s.exprArray indices).len rank⟩,
        ⟨1, .free, .indData c (s.exprArray params).len (s.exprArray indices).len (s.exprArray ctors).len
            groupRecursive rank⟩,
        ⟨hasK, .free, .recK r (s.exprArray params).len rank⟩] ++
        inductiveMember.outputs s ++
        recursorMember.outputs s ++
        [
        ⟨1, .free, .familyContext family⟩,
        ⟨1, .free, .familyTarget block recEntries params shifted pre motives i indConst motive recApplied
            (s.exprArray indices).len⟩])

  -- rule/family.rs Rule::family_block() for "adm-family-block"
  | adm_family_block
      (ax block recEntries params motives minors pre shifted l large first prefixWithMotives : Cell)
      (ready rank isPrivate groupRecursive groupErasable groupAxioms : Cell)
      (groupSpec : Value)
      (addrBlockValue : Value)
      (group : FamilyGroupContext) :
      group = {
        block := block, recEntries := recEntries, params := params, shifted := shifted, pre := pre,
        motives := motives, minors := minors, level := l, large := large, axioms := ax,
        first := first, ready := ready, rank := rank, isPrivate := isPrivate, root := groupSpec
      } →
      s.allStored .axiomSet [ax] →
      s.allStored .exprArray [block, recEntries, params, motives, minors, pre, prefixWithMotives] →
      s.allStored .levelArray [shifted] →
      s.allStored .level [l] →
      j.read (.batchMode 0) →
      Ranged large →
      Ranged first →
      Ranged ready →
      Ranged rank →
      Lt28 0 rank →
      Le28 first ready →
      Lt28 ready rank →
      j.read (.admissionSpan 1 block first rank) →
      Lt28 0 (s.exprArray block).len →
      (s.exprArray recEntries).len = (s.exprArray block).len →
      (s.exprArray motives).len = (s.exprArray block).len →
      j.read (.concat params motives prefixWithMotives) →
      j.read (.localsAfter motives (s.exprArray params).fvb) →
      j.read (.concat prefixWithMotives minors pre) →
      j.read (.localsAfter minors (s.exprArray prefixWithMotives).fvb) →
      addrBlockValue = Value.record .addrBlock [(s.levelArray shifted).len, (s.exprArray params).len, (s.exprArray
          block).len] [] →
      IsBit isPrivate →
      IsBit groupRecursive →
      IsBit groupErasable →
      s.stored .axiomSet groupAxioms →
      (s.axiomSet groupAxioms).members = (s.axiomSet ax).members →
      j.read (.familyGroupChain group (s.exprArray block).len (s.exprArray minors).len groupAxioms groupRecursive
          groupErasable groupSpec) →
      large = (bitOr (s.level l).positive ((bit ((s.exprArray block).len = 1)) * ((bit ((s.exprArray minors).len =
          0)) + ((bit ((s.exprArray minors).len = 1)) * groupErasable)))) →
      Admission s j [
        ⟨(1 - isPrivate), .fixed, .interfaceAdmission rank⟩,
        ⟨isPrivate, .fixed, .privateFamilyUse block rank⟩,
        ⟨1, .fixed, .familyGroupChain group 0 0 0 0 1 addrBlockValue⟩,
        ⟨1, .free, .familyGroup group groupRecursive⟩,
        ⟨1, .free, .familySeal block recEntries (s.levelArray shifted).len (s.exprArray params).len (s.exprArray
            block).len (s.exprArray minors).len groupRecursive (bitOr (s.level l).positive ((bit ((s.exprArray
            block).len = 1)) * ((bit ((s.exprArray minors).len = 0)) + ((bit ((s.exprArray minors).len = 1)) *
            groupErasable)))) isPrivate rank⟩,
        ⟨1, .free, .blockDone block first rank 0⟩]

  -- rule/quotient.rs Rule::quotient_admission(0) for "adm-quot-type"
  | adm_quot_type
      (c eq S rank premise0Rank premise1Rank : Cell) :
      s.allStored .slot [c, eq] →
      s.allStored .expr [S] →
      Ranged rank →
      Lt28 0 rank →
      j.read (.admissionSpan 0 0 rank rank) →
      (s.slot eq).kind = 4 →
      j.read (.address eq QuotientPackage.eqAddress) →
      s.termValue (s.slot eq).ty = QuotientPackage.eqTypeValue →
      Lt28 premise0Rank rank →
      j.read (.constType eq 1 (s.slot eq).ty premise0Rank) →
      (s.slot c).kind = 7 →
      (s.slot c).u = 1 →
      (s.slot c).rank = rank →
      (s.slot c).name = (QuotientPackage.memberName .former) →
      s.termValue (s.slot c).ty = (QuotientPackage.typeValue .former) →
      Lt28 premise1Rank rank →
      j.read (.check (s.slot c).ty S premise1Rank) →
      s.stored .expr (s.slot c).ty →
      s.stored .axiomSet (s.slot c).axioms →
      (s.axiomSet (s.slot c).axioms).members = [] →
      s.stored .axiomSet (s.expr (s.slot c).ty).axioms →
      (s.axiomSet (s.expr (s.slot c).ty).axioms).members = [] →
      (s.slot c).address = (QuotientPackage.memberAddress .former) →
      Admission s j [
        ⟨1, .free, .address c (QuotientPackage.memberAddress .former)⟩,
        ⟨1, .free, .exportCore c (QuotientPackage.memberCore .former)⟩,
        ⟨1, .free, .constType c (s.slot c).u (s.slot c).ty rank⟩,
        ⟨1, .free, .admitted c rank⟩]

  -- rule/quotient.rs Rule::quotient_admission(1) for "adm-quot-mk"
  | adm_quot_mk
      (c eq S rank premise0Rank premise1Rank : Cell) :
      s.allStored .slot [c, eq] →
      s.allStored .expr [S] →
      Ranged rank →
      Lt28 0 rank →
      j.read (.admissionSpan 0 0 rank rank) →
      (s.slot eq).kind = 4 →
      j.read (.address eq QuotientPackage.eqAddress) →
      s.termValue (s.slot eq).ty = QuotientPackage.eqTypeValue →
      Lt28 premise0Rank rank →
      j.read (.constType eq 1 (s.slot eq).ty premise0Rank) →
      (s.slot c).kind = 8 →
      (s.slot c).u = 1 →
      (s.slot c).rank = rank →
      (s.slot c).name = (QuotientPackage.memberName .ctor) →
      s.termValue (s.slot c).ty = (QuotientPackage.typeValue .ctor) →
      Lt28 premise1Rank rank →
      j.read (.check (s.slot c).ty S premise1Rank) →
      s.stored .expr (s.slot c).ty →
      s.stored .axiomSet (s.slot c).axioms →
      (s.axiomSet (s.slot c).axioms).members = [] →
      s.stored .axiomSet (s.expr (s.slot c).ty).axioms →
      (s.axiomSet (s.expr (s.slot c).ty).axioms).members = [] →
      (s.slot c).address = (QuotientPackage.memberAddress .ctor) →
      Admission s j [
        ⟨1, .free, .address c (QuotientPackage.memberAddress .ctor)⟩,
        ⟨1, .free, .exportCore c (QuotientPackage.memberCore .ctor)⟩,
        ⟨1, .free, .constType c (s.slot c).u (s.slot c).ty rank⟩,
        ⟨1, .free, .admitted c rank⟩]

  -- rule/quotient.rs Rule::quotient_admission(2) for "adm-quot-lift"
  | adm_quot_lift
      (c eq S rank premise0Rank premise1Rank : Cell) :
      s.allStored .slot [c, eq] →
      s.allStored .expr [S] →
      Ranged rank →
      Lt28 0 rank →
      j.read (.admissionSpan 0 0 rank rank) →
      (s.slot eq).kind = 4 →
      j.read (.address eq QuotientPackage.eqAddress) →
      s.termValue (s.slot eq).ty = QuotientPackage.eqTypeValue →
      Lt28 premise0Rank rank →
      j.read (.constType eq 1 (s.slot eq).ty premise0Rank) →
      (s.slot c).kind = 9 →
      (s.slot c).u = 2 →
      (s.slot c).rank = rank →
      (s.slot c).name = (QuotientPackage.memberName .lift) →
      s.termValue (s.slot c).ty = (QuotientPackage.typeValue .lift) →
      Lt28 premise1Rank rank →
      j.read (.check (s.slot c).ty S premise1Rank) →
      s.stored .expr (s.slot c).ty →
      s.stored .axiomSet (s.slot c).axioms →
      (s.axiomSet (s.slot c).axioms).members = [] →
      s.stored .axiomSet (s.expr (s.slot c).ty).axioms →
      (s.axiomSet (s.expr (s.slot c).ty).axioms).members = [] →
      (s.slot c).address = (QuotientPackage.memberAddress .lift) →
      Admission s j [
        ⟨1, .free, .address c (QuotientPackage.memberAddress .lift)⟩,
        ⟨1, .free, .exportCore c (QuotientPackage.memberCore .lift)⟩,
        ⟨1, .free, .constType c (s.slot c).u (s.slot c).ty rank⟩,
        ⟨1, .free, .admitted c rank⟩]

  -- rule/quotient.rs Rule::quotient_admission(3) for "adm-quot-ind"
  | adm_quot_ind
      (c eq S rank premise0Rank premise1Rank : Cell) :
      s.allStored .slot [c, eq] →
      s.allStored .expr [S] →
      Ranged rank →
      Lt28 0 rank →
      j.read (.admissionSpan 0 0 rank rank) →
      (s.slot eq).kind = 4 →
      j.read (.address eq QuotientPackage.eqAddress) →
      s.termValue (s.slot eq).ty = QuotientPackage.eqTypeValue →
      Lt28 premise0Rank rank →
      j.read (.constType eq 1 (s.slot eq).ty premise0Rank) →
      (s.slot c).kind = 10 →
      (s.slot c).u = 1 →
      (s.slot c).rank = rank →
      (s.slot c).name = (QuotientPackage.memberName .ind) →
      s.termValue (s.slot c).ty = (QuotientPackage.typeValue .ind) →
      Lt28 premise1Rank rank →
      j.read (.check (s.slot c).ty S premise1Rank) →
      s.stored .expr (s.slot c).ty →
      s.stored .axiomSet (s.slot c).axioms →
      (s.axiomSet (s.slot c).axioms).members = [] →
      s.stored .axiomSet (s.expr (s.slot c).ty).axioms →
      (s.axiomSet (s.expr (s.slot c).ty).axioms).members = [] →
      (s.slot c).address = (QuotientPackage.memberAddress .ind) →
      Admission s j [
        ⟨1, .free, .address c (QuotientPackage.memberAddress .ind)⟩,
        ⟨1, .free, .exportCore c (QuotientPackage.memberCore .ind)⟩,
        ⟨1, .free, .constType c (s.slot c).u (s.slot c).ty rank⟩,
        ⟨1, .free, .admitted c rank⟩]

end VLean.AdmissionRules
