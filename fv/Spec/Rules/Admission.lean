/-
Declaration and block admission, quotient admission and admission intervals.
Inspected at 389aed5b5bdb9a10866cd2b34c4df5e8040c3b5c. Link by inspection only.
Rust citations are relative to crates/vlean-circuit/src. Rule::build and the dedicated
AIRs in lib.rs supply the validity checks. Store and Inputs are the parameters
described in AdmissionTrace. Typing judgments are independent relation parameters.
Raw IDs distinguish identical decoded terms. Rank fields retain staged and recursive
lookup provenance. Outputs list gated free and fixed-multiplicity publications.
The compiled field-type map in docs/rule-fields.json supplies Rule::build's initial
record and range checks. Its display conclusions and premise descriptions are
outside the interpretation. The four hash rules and batch imports are omitted.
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
-/
import Spec.Rules.AdmissionTrace

set_option autoImplicit false

namespace VLean.AdmissionRules

inductive Admission (s : Store) (j : Inputs s) : List Publication → Prop where
  -- rule.rs Rule::admission, declaration
  | adm_axiom
      (c u t S sortL l ax rank premise0Rank premise1Rank singleton : Cell)
      (exprHashWitness : Digest)
      (addrAxiomHash : Digest)
      (infoAxiomHash : Digest)
      (coreHash : Digest) :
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
      j.read (.exprHash (s.slot c).ty exprHashWitness) →
      addrAxiomHash = s.tagged .addrAxiom [(s.slot c).u] [(s.slot c).name, exprHashWitness] →
      infoAxiomHash = s.tagged .infoAxiom [(s.slot c).u] [exprHashWitness] →
      addrAxiomHash = (s.slot c).address →
      j.read (.axiomSingleton singleton addrAxiomHash) →
      s.stored .axiomSet (s.slot c).axioms →
      j.read (.axiomUnion (s.slot c).axioms (s.expr (s.slot c).ty).axioms singleton 0) →
      coreHash = s.tagged .core [] [addrAxiomHash, infoAxiomHash, (s.axiomSet (s.slot c).axioms).digest] →
      Admission s j [
        ⟨1, .free, .address c addrAxiomHash⟩,
        ⟨1, .free, .exportCore c coreHash⟩,
        ⟨1, .free, .admitted c rank⟩,
        ⟨1, .free, .constType c (s.slot c).u (s.slot c).ty rank⟩]

  -- rule.rs Rule::admission, declaration
  | adm_def
      (c u t S sortL l ax v V rank premise0Rank premise1Rank premise2Rank premise3Rank : Cell)
      (exprHashWitness exprHashWitness2 : Digest)
      (addrDefHash : Digest)
      (infoDefHash : Digest)
      (coreHash : Digest) :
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
      j.read (.exprHash (s.slot c).ty exprHashWitness) →
      j.read (.exprHash (s.slot c).value exprHashWitness2) →
      addrDefHash = s.tagged .addrDef [(s.slot c).u] [(s.slot c).name, exprHashWitness, exprHashWitness2] →
      infoDefHash = s.tagged .infoDef [(s.slot c).u] [exprHashWitness, exprHashWitness2] →
      addrDefHash = (s.slot c).address →
      (s.slot c).value = v →
      Lt28 premise2Rank rank →
      j.read (.check (s.slot c).value V premise2Rank) →
      (V ≠ (s.slot c).ty → Lt28 premise3Rank rank) →
      (V ≠ (s.slot c).ty → j.read (.defEq V (s.slot c).ty 0 premise3Rank)) →
      s.stored .expr (s.slot c).value →
      s.stored .axiomSet (s.slot c).axioms →
      j.read (.axiomUnion (s.slot c).axioms (s.expr (s.slot c).ty).axioms (s.expr (s.slot c).value).axioms 0) →
      coreHash = s.tagged .core [] [addrDefHash, infoDefHash, (s.axiomSet (s.slot c).axioms).digest] →
      Admission s j [
        ⟨1, .free, .address c addrDefHash⟩,
        ⟨1, .free, .exportCore c coreHash⟩,
        ⟨1, .free, .admitted c rank⟩,
        ⟨1, .free, .constType c (s.slot c).u (s.slot c).ty rank⟩,
        ⟨1, .free, .constValue c (s.slot c).value rank⟩]

  -- rule.rs Rule::admission, declaration
  | adm_thm
      (c u t S sortL l ax v V rank premise0Rank premise1Rank premise2Rank premise3Rank : Cell)
      (exprHashWitness : Digest)
      (addrThmHash : Digest)
      (infoThmHash : Digest)
      (coreHash : Digest) :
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
      j.read (.exprHash (s.slot c).ty exprHashWitness) →
      addrThmHash = s.tagged .addrThm [(s.slot c).u] [(s.slot c).name, exprHashWitness] →
      infoThmHash = s.tagged .infoThm [(s.slot c).u] [exprHashWitness] →
      addrThmHash = (s.slot c).address →
      (s.slot c).value = v →
      Lt28 premise2Rank rank →
      j.read (.check (s.slot c).value V premise2Rank) →
      (V ≠ (s.slot c).ty → Lt28 premise3Rank rank) →
      (V ≠ (s.slot c).ty → j.read (.defEq V (s.slot c).ty 0 premise3Rank)) →
      s.stored .expr (s.slot c).value →
      (s.level l).zero = 1 →
      s.stored .axiomSet (s.slot c).axioms →
      j.read (.axiomUnion (s.slot c).axioms (s.expr (s.slot c).ty).axioms (s.expr (s.slot c).value).axioms 0) →
      coreHash = s.tagged .core [] [addrThmHash, infoThmHash, (s.axiomSet (s.slot c).axioms).digest] →
      Admission s j [
        ⟨1, .free, .address c addrThmHash⟩,
        ⟨1, .free, .exportCore c coreHash⟩,
        ⟨1, .free, .admitted c rank⟩,
        ⟨1, .free, .constType c (s.slot c).u (s.slot c).ty rank⟩]

  -- rule.rs Rule::admission, declaration
  | adm_opaque
      (c u t S sortL l ax v V rank premise0Rank premise1Rank premise2Rank premise3Rank : Cell)
      (exprHashWitness exprHashWitness2 : Digest)
      (addrOpaqueHash : Digest)
      (infoOpaqueHash : Digest)
      (coreHash : Digest) :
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
      j.read (.exprHash (s.slot c).ty exprHashWitness) →
      j.read (.exprHash (s.slot c).value exprHashWitness2) →
      addrOpaqueHash = s.tagged .addrOpaque [(s.slot c).u] [(s.slot c).name, exprHashWitness, exprHashWitness2] →
      infoOpaqueHash = s.tagged .infoOpaque [(s.slot c).u] [(s.slot c).name, exprHashWitness] →
      addrOpaqueHash = (s.slot c).address →
      (s.slot c).value = v →
      Lt28 premise2Rank rank →
      j.read (.check (s.slot c).value V premise2Rank) →
      (V ≠ (s.slot c).ty → Lt28 premise3Rank rank) →
      (V ≠ (s.slot c).ty → j.read (.defEq V (s.slot c).ty 0 premise3Rank)) →
      s.stored .expr (s.slot c).value →
      s.stored .axiomSet (s.slot c).axioms →
      j.read (.axiomUnion (s.slot c).axioms (s.expr (s.slot c).ty).axioms (s.expr (s.slot c).value).axioms 0) →
      coreHash = s.tagged .core [] [addrOpaqueHash, infoOpaqueHash, (s.axiomSet (s.slot c).axioms).digest] →
      Admission s j [
        ⟨1, .free, .address c addrOpaqueHash⟩,
        ⟨1, .free, .exportCore c coreHash⟩,
        ⟨1, .free, .admitted c rank⟩,
        ⟨1, .free, .constType c (s.slot c).u (s.slot c).ty rank⟩]

  -- rule/inductive.rs Rule::empty_admission
  | adm_empty
      (c r first recS rank premise0Rank slotPrivateOfSlot slotPrivateOfSlot2 : Cell)
      (exprHashWitness exprHashWitness2 interfaces : Digest)
      (nameStrHash : Digest)
      (indSpecHash : Digest)
      (infoRecHash : Digest)
      (addrBlockHash : Digest)
      (infoIndHash : Digest)
      (blockInterfaceHash : Digest)
      (addrMemberHash : Digest)
      (coreHash : Digest)
      (blockInterfaceHash2 : Digest)
      (addrMemberHash2 : Digest)
      (coreHash2 : Digest) :
      s.allStored .slot [c, r] →
      s.allStored .expr [recS] →
      s.allStored .levelArray [] →
      s.allStored .level [] →
      s.allStored .axiomSet [] →
      Ranged first →
      Ranged rank →
      Lt28 0 rank →
      j.read (.admissionSpan 1 0 first rank) →
      j.read (.slotPrivate c 0) →
      j.read (.slotPrivate r 0) →
      (s.slot c).kind = 4 →
      (s.slot r).kind = 6 →
      (s.slot r).u = ((s.slot c).u + 1) →
      s.stored .expr (s.slot c).ty →
      (s.expr (s.slot c).ty).kind = 2 →
      s.stored .expr (s.slot r).ty →
      (s.expr (s.slot r).ty).kind = 6 →
      s.stored .expr (s.expr (s.slot r).ty).x →
      (s.expr (s.expr (s.slot r).ty).x).kind = 6 →
      s.stored .expr (s.expr (s.expr (s.slot r).ty).x).x →
      (s.expr (s.expr (s.expr (s.slot r).ty).x).x).kind = 3 →
      (s.expr (s.expr (s.expr (s.slot r).ty).x).x).x = c →
      s.stored .levelArray (s.expr (s.expr (s.expr (s.slot r).ty).x).x).y →
      (s.levelArray (s.expr (s.expr (s.expr (s.slot r).ty).x).x).y).len = (s.slot c).u →
      j.read (.levelParams (s.expr (s.expr (s.expr (s.slot r).ty).x).x).y 1) →
      s.stored .expr (s.expr (s.expr (s.slot r).ty).x).y →
      (s.expr (s.expr (s.expr (s.slot r).ty).x).y).kind = 2 →
      s.stored .level (s.expr (s.expr (s.expr (s.slot r).ty).x).y).x →
      (s.level (s.expr (s.expr (s.expr (s.slot r).ty).x).y).x).kind = (0 + 1) →
      (s.level (s.expr (s.expr (s.expr (s.slot r).ty).x).y).x).x = 0 →
      nameStrHash = s.tagged .nameStr [3, 114, 101, 99] [(s.slot c).name] →
      (s.slot r).name = nameStrHash →
      (s.expr recS).kind = 2 →
      Lt28 premise0Rank rank →
      j.read (.check (s.slot r).ty recS premise0Rank) →
      s.stored .expr (s.expr (s.slot r).ty).y →
      (s.expr (s.expr (s.slot r).ty).y).kind = 6 →
      (s.expr (s.expr (s.slot r).ty).y).x = (s.expr (s.expr (s.slot r).ty).x).x →
      s.stored .expr (s.expr (s.expr (s.slot r).ty).y).y →
      (s.expr (s.expr (s.expr (s.slot r).ty).y).y).kind = 4 →
      s.stored .expr (s.expr (s.expr (s.expr (s.slot r).ty).y).y).x →
      (s.expr (s.expr (s.expr (s.expr (s.slot r).ty).y).y).x).kind = 0 →
      (s.expr (s.expr (s.expr (s.expr (s.slot r).ty).y).y).x).x = (0 + 1) →
      s.stored .expr (s.expr (s.expr (s.expr (s.slot r).ty).y).y).y →
      (s.expr (s.expr (s.expr (s.expr (s.slot r).ty).y).y).y).kind = 0 →
      (s.expr (s.expr (s.expr (s.expr (s.slot r).ty).y).y).y).x = 0 →
      j.read (.exprHash (s.slot c).ty exprHashWitness) →
      indSpecHash = s.tagged .indSpec [0] [(s.slot c).name, exprHashWitness] →
      j.read (.exprHash (s.slot r).ty exprHashWitness2) →
      infoRecHash = s.tagged .infoRec [(s.slot r).u, 0, 0, 1, 0, 0, 0] [(s.slot r).name, exprHashWitness2] →
      addrBlockHash = s.tagged .addrBlock [(s.slot c).u, 0, 1] [indSpecHash] →
      infoIndHash = s.tagged .infoInd [(s.slot c).u, 0, 0, 0, 0] [(s.slot c).name, exprHashWitness] →
      (s.slot c).rank = rank →
      (s.slot c).hasValue = 0 →
      s.stored .axiomSet (s.slot c).axioms →
      s.stored .axiomSet 0 →
      (s.axiomSet (s.slot c).axioms).digest = (s.axiomSet 0).digest →
      j.read (.slotPrivate c slotPrivateOfSlot) →
      ((1 - slotPrivateOfSlot) = 1 → j.read (.interfaceRoot rank interfaces)) →
      blockInterfaceHash = s.tagged .blockInterface [] [addrBlockHash, interfaces] →
      addrMemberHash = s.tagged .addrMember [0, 0, 0] [(if slotPrivateOfSlot = 1 then addrBlockHash else
          blockInterfaceHash)] →
      addrMemberHash = (s.slot c).address →
      coreHash = s.tagged .core [] [addrMemberHash, infoIndHash, (s.axiomSet (s.slot c).axioms).digest] →
      (s.slot r).rank = rank →
      (s.slot r).hasValue = 0 →
      s.stored .axiomSet (s.slot r).axioms →
      s.stored .axiomSet 0 →
      (s.axiomSet (s.slot r).axioms).digest = (s.axiomSet 0).digest →
      j.read (.slotPrivate r slotPrivateOfSlot2) →
      ((1 - slotPrivateOfSlot2) = 1 → j.read (.interfaceRoot rank interfaces)) →
      blockInterfaceHash2 = s.tagged .blockInterface [] [addrBlockHash, interfaces] →
      addrMemberHash2 = s.tagged .addrMember [2, 0, 0] [(if slotPrivateOfSlot2 = 1 then addrBlockHash else
          blockInterfaceHash2)] →
      addrMemberHash2 = (s.slot r).address →
      coreHash2 = s.tagged .core [] [addrMemberHash2, infoRecHash, (s.axiomSet (s.slot r).axioms).digest] →
      Admission s j [
        ⟨1, .free, .nestedStageSlot 0 c first rank⟩,
        ⟨1, .free, .nestedStageSlot 0 r first rank⟩,
        ⟨(1 - 0), .fixed, .interfaceFields rank r 2 0 0 (s.slot r).u 0 0 1 0 0 0⟩,
        ⟨1, .fixed, .interfaceAdmission rank⟩,
        ⟨(1 - 0), .fixed, .interfaceFields rank c 0 0 0 (s.slot c).u 0 0 0 0 0 0⟩,
        ⟨1, .free, .indData c 0 0 0 0 rank⟩,
        ⟨1, .free, .recData r (0 + 1) 0 rank⟩,
        ⟨0, .free, .recK r 0 rank⟩,
        ⟨(1 - slotPrivateOfSlot), .free, .interfaceCoordinate rank c 0 0 0⟩,
        ⟨1, .free, .address c addrMemberHash⟩,
        ⟨1, .free, .exportCore c coreHash⟩,
        ⟨1, .free, .admitted c rank⟩,
        ⟨1, .free, .constType c (s.slot c).u (s.slot c).ty rank⟩,
        ⟨(1 - slotPrivateOfSlot2), .free, .interfaceCoordinate rank r 2 0 0⟩,
        ⟨1, .free, .address r addrMemberHash2⟩,
        ⟨1, .free, .exportCore r coreHash2⟩,
        ⟨1, .free, .admitted r rank⟩,
        ⟨1, .free, .constType r (s.slot r).u (s.slot r).ty rank⟩]

  -- rule/inductive.rs Rule::direct_admission
  | adm_direct
      (c r ctors rules levels recId first recS rank premise0Rank result recursive : Cell)
      (slotPrivateOfSlot slotPrivateOfSlot2 : Cell)
      (specChain ruleChain exprHashWitness interfaces : Digest)
      (nameStrHash : Digest)
      (addrBlockHash : Digest)
      (infoIndHash : Digest)
      (blockInterfaceHash : Digest)
      (addrMemberHash : Digest)
      (coreHash : Digest)
      (blockInterfaceHash2 : Digest)
      (addrMemberHash2 : Digest)
      (coreHash2 : Digest) :
      s.allStored .slot [c, r] →
      s.allStored .exprArray [ctors, rules] →
      s.allStored .levelArray [levels] →
      s.allStored .expr [recId, recS] →
      s.allStored .level [] →
      s.allStored .axiomSet [] →
      Ranged first →
      Ranged rank →
      Lt28 0 rank →
      j.read (.admissionSpan 1 ctors first rank) →
      Lt28 0 (s.exprArray ctors).len →
      (s.exprArray ctors).len = (s.exprArray rules).len →
      j.read (.slotPrivate c 0) →
      j.read (.slotPrivate r 0) →
      (s.slot c).kind = 4 →
      (s.slot r).kind = 6 →
      (s.slot r).u = ((s.slot c).u + 1) →
      s.stored .expr (s.slot c).ty →
      (s.expr (s.slot c).ty).kind = 2 →
      s.stored .expr (s.slot r).ty →
      (s.expr (s.slot r).ty).kind = 6 →
      s.stored .expr (s.expr (s.slot r).ty).x →
      (s.expr (s.expr (s.slot r).ty).x).kind = 6 →
      s.stored .expr (s.expr (s.expr (s.slot r).ty).x).x →
      (s.expr (s.expr (s.expr (s.slot r).ty).x).x).kind = 3 →
      (s.expr (s.expr (s.expr (s.slot r).ty).x).x).x = c →
      s.stored .levelArray (s.expr (s.expr (s.expr (s.slot r).ty).x).x).y →
      (s.levelArray (s.expr (s.expr (s.expr (s.slot r).ty).x).x).y).len = (s.slot c).u →
      j.read (.levelParams (s.expr (s.expr (s.expr (s.slot r).ty).x).x).y 1) →
      s.stored .expr (s.expr (s.expr (s.slot r).ty).x).y →
      (s.expr (s.expr (s.expr (s.slot r).ty).x).y).kind = 2 →
      s.stored .level (s.expr (s.expr (s.expr (s.slot r).ty).x).y).x →
      (s.level (s.expr (s.expr (s.expr (s.slot r).ty).x).y).x).kind = (0 + 1) →
      (s.level (s.expr (s.expr (s.expr (s.slot r).ty).x).y).x).x = 0 →
      nameStrHash = s.tagged .nameStr [3, 114, 101, 99] [(s.slot c).name] →
      (s.slot r).name = nameStrHash →
      (s.expr recS).kind = 2 →
      Lt28 premise0Rank rank →
      j.read (.check (s.slot r).ty recS premise0Rank) →
      s.stored .expr (s.slot c).ty →
      (s.expr (s.slot c).ty).kind = 2 →
      j.read (.pos (s.expr (s.slot c).ty).x) →
      (s.levelArray levels).len = (s.slot c).u →
      j.read (.levelParams levels 0) →
      (s.expr recId).kind = 3 →
      (s.expr recId).x = r →
      s.stored .levelArray (s.expr recId).y →
      (s.levelArray (s.expr recId).y).len = (s.slot r).u →
      j.read (.levelParams (s.expr recId).y 0) →
      s.stored .expr result →
      (s.expr result).kind = 6 →
      (s.expr result).x = (s.expr (s.expr (s.slot r).ty).x).x →
      s.stored .expr (s.expr result).y →
      (s.expr (s.expr result).y).kind = 4 →
      s.stored .expr (s.expr (s.expr result).y).x →
      (s.expr (s.expr (s.expr result).y).x).kind = 0 →
      (s.expr (s.expr (s.expr result).y).x).x = ((s.exprArray ctors).len + 1) →
      s.stored .expr (s.expr (s.expr result).y).y →
      (s.expr (s.expr (s.expr result).y).y).kind = 0 →
      (s.expr (s.expr (s.expr result).y).y).x = 0 →
      IsBit recursive →
      j.read (.directPrefix c r ctors levels recId (s.expr (s.expr (s.slot r).ty).x).x 0 0 ctors rules result
          recursive specChain ruleChain) →
      j.read (.exprHash (s.slot c).ty exprHashWitness) →
      addrBlockHash = s.tagged .addrBlock [(s.slot c).u, 0, 1] [specChain] →
      infoIndHash = s.tagged .infoInd [(s.slot c).u, 0, 0, (s.exprArray ctors).len, recursive] [(s.slot c).name,
          exprHashWitness] →
      (s.slot c).rank = rank →
      (s.slot c).hasValue = 0 →
      s.stored .axiomSet (s.slot c).axioms →
      s.stored .axiomSet 0 →
      (s.axiomSet (s.slot c).axioms).digest = (s.axiomSet 0).digest →
      j.read (.slotPrivate c slotPrivateOfSlot) →
      ((1 - slotPrivateOfSlot) = 1 → j.read (.interfaceRoot rank interfaces)) →
      blockInterfaceHash = s.tagged .blockInterface [] [addrBlockHash, interfaces] →
      addrMemberHash = s.tagged .addrMember [0, 0, 0] [(if slotPrivateOfSlot = 1 then addrBlockHash else
          blockInterfaceHash)] →
      addrMemberHash = (s.slot c).address →
      coreHash = s.tagged .core [] [addrMemberHash, infoIndHash, (s.axiomSet (s.slot c).axioms).digest] →
      (s.slot r).rank = rank →
      (s.slot r).hasValue = 0 →
      s.stored .axiomSet (s.slot r).axioms →
      s.stored .axiomSet 0 →
      (s.axiomSet (s.slot r).axioms).digest = (s.axiomSet 0).digest →
      j.read (.slotPrivate r slotPrivateOfSlot2) →
      ((1 - slotPrivateOfSlot2) = 1 → j.read (.interfaceRoot rank interfaces)) →
      blockInterfaceHash2 = s.tagged .blockInterface [] [addrBlockHash, interfaces] →
      addrMemberHash2 = s.tagged .addrMember [2, 0, 0] [(if slotPrivateOfSlot2 = 1 then addrBlockHash else
          blockInterfaceHash2)] →
      addrMemberHash2 = (s.slot r).address →
      coreHash2 = s.tagged .core [] [addrMemberHash2, ruleChain, (s.axiomSet (s.slot r).axioms).digest] →
      Admission s j [
        ⟨1, .free, .nestedStageSlot ctors c first rank⟩,
        ⟨1, .free, .nestedStageSlot ctors r first rank⟩,
        ⟨(1 - 0), .fixed, .interfaceFields rank r 2 0 0 (s.slot r).u 0 0 1 (s.exprArray ctors).len 0 (s.exprArray
            ctors).len⟩,
        ⟨1, .fixed, .interfaceAdmission rank⟩,
        ⟨(1 - 0), .fixed, .interfaceFields rank c 0 0 0 (s.slot c).u 0 0 (s.exprArray ctors).len recursive 0 0⟩,
        ⟨1, .free, .indData c 0 0 (s.exprArray ctors).len recursive rank⟩,
        ⟨1, .free, .recData r ((s.exprArray ctors).len + 1) 0 rank⟩,
        ⟨0, .free, .recK r 0 rank⟩,
        ⟨(1 - slotPrivateOfSlot), .free, .interfaceCoordinate rank c 0 0 0⟩,
        ⟨1, .free, .address c addrMemberHash⟩,
        ⟨1, .free, .exportCore c coreHash⟩,
        ⟨1, .free, .admitted c rank⟩,
        ⟨1, .free, .constType c (s.slot c).u (s.slot c).ty rank⟩,
        ⟨(1 - slotPrivateOfSlot2), .free, .interfaceCoordinate rank r 2 0 0⟩,
        ⟨1, .free, .address r addrMemberHash2⟩,
        ⟨1, .free, .exportCore r coreHash2⟩,
        ⟨1, .free, .admitted r rank⟩,
        ⟨1, .free, .constType r (s.slot r).u (s.slot r).ty rank⟩,
        ⟨1, .free, .directBlock c r ctors levels recId (s.expr (s.expr (s.slot r).ty).x).x 0 rank first addrBlockHash⟩]

  -- rule/inductive.rs Rule::direct_admission
  | adm_direct_prop
      (c r ctors rules levels recId first recS rank premise0Rank result recursive : Cell)
      (slotPrivateOfSlot slotPrivateOfSlot2 : Cell)
      (specChain ruleChain exprHashWitness interfaces : Digest)
      (nameStrHash : Digest)
      (addrBlockHash : Digest)
      (infoIndHash : Digest)
      (blockInterfaceHash : Digest)
      (addrMemberHash : Digest)
      (coreHash : Digest)
      (blockInterfaceHash2 : Digest)
      (addrMemberHash2 : Digest)
      (coreHash2 : Digest) :
      s.allStored .slot [c, r] →
      s.allStored .exprArray [ctors, rules] →
      s.allStored .levelArray [levels] →
      s.allStored .expr [recId, recS] →
      s.allStored .level [] →
      s.allStored .axiomSet [] →
      Ranged first →
      Ranged rank →
      Lt28 0 rank →
      j.read (.admissionSpan 1 ctors first rank) →
      Lt28 0 (s.exprArray ctors).len →
      (s.exprArray ctors).len = (s.exprArray rules).len →
      j.read (.slotPrivate c 0) →
      j.read (.slotPrivate r 0) →
      (s.slot c).kind = 4 →
      (s.slot r).kind = 6 →
      (s.slot r).u = ((s.slot c).u + (bit ((s.exprArray ctors).len = 1))) →
      s.stored .expr (s.slot c).ty →
      (s.expr (s.slot c).ty).kind = 2 →
      s.stored .expr (s.slot r).ty →
      (s.expr (s.slot r).ty).kind = 6 →
      s.stored .expr (s.expr (s.slot r).ty).x →
      (s.expr (s.expr (s.slot r).ty).x).kind = 6 →
      s.stored .expr (s.expr (s.expr (s.slot r).ty).x).x →
      (s.expr (s.expr (s.expr (s.slot r).ty).x).x).kind = 3 →
      (s.expr (s.expr (s.expr (s.slot r).ty).x).x).x = c →
      s.stored .levelArray (s.expr (s.expr (s.expr (s.slot r).ty).x).x).y →
      (s.levelArray (s.expr (s.expr (s.expr (s.slot r).ty).x).x).y).len = (s.slot c).u →
      j.read (.levelParams (s.expr (s.expr (s.expr (s.slot r).ty).x).x).y (bit ((s.exprArray ctors).len = 1))) →
      s.stored .expr (s.expr (s.expr (s.slot r).ty).x).y →
      (s.expr (s.expr (s.expr (s.slot r).ty).x).y).kind = 2 →
      s.stored .level (s.expr (s.expr (s.expr (s.slot r).ty).x).y).x →
      (s.level (s.expr (s.expr (s.expr (s.slot r).ty).x).y).x).kind = (0 + ((bit ((s.exprArray ctors).len = 1)) * 1)) →
      (s.level (s.expr (s.expr (s.expr (s.slot r).ty).x).y).x).x = 0 →
      nameStrHash = s.tagged .nameStr [3, 114, 101, 99] [(s.slot c).name] →
      (s.slot r).name = nameStrHash →
      (s.expr recS).kind = 2 →
      Lt28 premise0Rank rank →
      j.read (.check (s.slot r).ty recS premise0Rank) →
      s.stored .expr (s.slot c).ty →
      (s.expr (s.slot c).ty).kind = 2 →
      j.read (.zero (s.expr (s.slot c).ty).x) →
      (s.levelArray levels).len = (s.slot c).u →
      j.read (.levelParams levels 0) →
      (s.expr recId).kind = 3 →
      (s.expr recId).x = r →
      s.stored .levelArray (s.expr recId).y →
      (s.levelArray (s.expr recId).y).len = (s.slot r).u →
      j.read (.levelParams (s.expr recId).y 0) →
      s.stored .expr result →
      (s.expr result).kind = 6 →
      (s.expr result).x = (s.expr (s.expr (s.slot r).ty).x).x →
      s.stored .expr (s.expr result).y →
      (s.expr (s.expr result).y).kind = 4 →
      s.stored .expr (s.expr (s.expr result).y).x →
      (s.expr (s.expr (s.expr result).y).x).kind = 0 →
      (s.expr (s.expr (s.expr result).y).x).x = ((s.exprArray ctors).len + 1) →
      s.stored .expr (s.expr (s.expr result).y).y →
      (s.expr (s.expr (s.expr result).y).y).kind = 0 →
      (s.expr (s.expr (s.expr result).y).y).x = 0 →
      IsBit recursive →
      j.read (.directPrefix c r ctors levels recId (s.expr (s.expr (s.slot r).ty).x).x 1 ((bit ((s.exprArray
          ctors).len = 1)) * (1 - recursive)) ctors rules result recursive specChain ruleChain) →
      j.read (.exprHash (s.slot c).ty exprHashWitness) →
      addrBlockHash = s.tagged .addrBlock [(s.slot c).u, 0, 1] [specChain] →
      infoIndHash = s.tagged .infoInd [(s.slot c).u, 0, 0, (s.exprArray ctors).len, recursive] [(s.slot c).name,
          exprHashWitness] →
      (s.slot c).rank = rank →
      (s.slot c).hasValue = 0 →
      s.stored .axiomSet (s.slot c).axioms →
      s.stored .axiomSet 0 →
      (s.axiomSet (s.slot c).axioms).digest = (s.axiomSet 0).digest →
      j.read (.slotPrivate c slotPrivateOfSlot) →
      ((1 - slotPrivateOfSlot) = 1 → j.read (.interfaceRoot rank interfaces)) →
      blockInterfaceHash = s.tagged .blockInterface [] [addrBlockHash, interfaces] →
      addrMemberHash = s.tagged .addrMember [0, 0, 0] [(if slotPrivateOfSlot = 1 then addrBlockHash else
          blockInterfaceHash)] →
      addrMemberHash = (s.slot c).address →
      coreHash = s.tagged .core [] [addrMemberHash, infoIndHash, (s.axiomSet (s.slot c).axioms).digest] →
      (s.slot r).rank = rank →
      (s.slot r).hasValue = 0 →
      s.stored .axiomSet (s.slot r).axioms →
      s.stored .axiomSet 0 →
      (s.axiomSet (s.slot r).axioms).digest = (s.axiomSet 0).digest →
      j.read (.slotPrivate r slotPrivateOfSlot2) →
      ((1 - slotPrivateOfSlot2) = 1 → j.read (.interfaceRoot rank interfaces)) →
      blockInterfaceHash2 = s.tagged .blockInterface [] [addrBlockHash, interfaces] →
      addrMemberHash2 = s.tagged .addrMember [2, 0, 0] [(if slotPrivateOfSlot2 = 1 then addrBlockHash else
          blockInterfaceHash2)] →
      addrMemberHash2 = (s.slot r).address →
      coreHash2 = s.tagged .core [] [addrMemberHash2, ruleChain, (s.axiomSet (s.slot r).axioms).digest] →
      Admission s j [
        ⟨1, .free, .nestedStageSlot ctors c first rank⟩,
        ⟨1, .free, .nestedStageSlot ctors r first rank⟩,
        ⟨(1 - 0), .fixed, .interfaceFields rank r 2 0 0 (s.slot r).u 0 0 1 (s.exprArray ctors).len ((bit
            ((s.exprArray ctors).len = 1)) * (1 - recursive)) (s.exprArray ctors).len⟩,
        ⟨1, .fixed, .interfaceAdmission rank⟩,
        ⟨(1 - 0), .fixed, .interfaceFields rank c 0 0 0 (s.slot c).u 0 0 (s.exprArray ctors).len recursive 0 0⟩,
        ⟨1, .free, .indData c 0 0 (s.exprArray ctors).len recursive rank⟩,
        ⟨1, .free, .recData r ((s.exprArray ctors).len + 1) 0 rank⟩,
        ⟨((bit ((s.exprArray ctors).len = 1)) * (1 - recursive)), .free, .recK r 0 rank⟩,
        ⟨(1 - slotPrivateOfSlot), .free, .interfaceCoordinate rank c 0 0 0⟩,
        ⟨1, .free, .address c addrMemberHash⟩,
        ⟨1, .free, .exportCore c coreHash⟩,
        ⟨1, .free, .admitted c rank⟩,
        ⟨1, .free, .constType c (s.slot c).u (s.slot c).ty rank⟩,
        ⟨(1 - slotPrivateOfSlot2), .free, .interfaceCoordinate rank r 2 0 0⟩,
        ⟨1, .free, .address r addrMemberHash2⟩,
        ⟨1, .free, .exportCore r coreHash2⟩,
        ⟨1, .free, .admitted r rank⟩,
        ⟨1, .free, .constType r (s.slot r).u (s.slot r).ty rank⟩,
        ⟨1, .free, .directBlock c r ctors levels recId (s.expr (s.expr (s.slot r).ty).x).x 1 rank first addrBlockHash⟩]

  -- rule/nested/publish.rs Rule::nested_seal
  | adm_nested_block
      (block shadows templates publicCtors shadowCtors sourceCtors ctorRecipes aliases targets : Cell)
      (auxTypes auxCtors ctorSources shadowRecs publicRecs hidden levels shifted np u count : Cell)
      (nminors isRec large privateRank first ax rank premise0Rank premise1Rank blockAxioms : Cell)
      (premise2Rank : Cell)
      (root chain : Digest)
      (addrBlockHash : Digest)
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
      (s.axiomSet blockAxioms).digest = (s.axiomSet ax).digest →
      addrBlockHash = s.tagged .addrBlock [(s.levelArray levels).len, np, (s.exprArray block).len] [] →
      chain = root →
      j.read (.nestedOuter sealContext count (s.exprArray publicCtors).len nminors chain) →
      Admission s j [
        ⟨1, .fixed, .interfaceAdmission rank⟩,
        ⟨1, .fixed, .nestedOuter sealContext 0 0 0 addrBlockHash⟩,
        ⟨1, .free, .blockDone block first rank 1⟩]

  -- rule.rs admission_spans
  | admission_span
      (staged first last owner hasNext nextFirst : Cell) :
      IsBit staged →
      Ranged first →
      Ranged last →
      Lt28 0 first →
      ((1 - staged) = 1 → first = last) →
      ((1 - staged) = 1 → owner = 0) →
      (staged = 1 → Lt28 first last) →
      (staged = 1 → s.stored .exprArray owner) →
      (hasNext = 1 → Lt28 last nextFirst) →
      IsBit hasNext →
      s.successor .span first hasNext nextFirst →
      Admission s j [
        ⟨1, .free, .admissionSpan staged owner first last⟩]

  -- rule/family.rs Rule::family_type
  | adm_family_type
      (c block S sortId last entry i rank sealKind premise0Rank premise1Rank : Cell) :
      s.allStored .slot [c] →
      s.allStored .exprArray [block] →
      s.allStored .expr [S, sortId, entry] →
      s.allStored .levelArray [] →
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

  -- rule/family.rs Rule::family_admission
  | adm_family
      (c r ax block params indices fullIndices majorArgs majorArray pre tShifted resultSort : Cell)
      (indConst majorType major motiveSort motiveTail motiveTy motive atMajor conclusion : Cell)
      (recBody shifted l resultLevel first hasK large recConst recApplied recLevels ctors : Cell)
      (minors rhses recEntries motives indEntry recEntry i offset sharedParams terminal domains : Cell)
      (n ready recS rank premise0Rank premise1Rank recursive erasable nullary slotPrivateOfSlot : Cell)
      (groupRecursive memberAxioms groupPrevRecursive groupPrevErasable groupAxioms : Cell)
      (nextGroupAxioms premise2Rank typeAxioms slotPrivateOfSlot2 slotPrivateOfSlot3 : Cell)
      (root specChain ruleChain groupSpec indBlock exprHashWitness exprHashWitness2 interfaces : Digest)
      (chainHash : Digest)
      (nameStrHash : Digest)
      (indSpecHash : Digest)
      (infoRecHash : Digest)
      (infoIndHash : Digest)
      (blockInterfaceHash : Digest)
      (addrMemberHash : Digest)
      (coreHash : Digest)
      (blockInterfaceHash2 : Digest)
      (addrMemberHash2 : Digest)
      (coreHash2 : Digest)
      (family : FamilyContext)
      (group : FamilyGroupContext) :
      family = {
        block := block, recEntries := recEntries, params := params, shifted := shifted, pre := pre,
        motives := motives, ind := c, recursor := r, i := i, offset := offset, ctors := ctors,
        minors := minors, rhses := rhses, indConst := indConst, motive := motive,
        recApplied := recApplied, recConst := recConst, level := l, large := large, axioms := ax,
        ready := ready, rank := rank, indices := (s.exprArray indices).len, root := root
      } →
      group = {
        block := block, recEntries := recEntries, params := params, shifted := shifted, pre := pre,
        motives := motives, minors := minors, level := l, large := large, axioms := ax,
        first := first, ready := ready, rank := rank, isPrivate := slotPrivateOfSlot, root := root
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
      Le28 premise0Rank ready →
      Le28 premise1Rank ready →
      (s.exprArray ctors).len = (s.exprArray rhses).len →
      IsBit recursive →
      IsBit erasable →
      IsBit nullary →
      j.read (.slotPrivate c slotPrivateOfSlot) →
      j.read (.slotPrivate r slotPrivateOfSlot) →
      IsBit groupRecursive →
      j.read (.familyGroup group groupRecursive) →
      j.read (.familyChain family (s.exprArray ctors).len
          memberAxioms recursive erasable nullary specChain ruleChain) →
      IsBit groupPrevRecursive →
      IsBit groupPrevErasable →
      j.read (.familyGroupChain group i offset groupAxioms groupPrevRecursive groupPrevErasable groupSpec) →
      chainHash = s.compress groupSpec specChain →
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
      (s.expr recS).kind = 2 →
      Lt28 premise2Rank rank →
      j.read (.check (s.slot r).ty recS premise2Rank) →
      nameStrHash = s.tagged .nameStr [3, 114, 101, 99] [(s.slot c).name] →
      (s.slot r).name = nameStrHash →
      j.read (.blockHash block (s.slot c).ty indBlock) →
      indSpecHash = s.tagged .indSpec [(s.exprArray ctors).len] [(s.slot c).name, indBlock] →
      j.read (.exprHash (s.slot r).ty exprHashWitness) →
      infoRecHash = s.tagged .infoRec [(s.slot r).u, (s.exprArray params).len, (s.exprArray indices).len,
          (s.exprArray block).len, (s.exprArray minors).len, hasK, (s.exprArray ctors).len] [(s.slot r).name,
          exprHashWitness] →
      j.read (.blockAxioms block (s.slot c).ty typeAxioms) →
      j.read (.exprHash (s.slot c).ty exprHashWitness2) →
      infoIndHash = s.tagged .infoInd [(s.slot c).u, (s.exprArray params).len, (s.exprArray indices).len,
          (s.exprArray ctors).len, groupRecursive] [(s.slot c).name, exprHashWitness2] →
      s.stored .expr (s.slot c).ty →
      j.read (.axiomUnion ax ax (s.expr (s.slot c).ty).axioms 0) →
      j.read (.familyName block c (s.slot c).name) →
      (s.slot c).rank = rank →
      (s.slot c).hasValue = 0 →
      s.stored .axiomSet (s.slot c).axioms →
      (s.axiomSet (s.slot c).axioms).digest = (s.axiomSet ax).digest →
      j.read (.slotPrivate c slotPrivateOfSlot2) →
      ((1 - slotPrivateOfSlot2) = 1 → j.read (.interfaceRoot rank interfaces)) →
      blockInterfaceHash = s.tagged .blockInterface [] [root, interfaces] →
      addrMemberHash = s.tagged .addrMember [0, i, 0] [(if slotPrivateOfSlot2 = 1 then root else blockInterfaceHash)] →
      addrMemberHash = (s.slot c).address →
      coreHash = s.tagged .core [] [addrMemberHash, infoIndHash, (s.axiomSet (s.slot c).axioms).digest] →
      s.stored .expr (s.slot r).ty →
      j.read (.axiomUnion ax ax (s.expr (s.slot r).ty).axioms 0) →
      j.read (.familyName block r (s.slot r).name) →
      (s.slot r).rank = rank →
      (s.slot r).hasValue = 0 →
      s.stored .axiomSet (s.slot r).axioms →
      (s.axiomSet (s.slot r).axioms).digest = (s.axiomSet ax).digest →
      j.read (.slotPrivate r slotPrivateOfSlot3) →
      ((1 - slotPrivateOfSlot3) = 1 → j.read (.interfaceRoot rank interfaces)) →
      blockInterfaceHash2 = s.tagged .blockInterface [] [root, interfaces] →
      addrMemberHash2 = s.tagged .addrMember [2, i, 0] [(if slotPrivateOfSlot3 = 1 then root else blockInterfaceHash2)] →
      addrMemberHash2 = (s.slot r).address →
      coreHash2 = s.tagged .core [] [addrMemberHash2, ruleChain, (s.axiomSet (s.slot r).axioms).digest] →
      Admission s j [
        ⟨1, .fixed, .familyGroupChain group (i + 1) (offset + (s.exprArray ctors).len) nextGroupAxioms (bitOr
            groupPrevRecursive recursive) (groupPrevErasable * erasable) chainHash⟩,
        ⟨1, .free, .nestedStageSlot block r ready rank⟩,
        ⟨1, .free, .familyChain family 0 typeAxioms 0 1 1
            indSpecHash infoRecHash⟩,
        ⟨(1 - slotPrivateOfSlot), .fixed, .interfaceFields rank c 0 i 0 (s.slot c).u (s.exprArray params).len
            (s.exprArray indices).len (s.exprArray ctors).len groupRecursive 0 0⟩,
        ⟨(1 - slotPrivateOfSlot), .fixed, .interfaceFields rank r 2 i 0 (s.slot r).u (s.exprArray params).len
            (s.exprArray indices).len (s.exprArray block).len (s.exprArray minors).len hasK (s.exprArray
            ctors).len⟩,
        ⟨1, .free, .recData r (((s.exprArray params).len + (s.exprArray block).len) + (s.exprArray minors).len)
            (s.exprArray indices).len rank⟩,
        ⟨1, .free, .indData c (s.exprArray params).len (s.exprArray indices).len (s.exprArray ctors).len
            groupRecursive rank⟩,
        ⟨hasK, .free, .recK r (s.exprArray params).len rank⟩,
        ⟨(1 - slotPrivateOfSlot2), .free, .interfaceCoordinate rank c 0 i 0⟩,
        ⟨1, .free, .address c addrMemberHash⟩,
        ⟨1, .free, .exportCore c coreHash⟩,
        ⟨1, .free, .admitted c rank⟩,
        ⟨1, .free, .constType c (s.slot c).u (s.slot c).ty rank⟩,
        ⟨(1 - slotPrivateOfSlot3), .free, .interfaceCoordinate rank r 2 i 0⟩,
        ⟨1, .free, .address r addrMemberHash2⟩,
        ⟨1, .free, .exportCore r coreHash2⟩,
        ⟨1, .free, .admitted r rank⟩,
        ⟨1, .free, .constType r (s.slot r).u (s.slot r).ty rank⟩,
        ⟨1, .free, .familyContext family⟩,
        ⟨1, .free, .familyTarget block recEntries params shifted pre motives i indConst motive recApplied
            (s.exprArray indices).len⟩]

  -- rule/family.rs Rule::family_block
  | adm_family_block
      (ax block recEntries params motives minors pre shifted l large first prefixWithMotives : Cell)
      (ready rank isPrivate groupRecursive groupErasable groupAxioms : Cell)
      (groupSpec : Digest)
      (addrBlockHash : Digest)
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
      addrBlockHash = s.tagged .addrBlock [(s.levelArray shifted).len, (s.exprArray params).len, (s.exprArray
          block).len] [] →
      IsBit isPrivate →
      IsBit groupRecursive →
      IsBit groupErasable →
      s.stored .axiomSet groupAxioms →
      (s.axiomSet groupAxioms).digest = (s.axiomSet ax).digest →
      j.read (.familyGroupChain group (s.exprArray block).len (s.exprArray minors).len groupAxioms groupRecursive
          groupErasable groupSpec) →
      large = (bitOr (s.level l).positive ((bit ((s.exprArray block).len = 1)) * ((bit ((s.exprArray minors).len =
          0)) + ((bit ((s.exprArray minors).len = 1)) * groupErasable)))) →
      Admission s j [
        ⟨(1 - isPrivate), .fixed, .interfaceAdmission rank⟩,
        ⟨isPrivate, .fixed, .privateFamilyUse block rank⟩,
        ⟨1, .fixed, .familyGroupChain group 0 0 0 0 1 addrBlockHash⟩,
        ⟨1, .free, .familyGroup group groupRecursive⟩,
        ⟨1, .free, .familySeal block recEntries (s.levelArray shifted).len (s.exprArray params).len (s.exprArray
            block).len (s.exprArray minors).len groupRecursive (bitOr (s.level l).positive ((bit ((s.exprArray
            block).len = 1)) * ((bit ((s.exprArray minors).len = 0)) + ((bit ((s.exprArray minors).len = 1)) *
            groupErasable)))) isPrivate rank⟩,
        ⟨1, .free, .blockDone block first rank 0⟩]

  -- rule/quotient.rs Rule::quotient_admission
  | adm_quot_type
      (c eq S rank premise0Rank premise1Rank : Cell) :
      s.allStored .slot [c, eq] →
      s.allStored .expr [S] →
      s.allStored .axiomSet [] →
      Ranged rank →
      Lt28 0 rank →
      j.read (.admissionSpan 0 0 rank rank) →
      (s.slot eq).kind = 4 →
      j.read (.address eq s.eqAddress) →
      j.read (.exprHash (s.slot eq).ty s.eqType) →
      Lt28 premise0Rank rank →
      j.read (.constType eq 1 (s.slot eq).ty premise0Rank) →
      (s.slot c).kind = 7 →
      (s.slot c).u = 1 →
      (s.slot c).rank = rank →
      (s.slot c).name = s.quot0Name →
      j.read (.exprHash (s.slot c).ty s.quot0Type) →
      Lt28 premise1Rank rank →
      j.read (.check (s.slot c).ty S premise1Rank) →
      s.stored .expr (s.slot c).ty →
      s.stored .axiomSet (s.slot c).axioms →
      (s.axiomSet (s.slot c).axioms).digest = s.emptyAxioms →
      s.stored .axiomSet (s.expr (s.slot c).ty).axioms →
      (s.axiomSet (s.expr (s.slot c).ty).axioms).digest = s.emptyAxioms →
      (s.slot c).address = s.quot0Address →
      Admission s j [
        ⟨1, .free, .address c s.quot0Address⟩,
        ⟨1, .free, .exportCore c s.quot0Core⟩,
        ⟨1, .free, .constType c (s.slot c).u (s.slot c).ty rank⟩,
        ⟨1, .free, .admitted c rank⟩]

  -- rule/quotient.rs Rule::quotient_admission
  | adm_quot_mk
      (c eq S rank premise0Rank premise1Rank : Cell) :
      s.allStored .slot [c, eq] →
      s.allStored .expr [S] →
      s.allStored .axiomSet [] →
      Ranged rank →
      Lt28 0 rank →
      j.read (.admissionSpan 0 0 rank rank) →
      (s.slot eq).kind = 4 →
      j.read (.address eq s.eqAddress) →
      j.read (.exprHash (s.slot eq).ty s.eqType) →
      Lt28 premise0Rank rank →
      j.read (.constType eq 1 (s.slot eq).ty premise0Rank) →
      (s.slot c).kind = 8 →
      (s.slot c).u = 1 →
      (s.slot c).rank = rank →
      (s.slot c).name = s.quot1Name →
      j.read (.exprHash (s.slot c).ty s.quot1Type) →
      Lt28 premise1Rank rank →
      j.read (.check (s.slot c).ty S premise1Rank) →
      s.stored .expr (s.slot c).ty →
      s.stored .axiomSet (s.slot c).axioms →
      (s.axiomSet (s.slot c).axioms).digest = s.emptyAxioms →
      s.stored .axiomSet (s.expr (s.slot c).ty).axioms →
      (s.axiomSet (s.expr (s.slot c).ty).axioms).digest = s.emptyAxioms →
      (s.slot c).address = s.quot1Address →
      Admission s j [
        ⟨1, .free, .address c s.quot1Address⟩,
        ⟨1, .free, .exportCore c s.quot1Core⟩,
        ⟨1, .free, .constType c (s.slot c).u (s.slot c).ty rank⟩,
        ⟨1, .free, .admitted c rank⟩]

  -- rule/quotient.rs Rule::quotient_admission
  | adm_quot_lift
      (c eq S rank premise0Rank premise1Rank : Cell) :
      s.allStored .slot [c, eq] →
      s.allStored .expr [S] →
      s.allStored .axiomSet [] →
      Ranged rank →
      Lt28 0 rank →
      j.read (.admissionSpan 0 0 rank rank) →
      (s.slot eq).kind = 4 →
      j.read (.address eq s.eqAddress) →
      j.read (.exprHash (s.slot eq).ty s.eqType) →
      Lt28 premise0Rank rank →
      j.read (.constType eq 1 (s.slot eq).ty premise0Rank) →
      (s.slot c).kind = 9 →
      (s.slot c).u = 2 →
      (s.slot c).rank = rank →
      (s.slot c).name = s.quot2Name →
      j.read (.exprHash (s.slot c).ty s.quot2Type) →
      Lt28 premise1Rank rank →
      j.read (.check (s.slot c).ty S premise1Rank) →
      s.stored .expr (s.slot c).ty →
      s.stored .axiomSet (s.slot c).axioms →
      (s.axiomSet (s.slot c).axioms).digest = s.emptyAxioms →
      s.stored .axiomSet (s.expr (s.slot c).ty).axioms →
      (s.axiomSet (s.expr (s.slot c).ty).axioms).digest = s.emptyAxioms →
      (s.slot c).address = s.quot2Address →
      Admission s j [
        ⟨1, .free, .address c s.quot2Address⟩,
        ⟨1, .free, .exportCore c s.quot2Core⟩,
        ⟨1, .free, .constType c (s.slot c).u (s.slot c).ty rank⟩,
        ⟨1, .free, .admitted c rank⟩]

  -- rule/quotient.rs Rule::quotient_admission
  | adm_quot_ind
      (c eq S rank premise0Rank premise1Rank : Cell) :
      s.allStored .slot [c, eq] →
      s.allStored .expr [S] →
      s.allStored .axiomSet [] →
      Ranged rank →
      Lt28 0 rank →
      j.read (.admissionSpan 0 0 rank rank) →
      (s.slot eq).kind = 4 →
      j.read (.address eq s.eqAddress) →
      j.read (.exprHash (s.slot eq).ty s.eqType) →
      Lt28 premise0Rank rank →
      j.read (.constType eq 1 (s.slot eq).ty premise0Rank) →
      (s.slot c).kind = 10 →
      (s.slot c).u = 1 →
      (s.slot c).rank = rank →
      (s.slot c).name = s.quot3Name →
      j.read (.exprHash (s.slot c).ty s.quot3Type) →
      Lt28 premise1Rank rank →
      j.read (.check (s.slot c).ty S premise1Rank) →
      s.stored .expr (s.slot c).ty →
      s.stored .axiomSet (s.slot c).axioms →
      (s.axiomSet (s.slot c).axioms).digest = s.emptyAxioms →
      s.stored .axiomSet (s.expr (s.slot c).ty).axioms →
      (s.axiomSet (s.expr (s.slot c).ty).axioms).digest = s.emptyAxioms →
      (s.slot c).address = s.quot3Address →
      Admission s j [
        ⟨1, .free, .address c s.quot3Address⟩,
        ⟨1, .free, .exportCore c s.quot3Core⟩,
        ⟨1, .free, .constType c (s.slot c).u (s.slot c).ty rank⟩,
        ⟨1, .free, .admitted c rank⟩]

end VLean.AdmissionRules
