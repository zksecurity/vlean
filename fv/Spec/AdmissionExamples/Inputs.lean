/-
Concrete inputs for the admission examples. Rust paths below are relative to
crates/vlean-circuit/src/. The examples exercise rule.rs Rule::admission,
rule/family.rs Rule::family_fields,
rule/nested/scan.rs Rule::nested_scan, rule/nested/map.rs Rule::nested_check_templates,
rule/nested/publish.rs Rule::nested_spec and rule/inductive.rs admission_airs.

Slot 0 declares an axiom of type Sort 0, and slot 1 defines Sort 0 at type
Sort 1. IDs 5 and 13 both decode to Sort 1. The definition's value check
returns 13, enabling DefEq against declared type ID 5. Check, Infer, Red and
DefEq use the core relations before either slot publishes ConstType or ConstValue.
Array 0 is empty in both stores. Expression array 1 contains Sort 0,
and level array 1 contains level zero. The initial spec hashes [1, 2, 0].
The family-name example compares two adjacent names in one block. Small digest
labels stand for observed hashes. Unread pins and observations outside the
displayed domains have dummy values. These inputs describe individual rows.

No theorem covers this file. The examples establish that particular rows can
be derived. The Rust correspondence below concerns the rules they exercise.
Link to Rust: mirror by inspection at 389aed5b5bdb9a10866cd2b34c4df5e8040c3b5c; no CI check of the correspondence.
-/
import Spec.Rules.Admission
import Spec.Rules.AdmissionDirect
import Spec.Rules.InductiveFamily
import Spec.Rules.NestedTranslation
import Spec.Rules.NestedRestore
import Spec.Rules.NestedPublish
import Spec.Rules.RecursiveRecursor

set_option autoImplicit false

namespace VLean.AdmissionRules.Examples

open VLean.Core

def label (n : Cell) : Digest := Vector.replicate 8 n

def exampleLevel (id : Cell) : Level :=
  if id = 0 then .zero else if id = 1 then .succ .zero else .succ (.succ .zero)

def sortLevelId (id : Cell) : Cell := if id = 1 then 0 else if id = 5 ∨ id = 13 then 1 else 2

def exampleStore : Store where
  stored table id := match table with
    | .expr => id = 1 ∨ id = 5 ∨ id = 9 ∨ id = 13
    | .level => id = 0 ∨ id = 1 ∨ id = 2
    | .axiomSet | .slot => id = 0 ∨ id = 1
    | .exprArray | .levelArray => id = 0 ∨ id = 1
  successor _ _ _ _ := False
  term id := .sort (exampleLevel (sortLevelId id))
  decodeLevel := exampleLevel
  terms id := if id = 1 then [.sort .zero] else []
  universes id := if id = 1 then [.zero] else []
  privateSlot _ := false
  annotationCount _ _ := 0
  earlierInner _ _ := False
  tagged tag scalars payload := match tag with
    | .addrBlock => if scalars = [1, 2, 0] ∧ payload = [] then label 32 else label 0
    | .addrAxiom => if scalars = [0] ∧ payload = [label 20, label 30] then label 10 else label 0
    | .addrDef => if scalars = [0] ∧ payload = [label 21, label 31, label 30] then label 11 else label 0
    | .infoAxiom => if scalars = [0] ∧ payload = [label 30] then label 12 else label 0
    | .infoDef => if scalars = [0] ∧ payload = [label 31, label 30] then label 13 else label 0
    | .core => if scalars = [] ∧ payload = [label 10, label 12, label 22] then label 14
      else if scalars = [] ∧ payload = [label 11, label 13, label 0] then label 15 else label 0
    | _ => label 0
  compress _ _ := label 0
  expr id := ⟨2, sortLevelId id, 0, 0, 0, 0, 0, 0⟩
  level id := if id = 0 then ⟨0, 0, 0, 0, 1, 0⟩ else ⟨2, id - 1, 0, 0, 0, 1⟩
  exprArray id := if id = 1 then ⟨1, 0, 1, 1, 0, 0⟩ else ⟨0, 0, 0, 0, 0, 0⟩
  levelArray id := if id = 1 then ⟨1, 0, 0, 1, 0⟩ else ⟨0, 0, 0, 0, 0⟩
  slot id := if id = 0 then ⟨0, 0, 1, 0, 0, 1, 2, label 20, label 10⟩
    else ⟨1, 0, 5, 1, 1, 0, 3, label 21, label 11⟩
  axiomSet id := if id = 0 then ⟨0, 0, label 0⟩ else ⟨1, 1, label 22⟩
  emptyAxioms := label 0
  eqAddress := label 0
  eqType := label 0
  quot0Address := label 0
  quot0Core := label 0
  quot0Name := label 0
  quot0Type := label 0
  quot1Address := label 0
  quot1Core := label 0
  quot1Name := label 0
  quot1Type := label 0
  quot2Address := label 0
  quot2Core := label 0
  quot2Name := label 0
  quot2Type := label 0
  quot3Address := label 0
  quot3Core := label 0
  quot3Name := label 0
  quot3Type := label 0

def initialBlock : NestedBlockContext where
  block := 0
  shadows := 0
  templates := 0
  publicCtors := 0
  levels := 1
  np := 2
  shadowCtors := 0
  sourceCtors := 0
  ctorRecipes := 0

def exampleDirectInputs : DirectInputs where
  ctorName _ _ _ _ := False
  levelsHash _ _ := False
  lamPrefixWire _ _ _ _ := False
  bvarAppWire _ _ _ _ := False
  selfDigest _ := label 0
  piDigest _ _ := label 0
  nextName table key name := match table with
    | .familyMembers => if key = 0 ∧ name = label 20 then some (0, label 21) else none
    | .directConstructors => none

def exampleEnvironment : Environment where
  kind c := if c = 0 then .axiomSlot else .definition
  natOpClass _ := 0
  eliminator _ := false
  eagerReduce _ := false
  constType _ _ _ _ := False
  constValue _ _ _ := False
  -- Neither slot has a pinned Nat, String or quotient address.
  natAddress _ := false
  stringAddress _ := none
  quotAddress _ := none
  -- The public axiom and definition already have types in the slot store,
  -- even before admission publishes ConstType. Neither slot is a recursor.
  slotType c := if c = 0 then .sort .zero else .sort (.succ .zero)
  slotPrivate _ := false
  recData _ _ _ _ := False

def exampleInputs : Inputs exampleStore where
  available fact := fact ∈ [
    .admissionSpan 0 0 2 2, .admissionSpan 0 0 3 3,
    .check 1 13 1, .check 5 9 1, .defEq 13 5 0 2, .exprHash 1 (label 30), .exprHash 5 (label 31),
    .axiomSingleton 1 (label 10), .axiomUnion 1 0 1 0, .axiomUnion 0 0 0 0]
  check := Circuit.Check exampleEnvironment RecursorRows.emptyDeclarations
  infer := Circuit.Infer exampleEnvironment RecursorRows.emptyDeclarations
  red := Circuit.Red exampleEnvironment RecursorRows.emptyDeclarations
  defEq := Circuit.DefEq exampleEnvironment RecursorRows.emptyDeclarations

end VLean.AdmissionRules.Examples
