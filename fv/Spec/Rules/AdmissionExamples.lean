/-
Concrete inputs for row-local smoke tests of Rule::admission in
crates/vlean-circuit/src/rule.rs, inspected at 389aed5b5bdb9a10866cd2b34c4df5e8040c3b5c.
Link by inspection only. Slot 0 declares an axiom of type Sort 0, and slot 1
defines Sort 0 at type Sort 1. IDs 5 and 13 both decode to Sort 1.
The definition's value check returns 13, enabling DefEq against declared type ID 5. Check, Infer, Red and DefEq use the core relations.
Small digest labels stand for observed hashes. Only the displayed store rows and
incoming messages are available. The examples exercise neither hashing nor a
complete batch trace. Unread quotient pins and values of the total store functions
outside their domains are dummy labels. The pre-admission environment has no
available constants. The empty family and nested fold examples use array ID 0
in both stores and a block hash label for the initial specification.
-/
import Spec.Rules.Admission
import Spec.Rules.InductiveFamily
import Spec.Rules.NestedTranslation
import Spec.Rules.NestedRestore
import Spec.Rules.NestedPublish
import Spec.Rules.Typing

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
    | .exprArray | .levelArray => id = 0
  successor _ _ _ _ := False
  term id := .sort (exampleLevel (sortLevelId id))
  decodeLevel := exampleLevel
  terms _ := []
  universes _ := []
  privateSlot _ := false
  annotationCount _ _ := 0
  earlierInner _ _ := False
  tagged tag scalars payload := match tag with
    | .addrBlock => if scalars = [0, 0, 0] ∧ payload = [] then label 32 else label 0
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
  exprArray _ := ⟨0, 0, 0, 0, 0, 0⟩
  levelArray _ := ⟨0, 0, 0, 0, 0⟩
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

def emptyBlock : NestedBlockContext where
  block := 0
  shadows := 0
  templates := 0
  publicCtors := 0
  levels := 0
  np := 0
  shadowCtors := 0
  sourceCtors := 0
  ctorRecipes := 0

def exampleEnvironment : Environment where
  kind c := if c = 0 then .axiomSlot else .definition
  natOpClass _ := 0
  eliminator _ := false
  eagerReduce _ := false
  constType _ _ _ _ := False
  constValue _ _ _ := False

def exampleInputs : Inputs exampleStore where
  available fact := fact ∈ [
    .admissionSpan 0 0 2 2, .admissionSpan 0 0 3 3,
    .check 1 13 1, .check 5 9 1, .defEq 13 5 0 2, .exprHash 1 (label 30), .exprHash 5 (label 31),
    .axiomSingleton 1 (label 10), .axiomUnion 1 0 1 0, .axiomUnion 0 0 0 0]
  check := Check exampleEnvironment
  infer := Infer exampleEnvironment
  red := Red exampleEnvironment
  defEq := VLean.Core.DefEq exampleEnvironment
  inst := Inst
  abs := Abs
  linst := LInst
  linstS := LInstS

end VLean.AdmissionRules.Examples
