/-
Concrete inputs for row-local smoke tests of Rule::admission in
crates/vlean-circuit/src/rule.rs, inspected at 389aed5b5bdb9a10866cd2b34c4df5e8040c3b5c.
Link by inspection only. Slot 0 declares an axiom of type Sort 0, and slot 1
defines Sort 0 at type Sort 1. Check, Infer, Red and DefEq use the core relations.
Small digest labels stand for observed hashes. Only the displayed store rows and
incoming messages are available. The examples exercise neither hashing nor a
complete batch trace. The total decoder has dummy values outside the stored IDs.
-/
import Spec.Rules.Admission
import Spec.Rules.Typing

set_option autoImplicit false

namespace VLean.AdmissionRules.Examples

open VLean.Core

def label (n : Cell) : Digest := Vector.replicate 8 n

def exampleLevel (id : Cell) : Level :=
  if id = 0 then .zero else if id = 1 then .succ .zero else .succ (.succ .zero)

def sortLevelId (id : Cell) : Cell := if id = 1 then 0 else if id = 5 then 1 else 2

def exampleStore : Store where
  stored table id := match table with
    | .expr => id = 1 ∨ id = 5 ∨ id = 9
    | .level => id = 0 ∨ id = 1 ∨ id = 2
    | .axiomSet | .slot => id = 0 ∨ id = 1
    | _ => False
  successor _ _ _ _ := False
  term id := .sort (exampleLevel (sortLevelId id))
  decodeLevel := exampleLevel
  terms _ := []
  universes _ := []
  privateSlot _ := false
  annotationCount _ _ := 0
  earlierInner _ _ := False
  tagged tag _ payload := match tag with
    | .addrAxiom => label 10
    | .addrDef => label 11
    | .infoAxiom => label 12
    | .infoDef => label 13
    | .core => if payload.head? = some (label 10) then label 14 else label 15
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
    .check 1 5 1, .check 5 9 1, .exprHash 1 (label 30), .exprHash 5 (label 31),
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
