/-
The direct constructor fold and two sorted name tables. lib.rs
KernelCircuit::with_groups installs all six AIRs through rule/inductive.rs
admission_airs. They have no catalog entries. rule/inductive.rs internal checks the ranks
of the three step rows. The prefix start and steps feed the direct admission
seal. The steps read DirectBlock at the seal's rank. AdmissionTrace.lean describes
the typing inputs and trace membership.

DirectInputs supplies the four additional input buses on their raw wires.
LamPrefix and BvarApp also carry their decoded structural judgments. selfDigest
denotes tagged(EXPR_SELF, [0], [levels]); piDigest denotes tagged(EXPR_PI, [],
[domain, body]). The name successor observation supplies the next valid row or
none at the table end. DirectInputs.Valid below binds both name tables to
their actual valid rows and the two hash observations to Store.compress.
Any result using distinct names within an inductive or block must assume this
binding because an isolated orderedName check can end at any row. A trace
also binds lamPrefixWire, bvarAppWire and levelsHash to the structural
and hash providers. DirectCtorName is the free CtorName output indexed by
inductive, constructor index, slot and name digest. FamilyName is a free Fact.
The steps publish DirectPrefix, InterfaceRule, InterfaceFields, RecItem,
NestedStageSlot, CtorData and the five outputs of publish_inductive_member.
These feed direct admission, interface hashing, reduction, staging, slot checks,
typing and exports. The direct fold uses raw identifier equality throughout.

No theorem covers this file as a whole. In Spec.AdmissionExamples.Challenge,
publishFirstFamilyName checks one sorted family-name row.
Store.Valid (in AdmissionStore.lean) states the store
invariants a future admission theorem would assume. Nothing uses it yet.
Link to Rust: mirror by inspection at 389aed5b5bdb9a10866cd2b34c4df5e8040c3b5c; no CI check of the correspondence.
-/
import Spec.Rules.AdmissionMember

set_option autoImplicit false

namespace VLean.AdmissionRules

open VLean.Core

inductive NameTable where
  | directConstructors | familyMembers

structure DirectInputs where
  ctorName : Cell → Cell → Cell → Digest → Prop
  levelsHash : Cell → Digest → Prop
  lamPrefixWire : Cell → Cell → Cell → Cell → Prop
  bvarAppWire : Cell → Cell → Cell → Cell → Prop
  selfDigest : Digest → Digest
  piDigest : Digest → Digest → Digest
  nextName : NameTable → Cell → Digest → Option (Cell × Digest)

def DirectInputs.lamPrefix (d : DirectInputs) (s : Store) (t e n tail : Cell) : Prop :=
  d.lamPrefixWire t e n tail ∧ LamPrefix (s.term t) (s.term e) n.val (s.term tail)

def DirectInputs.bvarApp (d : DirectInputs) (s : Store) (e head i n : Cell) : Prop :=
  d.bvarAppWire e head i n ∧ BvarApp (s.term e) (s.term head) i.val n.val

-- air.rs Spec::digest_key_sequence and Spec::digest_lt, on a valid row.
-- Canonical limbs are compared in order, first differing limb most significant.
def DirectInputs.orderedName (d : DirectInputs) (table : NameTable) (key : Cell) (name : Digest) : Prop :=
  Ranged key ∧ match d.nextName table key name with
    | none => True
    | some (nextKey, nextName) =>
      if key = nextKey then name.toList < nextName.toList else Lt28 key nextKey

-- rule/inductive.rs admission_airs and air.rs Spec::digest_key_sequence. The list
-- enumerates valid rows only. Its positions identify neighbors, even though a
-- lookup carries only the key and digest. Strict order excludes duplicate names
-- for a given key. The remaining fields in each table stay attached to that row.
def DirectInputs.nameSequence (d : DirectInputs) (t : NameTable)
    (keys : List (Cell × Digest)) : Prop :=
  ∀ i row, keys[i]? = some row →
    d.nextName t row.1 row.2 = keys[i+1]? ∧ d.orderedName t row.1 row.2

-- Distinct constructor or member names require DirectInputs.Valid. A single
-- orderedName check can end at any row if nextName is unconstrained.
-- rule/inductive.rs Rule::direct_step and rule/inductive.rs admission_airs,
-- air.rs header, Spec::hash_start and Spec::tagged,
-- crates/vlean-hash/src/lib.rs tag::{EXPR_SELF, EXPR_PI}.
structure DirectInputs.Valid (d : DirectInputs) (s : Store) (j : Inputs s)
    (ctorRows : List (Cell × Cell × Cell × Digest)) (memberRows : List (Cell × Cell × Digest)) : Prop where
  selfHash : ∀ levels, d.selfDigest levels =
    s.compress (s.compress (Vector.replicate 8 0) #v[26, 0, 0, 0, 0, 0, 0, 0]) levels
  piHash : ∀ domain body, d.piDigest domain body =
    s.compress (s.compress (s.compress (Vector.replicate 8 0) #v[21, 0, 0, 0, 0, 0, 0, 0]) domain) body
  ctorNames : ∀ ind index ctor name, d.ctorName ind index ctor name ↔ (ind, index, ctor, name) ∈ ctorRows
  memberNames : ∀ block member name, j.available (.familyName block member name) ↔
    (block, member, name) ∈ memberRows
  ctorOrder : d.nameSequence .directConstructors (ctorRows.map fun (ind, _, _, name) => (ind, name))
  memberOrder : d.nameSequence .familyMembers (memberRows.map fun (block, _, name) => (block, name))

inductive DirectCtorName (inputs : DirectInputs) : Cell → Cell → Cell → Digest → Prop where
  -- rule/inductive.rs admission_airs() for "direct-ctor-name"
  | direct_ctor_name (ind ctorIndex ctor : Cell) (name : Digest) :
      inputs.orderedName .directConstructors ind name → DirectCtorName inputs ind ctorIndex ctor name

-- rule/inductive.rs Rule::direct_step. The three forms share these witnesses.
structure DirectStep where
  -- Rank and start of the admission span.
  rank : Cell
  first : Cell
  -- Block slots, expression IDs and direct-prefix flags.
  recursor : Cell
  ind : Cell
  ctor : Cell
  major : Cell
  entry : Cell
  levels : Cell
  recConst : Cell
  shifted : Cell
  prop : Cell
  hashK : Cell
  recursive : Cell
  -- Constructor and rule arrays, cursor at the current minor premise.
  ctors : Cell
  ctorPrefix : Cell
  nextCtors : Cell
  rulePrefix : Cell
  nextRules : Cell
  rhs : Cell
  cursor : Cell
  minor : Cell
  rest : Cell
  count : Cell
  ctorIndex : Cell
  body : Cell
  -- Incoming chains and the next constructor specification.
  specChain : Digest
  ruleChain : Digest
  levelsDigest : Digest
  exprSelfHash : Digest
  specWithName : Digest
  nextSpec : Digest
  -- Sealed block and recursor rule commitments.
  block : Digest
  rhsDigest : Digest
  ctorTypeDigest : Digest
  recRuleHash : Digest
  nextRuleDigest : Digest
  infoCtorHash : Digest
  -- Public constructor publication.
  ctorPrivate : Cell
  interfaces : Digest
  bound : Digest
  memberAddress : Digest
  coreHash : Digest
  member : MemberPublication

-- rule/inductive.rs Rule::direct_step. fields is the constructor field count.
-- The form supplies its own type specification digest (self or pi).
structure DirectStep.Checks (step : DirectStep) (s : Store) (j : Inputs s)
    (inputs : DirectInputs) (fields : Cell) (typeSpec : Digest) : Prop where
  -- rule/inductive.rs internal rank checks and the inductive, recursor and constructor records.
  rankRange : Ranged step.rank
  positiveRank : Lt28 0 step.rank
  recursorSlot : s.stored .slot step.recursor
  indSlot : s.stored .slot step.ind
  ctorSlot : s.stored .slot step.ctor
  ctorKind : (s.slot step.ctor).kind = 5
  ctorUniverses : (s.slot step.ctor).u = (s.slot step.ind).u
  distinctIndName : (bit ((s.slot step.ctor).name = (s.slot step.ind).name)) = 0
  distinctRecName : (bit ((s.slot step.ctor).name = (s.slot step.recursor).name)) = 0
  majorExpr : s.stored .expr step.major
  majorKind : (s.expr step.major).kind = 3
  majorSlot : (s.expr step.major).x = step.ind
  entryExpr : s.stored .expr step.entry
  entryKind : (s.expr step.entry).kind = 3
  entrySlot : (s.expr step.entry).x = step.ctor
  majorLevels : step.shifted = (s.expr step.major).y
  entryLevels : (s.expr step.entry).y = step.shifted
  ctorTypeExpr : s.stored .expr (s.slot step.ctor).ty
  -- Both snoc arrays have the same last index.
  ctorArray : s.stored .exprArray step.nextCtors
  ctorSnoc : (s.exprArray step.nextCtors).snoc = 1
  ctorPrev : (s.exprArray step.nextCtors).prev = step.ctorPrefix
  ctorEntry : (s.exprArray step.nextCtors).entry = step.entry
  ruleArray : s.stored .exprArray step.nextRules
  ruleSnoc : (s.exprArray step.nextRules).snoc = 1
  rulePrev : (s.exprArray step.nextRules).prev = step.rulePrefix
  ruleEntry : (s.exprArray step.nextRules).entry = step.rhs
  ctorPosition : step.ctorIndex = ((s.exprArray step.nextCtors).len - 1)
  rulePosition : step.ctorIndex = ((s.exprArray step.nextRules).len - 1)
  entryLookup : j.read (.get step.ctors step.ctorIndex step.entry)
  ctorsArray : s.stored .exprArray step.ctors
  nameLookup : inputs.ctorName step.ind step.ctorIndex step.ctor (s.slot step.ctor).name
  cursorExpr : s.stored .expr step.cursor
  cursorKind : (s.expr step.cursor).kind = 6
  cursorMinor : step.minor = (s.expr step.cursor).x
  cursorRest : step.rest = (s.expr step.cursor).y
  minorExpr : s.stored .expr step.minor
  -- The rule body starts after the motive and the constructor minors.
  ctorCount : step.count = (s.exprArray step.ctors).len
  lambdaPrefix : inputs.lamPrefix s (s.slot step.recursor).ty step.rhs (step.count + 1) step.body
  bodyExpr : s.stored .expr step.body
  -- Read the incoming prefix and commit the constructor name and type.
  recursiveBit : IsBit step.recursive
  previousPrefix : j.read (.directPrefix step.ind step.recursor step.ctors step.levels step.recConst
    step.major step.prop step.hashK step.ctorPrefix step.rulePrefix step.cursor step.recursive
    step.specChain step.ruleChain)
  levelsHash : inputs.levelsHash step.levels step.levelsDigest
  selfHash : step.exprSelfHash = inputs.selfDigest step.levelsDigest
  namedSpec : step.specWithName = s.compress step.specChain (s.slot step.ctor).name
  foldedSpec : step.nextSpec = s.compress step.specWithName typeSpec
  sealedBlock : j.read (.directBlock step.ind step.recursor step.ctors step.levels step.recConst
    step.major step.prop step.rank step.first step.block)
  rhsHash : j.read (.exprHash step.rhs step.rhsDigest)
  -- Extend the recursor rule chain and validate the constructor interface.
  ruleHash : step.recRuleHash = s.tagged .recRule [fields] [(s.slot step.ctor).address, step.rhsDigest]
  foldedRule : step.nextRuleDigest = s.compress step.ruleChain step.recRuleHash
  ctorHash : j.read (.exprHash (s.slot step.ctor).ty step.ctorTypeDigest)
  ruleCheck : j.read (.directRuleCheck step.recConst step.entry step.rhs step.count fields step.rank)
  ctorInfo : step.infoCtorHash = s.tagged .infoCtor [(s.slot step.ctor).u, 0, fields]
    [(s.slot step.ctor).name, step.ctorTypeDigest]
  publicSlot : j.read (.slotPrivate step.ctor 0)
  -- rule/inductive.rs Rule::publish_inductive_member.
  memberFields : step.member = {
    slot := step.ctor, rank := step.rank, role := 1, memberIndex := 0, ctorIndex := step.ctorIndex,
    axioms := 0, isPrivate := step.ctorPrivate, block := step.block, interfaces := step.interfaces,
    bound := step.bound, info := step.infoCtorHash, address := step.memberAddress, core := step.coreHash
  }
  memberChecks : step.member.Checks s j

-- rule/inductive.rs Rule::direct_step, in publication order. Only the unary
-- recursive constructor forces the outgoing recursive flag to one.
def DirectStep.outputs (step : DirectStep) (s : Store) (fields nextRecursive : Cell) : List Publication :=
  [⟨1, .fixed, .interfaceRule step.rank step.recursor step.ctorIndex step.ctor fields step.rhs⟩,
   ⟨1, .fixed, .interfaceFields step.rank step.ctor 1 0 step.ctorIndex (s.slot step.ctor).u 0 fields 0 0 0 0⟩,
   ⟨1, .free, .recItem step.recursor step.ctorIndex step.recRuleHash⟩,
   ⟨1, .free, .directPrefix step.ind step.recursor step.ctors step.levels step.recConst step.major step.prop
     step.hashK step.nextCtors step.nextRules step.rest nextRecursive step.nextSpec step.nextRuleDigest⟩,
   ⟨1, .free, .nestedStageSlot step.ctors step.ctor step.first step.rank⟩,
   ⟨1, .free, .ctorData step.ctor 0 fields step.rank⟩] ++ step.member.outputs s

inductive DirectAdmission (s : Store) (j : Inputs s) (inputs : DirectInputs) : List Publication → Prop where
  -- rule/inductive.rs admission_airs() for "family-member-name"
  | family_member_name (block member : Cell) (name : Digest) :
      inputs.orderedName .familyMembers block name →
      DirectAdmission s j inputs [⟨1, .free, .familyName block member name⟩]

  -- rule/inductive.rs Rule::direct_start() for "direct-start"
  | direct_start
      (pre prefixRules c r ctors hashK levels recConst prop : Cell)
      (indTypeDigest recTypeDigest : Digest)
      (indSpecHash : Digest)
      (infoRecHash : Digest)
      (count motive cursor major : Cell) :
      s.stored .exprArray pre →
      (s.exprArray pre).snoc = 0 →
      s.stored .exprArray prefixRules →
      (s.exprArray prefixRules).snoc = 0 →
      s.stored .slot c →
      s.stored .slot r →
      s.stored .expr (s.slot r).ty →
      (s.expr (s.slot r).ty).kind = 6 →
      motive = (s.expr (s.slot r).ty).x →
      s.stored .expr motive →
      (s.expr motive).kind = 6 →
      j.read (.exprHash (s.slot c).ty indTypeDigest) →
      s.stored .exprArray ctors →
      count = (s.exprArray ctors).len →
      indSpecHash = s.tagged .indSpec [count] [(s.slot c).name, indTypeDigest] →
      j.read (.exprHash (s.slot r).ty recTypeDigest) →
      infoRecHash = s.tagged .infoRec [(s.slot r).u, 0, 0, 1, count, hashK, count] [(s.slot r).name,
            recTypeDigest] →
      cursor = (s.expr (s.slot r).ty).y →
      major = (s.expr motive).x →
      DirectAdmission s j inputs [
        ⟨1, .free, .directPrefix c r ctors levels recConst major prop hashK pre prefixRules cursor 0 indSpecHash
            infoRecHash⟩]

  -- rule/inductive.rs Rule::direct_step(ConstructorForm::Nullary) for "direct-nullary"
  | direct_nullary (step : DirectStep)
      (motiveVar introduced : Cell) :
      step.Checks s j inputs 0 step.exprSelfHash →
      (s.expr (s.slot step.ctor).ty).kind = 3 →
      (s.expr (s.slot step.ctor).ty).x = step.ind →
      (s.expr (s.slot step.ctor).ty).y = step.levels →
      (s.expr step.minor).kind = 4 →
      motiveVar = (s.expr step.minor).x →
      s.stored .expr motiveVar →
      (s.expr motiveVar).kind = 0 →
      (s.expr motiveVar).x = step.ctorIndex →
      introduced = (s.expr step.minor).y →
      introduced = step.entry →
      (s.expr step.body).kind = 0 →
      (s.expr step.body).x = ((step.count - 1) - step.ctorIndex) →
      DirectAdmission s j inputs (step.outputs s 0 step.recursive)

  -- rule/inductive.rs Rule::direct_step(ConstructorForm::Recursive) for "direct-unary"
  | direct_unary (step : DirectStep)
      (exprPiHash : Digest)
      (domain ctorResult minorBody ih ihMotive ihArgument minorResult motiveVar : Cell)
      (introduced argument app minorApplied call minorHead minorArg : Cell) :
      step.Checks s j inputs 1 exprPiHash →
      (s.expr (s.slot step.ctor).ty).kind = 6 →
      domain = (s.expr (s.slot step.ctor).ty).x →
      ctorResult = (s.expr (s.slot step.ctor).ty).y →
      domain = ctorResult →
      s.stored .expr ctorResult →
      (s.expr ctorResult).kind = 3 →
      (s.expr ctorResult).x = step.ind →
      (s.expr ctorResult).y = step.levels →
      (s.expr step.minor).kind = 6 →
      (s.expr step.minor).x = step.major →
      minorBody = (s.expr step.minor).y →
      s.stored .expr minorBody →
      (s.expr minorBody).kind = 6 →
      ih = (s.expr minorBody).x →
      s.stored .expr ih →
      (s.expr ih).kind = 4 →
      ihMotive = (s.expr ih).x →
      s.stored .expr ihMotive →
      (s.expr ihMotive).kind = 0 →
      (s.expr ihMotive).x = (step.ctorIndex + 1) →
      ihArgument = (s.expr ih).y →
      s.stored .expr ihArgument →
      (s.expr ihArgument).kind = 0 →
      (s.expr ihArgument).x = 0 →
      minorResult = (s.expr minorBody).y →
      s.stored .expr minorResult →
      (s.expr minorResult).kind = 4 →
      motiveVar = (s.expr minorResult).x →
      s.stored .expr motiveVar →
      (s.expr motiveVar).kind = 0 →
      (s.expr motiveVar).x = (step.ctorIndex + 2) →
      introduced = (s.expr minorResult).y →
      s.stored .expr introduced →
      (s.expr introduced).kind = 4 →
      (s.expr introduced).x = step.entry →
      argument = (s.expr introduced).y →
      s.stored .expr argument →
      (s.expr argument).kind = 0 →
      (s.expr argument).x = 1 →
      (s.expr step.body).kind = 5 →
      (s.expr step.body).x = step.major →
      app = (s.expr step.body).y →
      s.stored .expr app →
      (s.expr app).kind = 4 →
      call = (s.expr app).y →
      inputs.bvarApp s call step.recConst 0 (step.count + 2) →
      minorApplied = (s.expr app).x →
      s.stored .expr minorApplied →
      (s.expr minorApplied).kind = 4 →
      minorHead = (s.expr minorApplied).x →
      s.stored .expr minorHead →
      (s.expr minorHead).kind = 0 →
      (s.expr minorHead).x = (step.count - step.ctorIndex) →
      minorArg = (s.expr minorApplied).y →
      s.stored .expr minorArg →
      (s.expr minorArg).kind = 0 →
      (s.expr minorArg).x = 0 →
      exprPiHash = inputs.piDigest step.exprSelfHash step.exprSelfHash →
      DirectAdmission s j inputs (step.outputs s 1 1)

  -- rule/inductive.rs Rule::direct_step(ConstructorForm::Field) for "direct-field"
  | direct_field (step : DirectStep)
      (premise0Rank fieldId : Cell)
      (domainDigest exprPiHash : Digest)
      (domain ctorResult minorBody motiveVar introduced argument app minorHead : Cell)
      (minorArg : Cell) :
      step.Checks s j inputs 1 exprPiHash →
      (s.expr (s.slot step.ctor).ty).kind = 6 →
      ctorResult = (s.expr (s.slot step.ctor).ty).y →
      s.stored .expr ctorResult →
      (s.expr ctorResult).kind = 3 →
      (s.expr ctorResult).x = step.ind →
      (s.expr ctorResult).y = step.levels →
      Lt28 premise0Rank step.rank →
      domain = (s.expr (s.slot step.ctor).ty).x →
      j.read (.ctorField step.ind step.ctor domain premise0Rank) →
      Lt28 premise0Rank step.first →
      j.read (.lInst domain step.shifted fieldId) →
      (s.expr step.minor).kind = 6 →
      (s.expr step.minor).x = fieldId →
      minorBody = (s.expr step.minor).y →
      s.stored .expr minorBody →
      (s.expr minorBody).kind = 4 →
      motiveVar = (s.expr minorBody).x →
      s.stored .expr motiveVar →
      (s.expr motiveVar).kind = 0 →
      (s.expr motiveVar).x = (step.ctorIndex + 1) →
      introduced = (s.expr minorBody).y →
      s.stored .expr introduced →
      (s.expr introduced).kind = 4 →
      (s.expr introduced).x = step.entry →
      argument = (s.expr introduced).y →
      s.stored .expr argument →
      (s.expr argument).kind = 0 →
      (s.expr argument).x = 0 →
      (s.expr step.body).kind = 5 →
      (s.expr step.body).x = fieldId →
      app = (s.expr step.body).y →
      s.stored .expr app →
      (s.expr app).kind = 4 →
      minorHead = (s.expr app).x →
      s.stored .expr minorHead →
      (s.expr minorHead).kind = 0 →
      (s.expr minorHead).x = (step.count - step.ctorIndex) →
      minorArg = (s.expr app).y →
      s.stored .expr minorArg →
      (s.expr minorArg).kind = 0 →
      (s.expr minorArg).x = 0 →
      step.prop = 0 →
      j.read (.exprHash domain domainDigest) →
      exprPiHash = inputs.piDigest domainDigest step.exprSelfHash →
      DirectAdmission s j inputs (step.outputs s 1 step.recursive)

end VLean.AdmissionRules
