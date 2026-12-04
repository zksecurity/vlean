/-
Internal direct-constructor fold and sorted member-name tables, installed by
KernelCircuit::with_groups via rule/inductive.rs admission_airs. Inspection
pin 389aed5b5bdb9a10866cd2b34c4df5e8040c3b5c. Link by inspection only.
These six AIRs are outside the catalog. internal supplies rank checks to the
three step rows. Its scalar inputs receive store checks only at actual record
calls. The prefix start and steps feed the direct admission seal. DirectBlock
is available at the same rank as the steps. The complete trace must bind every
lookup to its producer, including both sorted name tables. Store.Valid is a
separate hypothesis. The typing inputs are those in AdmissionTrace.

DirectInputs supplies the four additional input buses on their raw wires.
LamPrefix and BvarApp also carry their decoded structural judgments. selfDigest
denotes tagged(EXPR_SELF, [0], [levels]); piDigest denotes tagged(EXPR_PI, [],
[domain, body]). The name successor observation supplies the next valid row or
none at the table end. DirectInputs.Valid below binds both name tables to
their actual valid rows and the two hash observations to Store.compress. A
trace also binds lamPrefixWire, bvarAppWire and levelsHash to the structural
and hash providers. DirectCtorName is the free CtorName output indexed by
inductive, constructor index, slot and name digest. FamilyName is a free Fact.
The steps publish DirectPrefix, InterfaceRule, InterfaceFields, RecItem,
NestedStageSlot, CtorData and the five outputs of publish_inductive_member.
These feed direct admission, interface hashing, reduction, staging, slot checks,
typing and exports. The direct fold uses raw identifier equality throughout.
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

-- rule/inductive.rs admission_airs and air.rs digest_key_sequence. The list
-- enumerates valid rows only. Its positions identify neighbors, even though a
-- lookup carries only the key and digest. Strict order excludes duplicate names
-- for a given key. The remaining fields in each table stay attached to that row.
def DirectInputs.nameSequence (d : DirectInputs) (t : NameTable)
    (keys : List (Cell × Digest)) : Prop :=
  ∀ i row, keys[i]? = some row →
    d.nextName t row.1 row.2 = keys[i+1]? ∧ d.orderedName t row.1 row.2

-- Optional interpretation of the direct fold's external hashes and name buses.
-- rule/inductive.rs direct_step and admission_airs, air.rs header/hash_start/tagged,
-- vlean-hash/src/lib.rs tag::{EXPR_SELF, EXPR_PI}.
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
  -- rule/inductive.rs admission_airs ("direct-ctor-name")
  | direct_ctor_name (ind ctorIndex ctor : Cell) (name : Digest) :
      inputs.orderedName .directConstructors ind name → DirectCtorName inputs ind ctorIndex ctor name

inductive DirectAdmission (s : Store) (j : Inputs s) (inputs : DirectInputs) : List Publication → Prop where
  -- rule/inductive.rs admission_airs ("family-member-name")
  | family_member_name (block member : Cell) (name : Digest) :
      inputs.orderedName .familyMembers block name →
      DirectAdmission s j inputs [⟨1, .free, .familyName block member name⟩]

  -- rule/inductive.rs Rule::direct_start ("direct-start")
  | direct_start
      (pre prefixRules c r ctors hashK levels recId prop : Cell)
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
        ⟨1, .free, .directPrefix c r ctors levels recId major prop hashK pre prefixRules cursor 0 indSpecHash
            infoRecHash⟩]

  -- rule/inductive.rs Rule::direct_step ("direct-nullary")
  | direct_nullary
      (rank r c ctor major entry levels next pre nextRules prefixRules rhs ctors cursor body : Cell)
      (recursive recId prop hashK first ctorPrivate : Cell)
      (specChain ruleChain levelsDigest block rhsDigest ctorTypeDigest interfaces : Digest)
      (exprSelfHash : Digest)
      (specWithName : Digest)
      (nextSpec : Digest)
      (recRuleHash : Digest)
      (nextRuleDigest : Digest)
      (infoCtorHash : Digest)
      (blockInterfaceHash : Digest)
      (addrMemberHash : Digest)
      (coreHash : Digest)
      (count ctorIndex shifted minor rest motiveVar introduced : Cell)
      (member : MemberPublication) :
      Ranged rank →
      Lt28 0 rank →
      s.stored .slot r →
      s.stored .slot c →
      s.stored .slot ctor →
      (s.slot ctor).kind = 5 →
      (s.slot ctor).u = (s.slot c).u →
      (bit ((s.slot ctor).name = (s.slot c).name)) = 0 →
      (bit ((s.slot ctor).name = (s.slot r).name)) = 0 →
      s.stored .expr major →
      (s.expr major).kind = 3 →
      (s.expr major).x = c →
      s.stored .expr entry →
      (s.expr entry).kind = 3 →
      (s.expr entry).x = ctor →
      shifted = (s.expr major).y →
      (s.expr entry).y = shifted →
      s.stored .expr (s.slot ctor).ty →
      (s.expr (s.slot ctor).ty).kind = 3 →
      (s.expr (s.slot ctor).ty).x = c →
      (s.expr (s.slot ctor).ty).y = levels →
      s.stored .exprArray next →
      (s.exprArray next).snoc = 1 →
      (s.exprArray next).prev = pre →
      (s.exprArray next).entry = entry →
      s.stored .exprArray nextRules →
      (s.exprArray nextRules).snoc = 1 →
      (s.exprArray nextRules).prev = prefixRules →
      (s.exprArray nextRules).entry = rhs →
      ctorIndex = ((s.exprArray next).len - 1) →
      ctorIndex = ((s.exprArray nextRules).len - 1) →
      j.read (.get ctors ctorIndex entry) →
      s.stored .exprArray ctors →
      inputs.ctorName c ctorIndex ctor (s.slot ctor).name →
      s.stored .expr cursor →
      (s.expr cursor).kind = 6 →
      minor = (s.expr cursor).x →
      rest = (s.expr cursor).y →
      s.stored .expr minor →
      (s.expr minor).kind = 4 →
      motiveVar = (s.expr minor).x →
      s.stored .expr motiveVar →
      (s.expr motiveVar).kind = 0 →
      (s.expr motiveVar).x = (ctorIndex + 0) →
      introduced = (s.expr minor).y →
      introduced = entry →
      count = (s.exprArray ctors).len →
      inputs.lamPrefix s (s.slot r).ty rhs (count + 1) body →
      s.stored .expr body →
      (s.expr body).kind = 0 →
      (s.expr body).x = ((count - 1) - ctorIndex) →
      IsBit recursive →
      j.read (.directPrefix c r ctors levels recId major prop hashK pre prefixRules cursor recursive specChain
            ruleChain) →
      inputs.levelsHash levels levelsDigest →
      exprSelfHash = inputs.selfDigest levelsDigest →
      specWithName = s.compress specChain (s.slot ctor).name →
      nextSpec = s.compress specWithName exprSelfHash →
      j.read (.directBlock c r ctors levels recId major prop rank first block) →
      j.read (.exprHash rhs rhsDigest) →
      recRuleHash = s.tagged .recRule [0] [(s.slot ctor).address, rhsDigest] →
      nextRuleDigest = s.compress ruleChain recRuleHash →
      j.read (.exprHash (s.slot ctor).ty ctorTypeDigest) →
      j.read (.directRuleCheck recId entry rhs count 0 rank) →
      infoCtorHash = s.tagged .infoCtor [(s.slot ctor).u, 0, 0] [(s.slot ctor).name, ctorTypeDigest] →
      j.read (.slotPrivate ctor 0) →
      -- publish_inductive_member
      member = {
        slot := ctor, rank := rank, role := 1, memberIndex := 0, ctorIndex := ctorIndex, axioms := 0,
        isPrivate := ctorPrivate, block := block, interfaces := interfaces, bound := blockInterfaceHash,
        info := infoCtorHash, address := addrMemberHash, core := coreHash
      } →
      member.Checks s j →
      DirectAdmission s j inputs ([
        ⟨(1 - 0), .fixed, .interfaceRule rank r ctorIndex ctor 0 rhs⟩,
        ⟨(1 - 0), .fixed, .interfaceFields rank ctor 1 0 ctorIndex (s.slot ctor).u 0 0 0 0 0 0⟩,
        ⟨1, .free, .recItem r ctorIndex recRuleHash⟩,
        ⟨1, .free, .directPrefix c r ctors levels recId major prop hashK next nextRules rest recursive nextSpec
            nextRuleDigest⟩,
        ⟨1, .free, .nestedStageSlot ctors ctor first rank⟩,
        ⟨1, .free, .ctorData ctor 0 0 rank⟩] ++ member.outputs s)

  -- rule/inductive.rs Rule::direct_step ("direct-unary")
  | direct_unary
      (rank r c ctor major entry levels next pre nextRules prefixRules rhs ctors cursor body : Cell)
      (recId recursive prop hashK first ctorPrivate : Cell)
      (specChain ruleChain levelsDigest block rhsDigest ctorTypeDigest interfaces : Digest)
      (exprSelfHash : Digest)
      (exprPiHash : Digest)
      (specWithName : Digest)
      (nextSpec : Digest)
      (recRuleHash : Digest)
      (nextRuleDigest : Digest)
      (infoCtorHash : Digest)
      (blockInterfaceHash : Digest)
      (addrMemberHash : Digest)
      (coreHash : Digest)
      (count ctorIndex shifted domain ctorResult minor rest minorBody ih ihMotive : Cell)
      (ihArgument minorResult motiveVar introduced argument app minorApplied call minorHead : Cell)
      (minorArg : Cell)
      (member : MemberPublication) :
      Ranged rank →
      Lt28 0 rank →
      s.stored .slot r →
      s.stored .slot c →
      s.stored .slot ctor →
      (s.slot ctor).kind = 5 →
      (s.slot ctor).u = (s.slot c).u →
      (bit ((s.slot ctor).name = (s.slot c).name)) = 0 →
      (bit ((s.slot ctor).name = (s.slot r).name)) = 0 →
      s.stored .expr major →
      (s.expr major).kind = 3 →
      (s.expr major).x = c →
      s.stored .expr entry →
      (s.expr entry).kind = 3 →
      (s.expr entry).x = ctor →
      shifted = (s.expr major).y →
      (s.expr entry).y = shifted →
      s.stored .expr (s.slot ctor).ty →
      (s.expr (s.slot ctor).ty).kind = 6 →
      domain = (s.expr (s.slot ctor).ty).x →
      ctorResult = (s.expr (s.slot ctor).ty).y →
      domain = ctorResult →
      s.stored .expr ctorResult →
      (s.expr ctorResult).kind = 3 →
      (s.expr ctorResult).x = c →
      (s.expr ctorResult).y = levels →
      s.stored .exprArray next →
      (s.exprArray next).snoc = 1 →
      (s.exprArray next).prev = pre →
      (s.exprArray next).entry = entry →
      s.stored .exprArray nextRules →
      (s.exprArray nextRules).snoc = 1 →
      (s.exprArray nextRules).prev = prefixRules →
      (s.exprArray nextRules).entry = rhs →
      ctorIndex = ((s.exprArray next).len - 1) →
      ctorIndex = ((s.exprArray nextRules).len - 1) →
      j.read (.get ctors ctorIndex entry) →
      s.stored .exprArray ctors →
      inputs.ctorName c ctorIndex ctor (s.slot ctor).name →
      s.stored .expr cursor →
      (s.expr cursor).kind = 6 →
      minor = (s.expr cursor).x →
      rest = (s.expr cursor).y →
      s.stored .expr minor →
      (s.expr minor).kind = 6 →
      (s.expr minor).x = major →
      minorBody = (s.expr minor).y →
      s.stored .expr minorBody →
      (s.expr minorBody).kind = 6 →
      ih = (s.expr minorBody).x →
      s.stored .expr ih →
      (s.expr ih).kind = 4 →
      ihMotive = (s.expr ih).x →
      s.stored .expr ihMotive →
      (s.expr ihMotive).kind = 0 →
      (s.expr ihMotive).x = (ctorIndex + 1) →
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
      (s.expr motiveVar).x = (ctorIndex + 2) →
      introduced = (s.expr minorResult).y →
      s.stored .expr introduced →
      (s.expr introduced).kind = 4 →
      (s.expr introduced).x = entry →
      argument = (s.expr introduced).y →
      s.stored .expr argument →
      (s.expr argument).kind = 0 →
      (s.expr argument).x = 1 →
      count = (s.exprArray ctors).len →
      inputs.lamPrefix s (s.slot r).ty rhs (count + 1) body →
      s.stored .expr body →
      (s.expr body).kind = 5 →
      (s.expr body).x = major →
      app = (s.expr body).y →
      s.stored .expr app →
      (s.expr app).kind = 4 →
      call = (s.expr app).y →
      inputs.bvarApp s call recId 0 (count + 2) →
      minorApplied = (s.expr app).x →
      s.stored .expr minorApplied →
      (s.expr minorApplied).kind = 4 →
      minorHead = (s.expr minorApplied).x →
      s.stored .expr minorHead →
      (s.expr minorHead).kind = 0 →
      (s.expr minorHead).x = (count - ctorIndex) →
      minorArg = (s.expr minorApplied).y →
      s.stored .expr minorArg →
      (s.expr minorArg).kind = 0 →
      (s.expr minorArg).x = 0 →
      IsBit recursive →
      j.read (.directPrefix c r ctors levels recId major prop hashK pre prefixRules cursor recursive specChain
            ruleChain) →
      inputs.levelsHash levels levelsDigest →
      exprSelfHash = inputs.selfDigest levelsDigest →
      exprPiHash = inputs.piDigest exprSelfHash exprSelfHash →
      specWithName = s.compress specChain (s.slot ctor).name →
      nextSpec = s.compress specWithName exprPiHash →
      j.read (.directBlock c r ctors levels recId major prop rank first block) →
      j.read (.exprHash rhs rhsDigest) →
      recRuleHash = s.tagged .recRule [1] [(s.slot ctor).address, rhsDigest] →
      nextRuleDigest = s.compress ruleChain recRuleHash →
      j.read (.exprHash (s.slot ctor).ty ctorTypeDigest) →
      j.read (.directRuleCheck recId entry rhs count 1 rank) →
      infoCtorHash = s.tagged .infoCtor [(s.slot ctor).u, 0, 1] [(s.slot ctor).name, ctorTypeDigest] →
      j.read (.slotPrivate ctor 0) →
      -- publish_inductive_member
      member = {
        slot := ctor, rank := rank, role := 1, memberIndex := 0, ctorIndex := ctorIndex, axioms := 0,
        isPrivate := ctorPrivate, block := block, interfaces := interfaces, bound := blockInterfaceHash,
        info := infoCtorHash, address := addrMemberHash, core := coreHash
      } →
      member.Checks s j →
      DirectAdmission s j inputs ([
        ⟨(1 - 0), .fixed, .interfaceRule rank r ctorIndex ctor 1 rhs⟩,
        ⟨(1 - 0), .fixed, .interfaceFields rank ctor 1 0 ctorIndex (s.slot ctor).u 0 1 0 0 0 0⟩,
        ⟨1, .free, .recItem r ctorIndex recRuleHash⟩,
        ⟨1, .free, .directPrefix c r ctors levels recId major prop hashK next nextRules rest 1 nextSpec
            nextRuleDigest⟩,
        ⟨1, .free, .nestedStageSlot ctors ctor first rank⟩,
        ⟨1, .free, .ctorData ctor 0 1 rank⟩] ++ member.outputs s)

  -- rule/inductive.rs Rule::direct_step ("direct-field")
  | direct_field
      (rank r c ctor major entry levels premise0Rank first fieldId next pre nextRules : Cell)
      (prefixRules rhs ctors cursor body recursive prop recId hashK ctorPrivate : Cell)
      (specChain ruleChain levelsDigest domainDigest block rhsDigest : Digest)
      (ctorTypeDigest interfaces : Digest)
      (exprSelfHash : Digest)
      (exprPiHash : Digest)
      (specWithName : Digest)
      (nextSpec : Digest)
      (recRuleHash : Digest)
      (nextRuleDigest : Digest)
      (infoCtorHash : Digest)
      (blockInterfaceHash : Digest)
      (addrMemberHash : Digest)
      (coreHash : Digest)
      (count ctorIndex shifted domain ctorResult minor rest minorBody motiveVar introduced : Cell)
      (argument app minorHead minorArg : Cell)
      (member : MemberPublication) :
      Ranged rank →
      Lt28 0 rank →
      s.stored .slot r →
      s.stored .slot c →
      s.stored .slot ctor →
      (s.slot ctor).kind = 5 →
      (s.slot ctor).u = (s.slot c).u →
      (bit ((s.slot ctor).name = (s.slot c).name)) = 0 →
      (bit ((s.slot ctor).name = (s.slot r).name)) = 0 →
      s.stored .expr major →
      (s.expr major).kind = 3 →
      (s.expr major).x = c →
      s.stored .expr entry →
      (s.expr entry).kind = 3 →
      (s.expr entry).x = ctor →
      shifted = (s.expr major).y →
      (s.expr entry).y = shifted →
      s.stored .expr (s.slot ctor).ty →
      (s.expr (s.slot ctor).ty).kind = 6 →
      ctorResult = (s.expr (s.slot ctor).ty).y →
      s.stored .expr ctorResult →
      (s.expr ctorResult).kind = 3 →
      (s.expr ctorResult).x = c →
      (s.expr ctorResult).y = levels →
      Lt28 premise0Rank rank →
      domain = (s.expr (s.slot ctor).ty).x →
      j.read (.ctorField c ctor domain premise0Rank) →
      Lt28 premise0Rank first →
      j.read (.lInst domain shifted fieldId) →
      s.stored .exprArray next →
      (s.exprArray next).snoc = 1 →
      (s.exprArray next).prev = pre →
      (s.exprArray next).entry = entry →
      s.stored .exprArray nextRules →
      (s.exprArray nextRules).snoc = 1 →
      (s.exprArray nextRules).prev = prefixRules →
      (s.exprArray nextRules).entry = rhs →
      ctorIndex = ((s.exprArray next).len - 1) →
      ctorIndex = ((s.exprArray nextRules).len - 1) →
      j.read (.get ctors ctorIndex entry) →
      s.stored .exprArray ctors →
      inputs.ctorName c ctorIndex ctor (s.slot ctor).name →
      s.stored .expr cursor →
      (s.expr cursor).kind = 6 →
      minor = (s.expr cursor).x →
      rest = (s.expr cursor).y →
      s.stored .expr minor →
      (s.expr minor).kind = 6 →
      (s.expr minor).x = fieldId →
      minorBody = (s.expr minor).y →
      s.stored .expr minorBody →
      (s.expr minorBody).kind = 4 →
      motiveVar = (s.expr minorBody).x →
      s.stored .expr motiveVar →
      (s.expr motiveVar).kind = 0 →
      (s.expr motiveVar).x = (ctorIndex + 1) →
      introduced = (s.expr minorBody).y →
      s.stored .expr introduced →
      (s.expr introduced).kind = 4 →
      (s.expr introduced).x = entry →
      argument = (s.expr introduced).y →
      s.stored .expr argument →
      (s.expr argument).kind = 0 →
      (s.expr argument).x = 0 →
      count = (s.exprArray ctors).len →
      inputs.lamPrefix s (s.slot r).ty rhs (count + 1) body →
      s.stored .expr body →
      (s.expr body).kind = 5 →
      (s.expr body).x = fieldId →
      app = (s.expr body).y →
      s.stored .expr app →
      (s.expr app).kind = 4 →
      minorHead = (s.expr app).x →
      s.stored .expr minorHead →
      (s.expr minorHead).kind = 0 →
      (s.expr minorHead).x = (count - ctorIndex) →
      minorArg = (s.expr app).y →
      s.stored .expr minorArg →
      (s.expr minorArg).kind = 0 →
      (s.expr minorArg).x = 0 →
      IsBit recursive →
      prop = 0 →
      j.read (.directPrefix c r ctors levels recId major prop hashK pre prefixRules cursor recursive specChain
            ruleChain) →
      inputs.levelsHash levels levelsDigest →
      exprSelfHash = inputs.selfDigest levelsDigest →
      j.read (.exprHash domain domainDigest) →
      exprPiHash = inputs.piDigest domainDigest exprSelfHash →
      specWithName = s.compress specChain (s.slot ctor).name →
      nextSpec = s.compress specWithName exprPiHash →
      j.read (.directBlock c r ctors levels recId major prop rank first block) →
      j.read (.exprHash rhs rhsDigest) →
      recRuleHash = s.tagged .recRule [1] [(s.slot ctor).address, rhsDigest] →
      nextRuleDigest = s.compress ruleChain recRuleHash →
      j.read (.exprHash (s.slot ctor).ty ctorTypeDigest) →
      j.read (.directRuleCheck recId entry rhs count 1 rank) →
      infoCtorHash = s.tagged .infoCtor [(s.slot ctor).u, 0, 1] [(s.slot ctor).name, ctorTypeDigest] →
      j.read (.slotPrivate ctor 0) →
      -- publish_inductive_member
      member = {
        slot := ctor, rank := rank, role := 1, memberIndex := 0, ctorIndex := ctorIndex, axioms := 0,
        isPrivate := ctorPrivate, block := block, interfaces := interfaces, bound := blockInterfaceHash,
        info := infoCtorHash, address := addrMemberHash, core := coreHash
      } →
      member.Checks s j →
      DirectAdmission s j inputs ([
        ⟨(1 - 0), .fixed, .interfaceRule rank r ctorIndex ctor 1 rhs⟩,
        ⟨(1 - 0), .fixed, .interfaceFields rank ctor 1 0 ctorIndex (s.slot ctor).u 0 1 0 0 0 0⟩,
        ⟨1, .free, .recItem r ctorIndex recRuleHash⟩,
        ⟨1, .free, .directPrefix c r ctors levels recId major prop hashK next nextRules rest recursive nextSpec
            nextRuleDigest⟩,
        ⟨1, .free, .nestedStageSlot ctors ctor first rank⟩,
        ⟨1, .free, .ctorData ctor 0 1 rank⟩] ++ member.outputs s)

end VLean.AdmissionRules
