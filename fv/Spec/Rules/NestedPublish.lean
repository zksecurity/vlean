/-
Nested outer specification, staging and member publication.
Inspected at 389aed5b5bdb9a10866cd2b34c4df5e8040c3b5c. Link by inspection only.
Rust citations are relative to crates/vlean-circuit/src. Rule::build and the dedicated
AIRs in lib.rs supply the validity checks. Store and Inputs are the parameters
described in AdmissionTrace. Typing judgments are independent relation parameters.
Raw IDs distinguish identical decoded terms. Rank fields retain staged and recursive
lookup provenance. Outputs list gated free and fixed-multiplicity publications.
The compiled field-type map in docs/rule-fields.json supplies Rule::build's initial
record and range checks. Its display conclusions and premise descriptions are
outside the interpretation. The four hash rules and batch imports are omitted.
NestedBlockSpec and NestedCtorSpec carry the paired axiom and digest folds.
They feed the specification steps, root, and public type publication.
NestedRoot feeds adm-nested-block. NestedOuter and NestedInner connect the seal,
member and constructor publication rows. Slot staging consumes NestedStageSlot.
Public slots supply Admitted to slot checks, ConstType to typing and staging,
Address to address-sensitive rules and ExportCore to the boundary. InterfaceFields,
InterfaceRule and InterfaceCoordinate feed public interface commitments. RecItem,
IndData, RecData and CtorData feed iota, projections, guards and recursor checks.
Rust field names j, from and prefix are written ctorIndex, src and pre where present.
A named private flag is the SlotPrivate record for the indicated slot. Type, value
and RHS digests are ExprHash records of the named terms. Member addresses, cores
and interface roots name the address, core and bound in publish_inductive_member.
SpecWithName and nextSpec/nextRules name successive compress results in the folds.
-/
import Spec.Rules.AdmissionTrace

set_option autoImplicit false

namespace VLean.AdmissionRules

inductive NestedPublish (s : Store) (j : Inputs s) : List Publication → Prop where
  -- rule/nested/publish.rs Rule::nested_spec
  | nested_spec_nil
      (block shadows templates publicCtors shadowCtors sourceCtors ctorRecipes levels np rank : Cell)
      (addrBlockHash : Digest)
      (blockContext : NestedBlockContext) :
      blockContext = {
        block := block, shadows := shadows, templates := templates, publicCtors := publicCtors,
        levels := levels, np := np, shadowCtors := shadowCtors, sourceCtors := sourceCtors,
        ctorRecipes := ctorRecipes
      } →
      s.allStored .exprArray [block, shadows, templates, publicCtors, shadowCtors, sourceCtors, ctorRecipes] →
      s.allStored .levelArray [levels] →
      Ranged np →
      Ranged rank →
      Lt28 0 rank →
      addrBlockHash = s.tagged .addrBlock [(s.levelArray levels).len, np, (s.exprArray block).len] [] →
      NestedPublish s j [
        ⟨1, .free, .nestedBlockSpec blockContext 0 0 addrBlockHash 0 rank⟩]

  -- rule/nested/publish.rs Rule::nested_spec
  | nested_spec_ctor_nil
      (block shadows templates publicCtors shadowCtors sourceCtors ctorRecipes levels np i : Cell)
      (nctors offset parent member entry rank typeAxioms : Cell)
      (relative : Digest)
      (indSpecHash : Digest)
      (blockContext : NestedBlockContext) :
      blockContext = {
        block := block, shadows := shadows, templates := templates, publicCtors := publicCtors,
        levels := levels, np := np, shadowCtors := shadowCtors, sourceCtors := sourceCtors,
        ctorRecipes := ctorRecipes
      } →
      s.allStored .exprArray [block, shadows, templates, publicCtors, shadowCtors, sourceCtors, ctorRecipes] →
      s.allStored .levelArray [levels] →
      s.allStored .slot [parent, member] →
      s.allStored .expr [entry] →
      Ranged np →
      Ranged i →
      Ranged nctors →
      Ranged offset →
      Ranged rank →
      Lt28 0 rank →
      j.read (.get block i entry) →
      (s.expr entry).kind = 3 →
      (s.expr entry).x = parent →
      Lt28 0 (s.slot member).rank →
      j.read (.blockHash block (s.slot member).ty relative) →
      j.read (.blockAxioms block (s.slot member).ty typeAxioms) →
      parent = member →
      (s.slot member).kind = 4 →
      indSpecHash = s.tagged .indSpec [nctors] [(s.slot member).name, relative] →
      NestedPublish s j [
        ⟨1, .free, .nestedCtorSpec blockContext
            i offset nctors 0 indSpecHash typeAxioms rank⟩]

  -- rule/nested/publish.rs Rule::nested_spec
  | nested_spec_ctor_step
      (block shadows templates publicCtors shadowCtors sourceCtors ctorRecipes levels np i : Cell)
      (nctors offset parent member entry ctorIndex ctorEntry rank typeAxioms premise0Rank : Cell)
      (previousAxioms nextAxioms : Cell)
      (relative previous : Digest)
      (specWithName : Digest)
      (nextCtorSpec : Digest)
      (blockContext : NestedBlockContext) :
      blockContext = {
        block := block, shadows := shadows, templates := templates, publicCtors := publicCtors,
        levels := levels, np := np, shadowCtors := shadowCtors, sourceCtors := sourceCtors,
        ctorRecipes := ctorRecipes
      } →
      s.allStored .exprArray [block, shadows, templates, publicCtors, shadowCtors, sourceCtors, ctorRecipes] →
      s.allStored .levelArray [levels] →
      s.allStored .slot [parent, member] →
      s.allStored .expr [entry, ctorEntry] →
      Ranged np →
      Ranged i →
      Ranged nctors →
      Ranged offset →
      Ranged ctorIndex →
      Ranged rank →
      Lt28 0 rank →
      j.read (.get block i entry) →
      (s.expr entry).kind = 3 →
      (s.expr entry).x = parent →
      Lt28 0 (s.slot member).rank →
      j.read (.blockHash block (s.slot member).ty relative) →
      j.read (.blockAxioms block (s.slot member).ty typeAxioms) →
      Lt28 premise0Rank rank →
      j.read (.nestedCtorSpec blockContext i
          offset nctors ctorIndex previous previousAxioms premise0Rank) →
      j.read (.get publicCtors (offset + ctorIndex) ctorEntry) →
      (s.expr ctorEntry).kind = 3 →
      (s.expr ctorEntry).x = member →
      (s.slot member).kind = 5 →
      j.read (.axiomUnion nextAxioms previousAxioms typeAxioms 0) →
      specWithName = s.compress previous (s.slot member).name →
      nextCtorSpec = s.compress specWithName relative →
      NestedPublish s j [
        ⟨1, .free, .nestedCtorSpec blockContext
            i offset nctors (ctorIndex + 1) nextCtorSpec nextAxioms rank⟩]

  -- rule/nested/publish.rs Rule::nested_spec
  | nested_spec_member
      (block shadows templates publicCtors shadowCtors sourceCtors ctorRecipes levels np i : Cell)
      (offset nctors before after rank premise0Rank previousAxioms premise1Rank premise2Rank : Cell)
      (premise3Rank memberAxioms nextAxioms : Cell)
      (previous ctorSpec : Digest)
      (nextBlockSpec : Digest)
      (blockContext : NestedBlockContext) :
      blockContext = {
        block := block, shadows := shadows, templates := templates, publicCtors := publicCtors,
        levels := levels, np := np, shadowCtors := shadowCtors, sourceCtors := sourceCtors,
        ctorRecipes := ctorRecipes
      } →
      s.allStored .exprArray [block, shadows, templates, publicCtors, shadowCtors, sourceCtors, ctorRecipes] →
      s.allStored .levelArray [levels] →
      Ranged np →
      Ranged i →
      Ranged offset →
      Ranged nctors →
      Ranged before →
      Ranged after →
      Ranged rank →
      Lt28 0 rank →
      Lt28 i (s.exprArray block).len →
      Lt28 premise0Rank rank →
      j.read (.nestedBlockSpec blockContext i
          offset previous previousAxioms premise0Rank) →
      Lt28 premise1Rank rank →
      j.read (.nestedScan blockContext i before
          offset offset premise1Rank) →
      Lt28 premise2Rank rank →
      j.read (.nestedScan blockContext (i + 1)
          after (offset + nctors) (offset + nctors) premise2Rank) →
      Lt28 premise3Rank rank →
      j.read (.nestedCtorSpec blockContext i
          offset nctors nctors ctorSpec memberAxioms premise3Rank) →
      nextBlockSpec = s.compress previous ctorSpec →
      j.read (.axiomUnion nextAxioms previousAxioms memberAxioms 0) →
      NestedPublish s j [
        ⟨1, .free, .nestedBlockSpec blockContext (i + 1) (offset + nctors) nextBlockSpec nextAxioms rank⟩]

  -- rule/nested/publish.rs Rule::nested_spec
  | nested_spec_root
      (block shadows templates publicCtors shadowCtors sourceCtors ctorRecipes levels np rank : Cell)
      (premise0Rank premise1Rank blockAxioms : Cell)
      (chain : Digest)
      (blockContext : NestedBlockContext) :
      blockContext = {
        block := block, shadows := shadows, templates := templates, publicCtors := publicCtors,
        levels := levels, np := np, shadowCtors := shadowCtors, sourceCtors := sourceCtors,
        ctorRecipes := ctorRecipes
      } →
      s.allStored .exprArray [block, shadows, templates, publicCtors, shadowCtors, sourceCtors, ctorRecipes] →
      s.allStored .levelArray [levels] →
      Ranged np →
      Ranged rank →
      Lt28 0 rank →
      Lt28 premise0Rank rank →
      j.read (.nestedCompiled blockContext
          premise0Rank) →
      Lt28 premise1Rank rank →
      j.read (.nestedBlockSpec blockContext
          (s.exprArray block).len (s.exprArray publicCtors).len chain blockAxioms premise1Rank) →
      NestedPublish s j [
        ⟨1, .free, .nestedRoot blockContext
            chain blockAxioms rank⟩]

  -- rule/nested/publish.rs Rule::nested_stage
  | nested_stage
      (block c first last rank : Cell) :
      s.allStored .exprArray [block] →
      s.allStored .slot [c] →
      Ranged first →
      Ranged last →
      Ranged rank →
      Lt28 0 rank →
      (s.slot c).rank = last →
      Lt28 first rank →
      Lt28 rank last →
      j.read (.nestedStageSlot block c first last) →
      NestedPublish s j [
        ⟨1, .free, .constType c (s.slot c).u (s.slot c).ty rank⟩]

  -- rule/nested/publish.rs Rule::nested_publish
  | nested_publish_type
      (S block shadows templates publicCtors shadowCtors sourceCtors ctorRecipes aliases : Cell)
      (targets auxTypes auxCtors ctorSources shadowRecs publicRecs hidden levels shifted np u : Cell)
      (count nminors isRec large privateRank first ax i offset total c entry r ni nctors rank : Cell)
      (premise0Rank premise1Rank ctorAxioms premise2Rank recursorPrivate inductivePrivate : Cell)
      (root spec ctorSpec recursorTypeDigest rules interfaces inductiveTypeDigest : Digest)
      (nextBlockSpec : Digest)
      (infoRecHash : Digest)
      (nameStrHash : Digest)
      (recursorInterfaceRoot : Digest)
      (recursorAddress : Digest)
      (recursorCore : Digest)
      (infoIndHash : Digest)
      (inductiveInterfaceRoot : Digest)
      (inductiveAddress : Digest)
      (inductiveCore : Digest)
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
      s.allStored .expr [S, entry] →
      s.allStored .exprArray [block, shadows, templates, publicCtors, shadowCtors, sourceCtors, ctorRecipes,
          aliases, targets, auxTypes, auxCtors, ctorSources, shadowRecs, publicRecs, hidden] →
      s.allStored .levelArray [levels, shifted] →
      s.allStored .axiomSet [ax] →
      s.allStored .slot [c, r] →
      Ranged np →
      Ranged u →
      Ranged count →
      Ranged nminors →
      Ranged isRec →
      Ranged large →
      Ranged privateRank →
      Ranged first →
      Ranged i →
      Ranged offset →
      Ranged total →
      Ranged ni →
      Ranged nctors →
      Ranged rank →
      Lt28 0 rank →
      Lt28 i (s.exprArray block).len →
      j.read (.get block i entry) →
      (s.expr entry).kind = 3 →
      (s.expr entry).x = c →
      s.stored .levelArray (s.expr entry).y →
      (s.levelArray (s.expr entry).y).len = 0 →
      Lt28 premise0Rank rank →
      j.read (.nestedRecType maps i r ni nctors premise0Rank) →
      j.read (.nestedOuter sealContext i offset total spec) →
      Lt28 premise1Rank rank →
      j.read (.nestedCtorSpec blockContext i
          offset nctors nctors ctorSpec ctorAxioms premise1Rank) →
      nextBlockSpec = s.compress spec ctorSpec →
      j.read (.slotPrivate r 0) →
      Lt28 premise2Rank rank →
      j.read (.check (s.slot r).ty S premise2Rank) →
      j.read (.exprHash (s.slot r).ty recursorTypeDigest) →
      infoRecHash = s.tagged .infoRec [(s.slot r).u, np, ni, count, nminors, 0, nctors] [(s.slot r).name, recursorTypeDigest] →
      j.read (.nestedInner sealContext i nctors offset rules) →
      Lt28 0 (s.slot c).rank →
      nameStrHash = s.tagged .nameStr [3, 114, 101, 99] [(s.slot c).name] →
      (s.slot r).name = nameStrHash →
      s.stored .expr (s.slot r).ty →
      j.read (.axiomUnion ax ax (s.expr (s.slot r).ty).axioms 0) →
      j.read (.familyName block r (s.slot r).name) →
      (s.slot r).rank = rank →
      (s.slot r).hasValue = 0 →
      s.stored .axiomSet (s.slot r).axioms →
      (s.axiomSet (s.slot r).axioms).digest = (s.axiomSet ax).digest →
      j.read (.slotPrivate r recursorPrivate) →
      ((1 - recursorPrivate) = 1 → j.read (.interfaceRoot rank interfaces)) →
      recursorInterfaceRoot = s.tagged .blockInterface [] [root, interfaces] →
      recursorAddress = s.tagged .addrMember [2, i, 0] [(if recursorPrivate = 1 then root else recursorInterfaceRoot)] →
      recursorAddress = (s.slot r).address →
      recursorCore = s.tagged .core [] [recursorAddress, rules, (s.axiomSet (s.slot r).axioms).digest] →
      j.read (.slotPrivate c 0) →
      (s.slot c).kind = 4 →
      (s.slot c).u = u →
      j.read (.familyType block c rank first) →
      j.read (.scopeClear (s.slot c).ty hidden) →
      j.read (.exprHash (s.slot c).ty inductiveTypeDigest) →
      infoIndHash = s.tagged .infoInd [u, np, ni, nctors, isRec] [(s.slot c).name, inductiveTypeDigest] →
      s.stored .expr (s.slot c).ty →
      j.read (.axiomUnion ax ax (s.expr (s.slot c).ty).axioms 0) →
      j.read (.familyName block c (s.slot c).name) →
      (s.slot c).rank = rank →
      (s.slot c).hasValue = 0 →
      s.stored .axiomSet (s.slot c).axioms →
      (s.axiomSet (s.slot c).axioms).digest = (s.axiomSet ax).digest →
      j.read (.slotPrivate c inductivePrivate) →
      ((1 - inductivePrivate) = 1 → j.read (.interfaceRoot rank interfaces)) →
      inductiveInterfaceRoot = s.tagged .blockInterface [] [root, interfaces] →
      inductiveAddress = s.tagged .addrMember [0, i, 0] [(if inductivePrivate = 1 then root else inductiveInterfaceRoot)] →
      inductiveAddress = (s.slot c).address →
      inductiveCore = s.tagged .core [] [inductiveAddress, infoIndHash, (s.axiomSet (s.slot c).axioms).digest] →
      NestedPublish s j [
        ⟨1, .fixed, .nestedOuter sealContext (i + 1) (offset + nctors) (total +
            nctors) nextBlockSpec⟩,
        ⟨1, .free, .nestedStageSlot block r first rank⟩,
        ⟨(1 - 0), .fixed, .interfaceFields rank r 2 i 0 (s.slot r).u np ni count nminors 0 nctors⟩,
        ⟨1, .fixed, .nestedInner sealContext i 0 offset infoRecHash⟩,
        ⟨1, .free, .recData r ((np + count) + nminors) ni rank⟩,
        ⟨(1 - recursorPrivate), .free, .interfaceCoordinate rank r 2 i 0⟩,
        ⟨1, .free, .address r recursorAddress⟩,
        ⟨1, .free, .exportCore r recursorCore⟩,
        ⟨1, .free, .admitted r rank⟩,
        ⟨1, .free, .constType r (s.slot r).u (s.slot r).ty rank⟩,
        ⟨(1 - 0), .fixed, .interfaceFields rank c 0 i 0 u np ni nctors isRec 0 0⟩,
        ⟨1, .free, .indData c np ni nctors isRec rank⟩,
        ⟨(1 - inductivePrivate), .free, .interfaceCoordinate rank c 0 i 0⟩,
        ⟨1, .free, .address c inductiveAddress⟩,
        ⟨1, .free, .exportCore c inductiveCore⟩,
        ⟨1, .free, .admitted c rank⟩,
        ⟨1, .free, .constType c (s.slot c).u (s.slot c).ty rank⟩]

  -- rule/nested/publish.rs Rule::nested_publish
  | nested_publish_aux
      (S block shadows templates publicCtors shadowCtors sourceCtors ctorRecipes aliases : Cell)
      (targets auxTypes auxCtors ctorSources shadowRecs publicRecs hidden levels shifted np u : Cell)
      (count nminors isRec large privateRank first ax i offset total c entry r ni nctors rank : Cell)
      (premise0Rank premise1Rank recTwoDigits recTens recOnes recursorPrivate : Cell)
      (root spec recursorTypeDigest rules interfaces : Digest)
      (infoRecHash : Digest)
      (nameStrHash : Digest)
      (recursorInterfaceRoot : Digest)
      (recursorAddress : Digest)
      (recursorCore : Digest)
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
      s.allStored .expr [S, entry] →
      s.allStored .exprArray [block, shadows, templates, publicCtors, shadowCtors, sourceCtors, ctorRecipes,
          aliases, targets, auxTypes, auxCtors, ctorSources, shadowRecs, publicRecs, hidden] →
      s.allStored .levelArray [levels, shifted] →
      s.allStored .axiomSet [ax] →
      s.allStored .slot [c, r] →
      Ranged np →
      Ranged u →
      Ranged count →
      Ranged nminors →
      Ranged isRec →
      Ranged large →
      Ranged privateRank →
      Ranged first →
      Ranged i →
      Ranged offset →
      Ranged total →
      Ranged ni →
      Ranged nctors →
      Ranged rank →
      Lt28 0 rank →
      Le28 (s.exprArray block).len i →
      j.read (.get block 0 entry) →
      (s.expr entry).kind = 3 →
      (s.expr entry).x = c →
      s.stored .levelArray (s.expr entry).y →
      (s.levelArray (s.expr entry).y).len = 0 →
      Lt28 premise0Rank rank →
      j.read (.nestedRecType maps i r ni nctors premise0Rank) →
      j.read (.nestedOuter sealContext i offset total spec) →
      j.read (.slotPrivate r 0) →
      Lt28 premise1Rank rank →
      j.read (.check (s.slot r).ty S premise1Rank) →
      j.read (.exprHash (s.slot r).ty recursorTypeDigest) →
      infoRecHash = s.tagged .infoRec [(s.slot r).u, np, ni, count, nminors, 0, nctors] [(s.slot r).name, recursorTypeDigest] →
      j.read (.nestedInner sealContext i nctors offset rules) →
      Lt28 0 (s.slot c).rank →
      IsBit recTwoDigits →
      j.read (.range recTens) →
      j.read (.range (recTens + 65526)) →
      j.read (.range recOnes) →
      j.read (.range (recOnes + 65526)) →
      ((1 - recTwoDigits) = 1 → recTens = 0) →
      j.read (.range (recTwoDigits * (recTens - 1))) →
      ((i - (s.exprArray block).len) + 1) = ((recTens * 10) + recOnes) →
      nameStrHash = s.tagged .nameStr [(5 + recTwoDigits), 114, 101, 99, 95, ((48 + recOnes) + (recTwoDigits *
          (recTens - recOnes))), (recTwoDigits * (recOnes + 48))] [(s.slot c).name] →
      (s.slot r).name = nameStrHash →
      s.stored .expr (s.slot r).ty →
      j.read (.axiomUnion ax ax (s.expr (s.slot r).ty).axioms 0) →
      j.read (.familyName block r (s.slot r).name) →
      (s.slot r).rank = rank →
      (s.slot r).hasValue = 0 →
      s.stored .axiomSet (s.slot r).axioms →
      (s.axiomSet (s.slot r).axioms).digest = (s.axiomSet ax).digest →
      j.read (.slotPrivate r recursorPrivate) →
      ((1 - recursorPrivate) = 1 → j.read (.interfaceRoot rank interfaces)) →
      recursorInterfaceRoot = s.tagged .blockInterface [] [root, interfaces] →
      recursorAddress = s.tagged .addrMember [2, i, 0] [(if recursorPrivate = 1 then root else recursorInterfaceRoot)] →
      recursorAddress = (s.slot r).address →
      recursorCore = s.tagged .core [] [recursorAddress, rules, (s.axiomSet (s.slot r).axioms).digest] →
      NestedPublish s j [
        ⟨1, .fixed, .nestedOuter sealContext (i + 1) offset (total + nctors) spec⟩,
        ⟨1, .free, .nestedStageSlot block r first rank⟩,
        ⟨(1 - 0), .fixed, .interfaceFields rank r 2 i 0 (s.slot r).u np ni count nminors 0 nctors⟩,
        ⟨1, .fixed, .nestedInner sealContext i 0 offset infoRecHash⟩,
        ⟨1, .free, .recData r ((np + count) + nminors) ni rank⟩,
        ⟨(1 - recursorPrivate), .free, .interfaceCoordinate rank r 2 i 0⟩,
        ⟨1, .free, .address r recursorAddress⟩,
        ⟨1, .free, .exportCore r recursorCore⟩,
        ⟨1, .free, .admitted r rank⟩,
        ⟨1, .free, .constType r (s.slot r).u (s.slot r).ty rank⟩]

  -- rule/nested/publish.rs Rule::nested_publish
  | nested_publish_ctor
      (S ctorS block shadows templates publicCtors shadowCtors sourceCtors ctorRecipes aliases : Cell)
      (targets auxTypes auxCtors ctorSources shadowRecs publicRecs hidden levels shifted np u : Cell)
      (count nminors isRec large privateRank first ax i offset ctorIndex r k entry nfields rhs : Cell)
      (rank premise0Rank premise1Rank premise2Rank constructorPrivate : Cell)
      (addressWitness rhsDigest root previous constructorTypeDigest interfaces : Digest)
      (recRuleHash : Digest)
      (nextRules : Digest)
      (infoCtorHash : Digest)
      (constructorInterfaceRoot : Digest)
      (constructorAddress : Digest)
      (constructorCore : Digest)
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
      s.allStored .expr [S, ctorS, entry, rhs] →
      s.allStored .exprArray [block, shadows, templates, publicCtors, shadowCtors, sourceCtors, ctorRecipes,
          aliases, targets, auxTypes, auxCtors, ctorSources, shadowRecs, publicRecs, hidden] →
      s.allStored .levelArray [levels, shifted] →
      s.allStored .axiomSet [ax] →
      s.allStored .slot [r, k] →
      Ranged np →
      Ranged u →
      Ranged count →
      Ranged nminors →
      Ranged isRec →
      Ranged large →
      Ranged privateRank →
      Ranged first →
      Ranged i →
      Ranged offset →
      Ranged ctorIndex →
      Ranged nfields →
      Ranged rank →
      Lt28 0 rank →
      Lt28 premise0Rank rank →
      j.read (.nestedRecRule maps i r ctorIndex k nfields rhs premise0Rank) →
      Lt28 i (s.exprArray block).len →
      j.read (.get publicCtors (offset + ctorIndex) entry) →
      (s.expr entry).kind = 3 →
      (s.expr entry).x = k →
      s.stored .levelArray (s.expr entry).y →
      (s.levelArray (s.expr entry).y).len = 0 →
      j.read (.address k addressWitness) →
      Lt28 premise1Rank rank →
      j.read (.check rhs S premise1Rank) →
      j.read (.exprPrivate rhs 0) →
      j.read (.exprHash rhs rhsDigest) →
      recRuleHash = s.tagged .recRule [nfields] [addressWitness, rhsDigest] →
      j.read (.axiomUnion ax ax (s.expr rhs).axioms 0) →
      j.read (.nestedInner sealContext i ctorIndex offset previous) →
      nextRules = s.compress previous recRuleHash →
      j.read (.slotPrivate k 0) →
      (s.slot k).kind = 5 →
      (s.slot k).u = u →
      Lt28 premise2Rank rank →
      j.read (.check (s.slot k).ty ctorS premise2Rank) →
      j.read (.scopeClear (s.slot k).ty hidden) →
      j.read (.exprHash (s.slot k).ty constructorTypeDigest) →
      infoCtorHash = s.tagged .infoCtor [u, np, nfields] [(s.slot k).name, constructorTypeDigest] →
      s.stored .expr (s.slot k).ty →
      j.read (.axiomUnion ax ax (s.expr (s.slot k).ty).axioms 0) →
      j.read (.familyName block k (s.slot k).name) →
      (s.slot k).rank = rank →
      (s.slot k).hasValue = 0 →
      s.stored .axiomSet (s.slot k).axioms →
      (s.axiomSet (s.slot k).axioms).digest = (s.axiomSet ax).digest →
      j.read (.slotPrivate k constructorPrivate) →
      ((1 - constructorPrivate) = 1 → j.read (.interfaceRoot rank interfaces)) →
      constructorInterfaceRoot = s.tagged .blockInterface [] [root, interfaces] →
      constructorAddress = s.tagged .addrMember [1, i, ctorIndex] [(if constructorPrivate = 1 then root else
          constructorInterfaceRoot)] →
      constructorAddress = (s.slot k).address →
      constructorCore = s.tagged .core [] [constructorAddress, infoCtorHash, (s.axiomSet (s.slot k).axioms).digest] →
      NestedPublish s j [
        ⟨(1 - 0), .fixed, .interfaceRule rank r ctorIndex k nfields rhs⟩,
        ⟨1, .free, .recItem r ctorIndex recRuleHash⟩,
        ⟨1, .fixed, .nestedInner sealContext i (ctorIndex + 1) offset nextRules⟩,
        ⟨1, .free, .nestedStageSlot block k first rank⟩,
        ⟨(1 - 0), .fixed, .interfaceFields rank k 1 i ctorIndex u np nfields 0 0 0 0⟩,
        ⟨1, .free, .ctorData k np nfields rank⟩,
        ⟨(1 - constructorPrivate), .free, .interfaceCoordinate rank k 1 i ctorIndex⟩,
        ⟨1, .free, .address k constructorAddress⟩,
        ⟨1, .free, .exportCore k constructorCore⟩,
        ⟨1, .free, .admitted k rank⟩,
        ⟨1, .free, .constType k (s.slot k).u (s.slot k).ty rank⟩]

  -- rule/nested/publish.rs Rule::nested_publish
  | nested_publish_rule
      (S block shadows templates publicCtors shadowCtors sourceCtors ctorRecipes aliases : Cell)
      (targets auxTypes auxCtors ctorSources shadowRecs publicRecs hidden levels shifted np u : Cell)
      (count nminors isRec large privateRank first ax i offset ctorIndex r k nfields rhs rank : Cell)
      (premise0Rank premise1Rank : Cell)
      (addressWitness rhsDigest root previous : Digest)
      (recRuleHash : Digest)
      (nextRules : Digest)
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
      s.allStored .expr [S, rhs] →
      s.allStored .exprArray [block, shadows, templates, publicCtors, shadowCtors, sourceCtors, ctorRecipes,
          aliases, targets, auxTypes, auxCtors, ctorSources, shadowRecs, publicRecs, hidden] →
      s.allStored .levelArray [levels, shifted] →
      s.allStored .axiomSet [ax] →
      s.allStored .slot [r, k] →
      Ranged np →
      Ranged u →
      Ranged count →
      Ranged nminors →
      Ranged isRec →
      Ranged large →
      Ranged privateRank →
      Ranged first →
      Ranged i →
      Ranged offset →
      Ranged ctorIndex →
      Ranged nfields →
      Ranged rank →
      Lt28 0 rank →
      Lt28 premise0Rank rank →
      j.read (.nestedRecRule maps i r ctorIndex k nfields rhs premise0Rank) →
      Le28 (s.exprArray block).len i →
      j.read (.address k addressWitness) →
      Lt28 premise1Rank rank →
      j.read (.check rhs S premise1Rank) →
      j.read (.exprPrivate rhs 0) →
      j.read (.exprHash rhs rhsDigest) →
      recRuleHash = s.tagged .recRule [nfields] [addressWitness, rhsDigest] →
      j.read (.axiomUnion ax ax (s.expr rhs).axioms 0) →
      j.read (.nestedInner sealContext i ctorIndex offset previous) →
      nextRules = s.compress previous recRuleHash →
      NestedPublish s j [
        ⟨(1 - 0), .fixed, .interfaceRule rank r ctorIndex k nfields rhs⟩,
        ⟨1, .free, .recItem r ctorIndex recRuleHash⟩,
        ⟨1, .fixed, .nestedInner sealContext i (ctorIndex + 1) offset nextRules⟩]

end VLean.AdmissionRules
