/-
Inductive interfaces, constructor, family, recursor, telescope and scope rows.
Inspected at 389aed5b5bdb9a10866cd2b34c4df5e8040c3b5c. Link by inspection only.
Rust citations are relative to crates/vlean-circuit/src. Rule::build and the dedicated
AIRs in lib.rs supply the validity checks. Store and Inputs are the parameters
described in AdmissionTrace. Typing judgments are independent relation parameters.
Raw IDs distinguish identical decoded terms. Rank fields retain staged and recursive
lookup provenance. Outputs list gated free and fixed-multiplicity publications.
The compiled field-type map in docs/rule-fields.json supplies Rule::build's initial
record and range checks. Its display conclusions and premise descriptions are
outside the interpretation. The four hash rules and batch imports are omitted.
InterfaceFold serves the interface fold, and InterfaceRoot serves public member
publication. CtorOf feeds iota, projections, structures and nested copying.
BlockType and TemplateAbsent support nested copying and expansion. ScopeClear
serves nested template, recursor and public member checks. OpenTele serves type
and constructor formation. FamilyFields and FamilyHyps serve family-ctor.
CtorField and DirectRuleCheck serve the internal direct constructor AIRs.
RecursorRuleCheck feeds the direct and family constructor checks.
Family-ctor advances FamilyChain and publishes NestedStageSlot for staging.
Its InterfaceRule, InterfaceFields and InterfaceCoordinate serve interface AIRs.
RecItem, PrivateRecItem and CtorData serve iota, nested restoration and structural
checks. Its Address, ExportCore, Admitted and ConstType serve address-sensitive
rules, boundary exports, slot validation and constant typing respectively.
Rust field names j, from and prefix are written ctorIndex, src and pre where present.
A named private flag is the SlotPrivate record for the indicated slot. Type, value
and RHS digests are ExprHash records of the named terms. Member addresses, cores
and interface roots name the address, core and bound in publish_inductive_member.
SpecWithName and nextSpec/nextRules name successive compress results in the folds.
-/
import Spec.Rules.AdmissionTrace

set_option autoImplicit false

namespace VLean.AdmissionRules

inductive InductiveFamily (s : Store) (j : Inputs s) : List Publication → Prop where
  -- interface.rs fold (root)
  | inductive_interfaces
      (total admission hasNext nextAdmission role i ctorIndex : Cell)
      (interfaces : Digest)
      (memberInterfacesHash : Digest) :
      Ranged total →
      Ranged admission →
      (hasNext = 1 → Lt28 admission nextAdmission) →
      j.read (.interfaceAdmission admission) →
      memberInterfacesHash = s.tagged .memberInterfaces [total] [] →
      j.read (.interfaceFold admission total total role i ctorIndex interfaces) →
      IsBit hasNext →
      s.successor .interfaces admission hasNext nextAdmission →
      InductiveFamily s j [
        ⟨1, .fixed, .interfaceFold admission total 0 0 0 0 memberInterfacesHash⟩,
        ⟨1, .free, .interfaceRoot admission interfaces⟩]

  -- rule/inductive.rs Rule::recursor_check
  | recursor_rule
      (recId recApplied major atIndices lhs rhs rhsShifted rhsTail reduct expected actual pre : Cell)
      (indices binders reversed rank premise0Rank premise1Rank premise2Rank : Cell) :
      s.allStored .expr [recId, recApplied, major, atIndices, lhs, rhs, rhsShifted, rhsTail, reduct, expected, actual] →
      s.allStored .exprArray [pre, indices, binders, reversed] →
      Ranged rank →
      Lt28 0 rank →
      (s.expr recId).kind = 3 →
      j.read (.apps recId pre recApplied) →
      j.read (.apps recApplied indices atIndices) →
      (s.expr lhs).kind = 4 →
      (s.expr lhs).x = atIndices →
      (s.expr lhs).y = major →
      j.read (.lInstS rhs (s.expr recId).y rhsShifted) →
      j.read (.lamTail rhsShifted (s.exprArray binders).len rhsTail) →
      j.read (.arrayReverse binders reversed) →
      j.read (.inst rhsTail reversed 0 reduct) →
      Lt28 premise0Rank rank →
      j.read (.infer lhs expected premise0Rank) →
      Lt28 premise1Rank rank →
      j.read (.infer reduct actual premise1Rank) →
      (actual ≠ expected → Lt28 premise2Rank rank) →
      (actual ≠ expected → j.read (.defEq actual expected 0 premise2Rank)) →
      InductiveFamily s j [
        ⟨1, .free, .recursorRuleCheck recId pre indices major binders rhs rank⟩]

  -- rule/inductive.rs Rule::recursor_check
  | recursor_direct_rule
      (recId entry rhs rhsOpen major pre fields binders indices count nfields rank : Cell) :
      s.allStored .expr [recId, entry, rhs, rhsOpen, major] →
      s.allStored .exprArray [pre, fields, binders, indices] →
      Ranged count →
      Ranged nfields →
      Ranged rank →
      Lt28 0 rank →
      (s.exprArray indices).snoc = 0 →
      (s.exprArray pre).len = (count + 1) →
      (s.exprArray fields).len = nfields →
      j.read (.concat pre fields binders) →
      j.read (.localsAfter binders 0) →
      j.read (.closeLam rhsOpen binders rhs) →
      j.read (.apps entry fields major) →
      j.read (.recursorRuleCheck recId pre indices major binders rhs rank) →
      InductiveFamily s j [
        ⟨1, .free, .directRuleCheck recId entry rhs count nfields rank⟩]

  -- rule.rs Rule::ctor_parent
  | ctor_parent
      (c k i ctorIndex inductivePrivate : Cell)
      (root : Digest)
      (addrMemberHash : Digest)
      (addrMemberHash2 : Digest) :
      s.allStored .slot [c, k] →
      Ranged i →
      Ranged ctorIndex →
      j.read (.slotPrivate c inductivePrivate) →
      j.read (.slotPrivate k inductivePrivate) →
      (s.slot c).kind = 4 →
      addrMemberHash = s.tagged .addrMember [0, i, 0] [root] →
      j.read (.address c addrMemberHash) →
      (s.slot k).kind = 5 →
      addrMemberHash2 = s.tagged .addrMember [1, i, ctorIndex] [root] →
      j.read (.address k addrMemberHash2) →
      InductiveFamily s j [
        ⟨1, .free, .ctorOf k c ctorIndex⟩]

  -- rule/nested.rs Rule::block_type
  | block_type
      (c u params count i : Cell)
      (root interfaces : Digest)
      (blockInterfaceHash : Digest)
      (addrMemberHash : Digest) :
      s.allStored .slot [c] →
      Ranged u →
      Ranged params →
      Ranged count →
      Ranged i →
      j.read (.blockSpecPrefix u params count count root) →
      Lt28 i count →
      (s.slot c).kind = 4 →
      (s.slot c).u = u →
      blockInterfaceHash = s.tagged .blockInterface [] [root, interfaces] →
      addrMemberHash = s.tagged .addrMember [0, i, 0] [blockInterfaceHash] →
      j.read (.address c addrMemberHash) →
      InductiveFamily s j [
        ⟨1, .free, .blockType root u params count i c⟩]

  -- rule/nested/group.rs Rule::template_absent
  | template_absent_nil
      (templates nparams : Cell)
      (D : Digest) :
      s.allStored .exprArray [templates] →
      Ranged nparams →
      InductiveFamily s j [
        ⟨1, .free, .templateAbsent templates nparams 0 D⟩]

  -- rule/nested/group.rs Rule::template_absent
  | template_absent_step
      (templates nparams i entry tail : Cell)
      (D entryDigest : Digest) :
      s.allStored .exprArray [templates] →
      s.allStored .expr [entry, tail] →
      Ranged nparams →
      Ranged i →
      j.read (.templateAbsent templates nparams i D) →
      j.read (.get templates i entry) →
      j.read (.lamTail entry nparams tail) →
      j.read (.exprHash tail entryDigest) →
      (bit (entryDigest = D)) = 0 →
      InductiveFamily s j [
        ⟨1, .free, .templateAbsent templates nparams (i + 1) D⟩]

  -- rule/inductive.rs Rule::ctor_field
  | ctor_field
      (c k A selfId block S sortA lA lI rank premise0Rank premise1Rank premise2Rank : Cell) :
      s.allStored .slot [c, k] →
      s.allStored .expr [A, selfId, S, sortA] →
      s.allStored .exprArray [block] →
      s.allStored .level [lA, lI] →
      s.allStored .axiomSet [] →
      Ranged rank →
      Lt28 0 rank →
      (s.slot c).kind = 4 →
      s.stored .expr (s.slot c).ty →
      (s.expr (s.slot c).ty).kind = 2 →
      (s.expr (s.slot c).ty).x = lI →
      j.read (.pos lI) →
      (s.expr A).lbr = 0 →
      (s.expr A).fvb = 0 →
      Le28 (s.expr A).lpb (s.slot c).u →
      s.stored .axiomSet (s.expr A).axioms →
      (s.axiomSet (s.expr A).axioms).digest = s.emptyAxioms →
      (s.expr selfId).kind = 3 →
      (s.expr selfId).x = c →
      (s.exprArray block).snoc = 1 →
      (s.exprArray block).entry = selfId →
      (s.exprArray block).len = 1 →
      j.read (.occurs A block 0) →
      (s.expr sortA).kind = 2 →
      (s.expr sortA).x = lA →
      Lt28 premise0Rank rank →
      j.read (.check A S premise0Rank) →
      (S ≠ sortA → Lt28 premise1Rank rank) →
      (S ≠ sortA → j.read (.red S sortA premise1Rank)) →
      Lt28 premise2Rank rank →
      j.read (.leq lA 0 lI 0 premise2Rank) →
      j.read (.annotation A A) →
      InductiveFamily s j [
        ⟨1, .free, .ctorField c k A rank⟩]

  -- rule/family.rs Rule::family_fields
  | family_fields_nil
      (block fields l resultIndices domains rank : Cell) :
      s.allStored .exprArray [block, fields, resultIndices, domains] →
      s.allStored .level [l] →
      Ranged rank →
      Lt28 0 rank →
      (s.exprArray fields).snoc = 0 →
      (s.exprArray domains).snoc = 0 →
      InductiveFamily s j [
        ⟨1, .free, .familyFields block fields domains resultIndices l 1 rank⟩]

  -- rule/family.rs Rule::family_fields
  | family_fields_prop
      (block p fields x A S sortId l fieldLevel resultIndices visible erasable prefixErasable : Cell)
      (domains previousDomains rank premise0Rank premise1Rank premise2Rank : Cell) :
      s.allStored .exprArray [block, p, fields, resultIndices, domains, previousDomains] →
      s.allStored .expr [x, A, S, sortId] →
      s.allStored .level [l, fieldLevel] →
      Ranged visible →
      Ranged erasable →
      Ranged prefixErasable →
      Ranged rank →
      Lt28 0 rank →
      (s.exprArray fields).snoc = 1 →
      (s.exprArray fields).prev = p →
      (s.exprArray fields).entry = x →
      (s.expr x).kind = 1 →
      (s.exprArray domains).snoc = 1 →
      (s.exprArray domains).prev = previousDomains →
      (s.exprArray domains).entry = A →
      (s.expr sortId).kind = 2 →
      (s.expr sortId).x = fieldLevel →
      Lt28 premise0Rank rank →
      j.read (.familyFields block p previousDomains resultIndices l prefixErasable premise0Rank) →
      Lt28 premise1Rank rank →
      j.read (.check A S premise1Rank) →
      (S ≠ sortId → Lt28 premise2Rank rank) →
      (S ≠ sortId → j.read (.red S sortId premise2Rank)) →
      j.read (.zero l) →
      j.read (.contains resultIndices x visible) →
      erasable = (prefixErasable * (bitOr (s.level fieldLevel).zero visible)) →
      InductiveFamily s j [
        ⟨1, .free, .familyFields block fields domains resultIndices l erasable rank⟩]

  -- rule/family.rs Rule::family_fields
  | family_fields_snoc
      (block p fields x A S sortId l fieldLevel resultIndices visible erasable prefixErasable : Cell)
      (domains previousDomains rank premise0Rank premise1Rank premise2Rank premise3Rank : Cell) :
      s.allStored .exprArray [block, p, fields, resultIndices, domains, previousDomains] →
      s.allStored .expr [x, A, S, sortId] →
      s.allStored .level [l, fieldLevel] →
      Ranged visible →
      Ranged erasable →
      Ranged prefixErasable →
      Ranged rank →
      Lt28 0 rank →
      (s.exprArray fields).snoc = 1 →
      (s.exprArray fields).prev = p →
      (s.exprArray fields).entry = x →
      (s.expr x).kind = 1 →
      (s.exprArray domains).snoc = 1 →
      (s.exprArray domains).prev = previousDomains →
      (s.exprArray domains).entry = A →
      (s.expr sortId).kind = 2 →
      (s.expr sortId).x = fieldLevel →
      Lt28 premise0Rank rank →
      j.read (.familyFields block p previousDomains resultIndices l prefixErasable premise0Rank) →
      Lt28 premise1Rank rank →
      j.read (.check A S premise1Rank) →
      (S ≠ sortId → Lt28 premise2Rank rank) →
      (S ≠ sortId → j.read (.red S sortId premise2Rank)) →
      Lt28 premise3Rank rank →
      j.read (.leq fieldLevel 0 l 0 premise3Rank) →
      j.read (.contains resultIndices x visible) →
      erasable = (prefixErasable * (bitOr (s.level fieldLevel).zero visible)) →
      InductiveFamily s j [
        ⟨1, .free, .familyFields block fields domains resultIndices l erasable rank⟩]

  -- rule/family.rs Rule::family_constructor
  | family_ctor
      (c r ax block params indConst motive recApplied pre shifted l k S sortId kShifted : Cell)
      (ctorConst fields fullFields result resultIndices fullResultIndices constructor atResult : Cell)
      (minorResult minorTy minor hyps calls minorBinders rhsBinders rhsBody rhsTail rhs : Cell)
      (erasable ctors minors rhses ctorEntry ctorIndex nidx recEntries motives large i offset : Cell)
      (isRec paramDomains domains fullDomains ready recConst rank inductivePrivate : Cell)
      (premise0Rank premise1Rank premise3Rank premise2Rank premise4Rank prevRecursive : Cell)
      (prevErasable prevNullary previousMemberAxioms typeAxioms memberAxioms constructorPrivate : Cell)
      (root specChain ruleChain ctorBlock rhsDigest constructorTypeDigest interfaces : Digest)
      (specWithName : Digest)
      (nextSpec : Digest)
      (recRuleHash : Digest)
      (nextRules : Digest)
      (infoCtorHash : Digest)
      (constructorInterfaceRoot : Digest)
      (constructorAddress : Digest)
      (constructorCore : Digest)
      (family : FamilyContext) :
      family = {
        block := block, recEntries := recEntries, params := params, shifted := shifted, pre := pre,
        motives := motives, ind := c, recursor := r, i := i, offset := offset, ctors := ctors,
        minors := minors, rhses := rhses, indConst := indConst, motive := motive,
        recApplied := recApplied, recConst := recConst, level := l, large := large, axioms := ax,
        ready := ready, rank := rank, indices := nidx, root := root
      } →
      s.allStored .slot [c, r, k] →
      s.allStored .axiomSet [ax] →
      s.allStored .exprArray [block, params, pre, fields, fullFields, resultIndices, fullResultIndices, hyps, calls,
          minorBinders, rhsBinders, ctors, minors, rhses, recEntries, motives, paramDomains, domains, fullDomains] →
      s.allStored .expr [indConst, motive, recApplied, S, sortId, kShifted, ctorConst, result, constructor,
          atResult, minorResult, minorTy, minor, rhsBody, rhsTail, rhs, ctorEntry, recConst] →
      s.allStored .levelArray [shifted] →
      s.allStored .level [l] →
      Ranged erasable →
      Ranged ctorIndex →
      Ranged nidx →
      Ranged large →
      Ranged i →
      Ranged offset →
      Ranged isRec →
      Ranged ready →
      Ranged rank →
      Lt28 0 rank →
      (s.slot k).kind = 5 →
      (s.slot k).u = (s.slot c).u →
      j.read (.slotPrivate c inductivePrivate) →
      j.read (.slotPrivate k inductivePrivate) →
      ((1 - inductivePrivate) = 1 → j.read (.exprPrivate rhs 0)) →
      j.read (.familyContext family) →
      j.read (.get ctors ctorIndex ctorEntry) →
      j.read (.get rhses ctorIndex rhs) →
      j.read (.get minors (offset + ctorIndex) minor) →
      (s.expr ctorEntry).kind = 3 →
      (s.expr ctorEntry).x = k →
      s.stored .levelArray (s.expr ctorEntry).y →
      (s.levelArray (s.expr ctorEntry).y).len = 0 →
      (s.expr sortId).kind = 2 →
      Lt28 premise0Rank rank →
      j.read (.check (s.slot k).ty S premise0Rank) →
      (S ≠ sortId → Lt28 premise1Rank rank) →
      (S ≠ sortId → j.read (.red S sortId premise1Rank)) →
      j.read (.lInst (s.slot k).ty shifted kShifted) →
      (s.expr ctorConst).kind = 3 →
      (s.expr ctorConst).x = k →
      (s.expr ctorConst).y = shifted →
      j.read (.concat params fields fullFields) →
      j.read (.localsAfter fullFields 0) →
      (s.exprArray paramDomains).len = (s.exprArray params).len →
      j.read (.concat paramDomains domains fullDomains) →
      Lt28 premise3Rank rank →
      j.read (.openTele kShifted block params 1 fullFields fullDomains result premise3Rank) →
      j.read (.indApp result block i shifted params nidx) →
      Lt28 premise2Rank rank →
      j.read (.familyFields block fields domains resultIndices l erasable premise2Rank) →
      (s.expr minor).kind = 1 →
      (s.expr minor).y = minorTy →
      j.read (.localsAfter fields (s.exprArray pre).fvb) →
      j.read (.concat params resultIndices fullResultIndices) →
      j.read (.apps indConst fullResultIndices result) →
      j.read (.apps ctorConst fullFields constructor) →
      j.read (.apps motive resultIndices atResult) →
      (s.expr minorResult).kind = 4 →
      (s.expr minorResult).x = atResult →
      (s.expr minorResult).y = constructor →
      j.read (.concat fields hyps minorBinders) →
      j.read (.closePi minorResult minorBinders minorTy) →
      j.read (.localsAfter hyps (max (s.exprArray fields).fvb (s.exprArray pre).fvb)) →
      Lt28 premise4Rank rank →
      j.read (.familyHyps block recEntries params shifted pre motives (max (s.exprArray fields).fvb (s.exprArray
          pre).fvb) fields domains hyps calls isRec premise4Rank) →
      j.read (.concat pre fields rhsBinders) →
      j.read (.apps minor fields rhsBody) →
      j.read (.apps rhsBody calls rhsTail) →
      j.read (.closeLam rhsTail rhsBinders rhs) →
      Le28 premise0Rank ready →
      Le28 premise1Rank ready →
      Le28 premise2Rank ready →
      Le28 premise3Rank ready →
      Le28 premise4Rank ready →
      j.read (.recursorRuleCheck recConst pre resultIndices constructor rhsBinders rhs rank) →
      IsBit prevRecursive →
      IsBit prevErasable →
      IsBit prevNullary →
      j.read (.familyChain family ctorIndex previousMemberAxioms prevRecursive
          prevErasable prevNullary specChain ruleChain) →
      j.read (.blockHash block (s.slot k).ty ctorBlock) →
      specWithName = s.compress specChain (s.slot k).name →
      nextSpec = s.compress specWithName ctorBlock →
      j.read (.exprHash rhs rhsDigest) →
      j.read (.axiomUnion ax ax (s.expr rhs).axioms 0) →
      recRuleHash = s.tagged .recRule [(s.exprArray fields).len] [(s.slot k).address, rhsDigest] →
      nextRules = s.compress ruleChain recRuleHash →
      IsBit isRec →
      j.read (.blockAxioms block (s.slot k).ty typeAxioms) →
      j.read (.axiomUnion memberAxioms previousMemberAxioms typeAxioms 0) →
      j.read (.exprHash (s.slot k).ty constructorTypeDigest) →
      infoCtorHash = s.tagged .infoCtor [(s.slot k).u, (s.exprArray params).len, (s.exprArray fields).len] [(s.slot
          k).name, constructorTypeDigest] →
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
      InductiveFamily s j [
        ⟨1, .free, .nestedStageSlot block k ready rank⟩,
        ⟨(1 - inductivePrivate), .fixed, .interfaceRule rank r ctorIndex k (s.exprArray fields).len rhs⟩,
        ⟨(1 - inductivePrivate), .fixed, .interfaceFields rank k 1 i ctorIndex (s.slot k).u (s.exprArray
            params).len (s.exprArray fields).len 0 0 0 0⟩,
        ⟨1, .free, .recItem r ctorIndex recRuleHash⟩,
        ⟨inductivePrivate, .free, .privateRecItem r ctorIndex k (s.exprArray fields).len rhs rank⟩,
        ⟨1, .free, .familyChain family (ctorIndex + 1) memberAxioms (bitOr
            prevRecursive isRec) (prevErasable * erasable) (prevNullary * (bit ((s.exprArray fields).len = 0)))
            nextSpec nextRules⟩,
        ⟨1, .free, .ctorData k (s.exprArray params).len (s.exprArray fields).len rank⟩,
        ⟨(1 - constructorPrivate), .free, .interfaceCoordinate rank k 1 i ctorIndex⟩,
        ⟨1, .free, .address k constructorAddress⟩,
        ⟨1, .free, .exportCore k constructorCore⟩,
        ⟨1, .free, .admitted k rank⟩,
        ⟨1, .free, .constType k (s.slot k).u (s.slot k).ty rank⟩]

  -- rule/family.rs Rule::family_hyps
  | family_hyps_nil
      (block params fields hyps calls minDepth recEntries pre motives shifted domains rank : Cell) :
      s.allStored .exprArray [block, params, fields, hyps, calls, recEntries, pre, motives, domains] →
      s.allStored .levelArray [shifted] →
      Ranged minDepth →
      Ranged rank →
      Lt28 0 rank →
      (s.exprArray fields).snoc = 0 →
      (s.exprArray domains).snoc = 0 →
      (s.exprArray hyps).snoc = 0 →
      (s.exprArray calls).snoc = 0 →
      InductiveFamily s j [
        ⟨1, .free, .familyHyps block recEntries params shifted pre motives minDepth fields domains hyps calls 0 rank⟩]

  -- rule/family.rs Rule::family_hyps
  | family_hyps_plain
      (block params fields hyps calls minDepth previousFields x recEntries pre motives shifted : Cell)
      (priorRec domains previousDomains domain rank premise0Rank : Cell) :
      s.allStored .exprArray [block, params, fields, hyps, calls, previousFields, recEntries, pre, motives, domains,
          previousDomains] →
      s.allStored .expr [x, domain] →
      s.allStored .levelArray [shifted] →
      Ranged minDepth →
      Ranged priorRec →
      Ranged rank →
      Lt28 0 rank →
      (s.exprArray fields).snoc = 1 →
      (s.exprArray fields).prev = previousFields →
      (s.exprArray fields).entry = x →
      (s.expr x).kind = 1 →
      (s.exprArray domains).snoc = 1 →
      (s.exprArray domains).prev = previousDomains →
      (s.exprArray domains).entry = domain →
      IsBit priorRec →
      j.read (.occurs domain block 0) →
      Lt28 premise0Rank rank →
      j.read (.familyHyps block recEntries params shifted pre motives minDepth previousFields previousDomains hyps
          calls priorRec premise0Rank) →
      InductiveFamily s j [
        ⟨1, .free, .familyHyps block recEntries params shifted pre motives minDepth fields domains hyps calls
            priorRec rank⟩]

  -- rule/family.rs Rule::family_hyps
  | family_hyps_rec
      (block params fields hyps calls minDepth previousFields x previousHyps previousCalls args : Cell)
      (recursiveIndices fullRecursiveIndices h hypTy recurCall domain terminal argument : Cell)
      (motiveAtIx hypBody recAtIx callBody recEntries pre motives shifted indConst motive : Cell)
      (recApplied nidx target priorRec nil cursor domains previousDomains argumentDomains rank : Cell)
      (premise1Rank premise2Rank premise0Rank : Cell) :
      s.allStored .exprArray [block, params, fields, hyps, calls, previousFields, previousHyps, previousCalls, args,
          recursiveIndices, fullRecursiveIndices, recEntries, pre, motives, nil, domains, previousDomains,
          argumentDomains] →
      s.allStored .expr [x, h, hypTy, recurCall, domain, terminal, argument, motiveAtIx, hypBody, recAtIx, callBody,
          indConst, motive, recApplied, cursor] →
      s.allStored .levelArray [shifted] →
      Ranged minDepth →
      Ranged nidx →
      Ranged target →
      Ranged priorRec →
      Ranged rank →
      Lt28 0 rank →
      (s.exprArray fields).snoc = 1 →
      (s.exprArray fields).prev = previousFields →
      (s.exprArray fields).entry = x →
      (s.expr x).kind = 1 →
      (s.exprArray domains).snoc = 1 →
      (s.exprArray domains).prev = previousDomains →
      (s.exprArray domains).entry = domain →
      IsBit priorRec →
      j.read (.occurs domain block 1) →
      j.read (.uniform domain block params shifted) →
      (s.exprArray nil).snoc = 0 →
      j.read (.localsAfter args minDepth) →
      Lt28 premise1Rank rank →
      j.read (.openTele domain block nil 0 args argumentDomains cursor premise1Rank) →
      (cursor ≠ terminal → Lt28 premise2Rank rank) →
      (cursor ≠ terminal → j.read (.red cursor terminal premise2Rank)) →
      j.read (.arrayOccurs argumentDomains block 0) →
      (s.exprArray hyps).snoc = 1 →
      (s.exprArray hyps).prev = previousHyps →
      (s.exprArray hyps).entry = h →
      (s.exprArray calls).snoc = 1 →
      (s.exprArray calls).prev = previousCalls →
      (s.exprArray calls).entry = recurCall →
      j.read (.familyTarget block recEntries params shifted pre motives target indConst motive recApplied nidx) →
      (s.expr indConst).kind = 3 →
      j.read (.concat params recursiveIndices fullRecursiveIndices) →
      j.read (.apps indConst fullRecursiveIndices terminal) →
      j.read (.indApp terminal block target (s.expr indConst).y params nidx) →
      j.read (.apps x args argument) →
      j.read (.apps motive recursiveIndices motiveAtIx) →
      (s.expr hypBody).kind = 4 →
      (s.expr hypBody).x = motiveAtIx →
      (s.expr hypBody).y = argument →
      (s.expr h).kind = 1 →
      (s.expr h).y = hypTy →
      j.read (.closePi hypBody args hypTy) →
      j.read (.apps recApplied recursiveIndices recAtIx) →
      (s.expr callBody).kind = 4 →
      (s.expr callBody).x = recAtIx →
      (s.expr callBody).y = argument →
      j.read (.closeLam callBody args recurCall) →
      Lt28 premise0Rank rank →
      j.read (.familyHyps block recEntries params shifted pre motives minDepth previousFields previousDomains
          previousHyps previousCalls priorRec premise0Rank) →
      InductiveFamily s j [
        ⟨1, .free, .familyHyps block recEntries params shifted pre motives minDepth fields domains hyps calls 1 rank⟩]

  -- rule.rs Rule::telescope
  | open_tele_nil
      (t xs raw block params domains rank : Cell) :
      s.allStored .expr [t] →
      s.allStored .exprArray [xs, block, params, domains] →
      Ranged raw →
      Ranged rank →
      Lt28 0 rank →
      IsBit raw →
      (s.exprArray xs).snoc = 0 →
      (s.exprArray domains).snoc = 0 →
      (s.expr t).lbr = 0 →
      (s.expr t).lbr = 0 →
      InductiveFamily s j [
        ⟨1, .free, .openTele t block params raw xs domains t rank⟩]

  -- rule.rs Rule::telescope
  | open_tele_snoc
      (t p xs cursor pi A X body x d nil args result raw block params shared domains : Cell)
      (previousDomains stripped rank premise0Rank premise1Rank premise2Rank : Cell) :
      s.allStored .expr [t, cursor, pi, A, X, body, x, result, stripped] →
      s.allStored .exprArray [p, xs, nil, args, block, params, domains, previousDomains] →
      Ranged d →
      Ranged raw →
      Ranged shared →
      Ranged rank →
      Lt28 0 rank →
      IsBit raw →
      (s.expr pi).kind = 6 →
      (s.expr pi).x = A →
      (s.expr pi).y = body →
      Lt28 premise0Rank rank →
      j.read (.openTele t block params raw p previousDomains cursor premise0Rank) →
      (cursor ≠ pi → Lt28 premise1Rank rank) →
      (cursor ≠ pi → j.read (.red cursor pi premise1Rank)) →
      (A ≠ X → Lt28 premise2Rank rank) →
      (A ≠ X → j.read (.defEq A X 0 premise2Rank)) →
      (raw = 1 → cursor = pi) →
      IsBit shared →
      (shared = 1 → Lt28 (s.exprArray p).len (s.exprArray params).len) →
      ((1 - shared) = 1 → Le28 (s.exprArray params).len (s.exprArray p).len) →
      (shared = 1 → j.read (.get params (s.exprArray p).len x)) →
      (shared = 1 → j.read (.occurs A block 0)) →
      j.read (.annotation A stripped) →
      ((1 - shared) = 1 → stripped = X) →
      (s.exprArray domains).snoc = 1 →
      (s.exprArray domains).prev = previousDomains →
      (s.exprArray domains).entry = A →
      Le28 (s.exprArray p).fvb d →
      Le28 (s.expr t).fvb d →
      Le28 (s.expr pi).fvb d →
      (s.expr x).kind = 1 →
      (s.expr x).x = d →
      (s.expr x).y = X →
      (s.exprArray nil).snoc = 0 →
      (s.exprArray args).snoc = 1 →
      (s.exprArray args).prev = nil →
      (s.exprArray args).entry = x →
      (s.exprArray xs).snoc = 1 →
      (s.exprArray xs).prev = p →
      (s.exprArray xs).entry = x →
      j.read (.inst body args 0 result) →
      (s.expr t).lbr = 0 →
      (s.expr result).lbr = 0 →
      InductiveFamily s j [
        ⟨1, .free, .openTele t block params raw xs domains result rank⟩]

  -- rule/family.rs Rule::family_hyps
  | family_hyps_erased
      (block params fields hyps calls minDepth previousFields x recEntries pre motives shifted : Cell)
      (priorRec args nil domain cursor terminal domains previousDomains argumentDomains rank : Cell)
      (premise1Rank premise2Rank premise0Rank : Cell) :
      s.allStored .exprArray [block, params, fields, hyps, calls, previousFields, recEntries, pre, motives, args,
          nil, domains, previousDomains, argumentDomains] →
      s.allStored .expr [x, domain, cursor, terminal] →
      s.allStored .levelArray [shifted] →
      Ranged minDepth →
      Ranged priorRec →
      Ranged rank →
      Lt28 0 rank →
      (s.exprArray fields).snoc = 1 →
      (s.exprArray fields).prev = previousFields →
      (s.exprArray fields).entry = x →
      (s.expr x).kind = 1 →
      (s.exprArray domains).snoc = 1 →
      (s.exprArray domains).prev = previousDomains →
      (s.exprArray domains).entry = domain →
      IsBit priorRec →
      j.read (.occurs domain block 1) →
      j.read (.uniform domain block params shifted) →
      (s.exprArray nil).snoc = 0 →
      j.read (.localsAfter args minDepth) →
      Lt28 premise1Rank rank →
      j.read (.openTele domain block nil 0 args argumentDomains cursor premise1Rank) →
      (cursor ≠ terminal → Lt28 premise2Rank rank) →
      (cursor ≠ terminal → j.read (.red cursor terminal premise2Rank)) →
      j.read (.arrayOccurs argumentDomains block 0) →
      j.read (.occurs terminal block 0) →
      Lt28 premise0Rank rank →
      j.read (.familyHyps block recEntries params shifted pre motives minDepth previousFields previousDomains hyps
          calls priorRec premise0Rank) →
      InductiveFamily s j [
        ⟨1, .free, .familyHyps block recEntries params shifted pre motives minDepth fields domains hyps calls 1 rank⟩]

  -- rule/nested/map.rs Rule::scope_clear
  | scope_clear
      (e hidden : Cell) :
      s.allStored .expr [e] →
      s.allStored .exprArray [hidden] →
      ((s.expr e).kind = 1 → j.read (.scopeClear (s.expr e).y hidden)) →
      ((s.expr e).kind = 3 → j.read (.indMember (s.expr e).x hidden 0)) →
      ((s.expr e).kind = 4 → j.read (.scopeClear (s.expr e).x hidden)) →
      ((s.expr e).kind = 4 → j.read (.scopeClear (s.expr e).y hidden)) →
      ((s.expr e).kind = 5 → j.read (.scopeClear (s.expr e).x hidden)) →
      ((s.expr e).kind = 5 → j.read (.scopeClear (s.expr e).y hidden)) →
      ((s.expr e).kind = 6 → j.read (.scopeClear (s.expr e).x hidden)) →
      ((s.expr e).kind = 6 → j.read (.scopeClear (s.expr e).y hidden)) →
      ((s.expr e).kind = 7 → j.read (.scopeClear (s.expr e).x hidden)) →
      ((s.expr e).kind = 7 → j.read (.scopeClear (s.expr e).y hidden)) →
      ((s.expr e).kind = 7 → j.read (.scopeClear (s.expr e).z hidden)) →
      ((s.expr e).kind = 8 → j.read (.indMember (s.expr e).x hidden 0)) →
      ((s.expr e).kind = 8 → j.read (.scopeClear (s.expr e).z hidden)) →
      InductiveFamily s j [
        ⟨1, .free, .scopeClear e hidden⟩]

end VLean.AdmissionRules
