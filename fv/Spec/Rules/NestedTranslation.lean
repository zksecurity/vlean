/-
Nested copy, site classification, expansion, group, visit and scan rows.
Inspected at 389aed5b5bdb9a10866cd2b34c4df5e8040c3b5c. Link by inspection only.
Rust citations are relative to crates/vlean-circuit/src. Rule::build and the dedicated
AIRs in lib.rs supply the validity checks. Store and Inputs are the parameters
described in AdmissionTrace. Typing judgments are independent relation parameters.
Raw IDs distinguish identical decoded terms. Rank fields retain staged and recursive
lookup provenance. Outputs list gated free and fixed-multiplicity publications.
The compiled field-type map in docs/rule-fields.json supplies Rule::build's initial
record and range checks. Its display conclusions and premise descriptions are
outside the interpretation. The four hash rules and batch imports are omitted.
NestedCopy serves group and constructor copying. NestedMiss and NestedSite serve
expression expansion. NestedExpand serves child expansion and constructor visits.
NestedTypeGroup serves new template expansion and group steps. NestedCtorCopies
feeds its fold and its seal. NestedCtorList serves auxiliary scan steps.
NestedVisit feeds the scan. NestedScan feeds subsequent scan steps, scan finish,
recursor restoration and specification folding. NestedCompiled serves both
nested-map-seal and nested-spec-root.
Rust field names j, from and prefix are written ctorIndex, src and pre where present.
BlockType, TemplateAbsent, NestedNameChild, NestedSelectedSpec,
NestedSelectedBlock, ExprHash and IndData are trace membership only. Hashed
expressions contain no free-variable node because the recursive hash AIRs
have no FVAR case. Scope and positivity proofs must use these providers.
Store.Valid in AdmissionStore is an explicit hypothesis for later theorems.
-/
import Spec.Rules.AdmissionTrace

set_option autoImplicit false

namespace VLean.AdmissionRules

inductive NestedTranslation (s : Store) (j : Inputs s) : List Publication → Prop where
  -- rule/nested.rs Rule::nested_copy ("copy-type")
  | nested_copy_type
      (c u np count i t us args params shifted tail instanceId out reversed rank premise0Rank : Cell)
      (root : Digest) :
      s.allStored .slot [c] →
      s.allStored .expr [t, shifted, tail, instanceId, out] →
      s.allStored .levelArray [us] →
      s.allStored .exprArray [args, params, reversed] →
      Ranged u →
      Ranged np →
      Ranged count →
      Ranged i →
      Ranged rank →
      Lt28 0 rank →
      j.read (.blockType root u np count i c) →
      j.read (.slotPrivate c 0) →
      j.read (.slotPrivate c 0) →
      Lt28 premise0Rank rank →
      j.read (.constType c u t premise0Rank) →
      (s.levelArray us).len = u →
      (s.exprArray args).len = np →
      j.read (.lInstS t us shifted) →
      j.read (.piTail shifted np tail) →
      j.read (.arrayReverse args reversed) →
      j.read (.inst tail reversed 0 instanceId) →
      j.read (.localsAfter params 0) →
      j.read (.closePi instanceId params out) →
      j.read (.exprPrivate out 0) →
      NestedTranslation s j [
        ⟨1, .free, .nestedCopy c c us args params out rank⟩]

  -- rule/nested.rs Rule::nested_copy ("copy-ctor")
  | nested_copy_ctor
      (c k ctorIndex u np count i t us args params shifted tail instanceId out reversed rank : Cell)
      (ctorCount premise0Rank : Cell)
      (root selectedSpec : Digest) :
      s.allStored .slot [c, k] →
      s.allStored .expr [t, shifted, tail, instanceId, out] →
      s.allStored .levelArray [us] →
      s.allStored .exprArray [args, params, reversed] →
      Ranged ctorIndex →
      Ranged u →
      Ranged np →
      Ranged count →
      Ranged i →
      Ranged rank →
      Lt28 0 rank →
      j.read (.blockType root u np count i c) →
      j.read (.ctorOf k c ctorIndex) →
      j.read (.nestedNameChild (s.slot c).name (s.slot k).name) →
      Ranged ctorCount →
      Lt28 ctorIndex ctorCount →
      j.read (.nestedSelectedSpec (s.slot c).name ctorCount ctorIndex ctorCount (s.slot k).name selectedSpec) →
      Lt28 i count →
      j.read (.nestedSelectedBlock u np count i count selectedSpec root) →
      j.read (.slotPrivate c 0) →
      j.read (.slotPrivate k 0) →
      Lt28 premise0Rank rank →
      j.read (.constType k u t premise0Rank) →
      (s.levelArray us).len = u →
      (s.exprArray args).len = np →
      j.read (.lInstS t us shifted) →
      j.read (.piTail shifted np tail) →
      j.read (.arrayReverse args reversed) →
      j.read (.inst tail reversed 0 instanceId) →
      j.read (.localsAfter params 0) →
      j.read (.closePi instanceId params out) →
      j.read (.exprPrivate out 0) →
      NestedTranslation s j [
        ⟨1, .free, .nestedCopy c k us args params out rank⟩]

  -- rule/nested.rs Rule::nested_miss ("miss-head")
  | nested_miss_head
      (e head block args rank : Cell) :
      s.allStored .expr [e, head] →
      s.allStored .exprArray [block, args] →
      Ranged rank →
      Lt28 0 rank →
      (s.expr e).kind = 4 →
      j.read (.spine e head args) →
      (bit ((s.expr head).kind = 3)) = 0 →
      NestedTranslation s j [
        ⟨1, .free, .nestedMiss e block rank⟩]

  -- rule/nested.rs Rule::nested_miss ("miss-constant")
  | nested_miss_constant
      (e head block args c rank : Cell) :
      s.allStored .expr [e, head] →
      s.allStored .exprArray [block, args] →
      s.allStored .slot [c] →
      Ranged rank →
      Lt28 0 rank →
      (s.expr e).kind = 4 →
      j.read (.spine e head args) →
      (s.expr head).kind = 3 →
      (s.expr head).x = c →
      ((s.slot c).kind = 4 → j.read (.indMember c block 1)) →
      NestedTranslation s j [
        ⟨1, .free, .nestedMiss e block rank⟩]

  -- rule/nested.rs Rule::nested_site ("site-short")
  | nested_site_short
      (e head block all c np ni nctors isRec rank premise0Rank : Cell) :
      s.allStored .expr [e, head] →
      s.allStored .exprArray [block, all] →
      s.allStored .slot [c] →
      Ranged np →
      Ranged ni →
      Ranged nctors →
      Ranged isRec →
      Ranged rank →
      Lt28 0 rank →
      (s.expr e).kind = 4 →
      (s.expr head).kind = 3 →
      (s.expr head).x = c →
      j.read (.spine e head all) →
      j.read (.indMember c block 0) →
      j.read (.slotPrivate c 0) →
      Lt28 premise0Rank rank →
      j.read (.indData c np ni nctors isRec premise0Rank) →
      Lt28 (s.exprArray all).len np →
      NestedTranslation s j [
        ⟨1, .free, .nestedMiss e block rank⟩]

  -- rule/nested.rs Rule::nested_site ("site-clear")
  | nested_site_clear
      (e head block all c np ni nctors isRec params indices rank premise0Rank : Cell) :
      s.allStored .expr [e, head] →
      s.allStored .exprArray [block, all, params, indices] →
      s.allStored .slot [c] →
      Ranged np →
      Ranged ni →
      Ranged nctors →
      Ranged isRec →
      Ranged rank →
      Lt28 0 rank →
      (s.expr e).kind = 4 →
      (s.expr head).kind = 3 →
      (s.expr head).x = c →
      j.read (.spine e head all) →
      j.read (.indMember c block 0) →
      j.read (.slotPrivate c 0) →
      Lt28 premise0Rank rank →
      j.read (.indData c np ni nctors isRec premise0Rank) →
      (s.exprArray params).len = np →
      j.read (.concat params indices all) →
      j.read (.arrayOccurs params block 0) →
      NestedTranslation s j [
        ⟨1, .free, .nestedMiss e block rank⟩]

  -- rule/nested.rs Rule::nested_site ("site-replace")
  | nested_site_replace
      (e head block all c np ni nctors isRec params indices rank premise0Rank : Cell) :
      s.allStored .expr [e, head] →
      s.allStored .exprArray [block, all, params, indices] →
      s.allStored .slot [c] →
      Ranged np →
      Ranged ni →
      Ranged nctors →
      Ranged isRec →
      Ranged rank →
      Lt28 0 rank →
      (s.expr e).kind = 4 →
      (s.expr head).kind = 3 →
      (s.expr head).x = c →
      j.read (.spine e head all) →
      j.read (.indMember c block 0) →
      j.read (.slotPrivate c 0) →
      Lt28 premise0Rank rank →
      j.read (.indData c np ni nctors isRec premise0Rank) →
      (s.exprArray params).len = np →
      j.read (.concat params indices all) →
      j.read (.arrayOccurs params block 1) →
      (s.exprArray params).lbr = 0 →
      NestedTranslation s j [
        ⟨1, .free, .nestedSite e block c (s.expr head).y params indices rank⟩]

  -- rule/nested/expand.rs Rule::nested_expand ("expand-leaf")
  | nested_expand_leaf
      (e out block shadows templates params levels before after rank : Cell) :
      s.allStored .expr [e, out] →
      s.allStored .exprArray [block, shadows, templates, params] →
      s.allStored .levelArray [levels] →
      Ranged before →
      Ranged after →
      Ranged rank →
      Lt28 0 rank →
      Le28 before after →
      Le28 after (s.exprArray templates).len →
      before = after →
      e = out →
      (((((0 + (bit ((s.expr e).kind = 0))) + (bit ((s.expr e).kind = 1))) + (bit ((s.expr e).kind = 2))) + (bit
          ((s.expr e).kind = 9))) + (bit ((s.expr e).kind = 10))) = 1 →
      NestedTranslation s j [
        ⟨1, .free, .nestedExpand block shadows templates params levels e out before after rank⟩]

  -- rule/nested/expand.rs Rule::nested_expand ("expand-const")
  | nested_expand_const
      (e out block shadows templates params levels before after c rank : Cell) :
      s.allStored .expr [e, out] →
      s.allStored .exprArray [block, shadows, templates, params] →
      s.allStored .levelArray [levels] →
      s.allStored .slot [c] →
      Ranged before →
      Ranged after →
      Ranged rank →
      Lt28 0 rank →
      Le28 before after →
      Le28 after (s.exprArray templates).len →
      (s.expr e).kind = 3 →
      (s.expr e).x = c →
      before = after →
      j.read (.indMember c block 0) →
      e = out →
      NestedTranslation s j [
        ⟨1, .free, .nestedExpand block shadows templates params levels e out before after rank⟩]

  -- rule/nested/expand.rs Rule::nested_expand ("expand-shadow")
  | nested_expand_shadow
      (e out block shadows templates params levels before after c target i entry replacement : Cell)
      (rank : Cell) :
      s.allStored .expr [e, out, entry, replacement] →
      s.allStored .exprArray [block, shadows, templates, params] →
      s.allStored .levelArray [levels] →
      s.allStored .slot [c, target] →
      Ranged before →
      Ranged after →
      Ranged i →
      Ranged rank →
      Lt28 0 rank →
      Le28 before after →
      Le28 after (s.exprArray templates).len →
      (s.expr e).kind = 3 →
      (s.expr e).x = c →
      before = after →
      j.read (.indMember c block 1) →
      j.read (.get block i entry) →
      j.read (.get shadows i replacement) →
      (s.expr entry).kind = 3 →
      (s.expr entry).x = c →
      (s.expr replacement).kind = 3 →
      (s.expr replacement).x = target →
      (s.expr out).kind = 3 →
      (s.expr out).x = target →
      (s.expr out).y = (s.expr e).y →
      NestedTranslation s j [
        ⟨1, .free, .nestedExpand block shadows templates params levels e out before after rank⟩]

  -- rule/nested/expand.rs Rule::nested_expand ("expand-app")
  | nested_expand_app
      (e out block shadows templates params levels before after x xNew y yNew middle rank : Cell)
      (premise0Rank premise1Rank premise2Rank : Cell) :
      s.allStored .expr [e, out, x, xNew, y, yNew] →
      s.allStored .exprArray [block, shadows, templates, params] →
      s.allStored .levelArray [levels] →
      Ranged before →
      Ranged after →
      Ranged middle →
      Ranged rank →
      Lt28 0 rank →
      Le28 before after →
      Le28 after (s.exprArray templates).len →
      Lt28 premise0Rank rank →
      j.read (.nestedMiss e block premise0Rank) →
      Lt28 premise1Rank rank →
      j.read (.nestedExpand block shadows templates params levels x xNew before middle premise1Rank) →
      Lt28 premise2Rank rank →
      j.read (.nestedExpand block shadows templates params levels y yNew middle after premise2Rank) →
      (s.expr e).kind = 4 →
      (s.expr e).x = x →
      (s.expr e).y = y →
      (s.expr out).kind = 4 →
      (s.expr out).x = xNew →
      (s.expr out).y = yNew →
      NestedTranslation s j [
        ⟨1, .free, .nestedExpand block shadows templates params levels e out before after rank⟩]

  -- rule/nested/expand.rs Rule::nested_expand ("expand-lam")
  | nested_expand_lam
      (e out block shadows templates params levels before after x xNew y yNew middle rank : Cell)
      (premise0Rank premise1Rank : Cell) :
      s.allStored .expr [e, out, x, xNew, y, yNew] →
      s.allStored .exprArray [block, shadows, templates, params] →
      s.allStored .levelArray [levels] →
      Ranged before →
      Ranged after →
      Ranged middle →
      Ranged rank →
      Lt28 0 rank →
      Le28 before after →
      Le28 after (s.exprArray templates).len →
      Lt28 premise0Rank rank →
      j.read (.nestedExpand block shadows templates params levels x xNew before middle premise0Rank) →
      Lt28 premise1Rank rank →
      j.read (.nestedExpand block shadows templates params levels y yNew middle after premise1Rank) →
      (s.expr e).kind = 5 →
      (s.expr e).x = x →
      (s.expr e).y = y →
      (s.expr out).kind = 5 →
      (s.expr out).x = xNew →
      (s.expr out).y = yNew →
      NestedTranslation s j [
        ⟨1, .free, .nestedExpand block shadows templates params levels e out before after rank⟩]

  -- rule/nested/expand.rs Rule::nested_expand ("expand-pi")
  | nested_expand_pi
      (e out block shadows templates params levels before after x xNew y yNew middle rank : Cell)
      (premise0Rank premise1Rank : Cell) :
      s.allStored .expr [e, out, x, xNew, y, yNew] →
      s.allStored .exprArray [block, shadows, templates, params] →
      s.allStored .levelArray [levels] →
      Ranged before →
      Ranged after →
      Ranged middle →
      Ranged rank →
      Lt28 0 rank →
      Le28 before after →
      Le28 after (s.exprArray templates).len →
      Lt28 premise0Rank rank →
      j.read (.nestedExpand block shadows templates params levels x xNew before middle premise0Rank) →
      Lt28 premise1Rank rank →
      j.read (.nestedExpand block shadows templates params levels y yNew middle after premise1Rank) →
      (s.expr e).kind = 6 →
      (s.expr e).x = x →
      (s.expr e).y = y →
      (s.expr out).kind = 6 →
      (s.expr out).x = xNew →
      (s.expr out).y = yNew →
      NestedTranslation s j [
        ⟨1, .free, .nestedExpand block shadows templates params levels e out before after rank⟩]

  -- rule/nested/expand.rs Rule::nested_expand ("expand-let")
  | nested_expand_let
      (e out block shadows templates params levels before after x xNew y yNew z zNew middle : Cell)
      (next rank premise0Rank premise1Rank premise2Rank : Cell) :
      s.allStored .expr [e, out, x, xNew, y, yNew, z, zNew] →
      s.allStored .exprArray [block, shadows, templates, params] →
      s.allStored .levelArray [levels] →
      Ranged before →
      Ranged after →
      Ranged middle →
      Ranged next →
      Ranged rank →
      Lt28 0 rank →
      Le28 before after →
      Le28 after (s.exprArray templates).len →
      Lt28 premise0Rank rank →
      j.read (.nestedExpand block shadows templates params levels x xNew before middle premise0Rank) →
      Lt28 premise1Rank rank →
      j.read (.nestedExpand block shadows templates params levels y yNew middle next premise1Rank) →
      Lt28 premise2Rank rank →
      j.read (.nestedExpand block shadows templates params levels z zNew next after premise2Rank) →
      (s.expr e).kind = 7 →
      (s.expr e).x = x →
      (s.expr e).y = y →
      (s.expr e).z = z →
      (s.expr out).kind = 7 →
      (s.expr out).x = xNew →
      (s.expr out).y = yNew →
      (s.expr out).z = zNew →
      NestedTranslation s j [
        ⟨1, .free, .nestedExpand block shadows templates params levels e out before after rank⟩]

  -- rule/nested/expand.rs Rule::nested_expand ("expand-proj")
  | nested_expand_proj
      (e out block shadows templates params levels before after x xNew owner i rank : Cell)
      (premise0Rank : Cell) :
      s.allStored .expr [e, out, x, xNew] →
      s.allStored .exprArray [block, shadows, templates, params] →
      s.allStored .levelArray [levels] →
      s.allStored .slot [owner] →
      Ranged before →
      Ranged after →
      Ranged i →
      Ranged rank →
      Lt28 0 rank →
      Le28 before after →
      Le28 after (s.exprArray templates).len →
      Lt28 premise0Rank rank →
      j.read (.nestedExpand block shadows templates params levels x xNew before after premise0Rank) →
      (s.expr e).kind = 8 →
      (s.expr e).x = owner →
      (s.expr e).y = i →
      (s.expr e).z = x →
      (s.expr out).kind = 8 →
      (s.expr out).x = owner →
      (s.expr out).y = i →
      (s.expr out).z = xNew →
      NestedTranslation s j [
        ⟨1, .free, .nestedExpand block shadows templates params levels e out before after rank⟩]

  -- rule/nested/expand.rs Rule::nested_expand ("expand-reuse")
  | nested_expand_reuse
      (e out block shadows templates params levels before after i matched recipe head app : Cell)
      (abstracted entry targetHead applied c target us args indices probe rank premise0Rank : Cell)
      (D : Digest) :
      s.allStored .expr [e, out, matched, recipe, head, app, abstracted, entry, targetHead, applied, probe] →
      s.allStored .exprArray [block, shadows, templates, params, args, indices] →
      s.allStored .levelArray [levels, us] →
      s.allStored .slot [c, target] →
      Ranged before →
      Ranged after →
      Ranged i →
      Ranged rank →
      Lt28 0 rank →
      Le28 before after →
      Le28 after (s.exprArray templates).len →
      Lt28 premise0Rank rank →
      j.read (.nestedSite e block c us args indices premise0Rank) →
      before = after →
      Lt28 i before →
      (s.expr head).kind = 3 →
      (s.expr head).x = c →
      (s.expr head).y = us →
      j.read (.apps head args app) →
      j.read (.closeLam app params probe) →
      j.read (.lamTail probe (s.exprArray params).len abstracted) →
      j.read (.get templates i recipe) →
      j.read (.lamTail recipe (s.exprArray params).len matched) →
      abstracted = matched →
      j.read (.exprHash abstracted D) →
      j.read (.exprHash matched D) →
      j.read (.get shadows ((s.exprArray block).len + i) entry) →
      (s.expr entry).kind = 3 →
      (s.expr entry).x = target →
      (s.expr targetHead).kind = 3 →
      (s.expr targetHead).x = target →
      (s.expr targetHead).y = levels →
      j.read (.apps targetHead params applied) →
      j.read (.apps applied indices out) →
      NestedTranslation s j [
        ⟨1, .free, .nestedExpand block shadows templates params levels e out before after rank⟩]

  -- rule/nested/group.rs Rule::nested_type_group ("group-nil")
  | nested_group_nil
      (block shadows templates params args us start u np count rank : Cell)
      (root : Digest) :
      s.allStored .exprArray [block, shadows, templates, params, args] →
      s.allStored .levelArray [us] →
      Ranged start →
      Ranged u →
      Ranged np →
      Ranged count →
      Ranged rank →
      Lt28 0 rank →
      NestedTranslation s j [
        ⟨1, .free, .nestedTypeGroup block shadows templates params args us start u np count root 0 rank⟩]

  -- rule/nested/group.rs Rule::nested_type_group ("group-step")
  | nested_group_step
      (block shadows templates params args us start u np count i source target out entry head : Cell)
      (app recipe rank premise0Rank premise1Rank : Cell)
      (root : Digest) :
      s.allStored .exprArray [block, shadows, templates, params, args] →
      s.allStored .levelArray [us] →
      s.allStored .slot [source, target] →
      s.allStored .expr [out, entry, head, app, recipe] →
      Ranged start →
      Ranged u →
      Ranged np →
      Ranged count →
      Ranged i →
      Ranged rank →
      Lt28 0 rank →
      Lt28 premise0Rank rank →
      j.read (.nestedTypeGroup block shadows templates params args us start u np count root i premise0Rank) →
      j.read (.blockType root u np count i source) →
      Lt28 premise1Rank rank →
      j.read (.nestedCopy source source us args params out premise1Rank) →
      j.read (.get shadows ((s.exprArray block).len + (start + i)) entry) →
      (s.expr entry).kind = 3 →
      (s.expr entry).x = target →
      (s.slot target).kind = 4 →
      (s.slot target).ty = out →
      j.read (.get templates (start + i) recipe) →
      (s.expr head).kind = 3 →
      (s.expr head).x = source →
      (s.expr head).y = us →
      j.read (.apps head args app) →
      j.read (.closeLam app params recipe) →
      NestedTranslation s j [
        ⟨1, .free, .nestedTypeGroup block shadows templates params args us start u np count root (i + 1) rank⟩]

  -- rule/nested/expand.rs Rule::nested_expand ("expand-new")
  | nested_expand_new
      (e out block shadows templates params levels before after i position count u np matched : Cell)
      (recipe head app abstracted entry targetHead applied c target us args indices probe rank : Cell)
      (premise0Rank premise1Rank : Cell)
      (root D : Digest) :
      s.allStored .expr [e, out, matched, recipe, head, app, abstracted, entry, targetHead, applied, probe] →
      s.allStored .exprArray [block, shadows, templates, params, args, indices] →
      s.allStored .levelArray [levels, us] →
      s.allStored .slot [c, target] →
      Ranged before →
      Ranged after →
      Ranged i →
      Ranged position →
      Ranged count →
      Ranged u →
      Ranged np →
      Ranged rank →
      Lt28 0 rank →
      Le28 before after →
      Le28 after (s.exprArray templates).len →
      Lt28 premise0Rank rank →
      j.read (.nestedSite e block c us args indices premise0Rank) →
      j.read (.blockType root u np count position c) →
      i = (before + position) →
      after = (before + count) →
      j.read (.templateAbsent templates (s.exprArray params).len before D) →
      Lt28 premise1Rank rank →
      j.read (.nestedTypeGroup block shadows templates params args us before u np count root count premise1Rank) →
      (s.expr head).kind = 3 →
      (s.expr head).x = c →
      (s.expr head).y = us →
      j.read (.apps head args app) →
      j.read (.closeLam app params probe) →
      j.read (.lamTail probe (s.exprArray params).len abstracted) →
      j.read (.get templates i recipe) →
      j.read (.lamTail recipe (s.exprArray params).len matched) →
      abstracted = matched →
      j.read (.exprHash abstracted D) →
      j.read (.exprHash matched D) →
      j.read (.get shadows ((s.exprArray block).len + i) entry) →
      (s.expr entry).kind = 3 →
      (s.expr entry).x = target →
      (s.expr targetHead).kind = 3 →
      (s.expr targetHead).x = target →
      (s.expr targetHead).y = levels →
      j.read (.apps targetHead params applied) →
      j.read (.apps applied indices out) →
      NestedTranslation s j [
        ⟨1, .free, .nestedExpand block shadows templates params levels e out before after rank⟩]

  -- rule/nested/group.rs Rule::nested_ctor_list ("ctors-nil")
  | nested_ctors_nil
      (c us args params raw ctors rank : Cell) :
      s.allStored .slot [c] →
      s.allStored .levelArray [us] →
      s.allStored .exprArray [args, params, raw, ctors] →
      Ranged rank →
      Lt28 0 rank →
      NestedTranslation s j [
        ⟨1, .free, .nestedCtorCopies c us args params raw ctors 0 rank⟩]

  -- rule/nested/group.rs Rule::nested_ctor_list ("ctors-step")
  | nested_ctors_step
      (c us args params raw ctors k entry ty ctorIndex rank premise0Rank premise1Rank : Cell) :
      s.allStored .slot [c, k] →
      s.allStored .levelArray [us] →
      s.allStored .exprArray [args, params, raw, ctors] →
      s.allStored .expr [entry, ty] →
      Ranged ctorIndex →
      Ranged rank →
      Lt28 0 rank →
      Lt28 premise0Rank rank →
      j.read (.nestedCtorCopies c us args params raw ctors ctorIndex premise0Rank) →
      Lt28 premise1Rank rank →
      j.read (.nestedCopy c k us args params ty premise1Rank) →
      j.read (.ctorOf k c ctorIndex) →
      j.read (.get raw ctorIndex ty) →
      j.read (.get ctors ctorIndex entry) →
      (s.expr entry).kind = 3 →
      (s.expr entry).x = k →
      NestedTranslation s j [
        ⟨1, .free, .nestedCtorCopies c us args params raw ctors (ctorIndex + 1) rank⟩]

  -- rule/nested/group.rs Rule::nested_ctor_list ("ctors-seal")
  | nested_ctors_seal
      (c us args params raw ctors recipe head app np ni nctors isRec rank premise0Rank : Cell)
      (premise1Rank : Cell) :
      s.allStored .slot [c] →
      s.allStored .levelArray [us] →
      s.allStored .exprArray [args, params, raw, ctors] →
      s.allStored .expr [recipe, head, app] →
      Ranged np →
      Ranged ni →
      Ranged nctors →
      Ranged isRec →
      Ranged rank →
      Lt28 0 rank →
      Lt28 premise0Rank rank →
      j.read (.indData c np ni nctors isRec premise0Rank) →
      Lt28 premise1Rank rank →
      j.read (.nestedCtorCopies c us args params raw ctors nctors premise1Rank) →
      (s.exprArray raw).len = nctors →
      (s.exprArray ctors).len = nctors →
      (s.levelArray us).len = (s.slot c).u →
      (s.exprArray args).len = np →
      (s.expr head).kind = 3 →
      (s.expr head).x = c →
      (s.expr head).y = us →
      j.read (.apps head args app) →
      j.read (.closeLam app params recipe) →
      NestedTranslation s j [
        ⟨1, .free, .nestedCtorList recipe raw ctors rank⟩]

  -- rule/nested/scan.rs Rule::nested_visit ("visit-nil")
  | nested_visit_nil
      (block shadows templates publicCtors levels np parent raw start offset original : Cell)
      (shadowCtors sourceCtors ctorRecipes shadowOffset localSources recipe rank : Cell)
      (blockContext : NestedBlockContext) :
      blockContext = {
        block := block, shadows := shadows, templates := templates, publicCtors := publicCtors,
        levels := levels, np := np, shadowCtors := shadowCtors, sourceCtors := sourceCtors,
        ctorRecipes := ctorRecipes
      } →
      s.allStored .exprArray [block, shadows, templates, publicCtors, raw, shadowCtors, sourceCtors, ctorRecipes,
          localSources] →
      s.allStored .levelArray [levels] →
      s.allStored .slot [parent] →
      s.allStored .expr [recipe] →
      Ranged np →
      Ranged start →
      Ranged offset →
      Ranged original →
      Ranged shadowOffset →
      Ranged rank →
      Lt28 0 rank →
      IsBit original →
      NestedTranslation s j [
        ⟨1, .free, .nestedVisit blockContext
            parent raw start offset original shadowOffset (localSources * (1 - original)) (recipe * (1 - original))
            0 start rank⟩]

  -- rule/nested/scan.rs Rule::nested_visit ("visit-step")
  | nested_visit_step
      (block shadows templates publicCtors levels np parent raw start offset original k : Cell)
      (originalCtor params ty newTy body out entry ctorIndex before after u shadowCtors : Cell)
      (sourceCtors ctorRecipes shadowOffset localSources recipe privateEntry sourceEntry rank : Cell)
      (premise0Rank premise1Rank premise2Rank : Cell)
      (blockContext : NestedBlockContext) :
      blockContext = {
        block := block, shadows := shadows, templates := templates, publicCtors := publicCtors,
        levels := levels, np := np, shadowCtors := shadowCtors, sourceCtors := sourceCtors,
        ctorRecipes := ctorRecipes
      } →
      s.allStored .exprArray [block, shadows, templates, publicCtors, raw, params, shadowCtors, sourceCtors,
          ctorRecipes, localSources] →
      s.allStored .levelArray [levels] →
      s.allStored .slot [parent, k, originalCtor] →
      s.allStored .expr [ty, newTy, body, out, entry, recipe, privateEntry, sourceEntry] →
      Ranged np →
      Ranged start →
      Ranged offset →
      Ranged original →
      Ranged ctorIndex →
      Ranged before →
      Ranged after →
      Ranged u →
      Ranged shadowOffset →
      Ranged rank →
      Lt28 0 rank →
      IsBit original →
      Lt28 premise0Rank rank →
      j.read (.nestedVisit blockContext parent
          raw start offset original shadowOffset (localSources * (1 - original)) (recipe * (1 - original)) ctorIndex
          before premise0Rank) →
      Lt28 premise1Rank rank →
      j.read (.nestedExpand block shadows templates params levels body out before after premise1Rank) →
      Lt28 premise2Rank rank →
      j.read (.constType k u newTy premise2Rank) →
      j.read (.ctorOf k parent ctorIndex) →
      j.read (.get shadowCtors (shadowOffset + ctorIndex) privateEntry) →
      (s.expr privateEntry).kind = 3 →
      (s.expr privateEntry).x = k →
      j.read (.get raw ctorIndex ty) →
      j.read (.exprPrivate ty 0) →
      j.read (.exprPrivate body 0) →
      (s.exprArray params).len = np →
      (s.levelArray levels).len = u →
      j.read (.levelParams levels 0) →
      j.read (.localsAfter params 0) →
      j.read (.closePi body params ty) →
      j.read (.closePi out params newTy) →
      (original = 1 → j.read (.get publicCtors (offset + ctorIndex) entry)) →
      (original = 1 → s.stored .expr entry) →
      (original = 1 → (s.expr entry).kind = 3) →
      (original = 1 → (s.expr entry).x = originalCtor) →
      (original = 1 → j.read (.slotPrivate originalCtor 0)) →
      (original = 1 → s.stored .slot originalCtor) →
      (original = 1 → Lt28 0 (s.slot originalCtor).rank) →
      (original = 1 → (s.slot originalCtor).kind = 5) →
      (original = 1 → (s.slot originalCtor).u = u) →
      (original = 1 → (s.slot originalCtor).ty = ty) →
      (original = 1 → j.read (.uniform body block params levels)) →
      (original = 0 → j.read (.get localSources ctorIndex sourceEntry)) →
      (original = 0 → Le28 offset shadowOffset) →
      (original = 0 → j.read (.get sourceCtors ((shadowOffset - offset) + ctorIndex) sourceEntry)) →
      (original = 0 → j.read (.get ctorRecipes ((shadowOffset - offset) + ctorIndex) recipe)) →
      NestedTranslation s j [
        ⟨1, .free, .nestedVisit blockContext
            parent raw start offset original shadowOffset (localSources * (1 - original)) (recipe * (1 - original))
            (ctorIndex + 1) after rank⟩]

  -- rule/nested/scan.rs Rule::nested_scan ("scan-nil")
  | nested_scan_nil
      (block shadows templates publicCtors levels np shadowCtors sourceCtors ctorRecipes rank : Cell)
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
      NestedTranslation s j [
        ⟨1, .free, .nestedScan blockContext 0 0
            0 0 rank⟩]

  -- rule/nested/scan.rs Rule::nested_scan ("scan-original")
  | nested_scan_original
      (block shadows templates publicCtors levels np parent raw entry i before after offset ni : Cell)
      (count isRec c originalEntry shadowCtors sourceCtors ctorRecipes shadowOffset rank : Cell)
      (premise0Rank premise1Rank premise2Rank : Cell)
      (blockContext : NestedBlockContext) :
      blockContext = {
        block := block, shadows := shadows, templates := templates, publicCtors := publicCtors,
        levels := levels, np := np, shadowCtors := shadowCtors, sourceCtors := sourceCtors,
        ctorRecipes := ctorRecipes
      } →
      s.allStored .exprArray [block, shadows, templates, publicCtors, raw, shadowCtors, sourceCtors, ctorRecipes] →
      s.allStored .levelArray [levels] →
      s.allStored .slot [parent, c] →
      s.allStored .expr [entry, originalEntry] →
      Ranged np →
      Ranged i →
      Ranged before →
      Ranged after →
      Ranged offset →
      Ranged ni →
      Ranged count →
      Ranged isRec →
      Ranged shadowOffset →
      Ranged rank →
      Lt28 0 rank →
      Lt28 premise0Rank rank →
      j.read (.nestedScan blockContext i before
          offset shadowOffset premise0Rank) →
      j.read (.get shadows i entry) →
      (s.expr entry).kind = 3 →
      (s.expr entry).x = parent →
      Lt28 premise1Rank rank →
      j.read (.indData parent np ni count isRec premise1Rank) →
      (s.exprArray raw).len = count →
      Lt28 premise2Rank rank →
      j.read (.nestedVisit blockContext parent
          raw before offset 1 shadowOffset 0 0 count after premise2Rank) →
      j.read (.get block i originalEntry) →
      (s.expr originalEntry).kind = 3 →
      (s.expr originalEntry).x = c →
      j.read (.slotPrivate c 0) →
      Lt28 0 (s.slot c).rank →
      Lt28 0 (s.slot parent).rank →
      (s.slot c).kind = 4 →
      (s.slot c).ty = (s.slot parent).ty →
      (s.slot c).u = (s.slot parent).u →
      NestedTranslation s j [
        ⟨1, .free, .nestedScan blockContext (i
            + 1) after (offset + count) (shadowOffset + count) rank⟩]

  -- rule/nested/scan.rs Rule::nested_scan ("scan-aux")
  | nested_scan_aux
      (block shadows templates publicCtors levels np parent raw entry i before after offset ni : Cell)
      (count isRec recipe ctorSources shadowCtors sourceCtors ctorRecipes shadowOffset rank : Cell)
      (premise0Rank premise1Rank premise2Rank premise3Rank : Cell)
      (blockContext : NestedBlockContext) :
      blockContext = {
        block := block, shadows := shadows, templates := templates, publicCtors := publicCtors,
        levels := levels, np := np, shadowCtors := shadowCtors, sourceCtors := sourceCtors,
        ctorRecipes := ctorRecipes
      } →
      s.allStored .exprArray [block, shadows, templates, publicCtors, raw, ctorSources, shadowCtors, sourceCtors,
          ctorRecipes] →
      s.allStored .levelArray [levels] →
      s.allStored .slot [parent] →
      s.allStored .expr [entry, recipe] →
      Ranged np →
      Ranged i →
      Ranged before →
      Ranged after →
      Ranged offset →
      Ranged ni →
      Ranged count →
      Ranged isRec →
      Ranged shadowOffset →
      Ranged rank →
      Lt28 0 rank →
      Lt28 premise0Rank rank →
      j.read (.nestedScan blockContext i before
          offset shadowOffset premise0Rank) →
      j.read (.get shadows i entry) →
      (s.expr entry).kind = 3 →
      (s.expr entry).x = parent →
      Lt28 premise1Rank rank →
      j.read (.indData parent np ni count isRec premise1Rank) →
      (s.exprArray raw).len = count →
      Lt28 premise2Rank rank →
      j.read (.nestedVisit blockContext parent
          raw before offset 0 shadowOffset ctorSources recipe count after premise2Rank) →
      Le28 (s.exprArray block).len i →
      Lt28 (i - (s.exprArray block).len) before →
      j.read (.get templates (i - (s.exprArray block).len) recipe) →
      Lt28 premise3Rank rank →
      j.read (.nestedCtorList recipe raw ctorSources premise3Rank) →
      NestedTranslation s j [
        ⟨1, .free, .nestedScan blockContext (i
            + 1) after offset (shadowOffset + count) rank⟩]

  -- rule/nested/scan.rs Rule::nested_scan ("scan-finish")
  | nested_scan_finish
      (block shadows templates publicCtors levels np shadowCtors sourceCtors ctorRecipes rank : Cell)
      (premise0Rank : Cell)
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
      (s.exprArray shadowCtors).len = ((s.exprArray publicCtors).len + (s.exprArray sourceCtors).len) →
      (s.exprArray shadowCtors).len = ((s.exprArray publicCtors).len + (s.exprArray ctorRecipes).len) →
      Lt28 0 (s.exprArray block).len →
      Lt28 0 (s.exprArray templates).len →
      (s.exprArray shadows).len = ((s.exprArray block).len + (s.exprArray templates).len) →
      Lt28 premise0Rank rank →
      j.read (.nestedScan blockContext
          (s.exprArray shadows).len (s.exprArray templates).len (s.exprArray publicCtors).len (s.exprArray
          shadowCtors).len premise0Rank) →
      NestedTranslation s j [
        ⟨1, .free, .nestedCompiled blockContext rank⟩]

end VLean.AdmissionRules
