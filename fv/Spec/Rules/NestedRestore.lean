/-
Nested restoration, map sealing, template checks and recursor restoration.
Inspected at 389aed5b5bdb9a10866cd2b34c4df5e8040c3b5c. Link by inspection only.
Rust citations are relative to crates/vlean-circuit/src. Rule::build and the dedicated
AIRs in lib.rs supply the validity checks. Store and Inputs are the parameters
described in AdmissionTrace. Typing judgments are independent relation parameters.
Raw IDs distinguish identical decoded terms. Rank fields retain staged and recursive
lookup provenance. Outputs list gated free and fixed-multiplicity publications.
The compiled field-type map in docs/rule-fields.json supplies Rule::build's initial
record and range checks. Its display conclusions and premise descriptions are
outside the interpretation. The four hash rules and batch imports are omitted.
NestedRestore supplies recursive restoration and recursor body restoration.
NestedRestored is consumed by both recursor checks. NestedMaps binds the
compiled block to the private family seal and restoration arrays, and serves
adm-nested-block and both recursor checks. NestedTemplatesChecked supplies its
fold and adm-nested-block. NestedRecType feeds nested-publish-type and -aux.
NestedRecRule feeds nested-publish-ctor and -rule.
Rust field names j, from and prefix are written ctorIndex, src and pre where present.
A named private flag is the SlotPrivate record for the indicated slot. Type, value
and RHS digests are ExprHash records of the named terms. Member addresses, cores
and interface roots name the address, core and bound in publish_inductive_member.
SpecWithName and nextSpec/nextRules name successive compress results in the folds.
-/
import Spec.Rules.AdmissionTrace

set_option autoImplicit false

namespace VLean.AdmissionRules

inductive NestedRestore (s : Store) (j : Inputs s) : List Publication → Prop where
  -- rule/nested/restore.rs Rule::nested_restore ("restore-plain")
  | nested_restore_plain
      (aliases targets auxTypes templates auxCtors ctorSources ctorRecipes params shifted e out : Cell)
      (rank : Cell)
      (restore : RestoreContext) :
      restore = {
        aliases := aliases, targets := targets, auxTypes := auxTypes,
        restoreTemplates := templates, auxCtors := auxCtors, ctorSources := ctorSources,
        restoreRecipes := ctorRecipes, shifted := shifted
      } →
      s.allStored .exprArray [aliases, targets, auxTypes, templates, auxCtors, ctorSources, ctorRecipes, params] →
      s.allStored .levelArray [shifted] →
      s.allStored .expr [e, out] →
      Ranged rank →
      Lt28 0 rank →
      j.read (.occurs e aliases 0) →
      j.read (.occurs e auxTypes 0) →
      j.read (.occurs e auxCtors 0) →
      e = out →
      NestedRestore s j [
        ⟨1, .free, .nestedRestore restore params
            e out rank⟩]

  -- rule/nested/restore.rs Rule::nested_restore ("restore-alias")
  | nested_restore_alias
      (aliases targets auxTypes templates auxCtors ctorSources ctorRecipes params shifted e out : Cell)
      (i src to old new rank : Cell)
      (restore : RestoreContext) :
      restore = {
        aliases := aliases, targets := targets, auxTypes := auxTypes,
        restoreTemplates := templates, auxCtors := auxCtors, ctorSources := ctorSources,
        restoreRecipes := ctorRecipes, shifted := shifted
      } →
      s.allStored .exprArray [aliases, targets, auxTypes, templates, auxCtors, ctorSources, ctorRecipes, params] →
      s.allStored .levelArray [shifted] →
      s.allStored .expr [e, out, src, to] →
      s.allStored .slot [old, new] →
      Ranged i →
      Ranged rank →
      Lt28 0 rank →
      j.read (.get aliases i src) →
      j.read (.get targets i to) →
      (s.expr src).kind = 3 →
      (s.expr src).x = old →
      (s.expr to).kind = 3 →
      (s.expr to).x = new →
      (s.expr e).kind = 3 →
      (s.expr e).x = old →
      (s.expr out).kind = 3 →
      (s.expr out).x = new →
      (s.expr out).y = (s.expr e).y →
      NestedRestore s j [
        ⟨1, .free, .nestedRestore restore params
            e out rank⟩]

  -- rule/nested/restore.rs Rule::nested_restore ("restore-type")
  | nested_restore_type
      (aliases targets auxTypes templates auxCtors ctorSources ctorRecipes params shifted e out : Cell)
      (i head entry recipe instantiated tail app aux all leading rest reversed rank : Cell)
      (restore : RestoreContext) :
      restore = {
        aliases := aliases, targets := targets, auxTypes := auxTypes,
        restoreTemplates := templates, auxCtors := auxCtors, ctorSources := ctorSources,
        restoreRecipes := ctorRecipes, shifted := shifted
      } →
      s.allStored .exprArray [aliases, targets, auxTypes, templates, auxCtors, ctorSources, ctorRecipes, params,
          all, leading, rest, reversed] →
      s.allStored .levelArray [shifted] →
      s.allStored .expr [e, out, head, entry, recipe, instantiated, tail, app] →
      s.allStored .slot [aux] →
      Ranged i →
      Ranged rank →
      Lt28 0 rank →
      j.read (.get auxTypes i entry) →
      (s.expr entry).kind = 3 →
      (s.expr entry).x = aux →
      (s.expr head).kind = 3 →
      (s.expr head).x = aux →
      j.read (.spine e head all) →
      leading = params →
      j.read (.concat leading rest all) →
      j.read (.get templates i recipe) →
      j.read (.lInst recipe shifted instantiated) →
      j.read (.lamTail instantiated (s.exprArray params).len tail) →
      j.read (.arrayReverse params reversed) →
      j.read (.inst tail reversed 0 app) →
      j.read (.apps app rest out) →
      NestedRestore s j [
        ⟨1, .free, .nestedRestore restore params
            e out rank⟩]

  -- rule/nested/restore.rs Rule::nested_restore ("restore-ctor")
  | nested_restore_ctor
      (aliases targets auxTypes templates auxCtors ctorSources ctorRecipes params shifted e out : Cell)
      (i head entry recipe instantiated tail app aux all leading rest external source container : Cell)
      (ctorHead applied args reversed rank : Cell)
      (restore : RestoreContext) :
      restore = {
        aliases := aliases, targets := targets, auxTypes := auxTypes,
        restoreTemplates := templates, auxCtors := auxCtors, ctorSources := ctorSources,
        restoreRecipes := ctorRecipes, shifted := shifted
      } →
      s.allStored .exprArray [aliases, targets, auxTypes, templates, auxCtors, ctorSources, ctorRecipes, params,
          all, leading, rest, args, reversed] →
      s.allStored .levelArray [shifted] →
      s.allStored .expr [e, out, head, entry, recipe, instantiated, tail, app, source, container, ctorHead, applied] →
      s.allStored .slot [aux, external] →
      Ranged i →
      Ranged rank →
      Lt28 0 rank →
      j.read (.get auxCtors i entry) →
      (s.expr entry).kind = 3 →
      (s.expr entry).x = aux →
      (s.expr head).kind = 3 →
      (s.expr head).x = aux →
      j.read (.spine e head all) →
      leading = params →
      j.read (.concat leading rest all) →
      j.read (.get ctorRecipes i recipe) →
      j.read (.lInst recipe shifted instantiated) →
      j.read (.lamTail instantiated (s.exprArray params).len tail) →
      j.read (.arrayReverse params reversed) →
      j.read (.inst tail reversed 0 app) →
      j.read (.get ctorSources i source) →
      (s.expr source).kind = 3 →
      (s.expr source).x = external →
      (s.expr container).kind = 3 →
      j.read (.spine app container args) →
      (s.expr ctorHead).kind = 3 →
      (s.expr ctorHead).x = external →
      (s.expr ctorHead).y = (s.expr container).y →
      j.read (.apps ctorHead args applied) →
      j.read (.apps applied rest out) →
      NestedRestore s j [
        ⟨1, .free, .nestedRestore restore params
            e out rank⟩]

  -- rule/nested/restore.rs Rule::nested_restore ("restore-app")
  | nested_restore_app
      (aliases targets auxTypes templates auxCtors ctorSources ctorRecipes params shifted e out : Cell)
      (x xNew y yNew head headSlot all rank premise0Rank premise1Rank : Cell)
      (restore : RestoreContext) :
      restore = {
        aliases := aliases, targets := targets, auxTypes := auxTypes,
        restoreTemplates := templates, auxCtors := auxCtors, ctorSources := ctorSources,
        restoreRecipes := ctorRecipes, shifted := shifted
      } →
      s.allStored .exprArray [aliases, targets, auxTypes, templates, auxCtors, ctorSources, ctorRecipes, params, all] →
      s.allStored .levelArray [shifted] →
      s.allStored .expr [e, out, x, xNew, y, yNew, head] →
      s.allStored .slot [headSlot] →
      Ranged rank →
      Lt28 0 rank →
      j.read (.spine e head all) →
      ((s.expr head).kind = 3 → (s.expr head).x = headSlot) →
      ((s.expr head).kind = 3 → j.read (.indMember headSlot auxTypes 0)) →
      ((s.expr head).kind = 3 → j.read (.indMember headSlot auxCtors 0)) →
      Lt28 premise0Rank rank →
      j.read (.nestedRestore restore params x
          xNew premise0Rank) →
      Lt28 premise1Rank rank →
      j.read (.nestedRestore restore params y
          yNew premise1Rank) →
      (s.expr e).kind = 4 →
      (s.expr e).x = x →
      (s.expr e).y = y →
      (s.expr out).kind = 4 →
      (s.expr out).x = xNew →
      (s.expr out).y = yNew →
      NestedRestore s j [
        ⟨1, .free, .nestedRestore restore params
            e out rank⟩]

  -- rule/nested/restore.rs Rule::nested_restore ("restore-lam")
  | nested_restore_lam
      (aliases targets auxTypes templates auxCtors ctorSources ctorRecipes params shifted e out : Cell)
      (x xNew y yNew rank premise0Rank premise1Rank : Cell)
      (restore : RestoreContext) :
      restore = {
        aliases := aliases, targets := targets, auxTypes := auxTypes,
        restoreTemplates := templates, auxCtors := auxCtors, ctorSources := ctorSources,
        restoreRecipes := ctorRecipes, shifted := shifted
      } →
      s.allStored .exprArray [aliases, targets, auxTypes, templates, auxCtors, ctorSources, ctorRecipes, params] →
      s.allStored .levelArray [shifted] →
      s.allStored .expr [e, out, x, xNew, y, yNew] →
      Ranged rank →
      Lt28 0 rank →
      Lt28 premise0Rank rank →
      j.read (.nestedRestore restore params x
          xNew premise0Rank) →
      Lt28 premise1Rank rank →
      j.read (.nestedRestore restore params y
          yNew premise1Rank) →
      (s.expr e).kind = 5 →
      (s.expr e).x = x →
      (s.expr e).y = y →
      (s.expr out).kind = 5 →
      (s.expr out).x = xNew →
      (s.expr out).y = yNew →
      NestedRestore s j [
        ⟨1, .free, .nestedRestore restore params
            e out rank⟩]

  -- rule/nested/restore.rs Rule::nested_restore ("restore-pi")
  | nested_restore_pi
      (aliases targets auxTypes templates auxCtors ctorSources ctorRecipes params shifted e out : Cell)
      (x xNew y yNew rank premise0Rank premise1Rank : Cell)
      (restore : RestoreContext) :
      restore = {
        aliases := aliases, targets := targets, auxTypes := auxTypes,
        restoreTemplates := templates, auxCtors := auxCtors, ctorSources := ctorSources,
        restoreRecipes := ctorRecipes, shifted := shifted
      } →
      s.allStored .exprArray [aliases, targets, auxTypes, templates, auxCtors, ctorSources, ctorRecipes, params] →
      s.allStored .levelArray [shifted] →
      s.allStored .expr [e, out, x, xNew, y, yNew] →
      Ranged rank →
      Lt28 0 rank →
      Lt28 premise0Rank rank →
      j.read (.nestedRestore restore params x
          xNew premise0Rank) →
      Lt28 premise1Rank rank →
      j.read (.nestedRestore restore params y
          yNew premise1Rank) →
      (s.expr e).kind = 6 →
      (s.expr e).x = x →
      (s.expr e).y = y →
      (s.expr out).kind = 6 →
      (s.expr out).x = xNew →
      (s.expr out).y = yNew →
      NestedRestore s j [
        ⟨1, .free, .nestedRestore restore params
            e out rank⟩]

  -- rule/nested/restore.rs Rule::nested_restore ("restore-let")
  | nested_restore_let
      (aliases targets auxTypes templates auxCtors ctorSources ctorRecipes params shifted e out : Cell)
      (x xNew y yNew z zNew rank premise0Rank premise1Rank premise2Rank : Cell)
      (restore : RestoreContext) :
      restore = {
        aliases := aliases, targets := targets, auxTypes := auxTypes,
        restoreTemplates := templates, auxCtors := auxCtors, ctorSources := ctorSources,
        restoreRecipes := ctorRecipes, shifted := shifted
      } →
      s.allStored .exprArray [aliases, targets, auxTypes, templates, auxCtors, ctorSources, ctorRecipes, params] →
      s.allStored .levelArray [shifted] →
      s.allStored .expr [e, out, x, xNew, y, yNew, z, zNew] →
      Ranged rank →
      Lt28 0 rank →
      Lt28 premise0Rank rank →
      j.read (.nestedRestore restore params x
          xNew premise0Rank) →
      Lt28 premise1Rank rank →
      j.read (.nestedRestore restore params y
          yNew premise1Rank) →
      Lt28 premise2Rank rank →
      j.read (.nestedRestore restore params z
          zNew premise2Rank) →
      (s.expr e).kind = 7 →
      (s.expr e).x = x →
      (s.expr e).y = y →
      (s.expr e).z = z →
      (s.expr out).kind = 7 →
      (s.expr out).x = xNew →
      (s.expr out).y = yNew →
      (s.expr out).z = zNew →
      NestedRestore s j [
        ⟨1, .free, .nestedRestore restore params
            e out rank⟩]

  -- rule/nested/restore.rs Rule::nested_restore ("restore-proj")
  | nested_restore_proj
      (aliases targets auxTypes templates auxCtors ctorSources ctorRecipes params shifted e out : Cell)
      (x xNew owner i rank premise0Rank : Cell)
      (restore : RestoreContext) :
      restore = {
        aliases := aliases, targets := targets, auxTypes := auxTypes,
        restoreTemplates := templates, auxCtors := auxCtors, ctorSources := ctorSources,
        restoreRecipes := ctorRecipes, shifted := shifted
      } →
      s.allStored .exprArray [aliases, targets, auxTypes, templates, auxCtors, ctorSources, ctorRecipes, params] →
      s.allStored .levelArray [shifted] →
      s.allStored .expr [e, out, x, xNew] →
      s.allStored .slot [owner] →
      Ranged i →
      Ranged rank →
      Lt28 0 rank →
      Lt28 premise0Rank rank →
      j.read (.nestedRestore restore params x
          xNew premise0Rank) →
      (s.expr e).kind = 8 →
      (s.expr e).x = owner →
      (s.expr e).y = i →
      (s.expr e).z = x →
      (s.expr out).kind = 8 →
      (s.expr out).x = owner →
      (s.expr out).y = i →
      (s.expr out).z = xNew →
      NestedRestore s j [
        ⟨1, .free, .nestedRestore restore params
            e out rank⟩]

  -- rule/nested/restore.rs Rule::nested_restore ("restore-rec")
  | nested_restore_rec
      (aliases targets auxTypes templates auxCtors ctorSources ctorRecipes params shifted e out : Cell)
      (body restored np rank premise0Rank : Cell)
      (restore : RestoreContext) :
      restore = {
        aliases := aliases, targets := targets, auxTypes := auxTypes,
        restoreTemplates := templates, auxCtors := auxCtors, ctorSources := ctorSources,
        restoreRecipes := ctorRecipes, shifted := shifted
      } →
      s.allStored .exprArray [aliases, targets, auxTypes, templates, auxCtors, ctorSources, ctorRecipes, params] →
      s.allStored .levelArray [shifted] →
      s.allStored .expr [e, out, body, restored] →
      Ranged np →
      Ranged rank →
      Lt28 0 rank →
      (s.exprArray params).len = np →
      j.read (.localsAfter params 0) →
      j.read (.closePi body params e) →
      j.read (.closePi restored params out) →
      Lt28 premise0Rank rank →
      j.read (.nestedRestore restore params body
          restored premise0Rank) →
      NestedRestore s j [
        ⟨1, .free, .nestedRestored restore np e
            out rank⟩]

  -- rule/nested/restore.rs Rule::nested_restore ("restore-rule")
  | nested_restore_rule
      (aliases targets auxTypes templates auxCtors ctorSources ctorRecipes params shifted e out : Cell)
      (body restored np rank premise0Rank : Cell)
      (restore : RestoreContext) :
      restore = {
        aliases := aliases, targets := targets, auxTypes := auxTypes,
        restoreTemplates := templates, auxCtors := auxCtors, ctorSources := ctorSources,
        restoreRecipes := ctorRecipes, shifted := shifted
      } →
      s.allStored .exprArray [aliases, targets, auxTypes, templates, auxCtors, ctorSources, ctorRecipes, params] →
      s.allStored .levelArray [shifted] →
      s.allStored .expr [e, out, body, restored] →
      Ranged np →
      Ranged rank →
      Lt28 0 rank →
      (s.exprArray params).len = np →
      j.read (.localsAfter params 0) →
      j.read (.closeLam body params e) →
      j.read (.closeLam restored params out) →
      Lt28 premise0Rank rank →
      j.read (.nestedRestore restore params body
          restored premise0Rank) →
      NestedRestore s j [
        ⟨1, .free, .nestedRestored restore np e
            out rank⟩]

  -- rule/nested/map.rs Rule::nested_map ("map-seal")
  | nested_map_seal
      (block shadows templates publicCtors shadowCtors sourceCtors ctorRecipes aliases targets : Cell)
      (auxTypes auxCtors ctorSources shadowRecs publicRecs originalTypes originalCtors : Cell)
      (originalShadow originalPublic levels shifted np u count nminors isRec large auxNames : Cell)
      (hidden rank premise0Rank premise1Rank : Cell)
      (blockContext : NestedBlockContext)
      (restore : RestoreContext)
      (maps : MapsContext) :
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
        large := large, privateRank := premise1Rank, hidden := hidden
      } →
      s.allStored .exprArray [block, shadows, templates, publicCtors, shadowCtors, sourceCtors, ctorRecipes,
          aliases, targets, auxTypes, auxCtors, ctorSources, shadowRecs, publicRecs, originalTypes, originalCtors,
          originalShadow, originalPublic, auxNames, hidden] →
      s.allStored .levelArray [levels, shifted] →
      Ranged np →
      Ranged u →
      Ranged count →
      Ranged nminors →
      Ranged isRec →
      Ranged large →
      Ranged rank →
      Lt28 0 rank →
      Lt28 premise0Rank rank →
      j.read (.nestedCompiled blockContext
          premise0Rank) →
      Lt28 premise1Rank rank →
      j.read (.familySeal shadows shadowRecs u np count nminors isRec large 1 premise1Rank) →
      ctorSources = sourceCtors →
      j.read (.concat originalTypes auxTypes shadows) →
      j.read (.concat originalCtors auxCtors shadowCtors) →
      j.read (.concat originalTypes originalCtors originalShadow) →
      j.read (.concat originalShadow shadowRecs aliases) →
      j.read (.concat block publicCtors originalPublic) →
      j.read (.concat originalPublic publicRecs targets) →
      (s.exprArray block).len = (s.exprArray originalTypes).len →
      (s.exprArray publicCtors).len = (s.exprArray originalCtors).len →
      (s.exprArray shadowRecs).len = count →
      (s.exprArray publicRecs).len = count →
      (s.levelArray shifted).len = u →
      (s.levelArray levels).len = u →
      j.read (.levelParams levels 0) →
      j.read (.levelParams shifted large) →
      j.read (.concat auxTypes auxCtors auxNames) →
      j.read (.concat aliases auxNames hidden) →
      NestedRestore s j [
        ⟨1, .free, .nestedMaps maps rank⟩]

  -- rule/nested/map.rs Rule::nested_check_templates ("template-nil")
  | nested_template_nil
      (templates hidden rank : Cell) :
      s.allStored .exprArray [templates, hidden] →
      Ranged rank →
      Lt28 0 rank →
      (s.exprArray templates).snoc = 0 →
      NestedRestore s j [
        ⟨1, .free, .nestedTemplatesChecked templates hidden rank⟩]

  -- rule/nested/map.rs Rule::nested_check_templates ("template-snoc")
  | nested_template_snoc
      (templates pre recipe ty hidden rank premise0Rank premise1Rank : Cell) :
      s.allStored .exprArray [templates, pre, hidden] →
      s.allStored .expr [recipe, ty] →
      Ranged rank →
      Lt28 0 rank →
      (s.exprArray templates).snoc = 1 →
      (s.exprArray templates).prev = pre →
      (s.exprArray templates).entry = recipe →
      Lt28 premise0Rank rank →
      j.read (.nestedTemplatesChecked pre hidden premise0Rank) →
      j.read (.scopeClear recipe hidden) →
      j.read (.exprPrivate recipe 0) →
      Lt28 premise1Rank rank →
      j.read (.check recipe ty premise1Rank) →
      NestedRestore s j [
        ⟨1, .free, .nestedTemplatesChecked templates hidden rank⟩]

  -- rule/nested/recursor.rs Rule::nested_recursor ("recursor-type")
  | nested_recursor_type
      (block shadows templates publicCtors shadowCtors sourceCtors ctorRecipes aliases targets : Cell)
      (auxTypes auxCtors ctorSources shadowRecs publicRecs hidden levels shifted np u count : Cell)
      (nminors isRec large privateRank i ni nctors parent old r shadowTypeEntry oldEntry : Cell)
      (recEntry oldTy rank premise0Rank premise1Rank premise2Rank premise3Rank : Cell)
      (blockContext : NestedBlockContext)
      (restore : RestoreContext)
      (maps : MapsContext) :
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
      s.allStored .exprArray [block, shadows, templates, publicCtors, shadowCtors, sourceCtors, ctorRecipes,
          aliases, targets, auxTypes, auxCtors, ctorSources, shadowRecs, publicRecs, hidden] →
      s.allStored .levelArray [levels, shifted] →
      s.allStored .slot [parent, old, r] →
      s.allStored .expr [shadowTypeEntry, oldEntry, recEntry, oldTy] →
      Ranged np →
      Ranged u →
      Ranged count →
      Ranged nminors →
      Ranged isRec →
      Ranged large →
      Ranged privateRank →
      Ranged i →
      Ranged ni →
      Ranged nctors →
      Ranged rank →
      Lt28 0 rank →
      Lt28 premise0Rank rank →
      j.read (.nestedMaps maps premise0Rank) →
      j.read (.get shadows i shadowTypeEntry) →
      (s.expr shadowTypeEntry).kind = 3 →
      (s.expr shadowTypeEntry).x = parent →
      j.read (.get shadowRecs i oldEntry) →
      (s.expr oldEntry).kind = 3 →
      (s.expr oldEntry).x = old →
      j.read (.get publicRecs i recEntry) →
      (s.expr recEntry).kind = 3 →
      (s.expr recEntry).x = r →
      (s.slot r).kind = 6 →
      (s.slot r).u = (u + large) →
      Lt28 premise1Rank rank →
      j.read (.indData parent np ni nctors isRec premise1Rank) →
      premise1Rank = privateRank →
      Lt28 premise2Rank rank →
      j.read (.constType old (u + large) oldTy premise2Rank) →
      premise2Rank = privateRank →
      Lt28 premise3Rank rank →
      j.read (.nestedRestored restore np oldTy
          (s.slot r).ty premise3Rank) →
      s.stored .expr (s.slot r).ty →
      (s.expr (s.slot r).ty).lbr = 0 →
      (s.expr (s.slot r).ty).fvb = 0 →
      Le28 (s.expr (s.slot r).ty).lpb (u + large) →
      j.read (.scopeClear (s.slot r).ty hidden) →
      NestedRestore s j [
        ⟨1, .free, .nestedRecType maps i r ni nctors rank⟩]

  -- rule/nested/recursor.rs Rule::nested_recursor ("recursor-rule")
  | nested_recursor_rule
      (block shadows templates publicCtors shadowCtors sourceCtors ctorRecipes aliases targets : Cell)
      (auxTypes auxCtors ctorSources shadowRecs publicRecs hidden levels shifted np u count : Cell)
      (nminors isRec large privateRank i ni nctors parent old r shadowTypeEntry oldEntry : Cell)
      (recEntry ctorIndex nfields before offset shadowOffset k source ctorEntry rhs oldRhs : Cell)
      (sourceEntry rank premise0Rank premise1Rank premise2Rank premise3Rank premise4Rank : Cell)
      (addressWitness oldRhsDigest : Digest)
      (recRuleHash : Digest)
      (blockContext : NestedBlockContext)
      (restore : RestoreContext)
      (maps : MapsContext) :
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
      s.allStored .exprArray [block, shadows, templates, publicCtors, shadowCtors, sourceCtors, ctorRecipes,
          aliases, targets, auxTypes, auxCtors, ctorSources, shadowRecs, publicRecs, hidden] →
      s.allStored .levelArray [levels, shifted] →
      s.allStored .slot [parent, old, r, k, source] →
      s.allStored .expr [shadowTypeEntry, oldEntry, recEntry, ctorEntry, rhs, oldRhs, sourceEntry] →
      Ranged np →
      Ranged u →
      Ranged count →
      Ranged nminors →
      Ranged isRec →
      Ranged large →
      Ranged privateRank →
      Ranged i →
      Ranged ni →
      Ranged nctors →
      Ranged ctorIndex →
      Ranged nfields →
      Ranged before →
      Ranged offset →
      Ranged shadowOffset →
      Ranged rank →
      Lt28 0 rank →
      Lt28 premise0Rank rank →
      j.read (.nestedMaps maps premise0Rank) →
      j.read (.get shadows i shadowTypeEntry) →
      (s.expr shadowTypeEntry).kind = 3 →
      (s.expr shadowTypeEntry).x = parent →
      j.read (.get shadowRecs i oldEntry) →
      (s.expr oldEntry).kind = 3 →
      (s.expr oldEntry).x = old →
      j.read (.get publicRecs i recEntry) →
      (s.expr recEntry).kind = 3 →
      (s.expr recEntry).x = r →
      (s.slot r).kind = 6 →
      (s.slot r).u = (u + large) →
      Lt28 premise1Rank rank →
      j.read (.indData parent np ni nctors isRec premise1Rank) →
      premise1Rank = privateRank →
      Lt28 ctorIndex nctors →
      Lt28 premise2Rank rank →
      j.read (.nestedScan blockContext i before
          offset shadowOffset premise2Rank) →
      j.read (.ctorOf k parent ctorIndex) →
      j.read (.get shadowCtors (shadowOffset + ctorIndex) ctorEntry) →
      (s.expr ctorEntry).kind = 3 →
      (s.expr ctorEntry).x = k →
      Lt28 premise3Rank rank →
      j.read (.ctorData k np nfields premise3Rank) →
      premise3Rank = privateRank →
      j.read (.privateRecItem old ctorIndex k nfields oldRhs privateRank) →
      j.read (.address k addressWitness) →
      j.read (.exprHash oldRhs oldRhsDigest) →
      recRuleHash = s.tagged .recRule [nfields] [addressWitness, oldRhsDigest] →
      j.read (.recItem old ctorIndex recRuleHash) →
      Lt28 premise4Rank rank →
      j.read (.nestedRestored restore np oldRhs
          rhs premise4Rank) →
      j.read (.scopeClear rhs hidden) →
      (s.expr rhs).lbr = 0 →
      (s.expr rhs).fvb = 0 →
      Le28 (s.expr rhs).lpb (u + large) →
      (i < (s.exprArray block).len → j.read (.get publicCtors (shadowOffset + ctorIndex) sourceEntry)) →
      (¬ (i < (s.exprArray block).len) → Le28 (s.exprArray publicCtors).len shadowOffset) →
      (¬ (i < (s.exprArray block).len) → j.read (.get sourceCtors ((shadowOffset + ctorIndex) - (s.exprArray
          publicCtors).len) sourceEntry)) →
      (s.expr sourceEntry).kind = 3 →
      (s.expr sourceEntry).x = source →
      (s.slot source).kind = 5 →
      NestedRestore s j [
        ⟨1, .free, .nestedRecRule maps i r ctorIndex source nfields rhs rank⟩]

end VLean.AdmissionRules
