import Proof.K.Nested.Typing.Normalized
import Proof.K.Nested.Recursor.Identity

/-! Interpretation of the `recursor` providers in the nested public
certificate (`docs/nested-public/recursor.md`, contract §1.15).

A unit NpRecsDone request in a checked production K batch gives the ten
recursor clauses of `RelaxedCertificate`: `ruleKeys`, `streamTyped`,
`generatedTypes`, `generatedRules`, `recursorK`, `ruleShapes`, `majorsFire`,
`ruleBinders`, `streamTypes` and `streamRules`.

| bus | relation | theorem |
| --- | --- | --- |
| 374 | `NpRecOk` | `generatedScope_of_request`, `npRecOk_of_request` |
| 375 | `NpRuleOk` | `npRuleOk_of_request` |
| 376 | `NpShape` | `npShape_of_request` |
| 377 | `NpKeys` | `npKeys_of_request` |
| 378 | `NpNestedOk` | `npNestedOk_of_request` |
| 379 | `NpRecTy` | `npRecTy_of_request` |
| 380 | `NpRecTyDom` | `npRecTyDom_of_request` |
| 381 | `NpRuleAgree` | `npRuleAgree_of_request` |
| 382 | `NpResAll` | `npResAll_of_request` |
| 383 | `NpRecsStep` | `npRecsStep_of_request` |
| 384 | `NpRecsDone` | `npRecsDone_of_request`, `recursorClauses_of_request` |

The judgments at the last bundle read a view which holds the generated
recursor types, so they need the scope of these types. The loop gives it
first (`generatedScope`), from checks which use no typing judgment.

These premises remain, all about other families. `EntryReads` holds the header
entries, and `GeneratorReads` the two generated terms. The certificate's
`generated` and `agree` clauses fix the generator input. The literal classes and
the header chain give the local constructor identifiers. The normalization
premises follow from the checked stores and observations on published slots. -/

set_option autoImplicit false
namespace VLean.K.Nested.Recursor
open Swirl J0 Expressions Core Core.Families Core.Families.Nested Core.Families.Nested.PublicCheck
open Shift (readTerms)
open Typing (levelNames Request GeneratedScope Typed Normalization BatchFacts BlockScope)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {b first : F} {p : PublicBlock} {w : RelaxedWitness}
  {before : Context} {groups : List SourceGroup} {src : Sources before groups} {roles : Roles}

/-- The conclusions of the eleven buses at one certificate key. -/
structure Reads (events : List Event) (d : Decoders) (traces : List (Option Trace)) (b first : F)
    (roles : Roles) (src : Sources before groups) (p : PublicBlock) (w : RelaxedWitness) : Prop where
  record : ∀ {r}, Request events 374 [b, first, r] →
    ∃ rc i M t, p.recursors[r.val]? = some rc ∧ w.read.recCls[r.val]? = some i ∧
      w.classes[i]? = some M ∧ w.gtys[r.val]? = some t ∧
      RecordOk before.1 (ctorRecBundle roles src p) (rulesBundle roles src p w) p w r.val i rc M t
  rule : ∀ {r j}, Request events 375 [b, first, r, j] →
    ∃ rc i gens rule x g, p.recursors[r.val]? = some rc ∧ w.read.recCls[r.val]? = some i ∧
      w.gens[r.val]? = some gens ∧ rc.rules[j.val]? = some rule ∧
      (w.gen.ctors.getD i [])[j.val]? = some x ∧ gens[j.val]? = some g ∧
      RuleAt before.1 (rulesBundle roles src p w) (ctorView src p) p w r.val j.val i rule x g
  shape : ∀ {r n}, Request events 376 [b, first, r, n] → ShapePrefix p w r.val n.val
  keys : ∀ {r j n}, Request events 377 [b, first, r, j, n] → KeysPrefix p r.val j.val n.val
  major : ∀ {r}, Request events 378 [b, first, r] → MajorFires p w r.val
  type : ∀ {r}, Request events 379 [b, first, r] →
    ∀ rc g, p.recursors[r.val]? = some rc → w.gtys[r.val]? = some g →
      RecTypeAt before.1 (rulesBundle roles src p w) (recursorFormals p.original)
        (p.recPrefix + rc.numIndices + 1) (encode (recursorFormals p.original) rc.constant.type) g
  domains : ∀ {r n}, Request events 380 [b, first, r, n] →
    DomainsPrefix before.1 (rulesBundle roles src p w) p w r.val n.val
  agree : ∀ {r j}, Request events 381 [b, first, r, j] →
    ∀ rc rule gens g, p.recursors[r.val]? = some rc → rc.rules[j.val]? = some rule →
      w.gens[r.val]? = some gens → gens[j.val]? = some g →
      g.allLevelParamsDefined (recursorFormals p.original) = true →
      RuleAgreeAt before.1 (rulesBundle roles src p w) (recursorFormals p.original)
        (encode (recursorFormals p.original) rule.rhs) g
  resolved : ∀ {r j xs i}, Request events 382 [b, first, r, j, xs, i] →
    ∀ e ∈ (readTerms (levelNames p.original.large) d traces xs).drop i.val,
      ResolvesAt before.1 (ctorView src p) e
  loop : ∀ {r j}, Request events 383 [b, first, r, j] → LoopState events b first p w r j
  done : Request events 384 [b, first] → RecursorClauses roles src p w

/-- All eleven interpretations, for a certificate whose loop is closed. -/
theorem reads_of_setting (set : Setting key params pvs heights traces events d b first p w)
    (ids : ConstructorIds events d b first)
    (resolve : Tables.ResolveReads events d b first before.1 (ctorView src p) 2)
    (typed₃ : Typed events d traces b first 3 before.1 p.original.large (ctorRecBundle roles src p))
    (typed₄ : GeneratedScope p w →
      Typed events d traces b first 4 before.1 p.original.large (rulesBundle roles src p w))
    (sent : Request events 384 [b, first]) : Reads events d traces b first roles src p w :=
  let generated := generatedScope set sent
  let last := typed₄ generated
  { record := npRecOk_of_request set generated typed₃ last
    rule := npRuleOk_of_request set ids resolve last
    shape := npShape_of_request set
    keys := npKeys_of_request set ids
    major := npNestedOk_of_request set
    type := npRecTy_of_request set generated last
    domains := npRecTyDom_of_request set generated last
    agree := npRuleAgree_of_request set last
    resolved := npResAll_of_request set resolve
    loop := npRecsStep_of_request set
    done := recursorClauses_of_request set ids resolve typed₃ typed₄ }

/-- The resolution lookups at the constructors' view, from the View providers. -/
theorem resolveReads_of_view (set : Compare.Setting key params pvs heights traces events d)
    (checks : Typing.Checks key) (facts : Typing.ViewFacts key params pvs traces events d b first src p w)
    (scope : BlockScope before p) :
    Tables.ResolveReads events d b first before.1 (ctorView src p) 2 where
  viewAny sent le := by
    obtain ⟨ci, found, _⟩ := Typing.viewAny_at set.store checks.view facts scope (s := 2)
      (fun last => absurd last (by decide)) sent le
    exact ⟨ci, found⟩
  natSlot sent := Typing.natSlot_at set.store checks.view facts sent
  stringSlot sent := Typing.stringSlot_at set.store checks.view facts sent

variable {refs : References} {log : Log} {arena : Nat → Vector F 8}

/-- **The recursor interpretations on a checked production batch.** The typing
and comparison judgments come from the typing providers of the same batch. -/
theorem reads_of_batch (inv : Judgment.Inventory key) (checks : Typing.Checks key)
    (helpers : HelperChecks key) (checked : checkInventory key = true)
    (batch : Batch key params pvs heights traces events)
    (replay : ExportCore.SetupReplay arena params log) (compress : UnitCompressLogged log events)
    (good : ¬Bad log) (store : Judgment.StoreFacts d refs log traces events)
    (facts : BatchFacts key params pvs traces events d refs log b first src p w)
    (scope : BlockScope before p)
    (norm : Normal.checkInventory key = true) (external : Normal.checkExternal key = true)
    (source : View.SourceObservations before d events)
    (entries : EntryReads events d traces b first p w)
    (generator : GeneratorReads events d traces b first p w)
    (headers : Header.checkInventory key = true) (classes : ClassLiterals src p w)
    (generated : pubGenWithData (ConLeche.mkFEnv src.environment) (shape p w.sort) w.params w.read
      w.data = some w.gen)
    (agree : w.classes.map stripM = w.gen.cls.map stripM)
    (sent : Request events 384 [b, first]) : Reads events d traces b first roles src p w := by
  have set := Typing.setting_of_batch inv checks batch store
  have view := Typing.viewFacts_of_batch inv batch replay compress good store facts
  have normal := Typing.normalized_of_batch (roles := roles) inv checks norm external
    batch replay compress good store facts scope source
  have localRows : Setting key params pvs heights traces events d b first p w :=
    ⟨set.store, checked, helpers, ⟨fun _ => by rw [set.readLevel], fun _ => by rw [set.readLevels]⟩,
      facts.tables, entries, generator, .of_generated generated agree⟩
  have third := Typing.typed_of_view (b := 3) (roles := roles) set checks view scope
    (fun last => by
      have := (Typing.stageCode_high (b := 3) (by decide)).1
      rw [show (3 : F).val = 3 from rfl] at this
      omega) (normal.bundle 3)
  have fourth := fun last =>
    Typing.typed_rules inv checks batch replay compress good store facts scope last (normal.bundle 4)
  have ids : ConstructorIds events d b first := constructorIds_of_request localRows headers classes scope third fourth sent
  exact reads_of_setting localRows ids (resolveReads_of_view set checks view scope) third fourth sent

/-- The recursor clauses of the relaxed certificate on a checked production
batch. -/
theorem recursorClauses_of_batch (inv : Judgment.Inventory key) (checks : Typing.Checks key)
    (helpers : HelperChecks key) (checked : checkInventory key = true)
    (batch : Batch key params pvs heights traces events)
    (replay : ExportCore.SetupReplay arena params log) (compress : UnitCompressLogged log events)
    (good : ¬Bad log) (store : Judgment.StoreFacts d refs log traces events)
    (facts : BatchFacts key params pvs traces events d refs log b first src p w)
    (scope : BlockScope before p)
    (norm : Normal.checkInventory key = true) (external : Normal.checkExternal key = true)
    (source : View.SourceObservations before d events)
    (entries : EntryReads events d traces b first p w)
    (generator : GeneratorReads events d traces b first p w)
    (headers : Header.checkInventory key = true) (classes : ClassLiterals src p w)
    (generated : pubGenWithData (ConLeche.mkFEnv src.environment) (shape p w.sort) w.params w.read
      w.data = some w.gen)
    (agree : w.classes.map stripM = w.gen.cls.map stripM)
    (sent : Request events 384 [b, first]) : RecursorClauses roles src p w :=
  (reads_of_batch inv checks helpers checked batch replay compress good store facts scope norm
    external source entries generator headers classes generated agree sent).done sent

end VLean.K.Nested.Recursor
