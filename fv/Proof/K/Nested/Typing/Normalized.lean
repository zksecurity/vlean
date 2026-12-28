import Proof.K.Nested.Typing
import Proof.K.Nested.Normal

/-! Interpretation of the normalization requests of all five bundles.
The declaration view at a level contains the entries of all earlier levels.
A definition only comes from the source list, so its universe bounds can be
read before adding any generated type to the environment. -/

set_option autoImplicit false
namespace VLean.K.Nested.Typing
open Swirl J0 Expressions Core Core.Families Core.Families.Nested Core.Families.Nested.PublicCheck

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {refs : References} {log : Log} {arena : Nat → Vector F 8} {block first : F}
  {before : Context} {groups : List SourceGroup} {src : Sources before groups}
  {p : PublicBlock} {w : RelaxedWitness} {roles : Roles}

theorem BlockScope.layout (scope : BlockScope before p) : View.StageLayout before p := by
  have nd := scope.distinct
  simp only [PublicBlock.constants, List.map_append, List.map_map, Function.comp_def] at nd
  obtain ⟨original, _, apart⟩ := List.nodup_append.mp nd
  exact ⟨scope.fresh, original, fun _ ha _ he same =>
    apart _ (List.mem_map_of_mem he) _ (List.mem_map_of_mem ha) same.symm⟩

theorem normal_headers (tables : View.BlockTables events d traces block first p w) :
    Normal.HeaderReads events block first p.original.numUniverses p.original.large := by
  intro _ _ _ l _ _ _ _ _ _ _ _ _ _ _ _ sent
  obtain ⟨n, _, large⟩ := tables.header sent
  refine ⟨n.symm, Fin.ext ?_⟩
  rw [← large]
  cases p.original.large <;> rfl

theorem normal_stages (set : Compare.Setting key params pvs heights traces events d)
    (checks : Checks key) (facts : ViewFacts key params pvs traces events d block first src p w)
    (scope : BlockScope before p) (source : View.SourceObservations before d events) :
    Normal.StageReads d events block first (View.stageContext before p roles) := by
  have heard {s slot fam : F} (sent : Request events 246 [block, first, s, slot, fam]) :=
    (View.stage_of_request (roles := roles) set.store checks.view facts.history source
      facts.tables.members scope.layout sent).2
  constructor
  · intro s slot sent
    rcases heard sent with ⟨_, u, t, q, type, ind⟩ | ⟨bad, _⟩
    · exact ⟨⟨u, t, q, type⟩, ind⟩
    · exact absurd bad (by decide)
  · intro s slot sent
    rcases heard sent with ⟨bad, _⟩ | ⟨_, u, t, q, type, flags⟩
    · exact absurd bad (by decide)
    · exact ⟨⟨u, t, q, type⟩, flags⟩

theorem normal_views (set : Compare.Setting key params pvs heights traces events d)
    (checks : Checks key) (facts : ViewFacts key params pvs traces events d block first src p w)
    (scope : BlockScope before p) :
    Normal.ViewReads d traces events block first (View.introView src p w) := by
  constructor
  · intro lvl slot arity ty sent v le _
    obtain ⟨small, ci, hit, length, value⟩ := viewAny_of_history set.store checks.view facts.history
      facts.requests.types facts.tables (view_names_nodup scope) sent
    exact ⟨ci, lookup_at small le hit, length, value⟩
  · intro lvl slot arity ty value sent v _ _
    obtain ⟨cv, hint, hit, length, _, bound⟩ :=
      viewDefn_at set.store checks.view checks.values set.readLevels facts 0 sent
    have mem := List.mem_of_find?_eq_some hit
    have distinct := (sourceEntry_declared (src := src) mem).distinct
    exact ⟨cv, hint, lookup_at (lvl := 0) (by decide) (Nat.zero_le v) hit, length, distinct, bound⟩

/-- All normalization buses at the stage and view determined by the block. -/
abbrev Normalized (events : List Event) (d : Decoders) (traces : List (Option Trace))
    (block first : F) (roles : Roles) (src : Sources before groups) (p : PublicBlock)
    (w : RelaxedWitness) : Prop :=
  Normal.Reads (levelNames p.original.large) d traces events block first
    p.original.numUniverses p.original.large (View.stageContext before p roles) (View.introView src p w)

theorem Normalized.bundle (normal : Normalized events d traces block first roles src p w)
    (b : F) : Normalization events d traces block first b p.original.large (bundleAt roles src p w b.val) := by
  have reads := Normal.Reads.bundle normal b
  rw [← Normal.stageOf_code] at reads
  rw [bundleAt_codes]
  exact ⟨fun h => reads.headNormal h, fun h => reads.headReduction h, fun h => reads.rigid h,
    fun h => reads.nonProof h⟩

theorem normalized_of_batch (inv : Judgment.Inventory key) (checks : Checks key)
    (inventory : Normal.checkInventory key = true) (helpers : Normal.checkExternal key = true)
    (batch : Batch key params pvs heights traces events)
    (replay : ExportCore.SetupReplay arena params log) (compress : UnitCompressLogged log events)
    (good : ¬Bad log) (store : Judgment.StoreFacts d refs log traces events)
    (facts : BatchFacts key params pvs traces events d refs log block first src p w)
    (scope : BlockScope before p) (source : View.SourceObservations before d events) :
    Normalized events d traces block first roles src p w := by
  have set := setting_of_batch inv checks batch store
  have view := viewFacts_of_batch inv batch replay compress good store facts
  exact Normal.reads_of_store set.store inventory
    (Normal.external_of_store set.store helpers set.readLevel set.readLevels _)
    (Normal.represents_commonNames _ _) (normal_headers facts.tables)
    (normal_stages set checks view scope source) (normal_views set checks view scope)

/-- The inferred and compared terms at every bundle, including streamed
rules once the generator's type bounds are available. -/
theorem typed_of_normalized (set : Compare.Setting key params pvs heights traces events d)
    (checks : Checks key) (facts : ViewFacts key params pvs traces events d block first src p w)
    (scope : BlockScope before p)
    (normal : Normalized events d traces block first roles src p w)
    (b : F) (generated : 3 ≤ (Compare.stageCode b).val → GeneratedScope p w) :
    Typed events d traces block first b before.1 p.original.large (bundleAt roles src p w b.val) :=
  typed_of_view set checks facts scope generated (normal.bundle b)

/-- Supply the inference premises of the classes, selection and apartness rows. -/
theorem infer_of_normalized (set : Compare.Setting key params pvs heights traces events d)
    (checks : Checks key) (facts : ViewFacts key params pvs traces events d block first src p w)
    (scope : BlockScope before p)
    (normal : Normalized events d traces block first roles src p w)
    (b : F) (small : b.val ≤ 2) :
    Infer.Reads events d traces block first b
      (inferenceBundle before.1 p.original.large (bundleAt roles src p w b.val)) := by
  have early : 3 ≤ (Compare.stageCode b).val → GeneratedScope p w := by
    rw [(stageCode_low small).1]
    omega
  exact inference_reads set checks (leafReads_of_view set checks facts scope early) (normal.bundle b)

end VLean.K.Nested.Typing
