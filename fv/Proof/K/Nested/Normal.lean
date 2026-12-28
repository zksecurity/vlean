import Proof.K.Nested.Normal.Path
import Proof.K.Nested.Normal.NonProof
import Proof.K.Nested.Shift
import Proof.K.Nested.Occur.Bounds
import Proof.K.Nested.Substitution

/-! The normalization buses of the nested public certificate
(`docs/nested-public/contract.md`, section 1.8), interpreted on the unit
requests of a checked production K batch: NpHR, NpInert, NpHN, NpRigid,
NpDef, NpNorm, NpNonProof and NpEndsSort.

The targets are the relations of
`Spec/Rules/Families/NestedPublicNormalization.lean` on the con-leche
translation of the stored terms. The keyed buses are read for one block
`(block, first)` with `nu` universes and elimination bit `large`, at a name
assignment that reads the level representation of that block
(`Represents`). The stage contexts are indexed by the stage 0 to 3 and the
views by the view 0 to 3; a bundle `b` reads the stage and the view
`stageOf b` at the universe names `formalsAt nu large (psOf b)`.

The rows of the family are checked here. Their reads of NpInst1, NpLInst,
NpLpIn, NpLBB, Spine, Apps and the level-array store are discharged by the
provider inventories of those buses (`external_of_store`). The header,
stage and view tables of the block are provided by other rule families;
their unit-request readings `HeaderReads`, `StageReads` and `ViewReads`
remain premises. -/

set_option autoImplicit false
namespace VLean.K.Nested.Normal
open Swirl Expressions
open Judgment.Application (Store)
open CoreSoundness (Names)
open Shift (readTerm)
open Occur (bit)
open VLean.Core.Families.Nested.PublicCheck

/-- The provider inventories of the eight buses. -/
def checkInventory (key : OracleCircuit) : Bool :=
  checkHR key && checkInert key && checkHN key && checkRigid key && checkDef key &&
    checkNorm key && checkNonProof key && checkEndsSort key

/-- The provider inventories of the buses that the rows read and that have
a checked meaning: NpInst1, Spine, Apps, NpLInst with the level stores and
substitutions it is defined with, NpLpIn with its level range checks, and
NpLBB. -/
def checkExternal (key : OracleCircuit) : Bool :=
  Shift.checkOne key && Spine.checkInventory key && Judgment.Quotient.checkApps key &&
    K.Levels.checkAir key && Arrays.checkGet key && Nested.Levels.checkLConcat key &&
    Substitution.checkSubst key && Substitution.checkSubstArray key &&
    Substitution.checkExpr key && Occur.checkLvIn key && Occur.checkLvInA key &&
    Occur.checkLpIn key && Occur.checkLBB key

/-- The readings of the buses outside the family at their unit requests. -/
structure External (names : Names) (d : Decoders) (traces : List (Option Trace))
    (events : List Event) : Prop where
  inst1 : Inst1Reads names d traces events
  spines : Spine.ReadsSpine d traces events
  apps : Judgment.Quotient.ReadsApps d traces events
  linst : LInstReads d traces events
  ranges : RangeReads d traces events
  closed : ClosedReads names d traces events
  lengths : LengthReads d events

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders}

/-- The outside readings follow from the provider inventories of their
buses, for a decoder whose levels are the production level readers. -/
theorem external_of_store (store : Store key params pvs heights traces events d)
    (checked : checkExternal key = true) (readLevel : d.readLevel = K.Levels.read traces)
    (decoder : d.readLevels = Arrays.readLevels traces) (names : Names) :
    External names d traces events := by
  simp only [checkExternal, Bool.and_eq_true, and_assoc] at checked
  obtain ⟨one, spine, apps, levels, get, concat, subst, substArray, expr, lv, lva, lp, lbb⟩ :=
    checked
  have same : Arrays.withLevels d traces = d := by
    unfold Arrays.withLevels
    rw [← readLevel, ← decoder]
  exact {
    inst1 := fun sent => Shift.npInst1_of_request store one names sent
    spines := Spine.readsSpine store spine
    apps := Judgment.Quotient.readsApps store apps
    linst := fun sent => by
      have meaning := Substitution.npLInst_of_request (d := d) (same.symm ▸ store) levels get
        concat subst substArray expr sent
      simpa only [Substitution.readTerm, same, ← decoder] using meaning
    ranges := fun sent => Occur.npLpIn_of_request store levels concat lv lva lp
      ⟨fun _ => congrFun readLevel _, fun _ => congrFun decoder _⟩ indexNames sent
    closed := fun sent => Occur.npLBB_of_request store lbb names sent
    lengths := fun sent => by
      have view := Arrays.view (b := .level) store.batch store.arrays sent
      rw [decoder]
      simpa only [Arrays.readLevels, List.length_map] using view.length
  }

/-- The meanings of the eight buses on the unit requests of one block. -/
structure Reads (names : Names) (d : Decoders) (traces : List (Option Trace))
    (events : List Event) (block first : F) (nu : Nat) (large : Bool)
    (stage : Nat → Core.Families.Context) (view : Nat → ConLeche.Env) : Prop where
  headReduction : ∀ {h e e2 : F}, ((255, [h, e, e2]), (1 : F)) ∈ events →
    HeadReduction (readTerm names d traces e) (readTerm names d traces e2)
  inert : ∀ {s ps e : F}, ((256, [block, first, s, ps, e]), (1 : F)) ∈ events →
    RawInert (stage s.val) (formalsAt nu large ps) (readTerm names d traces e)
  headNormal : ∀ {s ps h e nf : F}, ((257, [block, first, s, ps, h, e, nf]), (1 : F)) ∈ events →
    HeadNormalAt (stage s.val) (formalsAt nu large ps) (readTerm names d traces e)
      (readTerm names d traces nf)
  rigid : ∀ {s ps e : F}, ((258, [block, first, s, ps, e]), (1 : F)) ∈ events →
    EncodedRigid (stage s.val) (formalsAt nu large ps) (readTerm names d traces e)
  definitionPath : ∀ {b h n e nf : F},
    ((259, [block, first, b, h, n, e, nf]), (1 : F)) ∈ events →
    DefinitionPath (stage (stageOf b.val)) (formalsAt nu large (psOf b.val))
      (view (stageOf b.val)) n.val (readTerm names d traces e) (readTerm names d traces nf)
  normal : ∀ {b h e nf : F}, ((260, [block, first, b, h, e, nf]), (1 : F)) ∈ events →
    NormalAt (stage (stageOf b.val)) (formalsAt nu large (psOf b.val)) (view (stageOf b.val))
      (readTerm names d traces e) (readTerm names d traces nf)
  nonProof : ∀ {b e res : F}, ((261, [block, first, b, e, res]), (1 : F)) ∈ events →
    res = bit (nonProofHead (view (stageOf b.val)) (readTerm names d traces e))
  endsSort : ∀ {e res : F}, ((262, [e, res]), (1 : F)) ∈ events →
    res = bit (endsInSort (readTerm names d traces e))

/-- The relations that typing and comparison read at a bundle `b`. Their
keyed requests carry the stage code `b - ps(b)` and the parameter-list code
`ps(b)`, and they read non-proof heads at result one only. -/
structure BundleReads (names : Names) (d : Decoders) (traces : List (Option Trace))
    (events : List Event) (block first b : F) (stage : Core.Families.Context)
    (ps : List ConLeche.Name) (view : ConLeche.Env) : Prop where
  headNormal : ∀ {h e nf : F},
    ((257, [block, first, b - psOf b.val, psOf b.val, h, e, nf]), (1 : F)) ∈ events →
    HeadNormalAt stage ps (readTerm names d traces e) (readTerm names d traces nf)
  headReduction : ∀ {h e e2 : F}, ((255, [h, e, e2]), (1 : F)) ∈ events →
    HeadReduction (readTerm names d traces e) (readTerm names d traces e2)
  rigid : ∀ {e : F}, ((258, [block, first, b - psOf b.val, psOf b.val, e]), (1 : F)) ∈ events →
    EncodedRigid stage ps (readTerm names d traces e)
  nonProof : ∀ {e : F}, ((261, [block, first, b, e, 1]), (1 : F)) ∈ events →
    nonProofHead view (readTerm names d traces e) = true

theorem bit_one {x : Bool} (one : (1 : F) = bit x) : x = true := by
  cases x
  · exact absurd one (by decide)
  · rfl

section Block
variable {names : Names} {block first : F} {nu : Nat} {large : Bool}
  {stage : Nat → Core.Families.Context} {view : Nat → ConLeche.Env}

/-- The meanings at one bundle, at the stage, the universe names and the
view of that bundle. -/
theorem Reads.bundle (reads : Reads names d traces events block first nu large stage view)
    (b : F) :
    BundleReads names d traces events block first b (stage (stageOf b.val))
      (formalsAt nu large (psOf b.val)) (view (stageOf b.val)) where
  headNormal sent := stageOf_code b ▸ reads.headNormal sent
  headReduction sent := reads.headReduction sent
  rigid sent := stageOf_code b ▸ reads.rigid sent
  nonProof sent := bit_one (reads.nonProof sent)

/-- A positive answer of the sort telescope test. -/
theorem Reads.endsSort_one (reads : Reads names d traces events block first nu large stage view)
    {e : F} (sent : ((262, [e, 1]), (1 : F)) ∈ events) :
    endsInSort (readTerm names d traces e) = true :=
  bit_one (reads.endsSort sent)

/-- The eight meanings from the checked rows of the family, the readings
of the outside buses, and the tables of the block. -/
theorem reads_of_store (store : Store key params pvs heights traces events d)
    (inventory : checkInventory key = true) (external : External names d traces events)
    (rep : Represents names nu large) (headers : HeaderReads events block first nu large)
    (stages : StageReads d events block first stage)
    (views : ViewReads d traces events block first view) :
    Reads names d traces events block first nu large stage view := by
  simp only [checkInventory, Bool.and_eq_true, and_assoc] at inventory
  obtain ⟨hr, inert, hn, rigid, path, norm, nonProof, ends⟩ := inventory
  obtain ⟨inst1, spines, apps, linst, ranges, closed, lengths⟩ := external
  exact {
    headReduction := npHR_of_request store hr inst1
    inert := npInert_of_request store inert spines ranges headers stages rep
    headNormal := npHN_of_request store hr inert hn inst1 spines ranges headers stages rep
    rigid := npRigid_of_request store rigid spines ranges closed headers stages rep
    definitionPath := npDef_of_request store hr rigid path inst1 spines ranges closed apps linst
      lengths headers stages views rep
    normal := npNorm_of_request store hr inert hn rigid path norm inst1 spines ranges closed
      apps linst lengths headers stages views rep
    nonProof := npNonProof_of_request store ends nonProof lengths views rep.constant
    endsSort := npEndsSort_of_request store ends names
  }

/-- The eight meanings on the unit requests of a checked production K
batch. -/
theorem reads_of_checked_batch {p : Equiv.Perm EndToEnd.Block} {seen : Finset EndToEnd.Block}
    {witness : EndToEnd.Witness} {imports exports : EndToEnd.Digest} {trace : Trace}
    (keyChecks : KeyChecks key)
    (batch : CheckedBatch key params p seen witness imports exports events trace)
    (stores : Stores.checkInventory key = true)
    (expressions : Expressions.checkInventory key = true)
    (arrays : Arrays.checkInventory key = true)
    (inventory : checkInventory key = true) (external : checkExternal key = true)
    (readLevel : d.readLevel = K.Levels.read witness.traces)
    (decoder : d.readLevels = Arrays.readLevels witness.traces)
    (agrees : d.Agrees witness.traces events)
    (rep : Represents names nu large) (headers : HeaderReads events block first nu large)
    (stages : StageReads d events block first stage)
    (views : ViewReads d witness.traces events block first view) :
    Reads names d witness.traces events block first nu large stage view := by
  let store : Store key params witness.publicValues witness.heights witness.traces events d :=
    ⟨batch.expressionBatch keyChecks stores, expressions, arrays, agrees⟩
  exact reads_of_store store inventory (external_of_store store external readLevel decoder names)
    rep headers stages views

end Block

end VLean.K.Nested.Normal
