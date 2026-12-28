import Proof.K.Family.LevelExports.Declarations

/-! Universe comparisons across the batches of a derivation, docs/rules.md §9.6.

`Fields.LevelMeaning log` says that a comparison fact in an entry holds
between the levels that the log opens. A batch whose imports have this meaning
gives it to every core that it exports. A JudgmentExport request (bus 120) has
it by `Fields.levelMeaning_of_export`, and an ExportCore request (bus 45)
because no declaration authenticates a comparison fact.

The statement mentions no typing context, so it needs only the layout of the
key, the replay of the setup and a log without collisions. -/

set_option autoImplicit false
namespace VLean.K.Family.LevelExports
open Swirl J0 Expressions
open Fields (LevelMeaning)

/-- The checks of the exported key that carry comparisons between batches. -/
structure Checks (key : OracleCircuit) : Prop where
  keys : KeyChecks key
  stores : Stores.checkInventory key = true
  exports : Fields.ExportChecks key
  get : Arrays.checkGet key = true
  norm : LevelNorm.checkInventory key = true
  levelMax : LevelMax.checkInventory key = true
  points : Point.checkInventory key = true
  addresses : ExportCore.checkBlockAddresses key = true

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {log : Log} {arena : Nat → Vector F 8}

/-- Every core that a batch requests for its export authenticates an entry
whose comparison facts hold. The entries of its imports may have any meaning
that includes the one of comparisons. -/
theorem levelMeaning_of_imports {valid : Entry → Prop} (checks : Checks key)
    (batch : Batch key params pvs heights traces events)
    (replay : ExportCore.SetupReplay arena params log) (compress : UnitCompressLogged log events)
    (good : ¬Bad log) (prior : ImportsBacked log valid events)
    (sound : ∀ e, valid e → LevelMeaning log e) {core : Digest}
    (request : Exports.CoreRequested events core) : Backed log (LevelMeaning log) core := by
  have exports := checks.exports
  rcases request with ⟨_, sent⟩ | ⟨_, sent⟩
  · exact levelMeaning_of_declaration checks.points checks.addresses exports.cores batch replay
      compress good sent
  · exact Fields.levelMeaning_of_export batch checks.keys exports
      (Fields.levelReads_of_batch batch exports.levels exports.arrays checks.get checks.norm
        checks.levelMax)
      (Fields.importedLeq batch exports.hashes exports.levels exports.arrays replay compress good
        prior sound)
      replay compress good sent

/-- One kernel evaluation preserves the meaning of comparisons. -/
theorem preservesEntries (checks : Checks key) (replay : ExportCore.SetupReplay arena params log)
    (good : ¬Bad log) : PreservesEntries key params log (LevelMeaning log) := by
  intro _ _ _ _ _ boundary evaluation balance external compress prior _ request
  exact levelMeaning_of_imports checks
    ⟨checks.keys.decoded, checks.stores, evaluation, boundary, balance, external⟩ replay compress
    good prior (fun _ h => h) request

end VLean.K.Family.LevelExports
