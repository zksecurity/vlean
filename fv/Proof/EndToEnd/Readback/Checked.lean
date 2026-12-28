import Proof.EndToEnd.Readback.Table

/-! Recover the submitted declaration header directly from the selected
K row. Universe parameter names are supplied by the consumer in order.
The circuit stores their count and uses positions in the term. -/

set_option autoImplicit false
namespace VLean.EndToEnd
open Swirl CoreSoundness
open J0.Encoding (logOf)
open Encoder (logNames addressSlot nameAt)
open K.Judgment (decoder)
attribute [local irreducible] K.setupParams Encoder.encode Encoder.axiomAddress

noncomputable def readHeader (key : OracleCircuit) (params : Array F) (log : J0.Log)
    (events : List Event) (traces : List (Option Trace)) (r : Frame)
    (levels : List ConLeche.Name) : ConLeche.ConstantVal :=
  let d := decoder key params events addressSlot traces
  let t := K.Expressions.readExpr d traces (cell r.cur 33)
  ⟨nameAt log (K.Point.digest r 38), levels,
    term (declarationNames (logNames log) levels) id t⟩

theorem StatementOpening.readHeader_eq {key : OracleCircuit}
    {params : Array F} {p : Equiv.Perm Block} {seen : Finset Block} {w : Witness}
    {imports exports : Digest} {events : List Event} {trace : Trace}
    {c : Claim} {route : K.ExportCore.Route} {air : Air}
    {r : Frame} {out : List Event} {bus : Nat} {index : F} {core : J0.Digest}
    {arena : Nat → Digest}
    (statement : StatementOpening p seen c (route.entry params r))
    (keyOk : AdmissionKey key) (inventory : K.Judgment.Inventory key)
    (batch : K.CheckedBatch key params p seen w imports exports events trace)
    (member : air ∈ key.circuit.airs)
    (provider : K.ExportCore.ProviderRow route air params r out events bus index core)
    (selected : route.air = 203)
    (replay : K.ExportCore.SetupReplay arena params (logOf p seen))
    (good : ¬J0.Bad (logOf p seen)) :
    (cell r.cur 32).val = c.target.levelParams.length ∧
    readHeader key params (logOf p seen) events w.traces r c.target.levelParams = c.target := by
  have name := (statement.theorem_name keyOk.point member provider selected batch.logged good).2
  have point : route.air ∈ [201, 202, 203, 204, 212, 213, 214, 242] := by rw [selected]; decide
  obtain ⟨_, columns, requests⟩ :=
    statement.admission keyOk member provider point replay batch.logged good
  have evaluated := batch.expressionBatch keyOk.toKeyChecks keyOk.stores
  have store := K.Judgment.storeFacts_of_batch inventory evaluated replay batch.logged good addressSlot
  obtain ⟨_, _, _, _, _, _, _, _, run, _, iface, _⟩ := statement
  have info := (provider.theorem_preimages keyOk.point member selected batch.logged).2
  rw [iface] at info
  have ty := run.type_of_info good (Encoder.contextNames_of_log c good) info
  rw [(store.external.closed requests.typeHash).eq] at ty
  refine ⟨columns.fields.2.2, ?_⟩
  unfold readHeader
  dsimp only
  rw [name, ty]

end VLean.EndToEnd
