import Proof.K.AxiomSets.Replay
import Proof.K.AxiomSets.Theorem.Checked
import Proof.K.AxiomSets.Theorem.Own
import Proof.K.History.Prefix

/-! Replay the declaration of a checked row in a smaller context. The
address of a theorem omits its proof, so the history of the batch may
hold the same theorem with another proof. We replay the proof of the
given row, and require its slot to be fresh only in the target. -/

set_option autoImplicit false
namespace VLean.K.AxiomSets
open Swirl Core.Admission
open Core.Families (Context)
open History (Assignment Admitted Supplies temporary closed_of_admits)
open History.Locality (Transfer)
open ExportCore (Route ActiveRow)

variable {key : OracleCircuit} {params : Array F} {log : J0.Log} {b : History.Batch key params log}
  {ids : Assignment} {keep : Nat → Prop} {Γ Δ : Context} {ds : List Declaration}
  {route : Route} {a : Air} {r : Frame} {out : List Event} {name : ConLeche.Name}
  {auth : Core.Admission.Point → Prop}

/-- Any of the four kinds of rows, from judgments in the source itself. -/
theorem point_transfer (layout : History.Layout key) (member : a ∈ key.circuit.airs)
    (row : ActiveRow route a params r out b.events) (selected : route.air ∈ [201,202,203,204])
    (below : Point.Below key params b.w.publicValues b.w.traces b.events (b.reading ids) Γ
      (Point.rank route.air r).val)
    (support : PointSupport keep ((b.reading ids).point route.air r name))
    (base : Transfer keep Γ Δ)
    (fresh : Fresh Δ ((b.reading ids).point route.air r name).index)
    (authentic : auth ((b.reading ids).point route.air r name)) :
    let q := (b.reading ids).point route.air r name
    PointStep auth Δ q (publishPoint Δ q) :=
  ((row.point_checked layout.points b.evaluated member selected below).replay base
    support.type support.body).step fresh authentic

/-- The theorem `q` may already have a type in `Γ`. -/
theorem theorem_transfer (layout : History.Layout key) (member : a ∈ key.circuit.airs)
    (row : ActiveRow route a params r out b.events) (selected : route.air = 203)
    (below : Point.Below key params b.w.publicValues b.w.traces b.events (b.reading ids) Γ
      (Point.rank route.air r).val)
    (support : PointSupport keep ((b.reading ids).point route.air r name))
    (base : Transfer keep Γ Δ)
    (fresh : Fresh Δ ((b.reading ids).point route.air r name).index)
    (authentic : auth ((b.reading ids).point route.air r name)) :
    let q := (b.reading ids).point route.air r name
    PointStep auth Δ q (publishPoint Δ q) :=
  point_transfer layout member row (by simp [selected]) below support base fresh authentic

/-- The checks of a row hold in the admitted history. The judgments use
temporary observations at untyped slots, which a checked closed term
cannot mention. -/
theorem point_checked_before (layout : History.Layout key) (setup : History.Setup params log)
    (ok : Admitted ids log ds Γ) (imports : Supplies ids log ds b.events)
    (member : a ∈ key.circuit.airs) (row : ActiveRow route a params r out b.events)
    (selected : route.air ∈ [201,202,203,204])
    (before : b.Earlier ids ds (Point.rank route.air r).val)
    (packages : b.Blocks ids Γ (Point.rank route.air r).val)
    (pending : ∃ arity, b.Pending ids Γ arity) :
    PointChecked Γ ((b.reading ids).point route.air r name) := by
  obtain ⟨arity, tables⟩ := pending
  have checked := row.point_checked (name := name) layout.points b.evaluated member selected
    (b.below ids layout setup ok imports before packages (b.reads_before ids layout setup ok tables))
  have terms := checked.typed (keep := TermAdmission.HasType Γ) fun _ known => known
  exact checked.replay ⟨temporary.closed (closed_of_admits ok.reaches), temporary.backward⟩
    terms.1 terms.2

/-- Any of the four kinds of rows, from an admitted history that covers
the smaller ranks. -/
theorem point_transfer_before (layout : History.Layout key) (setup : History.Setup params log)
    (ok : Admitted ids log ds Γ) (imports : Supplies ids log ds b.events)
    (member : a ∈ key.circuit.airs) (row : ActiveRow route a params r out b.events)
    (selected : route.air ∈ [201,202,203,204])
    (before : b.Earlier ids ds (Point.rank route.air r).val)
    (packages : b.Blocks ids Γ (Point.rank route.air r).val)
    (pending : ∃ arity, b.Pending ids Γ arity)
    (support : PointSupport keep ((b.reading ids).point route.air r name))
    (base : Transfer keep Γ Δ)
    (fresh : Fresh Δ ((b.reading ids).point route.air r name).index)
    (authentic : auth ((b.reading ids).point route.air r name)) :
    let q := (b.reading ids).point route.air r name
    PointStep auth Δ q (publishPoint Δ q) :=
  ((point_checked_before layout setup ok imports member row selected before packages pending).replay
    base support.type support.body).step fresh authentic

/-- Each proof row of a theorem transfers its own proof. Nothing is
assumed about the proof that the history may already hold for it. -/
theorem theorem_transfer_before (layout : History.Layout key) (setup : History.Setup params log)
    (ok : Admitted ids log ds Γ) (imports : Supplies ids log ds b.events)
    (member : a ∈ key.circuit.airs) (row : ActiveRow route a params r out b.events)
    (selected : route.air = 203)
    (before : b.Earlier ids ds (Point.rank route.air r).val)
    (packages : b.Blocks ids Γ (Point.rank route.air r).val)
    (pending : ∃ arity, b.Pending ids Γ arity)
    (support : PointSupport keep ((b.reading ids).point route.air r name))
    (base : Transfer keep Γ Δ)
    (fresh : Fresh Δ ((b.reading ids).point route.air r name).index)
    (authentic : auth ((b.reading ids).point route.air r name)) :
    let q := (b.reading ids).point route.air r name
    PointStep auth Δ q (publishPoint Δ q) :=
  point_transfer_before layout setup ok imports member row (by simp [selected]) before packages
    pending support base fresh authentic

end VLean.K.AxiomSets
