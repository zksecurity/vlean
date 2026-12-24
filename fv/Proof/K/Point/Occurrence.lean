import Proof.K.Point.Prefix

/-! Slot identity within one batch. Different provider registers or rows
can justify the same declaration lookup. Their term-level point and its
rank are determined by the common slot record. -/

set_option autoImplicit false
namespace VLean.K.Point
open Swirl Core.Admission Expressions ExportCore
open private point_routes from Proof.K.Point.Opening

structure Occurrence (key : OracleCircuit) (params : Array F) (events : List Event) where
  route : Route
  air : Air
  frame : Frame
  out : List Event
  member : air ∈ key.circuit.airs
  active : ActiveRow route air params frame out events
  point : route.air ∈ [201,202,203,204]

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Reading} {prior : List Declaration} {limit : Nat}

namespace Occurrence

def id (row : Occurrence key params events) : F := cell row.frame.cur row.route.occurrence

def time (row : Occurrence key params events) : Nat := (rank row.route.air row.frame).val

def decl (row : Occurrence key params events) (d : Reading) : ConLeche.Name → Core.Admission.Point :=
  d.point row.route.air row.frame

def Represented (row : Occurrence key params events) (d : Reading) (prior : List Declaration) : Prop :=
  ∃ p, Declaration.point p ∈ prior ∧ p.index = (row.decl d p.name).index ∧
    p.universes = (row.decl d p.name).universes ∧ p.type = (row.decl d p.name).type ∧
    p.value.published? = (row.decl d p.name).value.published?

theorem Represented.weaken {row : Occurrence key params events} {later : List Declaration}
    (h : row.Represented d prior) (inc : prior ⊆ later) : row.Represented d later := by
  obtain ⟨p, mem, fields⟩ := h
  exact ⟨p, inc mem, fields⟩

theorem id_mem (row : Occurrence key params events) (checks : Checks key)
    (batch : Batch key params pvs heights traces events) :
    row.id ∈ events.flatMap (fun e => e.1.2) := by
  obtain ⟨_, _, _, _, _, slot, _⟩ :=
    (slot_fields checks batch row.member row.active row.point).record
  exact List.mem_flatMap.mpr ⟨_, slot, List.mem_cons_self⟩

private def decoded (d : Reading) (i tag u t v : F) (name : ConLeche.Name) :
    Core.Admission.Point :=
  ⟨d.slot i, name, u.val, d.expr t,
    if tag = 0 then .axiomDecl else if tag = 1 then .definition (d.expr v)
    else if tag = 2 then .theoremDecl (d.expr v) else .opaqueDecl (d.expr v)⟩

set_option maxRecDepth 4096 in
private theorem slot (row : Occurrence key params events)
    (checks : Checks key) (batch : Batch key params pvs heights traces events) :
    ∃ k u t v hv axs q rest,
      ((7, row.id :: k :: u :: t :: v :: hv :: axs :: q :: rest), (1 : F)) ∈ events ∧
      row.time = q.val ∧ ∀ d, row.decl d = decoded d row.id k u t v := by
  obtain ⟨k, v, hv, axs, rest, req, tag, body⟩ :=
    (slot_fields checks batch row.member row.active row.point).record
  refine ⟨_, _, _, _, _, _, _, _, req, rfl, ?_⟩
  intro d
  rw [tag, body]
  rcases row with ⟨route, air, r, out, member, h, point⟩
  rcases point_routes h.listed point with rfl | rfl | rfl | rfl <;> funext name <;> rfl

theorem agree (x y : Occurrence key params events) (checks : Checks key)
    (batch : Batch key params pvs heights traces events) (same : x.id = y.id) :
    x.time = y.time ∧ ∀ d, x.decl d = y.decl d := by
  obtain ⟨_, _, _, _, _, _, _, _, xs, xt, xd⟩ := x.slot checks batch
  obtain ⟨_, _, _, _, _, _, _, _, ys, yt, yd⟩ := y.slot checks batch
  rw [same] at xs
  obtain ⟨_, balance, ext⟩ := batch.balance
  have eq := Stores.lookup_agree batch.decoded batch.stores batch.evaluation balance ext
    (by decide) xs ys
  simp only [List.cons.injEq] at eq
  obtain ⟨rfl, rfl, rfl, rfl, _, _, rfl, _⟩ := eq
  exact ⟨xt.trans yt.symm, fun d => by rw [xd, yd, same]⟩

theorem Represented.transfer {x y : Occurrence key params events}
    (h : x.Represented d prior) (equal : x.decl d = y.decl d) : y.Represented d prior := by
  unfold Represented at h
  rw [equal] at h
  exact h

end Occurrence

theorem inPrefix_iff : InPrefix key params events d prior limit ↔
    ∀ x : Occurrence key params events, x.time < limit → x.Represented d prior := by
  constructor
  · intro h x lt
    exact h x.member x.active x.point lt
  · intro h route a r out mem live point lt
    exact h ⟨route, a, r, out, mem, live, point⟩ lt

end VLean.K.Point
