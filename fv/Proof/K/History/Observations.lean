import Proof.K.History.Addresses
import Proof.K.History.Closure
import Proof.K.History.Locality

/-! Transport of the two kinds of exports to an earlier consumer
with additional observations at untyped slots. -/

set_option autoImplicit false
namespace VLean.K.History
open Swirl Core Core.Admission TermAdmission J0 Expressions ExportCore
open Core.Families (Context)
open CoreSoundness.Locality (Kept)
open private declaration_tag from Proof.K.History.Addresses

variable {Γ Δ : Context} {ids : Assignment} {log : Log} {ds : List Declaration}
  {key : OracleCircuit} {params : Array F} {a : Air} {r : Frame} {route : Route}
  {out events : List Event}

theorem declaration_agrees (layout : Layout key) (setup : Setup params log)
    (member : a ∈ key.circuit.airs) (active : ActiveRow route a params r out events)
    (compress : UnitCompressLogged log events)
    (decl : route.air ∉ [37,39,41,43,45]) (ok : Admitted ids log ds Γ)
    (ag : Agrees Γ Δ) {refs : Expressions.References}
    (entry : Judgment.EntryMeaning Γ refs log (route.entry params r)) :
    Judgment.EntryMeaning Δ refs log (route.entry params r) := by
  constructor
  · intro _ k x y opened
    obtain ⟨_, fact, _, addr⟩ := opened
    have eq : Slot.Kind.tag log (route.entry params r).address = 57 := by
      rw [Slot.Kind.tag, blocks_of_absorb setup.good addr]
      rfl
    have allowed := declaration_tag layout setup member active compress decl
    rw [eq] at allowed
    exact absurd allowed (by decide)
  · intro u digest h
    have old := entry.type h
    exact ag.constType _ _ _ _ ⟨_, _, _, old⟩ old
  · intro u ty digest h
    have old := entry.value h
    exact ag.constValue _ _ _ ((owned ok.reaches).1.constValue _ _ _ old) old

theorem judgment_agrees (closed : CoreSoundness.Locality.Closed Γ.1 Γ.2 (HasType Γ)) (ag : Agrees Γ Δ)
    {k : Nat} {x y : VLean.Expr} (hx : Kept (HasType Γ) x) (hy : Kept (HasType Γ) y)
    (holds : Judgment.Holds Γ k x y) : Judgment.Holds Δ k x y := by
  unfold Judgment.Holds at *
  split at holds <;> first
    | exact (Locality.replayChecked closed ag (f := .check x y) holds hx).2
    | exact (Locality.replayChecked closed ag (f := .infer x y) holds hx).2
    | exact (Locality.replayChecked closed ag (f := .red x y) holds hx).2
    | exact (Locality.replayChecked closed ag (f := .defeq x y true) holds ⟨hx, hy⟩).2
    | contradiction

theorem fact_agrees (closed : CoreSoundness.Locality.Closed Γ.1 Γ.2 (HasType Γ)) (ag : Agrees Γ Δ)
    {e : Entry} {d : K.Point.Reading} {read : Digest → VLean.Expr}
    (good : ¬Bad log) (exp : Judgment.Exported log events e)
    (operands : Judgment.ReadsOperands d read events)
    (kept : ∀ i, Kept (HasType Γ) (d.expr i))
    (meaning : Judgment.Meaning Γ read log e) : Judgment.Meaning Δ read log e := by
  obtain ⟨_, _, _, x, y, _, _, _, opened, left, right, _⟩ := exp
  intro k a b later
  have old := meaning later
  obtain ⟨rfl, rfl, rfl⟩ := opened.unique good later
  rw [operands left, operands right] at old ⊢
  exact judgment_agrees closed ag (kept x) (kept y) old

end VLean.K.History
