import Proof.EndToEnd.Readback.Permissions.Signature
import Proof.EndToEnd.Readback.Permissions.Records
import Proof.EndToEnd.Readback.Reserved.Points
import Proof.K.AxiomSets.Points

/-! A permitted axiom whose type is checked over an admitted history is
a standard axiom of that history. An address match alone would leave the
records of the prerequisite families unchecked. -/
set_option autoImplicit false
namespace VLean.EndToEnd.Permissions
open Swirl Encoder ReservedNames K.History
open Core Core.Admission TermAdmission
open J0.Encoding (unpack)

variable {key : OracleCircuit} {params : Array F} {arena : Nat → Vector F 8} {log : J0.Log}
  {ids : Assignment} {ds : List Declaration} {Γ : Core.Families.Context} {p : Permission}
  {d : Digest} {q : Point} {claim : Claim} {a : J0.Digest}

theorem standard_of_opening (replay : K.ExportCore.SetupReplay arena params log)
    (layout : Layout key) (setup : K.History.Setup params log) (checks : Batch.PackageChecks key)
    (labels : Labels arena ids) (perm : PermissionNames log ids)
    (linked : Recursors.Linked log ids) (pins : Pins.Named params ids)
    (retain : Retains key params ids log) (ok : Admitted ids log ds Γ)
    (opened : PermissionOpening log p d)
    (binding : K.Point.Binding log (K.Judgment.references log ids.slot) (unpack d) q)
    (label : q.name = ids.name q.index) (ref : References (HasType Γ) q.type) :
    StandardAxiom ds q := by
  obtain ⟨value, sig, typed⟩ :=
    signature_of_opening replay setup labels perm linked pins ok opened binding label ref
  have names : ∀ n a, Dependency log p n a → ids.name (ids.slot a) = n :=
    fun _ _ dep => dep.assigned replay setup labels perm linked
  refine ⟨value, ?_⟩
  cases p with
  | propext =>
    exact .inl ⟨sig, propext_records layout setup checks ok.reaches ok.recorded
      (ok.placements retain) opened names typed⟩
  | choice =>
    exact .inr (.inl ⟨sig, choice_records layout setup checks ok.reaches ok.recorded
      (ok.placements retain) opened names (typed _ (by decide))⟩)
  | quotSound =>
    have name : q.name = ConLeche.quotSoundName := label.trans (binding.index ▸
      permission_name replay setup perm pins opened)
    refine .inr (.inr ⟨name, ?_⟩)
    rw [sound_pinned replay setup.functional opened] at binding
    exact ReservedPoints.quotSound_matches replay setup.good labels ok binding name
      ⟨ref, by rw [value]; simp [K.Point.bodies]⟩

theorem standard_of_permitted (replay : K.ExportCore.SetupReplay arena params log)
    (layout : Layout key) (setup : K.History.Setup params log) (checks : Batch.PackageChecks key)
    (labels : Labels arena ids) (perm : PermissionNames log ids)
    (linked : Recursors.Linked log ids) (pins : Pins.Named params ids)
    (retain : Retains key params ids log) (ok : Admitted ids log ds Γ)
    (allowed : K.AxiomSets.Permitted log claim a)
    (binding : K.Point.Binding log (K.Judgment.references log ids.slot) a q)
    (label : q.name = ids.name q.index) (ref : References (HasType Γ) q.type) :
    StandardAxiom ds q := by
  obtain ⟨_,_,_,opened,rfl⟩ := allowed
  exact standard_of_opening replay layout setup checks labels perm linked pins retain ok
    opened binding label ref

end VLean.EndToEnd.Permissions
