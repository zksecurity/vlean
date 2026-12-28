import Proof.EndToEnd.Readback.Permissions.Assignment
import Proof.EndToEnd.Readback.Reserved.Catalog.Transfer.Terms
import Proof.TermAdmission.PublicTermModel

/-! Recover the exact signature read by the model theorem from a permission.
The public translation uses positional names for universes. Its constant
names are obtained from the admitted history. -/
set_option autoImplicit false
namespace VLean.EndToEnd.Permissions
open Swirl Encoder ReservedNames K.History
open Core Core.Admission CoreSoundness TermAdmission TermAdmission.PublicRename
open ConLeche (Name)
open J0.Encoding (unpack)

variable {params : Array F} {arena : Nat → Vector F 8} {log : J0.Log} {ids : Assignment}
  {ds : List Declaration} {Γ : Core.Families.Context} {p : Permission} {d : Digest} {q : Point}

private theorem permitted_params (p : Permission) :
    let pin := permissionRecord p
    let ps := universeNames pin.levelParams.length
    pin.levelParams.Nodup ∧ .anonymous ∉ pin.levelParams ∧
      renameExpr id (renameParams pin.levelParams ps) pin.type = (pin.atLps ps).type := by
  cases p <;> decide +kernel

private theorem type_mentions (p : Permission) :
    ∀ n ∈ typeNames p, Catalog.within (· != n) (permissionRecord p).type = false := by
  cases p <;> decide +kernel

private theorem parameter (names target : Names) (p : Permission) (i : Nat) :
    let l := (permissionRecord p).levelParams
    let ps := universeNames l.length
    renameParams l ps ((declarationNames names l).levelParam i) =
      (declarationNames target ps).levelParam i := by
  obtain ⟨nd, off, _⟩ := permitted_params p
  let l := (permissionRecord p).levelParams
  let ps := universeNames l.length
  have align : l.length = ps.length := (universeNames_length _).symm
  change renameParams l ps (l[i]?.getD .anonymous) = ps[i]?.getD .anonymous
  by_cases inside : i < l.length
  · rw [List.getElem?_eq_getElem inside, List.getElem?_eq_getElem (by omega : i < ps.length)]
    exact renameParams_at nd align inside
  · have miss : ((l.zip ps).lookup Name.anonymous) = none := List.lookup_eq_none_iff.mpr (by
      intro entry mem
      apply bne_iff_ne.mpr
      intro eq
      have key := List.mem_map_of_mem (f := Prod.fst) mem
      rw [List.map_fst_zip (Nat.le_of_eq align),← eq] at key
      exact off key)
    rw [List.getElem?_eq_none_iff.mpr (by omega : l.length ≤ i),
      List.getElem?_eq_none_iff.mpr (by omega : ps.length ≤ i)]
    simp only [renameParams,Option.getD_none,miss]

theorem within_term {P : Nat → Prop} {e : VLean.Expr} (names : Names)
    (test : Name → Bool) (ref : References P e) (ok : ∀ i, P i → test (names.constant i) = true) :
    Catalog.within test (term names id e) = true := by
  induction e <;> simp_all [term, Catalog.within, References]

def signature (ds : List Declaration) (q : Point) (pin : ConLeche.ConstantVal) : Prop :=
  let cv := inputValue (inputNames ds) q.name q.universes q.type
  q.universes = pin.levelParams.length ∧ cv = pin.atLps cv.levelParams

theorem signature_of_opening (replay : K.ExportCore.SetupReplay arena params log)
    (setup : K.History.Setup params log) (labels : Labels arena ids)
    (perm : PermissionNames log ids) (linked : Recursors.Linked log ids) (pins : Pins.Named params ids)
    (ok : Admitted ids log ds Γ) (opened : PermissionOpening log p d)
    (binding : K.Point.Binding log (K.Judgment.references log ids.slot) (unpack d) q)
    (label : q.name = ids.name q.index) (ref : References (HasType Γ) q.type) :
    q.value = .axiomDecl ∧ signature ds q (permissionRecord p) ∧
      ∀ n ∈ typeNames p, ∀ a, Dependency log p n a → HasType Γ (ids.slot a) := by
  let names : Names := ⟨ids.name, fun _ => .anonymous⟩
  let pin := permissionRecord p
  let ps := universeNames pin.levelParams.length
  have assigned : ∀ n ∈ typeNames p, ∀ a, Dependency log p n a → names.constant (ids.slot a) = n :=
    fun _ _ _ dep => dep.assigned replay setup labels perm linked
  obtain ⟨index,value,arity,ty⟩ := axiom_record setup.good opened assigned binding
  refine ⟨value, ⟨arity, ?_⟩, ?_⟩
  · have eq : q.name = pin.name := label.trans (index ▸ permission_name replay setup perm pins opened)
    have agree : ∀ i, HasType Γ i →
        id ((declarationNames names pin.levelParams).constant i) =
          (declarationNames (inputNames ds) ps).constant i := by
      intro i typed
      obtain ⟨n, mem⟩ := (typeInHistory ok.reaches i).mp typed
      exact (ok.recorded.named mem).trans (inputNameAt ok.reaches mem).symm
    have conv := renameTranslatedTerm agree (parameter names (inputNames ds) p) id ref
    rw [ty, (permitted_params p).2.2] at conv
    dsimp only [inputValue]
    rw [arity,eq,← conv]
    rfl
  · intro n mem a dep
    by_contra absent
    have none := within_term (declarationNames names pin.levelParams) (· != n) ref (by
      intro i typed
      apply bne_iff_ne.mpr
      exact fun he => absent (ids.labels (he.trans (assigned n mem a dep).symm) ▸ typed))
    rw [ty, type_mentions p n mem] at none
    contradiction

end VLean.EndToEnd.Permissions
