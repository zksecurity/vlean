import Proof.TermAdmission.PublicSupport
import Proof.TermAdmission.PublicRecords
import Proof.TermAdmission.QuotientSound

set_option autoImplicit false
namespace VLean.TermAdmission
open Core Core.Admission CoreSoundness PublicRename
open ConLeche.SetTheory ConLeche.Model

theorem universeNames_nodup (arity : Nat) : (universeNames arity).Nodup :=
  List.Pairwise.map _ (fun _ _ ne eq => ne (ConLeche.Name.num.inj eq).2) List.nodup_range

theorem universeNames_length (arity : Nat) : (universeNames arity).length = arity := by
  simp [universeNames]

private theorem renameLevelParamAt (n n' : Names) (arity : Nat) (qs : List ConLeche.Name)
    (len : qs.length = arity) (i : Nat) :
    renameParams (universeNames arity) qs ((declarationNames n (universeNames arity)).levelParam i) =
      (declarationNames n' qs).levelParam i := by
  let ps := universeNames arity
  have align : ps.length = qs.length := (universeNames_length _).trans len.symm
  change renameParams ps qs (ps[i]?.getD .anonymous) = qs[i]?.getD .anonymous
  by_cases inside : i < ps.length
  · rw [List.getElem?_eq_getElem inside, List.getElem?_eq_getElem (by omega : i < qs.length)]
    exact renameParams_at (universeNames_nodup _) align inside
  · have off : ConLeche.Name.anonymous ∉ ps := by
      intro mem
      obtain ⟨j,_,eq⟩ := List.mem_map.mp mem
      cases eq
    have miss : ((ps.zip qs).lookup ConLeche.Name.anonymous) = none := List.lookup_eq_none_iff.mpr (by
      intro entry mem
      apply bne_iff_ne.mpr
      intro eq
      have key := List.mem_map_of_mem (f := Prod.fst) mem
      rw [List.map_fst_zip (Nat.le_of_eq align),← eq] at key
      exact off key)
    rw [List.getElem?_eq_none_iff.mpr (by omega : ps.length ≤ i),
      List.getElem?_eq_none_iff.mpr (by omega : qs.length ≤ i)]
    simp only [renameParams,Option.getD_none,miss]

theorem inputTerm_rename {ds Γ} (h : Admits ds Γ) (n : Names) (arity : Nat)
    (qs : List ConLeche.Name) (len : qs.length = arity) {e : Expr}
    (refs : References (fun i => ∃ k, (i,k) ∈ historyEntries ds) e) :
    renameExpr (internalName ds n) (renameParams (universeNames arity) qs)
      (term (declarationNames (inputNames ds) (universeNames arity)) id e) =
    term (declarationNames n qs) id e := by
  apply renameTranslatedTerm (P := fun i => ∃ k, (i,k) ∈ historyEntries ds) _ _ id refs
  · rintro i ⟨k,mem⟩
    change internalName ds n ((inputNames ds).constant i) = n.constant i
    rw [inputNameAt h mem]
    exact internalNameAt h n mem
  · exact renameLevelParamAt _ _ _ _ len

theorem pinnedLiterals {ds Γ} (h : Admits ds Γ) (n : Names)
    (unprotected : NestedUnprotected ds) (pinned : PinnedNames ds n) : LitFixed (internalName ds n) := by
  constructor <;> apply internalNameProtected h n unprotected pinned <;> decide

-- Interpret the source's declared names through the internal history names.
def publicValuation (V : Type _) (ds : List Declaration) (n : Names)
    (M : ConLeche.Name → List Nat → V) : ConLeche.Name → List Nat → V :=
  fun key => M (internalName ds n key)

theorem evalInputTerm (V : Type _) [ConLeche.SetTheory V]
    {ds Γ} (h : Admits ds Γ) (n : Names) (unprotected : NestedUnprotected ds) (pinned : PinnedNames ds n)
    (M : ConLeche.Name → List Nat → V) (arity : Nat) (qs : List ConLeche.Name)
    (len : qs.length = arity) (nd : qs.Nodup) {e : Expr}
    (refs : References (fun i => ∃ k, (i,k) ∈ historyEntries ds) e)
    (defined : (term (declarationNames (inputNames ds) (universeNames arity)) id e).allLevelParamsDefined
      (universeNames arity) = true) (vs : List Nat) :
    ConLeche.Expr.eval (publicValuation V ds n M) (ConLeche.Level.assign (universeNames arity) vs)
        ConLeche.σ₀ ConLeche.ρ₀ (term (declarationNames (inputNames ds) (universeNames arity)) id e) =
      ConLeche.Expr.eval M (ConLeche.Level.assign qs vs) ConLeche.σ₀ ConLeche.ρ₀
        (term (declarationNames n qs) id e) := by
  rw [← inputTerm_rename h n arity qs len refs]
  symm
  apply PublicRename.Expr.eval_rename _ (pinnedLiterals h n unprotected pinned)
    (readsAs_comp (internalName ds n) M) _ _ (universeNames arity) _ _ _ _ defined
  intro p mem
  have align : (universeNames arity).length = qs.length := (universeNames_length _).trans len.symm
  have read := assign_map (renameParams (universeNames arity) qs) (universeNames arity) vs
    (fun p hp q hq same => renameParams_injective (universeNames_nodup _) nd align hp hq same) p mem
  rwa [renameParams_map (universeNames_nodup _) align] at read

end VLean.TermAdmission
