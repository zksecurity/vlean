import Proof.Families.UniformFields
import Proof.Families.Crest
import Proof.Families.FieldOpening
import Proof.CoreSoundness.Recursor

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem

private theorem getMember {block : List Expr} {i : Nat} {e : Expr}
    (h : Get block i e) : e ∈ block := by
  induction h with
  | get_last => simp
  | get_prev _ _ _ _ _ _ ih => simp [ih]

private theorem targetName {block : List Expr} {i c : Nat} {us : List Level}
    (h : Get block i (.const c us)) (n : Names) : n.constant c ∈ memberNames n block :=
  List.mem_filterMap.mpr ⟨_,getMember h,rfl⟩

private theorem replaceImage {names : List ConLeche.Name} {lps : List ConLeche.Level} {p : Nat}
    {c : ConLeche.Name} {us : List ConLeche.Level} {h : ConLeche.Expr}
    (image : ConLeche.nestCanonSub names lps p c us = some h) :
    h.nestOcc names 0 0 = false := by
  obtain ⟨_,_,_,_,rfl⟩ := ConLeche.nestCanonSub_some image
  rfl

private theorem replacedHitClear {names : List ConLeche.Name} {lps : List ConLeche.Level} {p : Nat}
    {e h : ConLeche.Expr} (hit : e.appHole? (ConLeche.nestCanonSub names lps p) 0 p = some h) :
    h.nestOcc names 0 0 = false := by
  obtain ⟨_,_,image⟩ := ConLeche.Expr.appHole?_some hit
  exact replaceImage image

/-- Uniform parameter occurrences are precisely at applications that the
canonical crest replaces by holes. A constructor's other constants survive,
but no member name remains in a uniformly constrained field. -/
theorem Uniform.crestClear {e : Expr} {block params : List Expr} {us : List Level}
    (h : Uniform e block params us) (n : Names) (index : Nat → Nat) (inj : Function.Injective n.constant)
    (canon : params.map (fun x => (term n index x).eraseFVarTys) = ConLeche.nestPhs params.length) :
    let names := memberNames n block
    let lps := us.map (level n)
    let p := params.length
    ((term n index e).eraseFVarTys.replaceApps (ConLeche.nestCanonSub names lps p) 0 p).nestOcc names 0 0 = false := by
  induction h with
  | uniform_plain e block params us absent =>
    have clear := (occursAfterErase (memberNames n block) _).trans (occurrenceAtRoot n inj index absent)
    dsimp only
    rw [plainDomainUnchanged _ _ _ clear]
    exact clear
  | uniform_target e block params us i app =>
    obtain ⟨c,vs,entry,rfl⟩ := IndApp.appliedAtParams app
    let names := memberNames n block
    let lps := us.map (level n)
    let p := params.length
    have mem : n.constant c ∈ names := targetName entry n
    have idx : ∃ j, names.findIdx? (fun x => x == n.constant c) = some j := by
      cases eq : names.findIdx? (fun x => x == n.constant c) with
      | some j => exact ⟨j,rfl⟩
      | none =>
        have no := List.findIdx?_eq_none_iff.mp eq (n.constant c) mem
        simp at no
    obtain ⟨j,atJ⟩ := idx
    have hit : ConLeche.nestCanonSub names lps p (n.constant c) lps = some (.fvar (p+j) (.sort .zero)) := by
      simp [ConLeche.nestCanonSub,atJ]
    have args : (ConLeche.Expr.mkAppN (.const (n.constant c) lps) (ConLeche.nestPhs p)).phApp? 0 p =
        some (n.constant c,lps) := by
      apply phApp?_mkAppN_params p _ (nestPhs_length _)
      intro i x hx
      have hi := (List.getElem?_eq_some_iff.mp hx).1
      rw [nestPhs_length] at hi
      exact ⟨_,by simpa using Option.some.inj (hx.symm.trans (nestPhs_getElem? hi))⟩
    change ((term n index (apps (.const c us) params)).eraseFVarTys.replaceApps
      (ConLeche.nestCanonSub names lps p) 0 p).nestOcc names 0 0 = false
    unfold apps
    rw [RecursorProof.translateApps,eraseApplication,List.map_map]
    change ((ConLeche.Expr.mkAppN (.const (n.constant c) lps)
      (params.map (fun x => (term n index x).eraseFVarTys))).replaceApps
      (ConLeche.nestCanonSub names lps p) 0 p).nestOcc names 0 0 = false
    rw [canon]
    change ((ConLeche.Expr.mkAppN (.const (n.constant c) lps) (ConLeche.nestPhs p)).replaceApps
      (ConLeche.nestCanonSub names lps p) 0 p).nestOcc names 0 0 = false
    have out := ConLeche.Expr.replaceApps_mkAppN_hit hit args []
    simp only [List.append_nil,List.map_nil] at out
    rw [out]
    rfl
  | uniform_app a b _ _ _ _ _ ha hb =>
    simp only [term,ConLeche.Expr.eraseFVarTys,ConLeche.Expr.replaceFVars,ConLeche.Expr.replaceApps_app]
    split
    · exact replacedHitClear (by assumption)
    · exact Bool.or_eq_false_iff.mpr ⟨ha canon,hb canon⟩
  | uniform_lam => simp_all [term,ConLeche.Expr.eraseFVarTys,ConLeche.Expr.replaceFVars,
      ConLeche.Expr.replaceApps,ConLeche.Expr.nestOcc]
  | uniform_pi => simp_all [term,ConLeche.Expr.eraseFVarTys,ConLeche.Expr.replaceFVars,
      ConLeche.Expr.replaceApps,ConLeche.Expr.nestOcc]
  | uniform_let => simp_all [term,ConLeche.Expr.eraseFVarTys,ConLeche.Expr.replaceFVars,
      ConLeche.Expr.replaceApps,ConLeche.Expr.nestOcc]
  | uniform_proj => simp_all [term,ConLeche.Expr.eraseFVarTys,ConLeche.Expr.replaceFVars,
      ConLeche.Expr.replaceApps,ConLeche.Expr.nestOcc]

end VLean.Core.Families
