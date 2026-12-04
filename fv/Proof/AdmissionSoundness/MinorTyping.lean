import Proof.AdmissionSoundness.FamilyEquation

set_option autoImplicit false
namespace VLean.AdmissionSoundness
open VLean.Core VLean.CoreSoundness VLean.AdmissionRules
open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower

private theorem closePiGenerated (names : Names) (index : Nat → Nat) (xs : List Expr)
    (ds : List ConLeche.Expr) (start : Nat) (body : ConLeche.Expr) (len : xs.length = ds.length)
    (layout : ∀ i x, xs[i]? = some x → ∃ d a, x = .fvar d a ∧ index d = start+i ∧
      ds[i]? = some (term names index a)) :
    closePiAt names index xs body = ConLeche.closeTelescope ds start body := by
  induction xs generalizing ds start with
  | nil => cases ds <;> simp_all [closePiAt,ConLeche.closeTelescope]
  | cons x xs ih =>
    cases ds with
    | nil => simp at len
    | cons h ds =>
      obtain ⟨d,a,rfl,hid,hat⟩ := layout 0 x rfl
      obtain rfl := Option.some.inj hat
      have tail := ih ds (start+1) (by simpa using len) fun i y hy => by
        simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using layout (i+1) y hy
      simp only [Nat.add_zero] at hid
      simpa only [closePiAt,List.foldr_cons,ConLeche.closeTelescope,hid] using
        congrArg (fun e : ConLeche.Expr => ConLeche.Expr.forallE (term names index a) (e.abstract1 start 0)) tail

-- Reindexing a circuit context may leave other free variables above the last
-- field. Evaluation of a closed binder only requires de Bruijn scoping.
theorem evalBoundedPis {V : Type _} [ConLeche.SetTheory V]
    {M : ConLeche.Name → List Nat → V} {φ : ConLeche.Name → Nat}
    (ρ : Nat → V) (ds : List ConLeche.Expr) (σ : Nat → V) (start : Nat) (b : ConLeche.Expr)
    (hd : ∀ a ∈ ds, a.looseBVarsBounded 0 = true) (hb : b.looseBVarsBounded 0 = true) :
    eval M φ σ ρ (ConLeche.closeTelescope ds start b) =
      piTele (openTele M φ ρ σ start ds) (fun xs => eval M φ (setFs σ start xs) ρ b) := by
  induction ds generalizing start σ with
  | nil => rfl
  | cons a xs ih =>
    have tail := fun x hx => hd x (List.mem_cons_of_mem _ hx)
    simp only [ConLeche.closeTelescope,eval_forallE,openTele,piTele_cons]
    congr 1; funext x
    rw [← instE_zero,evalAbstract _ _ _ _ _ (ConLeche.closeTelescope_bounded _ _ _ tail hb),
      ih _ _ tail]
    rfl

-- At a fitting field spine the minor selected in the constructor row returns
-- an element of the motive applied to this constructor, at its result indices.
theorem MinorBinder.applyFields {s : Store} {j : Inputs s} {f : FamilyContext} {k fs m : Cell}
    (minor : MinorBinder s j f k fs m) (decode : ∀ a xs d h b, j.abs a xs d h b → Abs a xs d h b)
    (names : Names) (index : Nat → Nat) (inj : Function.Injective index)
    (start : Nat) (ds : List ConLeche.Expr) (len : (s.terms fs).length = ds.length)
    (layout : ∀ i x, (s.terms fs)[i]? = some x → ∃ d a, x = .fvar d a ∧ index d = start+i ∧
      ds[i]? = some (term names index a)) (doms : ∀ a ∈ ds, a.looseBVarsBounded 0 = true)
    {V : Type _} [ConLeche.SetTheory V] {M : ConLeche.Name → List Nat → V} {φ : ConLeche.Name → Nat}
    (σ ρ : Nat → V) (v : V) (vs : List V) (fit : FitsS (openTele M φ ρ σ start ds) vs)
    (typed : v ∈ˢ eval M φ σ ρ (term names index minor.type)) :
    let read := fun x => eval M φ (setFs σ start vs) ρ (term names index x)
    appList v vs ∈ˢ app (appList (read (s.term f.motive)) (minor.indices.map read))
      (appList (M (names.constant k.val) ((s.universes f.shifted).map (fun u => (level names u).eval φ)))
        ((s.terms f.params ++ s.terms fs).map read)) := by
  let body := Expr.app (minor.indices.foldl .app (s.term f.motive))
    ((s.terms f.params ++ s.terms fs).foldl .app (.const k.val (s.universes f.shifted)))
  have inputBound {abs e xs out} (cl : ClosePi abs e xs out) : e.lbr = 0 := by
    cases cl <;> assumption
  have hb : body.lbr = 0 := inputBound minor.close
  have bounded : (term names index body).looseBVarsBounded 0 := by
    apply ConLeche.Expr.looseBVarsBounded_iff.mpr
    rw [boundedTerm,hb]
    exact Nat.le_refl _
  have closed := closePiEq decode minor.close names index inj
  change _ = closePiAt _ _ _ (term names index body) at closed
  rw [closed,closePiGenerated _ _ _ _ _ _ len layout,evalBoundedPis ρ ds σ start _ doms bounded] at typed
  have mem := appList_mem _ typed fit
  simpa only [body,term,RecursorProof.translateApps,eval_app,eval_mkAppN_appList,eval_const,List.map_map,
    Function.comp_def] using mem

end VLean.AdmissionSoundness
