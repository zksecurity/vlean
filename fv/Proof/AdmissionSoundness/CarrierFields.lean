import Proof.AdmissionSoundness.FieldValues
import Proof.AdmissionSoundness.SealedCarrier

set_option autoImplicit false
namespace VLean.AdmissionSoundness
open VLean.Core VLean.CoreSoundness VLean.AdmissionRules
open ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower

variable {V : Type _} [ConLeche.SetTheory V]

-- The terminal of a constructor changes from a member application to a
-- hole. Its field telescope reads only the common, member-free domains.
private theorem domainValues {E : ConLeche.Env} {M M' : ConLeche.Name → List Nat → V}
    {names : List ConLeche.Name} (agree : AgreeOff E names M M') (φ : ConLeche.Name → Nat)
    {σ τ : Nat → V} {d : Nat} (frame : ∀ i, i < d → σ i = τ i)
    {n : Nat} {C B r t : ConLeche.Expr} {ds : List ConLeche.Expr}
    (left : C.stripPis n = some (ds,r)) (right : B.stripPis n = some (ds,t))
    (scope : B.fvarsBelow d) (res : ∀ a ∈ ds, a.constsResolve E = true) (clear : ∀ a ∈ ds, a.nestOcc names 0 0 = false)
    (ρ : Nat → V) : evalTele M φ σ n ρ C = evalTele M' φ τ n ρ B := by
  induction n generalizing C B ds ρ with
  | zero => rfl
  | succ n ih =>
    cases C <;> try contradiction
    case forallE a c =>
      cases B <;> try contradiction
      case forallE b e =>
        simp only [ConLeche.Expr.stripPis,Option.map_eq_some_iff] at left right
        obtain ⟨⟨xs,R⟩,hc,h⟩ := left
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
        obtain ⟨⟨ys,T⟩,hb,h⟩ := right
        obtain ⟨h,rfl⟩ := Prod.mk.inj h
        cases h
        simp only [evalTele]
        rw [eval_congr_off agree ρ (res _ List.mem_cons_self) (clear _ List.mem_cons_self),eval_congr_σ frame ρ scope.1]
        congr 1
        funext x
        exact ih hc hb scope.2 (fun a ha => res a (List.mem_cons_of_mem _ ha)) (fun a ha => clear a (List.mem_cons_of_mem _ ha)) _

-- The model of the prefix builds the carrier. The field checks are read
-- in the model containing the former. Their equality holds for all hole
-- assignments and also at zero-valued instances of polymorphic families.
theorem carrierFieldBound {E : ConLeche.Env} {M M' : ConLeche.Name → List Nat → V}
    (p : ConLeche.BlockShape) (isorts : List (List ConLeche.Level)) (c k : Nat)
    (agree : AgreeOff E p.memberNames M M') (φ : ConLeche.Name → Nat)
    (ps hs : List V) (fitLength : ps.length = p.nP)
    {n : Names} {index : Nat → Nat} {params fs fd : List VLean.Expr} {B : ConLeche.Expr}
    (np : params.length = p.nP) (nf : fs.length = (blkCtor p c k).2)
    (opening : FieldOpeningAt n index params fs fd B)
    {ds : List ConLeche.Expr} {r t : ConLeche.Expr}
    (crest : (blkCrest p c k).stripPis (blkCtor p c k).2 = some (ds,r))
    (body : B.stripPis (blkCtor p c k).2 = some (ds,t))
    (scope : B.fvarsBelow p.nP) (res : ∀ a ∈ ds, a.constsResolve E = true)
    (clear : ∀ a ∈ ds, a.nestOcc p.memberNames 0 0 = false)
    (small : TeleIn (p.resSort.eval φ) (teleOfDom (fun i xs _ => eval M' φ (fun k => (ps ++ xs).getD k empty) ConLeche.ρ₀
      (term n index (fd.getD i (.sort .zero)))) [] 0 fd.length [])) :
    TeleIn (p.resSort.eval φ) ((BlockData.ofRun M p isorts).fields φ c k ps hs) := by
  have hb := fieldOpeningSmall n index opening M' φ ps (fitLength.trans np.symm) (np.symm ▸ scope) _ small
  rw [nf] at hb
  have frame (i : Nat) (hi : i < p.nP) : crestVal ps hs i = ps.getD i empty := crestVal_lt (fitLength.symm ▸ hi)
  change TeleIn _ (evalTele M φ (crestVal ps hs) (blkCtor p c k).2 ConLeche.ρ₀ (blkCrest p c k))
  rw [domainValues agree φ frame crest body scope res clear]
  exact hb

end VLean.AdmissionSoundness
