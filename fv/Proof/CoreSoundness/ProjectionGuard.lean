import Spec.CoreSoundness.ProjectionGuard
import Proof.CoreSoundness.Derivations
import ConLeche.Model.Rules.GuardSound
import ConLeche.Model.Rules.OpenKit
import ConLeche.Verify.ProjGuard

set_option autoImplicit false
namespace VLean.CoreSoundness.ProjectionGuardProof
open ConLeche.SetTheory ConLeche.SetModel VLean.Core ConLeche.Model ConLeche.Model.Rules ConLeche.Sem
open ConLeche (ρ₀ σ₀)

private theorem openModel (n : Names) {k d : Nat} {e t : Expr}
    (h : OpenProjectionBinders k d e t) :
    ∃ vs, ConLeche.openPisAtFvars k (term n id e) d = some (vs, term n id t) := by
  induction h with
  | done => exact ⟨[],rfl⟩
  | bind k d a b o t op _ ih =>
    obtain ⟨vs,h⟩ := ih
    rw [instOne op] at h
    exact ⟨_,by simp [term,ConLeche.openPisAtFvars,term] at h ⊢; rw [h]⟩

private theorem fromScope (n : Names) (a : Expr) (d : Nat)
    (h : (term n id a).WScoped d) : Scoped (fun i => i < d) a := by
  induction a generalizing d <;> simp_all [Scoped,term,ConLeche.Expr.WScoped]
  case fvar i t ih =>
    have st := ih i h.2
    exact ⟨fvbBound t st,scopedMono st (fun _ x => Nat.lt_trans x h.1)⟩

private def identity (d : Nat) : World := ⟨fun i => i < d,id,d,fun _ h => h,fun _ _ _ _ h => h⟩

variable {V : Type _} [ConLeche.SetTheory V] {s : Environment} {n : Names} {env : ConLeche.Env}
variable {φ : ConLeche.Name → Nat}

def SortEvidence (m : EnvModel V env) (n : Names) (φ : ConLeche.Name → Nat) (infer red : Expr → Expr → Prop) : Prop :=
  ∀ {a : Expr} {d : Nat}, ProjectionRows.SortFlag infer red a true →
      Scoped (fun i => i < d) a → ∀ σ, Frame d (term n id a) → FvarsOk m.M φ σ (term n id a) →
      WellDenotedTy m.M φ σ ρ₀ (term n id a) → eval m.M φ σ ρ₀ (term n id a) ∈ˢ (univ 0 : V)

theorem rowsWith (m : EnvModel V env) {infer red : Expr → Expr → Prop}
    (sort : SortEvidence m n φ infer red)
    {ctorTy : Expr} {us : List Level} {np i : Nat} {cc : ConLeche.ConstantVal}
    {entry : ConLeche.ProjEntry} {k T : ConLeche.Name} {nc nf : Nat}
    (guard : ProjectionGuard infer red ctorTy us np i)
    (ck : env.find? k = some (.ctorInfo cc nc nf T))
    (ktEq : cc.type = term (declarationNames n cc.levelParams) id ctorTy)
    (nd : cc.levelParams.Nodup) (arity : us.length = cc.levelParams.length)
    (pEq : entry.numParams = np) (idx : entry.idx = i) :
    RowsAt m.M φ entry (us.map (level n)) cc 0 := by
  obtain ⟨raw,plain,guard⟩ := guard
  intro strip j le used zs fit
  rw [idx] at le used
  rw [pEq] at strip used fit ⊢
  obtain ⟨a,b,op,types⟩ := guard j le
  have cvEq := plainView n id cc.levelParams us nd arity plain
  rw [← ktEq] at cvEq
  obtain ⟨vs,opened⟩ := openModel n op
  rw [cvEq] at opened
  have check := types (by
    rcases used with last | earlier
    · exact Or.inl last
    · right
      intro lb
      rw [← ConLeche.structUsedLater_instantiateLevelParams cc.levelParams (us.map (level n)) cc.type,
        show np = (np + j) - j by omega] at earlier
      have count (x : ConLeche.Expr) : ConLeche.structUsedLater x np j = ConLeche.structUsedLater x (np+j) 0 := by
        simp [ConLeche.structUsedLater]
      have rawUse : ConLeche.structUsedLater (cc.type.instantiateLevelParams cc.levelParams (us.map (level n))) np j = true := by
        simpa using earlier
      rw [count,ConLeche.structUsedLater_openPis _ _ opened] at rawUse
      change (term n id b).hasLooseBVarB 0 = true at rawUse
      have h := ConLeche.Expr.hasLooseBVar_eq_false_of_bounded (term n id b)
        (k := 0) (j := 0) (ConLeche.Expr.looseBVarsBounded_iff.mpr (by rw [boundedTerm,lb]; exact Nat.le_refl _)) (Nat.le_refl _)
      rw [ConLeche.Expr.hasLooseBVarB_eq,h] at rawUse
      contradiction)
  obtain ⟨closed,bound⟩ := storedType_closed m.wf ck (us.map (level n))
  have der := (m.const_at ck (us := us.map (level n)) (by simpa [ConLeche.ConstantInfo.toConstantVal] using arity) φ σ₀ ρ₀).1
  obtain ⟨fr,_,placed⟩ := frame_closed (d := 0) (M := m.M) (φ := φ) (σ := σ₀) closed bound
  rw [idx] at strip
  have hs := stripPis_mono strip (show np+j+1 ≤ np+i+1 by omega)
  obtain ⟨frame,ok,_,_,_,dom⟩ := openPisAtFvars_sem (np+j) zs σ₀ opened fr
    (stripPis_mono strip (by omega)) fit.length_eq placed der.1 fit
  obtain ⟨ev,wd⟩ := dom hs _ _ rfl
  obtain ⟨fd,_,_,_,subset,_⟩ := Frame.binder (Or.inr rfl) frame
  rw [Nat.zero_add] at fd
  have hty := WD_piDom_of_fit (np+j) hs der.1 fit
  have eq := ev ρ₀
  have mem := sort check (fromScope n a _ fd.1) _ fd (ok.of_subset subset)
    ⟨(wd ρ₀).mpr hty.1,eq ▸ hty.2⟩
  exact eq ▸ mem

theorem sortEvidence (m : EnvModel V env) (ag : EnvironmentAgreement s n env) :
    SortEvidence m n φ (Infer s) (Red s) := by
  rintro a d ⟨t,u,it,step,hz⟩ sc σ frame ok wd
  let w := identity d
  obtain ⟨ft,ls,sem⟩ := (inferSem (φ := φ) m ag it w sc).1 frame
  have hm := (sem σ ok wd.1).1.of_not_forallE (sortRigid w step)
  rcases hm with pt | ⟨wt,mem⟩
  · exact False.elim (wd.2.ne_pt pt)
  · obtain ⟨_,_,re⟩ := redOr (φ := φ) (m := m) ag w step ft
    obtain ⟨_,eq⟩ := re σ (ok.of_subset ls) wt.1 wt.2.ne_pt
    rw [eq,show term n w.index (.sort u) = .sort (level n u) from rfl,eval_sort,zeroLevel n φ u hz] at mem
    exact mem

theorem rows (m : EnvModel V env) (ag : EnvironmentAgreement s n env)
    {ctorTy : Expr} {us : List Level} {np i : Nat} {cc : ConLeche.ConstantVal}
    {entry : ConLeche.ProjEntry} {k T : ConLeche.Name} {nc nf : Nat}
    (guard : ProjectionGuard (Infer s) (Red s) ctorTy us np i)
    (ck : env.find? k = some (.ctorInfo cc nc nf T))
    (ktEq : cc.type = term (declarationNames n cc.levelParams) id ctorTy)
    (nd : cc.levelParams.Nodup) (arity : us.length = cc.levelParams.length)
    (pEq : entry.numParams = np) (idx : entry.idx = i) :
    RowsAt m.M φ entry (us.map (level n)) cc 0 := by
  exact rowsWith m (sortEvidence m ag) guard ck ktEq nd arity pEq idx
end VLean.CoreSoundness.ProjectionGuardProof
