import Proof.TermAdmission.OrdinaryLayout
import ConLeche.Model.Fold

set_option autoImplicit false
namespace VLean.TermAdmission.Ordinary
open Core Core.Admission CoreSoundness
open ConLeche.Model ConLeche.Sem ConLeche.SetTheory

private theorem namesOf {xs : List Declaration} (ord : OnlyPoints xs) {i : Nat} {n : ConLeche.Name}
    (h : canonical xs i = some n) : n ∉ Reserved.protectedNames := by
  induction xs with
  | nil => contradiction
  | cons d xs ih =>
    obtain ⟨p,rfl,good⟩ := ord d (.head _)
    change (match ([(p.index,p.name)] : List (Nat × ConLeche.Name)).lookup i with
      | some n => if Reserved.pointMatches (canonical xs) p then some n else none
      | none => canonical xs i) = some n at h
    by_cases id : p.index = i
    · simp [List.lookup,id] at h
      exact h.2 ▸ good
    · apply ih (fun d hd => ord d (.tail _ hd))
      simpa [List.lookup,beq_eq_false_iff_ne.mpr (Ne.symm id)] using h

private structure State (V : Type _) [ConLeche.SetTheory V] (xs : List Declaration) (Γ : Families.Context)
    (a : Nat → List Nat → V) where
  env : ConLeche.Env
  model : EnvModel V env
  off : OffBase env model.M
  cover : LfpCover model []
  layout : Layout Γ xs
  stored : ∀ p, Declaration.point p ∈ xs → env.find? (names.constant p.index) = some (info p)
  vacant : ∀ i, Fresh Γ i → env.find? (names.constant i) = none
  resolved : ∀ p, Declaration.point p ∈ xs → ∀ v, p.value.body? = some v →
    (template p v).constsResolve env
  values : ∀ p, Declaration.point p ∈ xs → ∀ vs, vs.length = p.universes →
    model.M (names.constant p.index) vs = match p.value.body? with
      | none => a p.index vs
      | some v => evaluate V model.M names (formals p) vs v

private theorem State.interp {V : Type _} [ConLeche.SetTheory V] {xs Γ a}
    (s : State V xs Γ a) (ord : OnlyPoints xs) : Interprets V xs names s.env s.model a := by
  refine ⟨fun _ _ h pin => ((namesOf ord h) pin).elim,
    fun i j h => (ConLeche.Name.num.inj h).2,?_,?_,?_⟩
  · intro b hb; obtain ⟨_,h,_⟩ := ord _ hb; contradiction
  · intro q hq; obtain ⟨_,h,_⟩ := ord _ hq; contradiction
  · intro p hp
    refine ⟨info p,s.stored p hp,?_,?_,?_⟩ <;> rw [infoVal]
    · exact formalLength p
    · rfl
    · exact s.values p hp

private theorem initial (V : Type _) [ConLeche.SetTheory V] (a : Nat → List Nat → V) :
    Nonempty (State V [] empty a) := by
  refine ⟨⟨.empty,EnvModel.base,fun _ _ => rfl,lfpCover_empty EnvModel.base_lfpBlocks,
    emptyLayout,?_,fun _ _ => rfl,?_,?_⟩⟩ <;> intros <;> contradiction

private theorem extend {V : Type _} [ConLeche.SetTheory V] {Γ after : Families.Context} {p : Point}
    {xs a auth} (prior : State V xs Γ a) (step : PointStep auth Γ p after)
    (ord : OnlyPoints (.point p :: xs)) (real : Realizers V (.point p :: xs) a) :
    Nonempty (State V (.point p :: xs) after a) := by
  have priorOrd : OnlyPoints xs := fun _ h => ord _ (.tail _ h)
  obtain ⟨_,hp,good⟩ := ord _ (.head _)
  obtain rfl := Declaration.point.inj hp
  have ag := agreements prior.layout prior.stored (declarationNames names (formals p)).levelParam
  have inh (h : p.value = .axiomDecl) (vs : List Nat) (len : vs.length = (formals p).length) :=
    real [] p xs rfl h names prior.env prior.model (prior.interp priorOrd) _ vs
      (formalDistinct p) (formalLength p) (len.trans (formalLength p))
  cases step with
  | admit fresh authentic closed u formation body isProp =>
    have step : PointStep auth Γ p (publishPoint Γ p) := .admit fresh authentic closed u formation body isProp
    have old := prior.vacant p.index fresh
    obtain ⟨m,agree,off,cov,_,atNew⟩ := installPoint step names (formals p) (formalLength p)
      (PointInstallName.numeric p.index) prior.model ag old prior.off prior.cover (a p.index) inh
    let E := prior.env.consC (info p)
    have lift {x : Point} (hx : Declaration.point x ∈ xs) :
        E.find? (names.constant x.index) = some (info x) := by
      have hit := prior.stored x hx
      have no : (info p).name ≠ names.constant x.index := by
        intro h; rw [← h,infoName,old] at hit; contradiction
      exact (find?_consC_ne no).trans hit
    refine ⟨⟨E,m,off,cov,layoutStep prior.layout p good,?_,?_,?_,?_⟩⟩
    · intro x hx
      rcases List.mem_cons.mp hx with eq | earlier
      · obtain rfl := Declaration.point.inj eq
        rw [← infoName]; exact ConLeche.Env.find?_cons_self _ _
      · exact lift earlier
    · intro i untyped
      have ne : p.index ≠ i := fun h => untyped p.universes p.type 0 (.inr ⟨h.symm,rfl,rfl⟩)
      have same : (info p).name ≠ names.constant i := fun eq => ne (ConLeche.Name.num.inj ((infoName p).symm.trans eq)).2
      exact (find?_consC_ne same).trans (prior.vacant _ (fun u t q h => untyped u t q (.inl h)))
    · intro x hx v hv
      apply ConLeche.Expr.constsResolve_mono
      rcases List.mem_cons.mp hx with eq | earlier
      · obtain rfl := Declaration.point.inj eq
        exact AdmissionSoundness.closedCheckResolves prior.model ag.environment
          (body _ hv).2.choose_spec.1 (body _ hv).1.1
      · exact prior.resolved x earlier v hv
    · intro x hx vs len
      rcases List.mem_cons.mp hx with eq | earlier
      · obtain rfl := Declaration.point.inj eq
        have out := atNew vs
        cases h : x.value.body? <;> simpa [h,valueLeaf,evaluate] using out
      · have hit := prior.stored x earlier
        rw [← congrFun (agree _ (Option.isSome_iff_exists.mpr ⟨_,hit⟩)) vs, prior.values x earlier vs len]
        cases h : x.value.body? with
        | none => rfl
        | some v => exact eval_congr_M agree _ (prior.resolved x earlier v h)

private theorem construct {V : Type _} [ConLeche.SetTheory V] {xs Γ} (h : Admits xs Γ)
    (ord : OnlyPoints xs) (a : Nat → List Nat → V) (real : Realizers V xs a) : Nonempty (State V xs Γ a) := by
  induction h with
  | empty => exact initial V a
  | point prev fresh step ih =>
    obtain ⟨s⟩ := ih (fun d h => ord d (.tail _ h)) (fun later p prior layout => real (_ :: later) p prior (congrArg (_ :: ·) layout))
    exact extend s step ord real
  | quotient => obtain ⟨_,eq,_⟩ := ord _ (.head _); contradiction
  | family => obtain ⟨_,eq,_⟩ := ord _ (.head _); contradiction

theorem publishedTypes {V : Type _} [ConLeche.SetTheory V] {Γ : Families.Context} {n E}
    (m : EnvModel V E) (ag : EnvironmentAgreement Γ.1 n E) : PublishedTypes V Γ n E m := by
  intro i u t q ht
  obtain ⟨ci,hit,len,_,ty⟩ := ag.typeLookup _ _ _ _ ht
  refine ⟨ci,hit,len,ty,fun vs h => ?_⟩
  have mem := (m.const_ty _ ci hit vs (h.trans len.symm)).2
  rw [ty] at mem
  exact mem

theorem sound {V : Type _} [ConLeche.SetTheory V] {Γ : Families.Context} (h : Admitted Γ)
    (ord : OnlyPoints h.declarations) (a : Nat → List Nat → V) (real : Realizers V h.declarations a) :
    ∃ (n : Names) (E : ConLeche.Env) (m : EnvModel V E), Interprets V h.declarations n E m a ∧
      PublishedTypes V Γ n E m ∧ (∀ φ r, Recursive.FullClaims V Γ.1 Γ.2 n E m φ r) ∧
      ∀ e : Expr, e.fvb = 0 → ¬Checked.Check Γ.1 Γ.2 e (.pi (.sort .zero) (.bvar 0)) := by
  obtain ⟨s⟩ := construct h.reaches ord a real
  have ag := agreements s.layout s.stored names.levelParam
  exact ⟨names,s.env,s.model,s.interp ord,publishedTypes s.model ag.environment,
    fun φ r => CoreSoundness.soundness V _ _ names _ s.model φ ag r,
    noUniversalRecursiveProof V _ _ names _ s.model ag.environment ag.projection ag.projectionBodies
      ag.structureEta ag.recursor ag.recursorDomain ag.recursorK ag.quotientLift ag.quotientInd⟩

end VLean.TermAdmission.Ordinary
