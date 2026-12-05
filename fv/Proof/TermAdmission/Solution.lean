import Proof.TermAdmission.SequentialHistory
import Proof.TermAdmission.ProtectedPoints
import Spec.TermAdmission.Semantics
import Proof.CoreSoundness.RecursorConversion
import ConLeche.SetTheory.Derive.Univ

set_option autoImplicit false
namespace VLean.TermAdmission
open Core Core.Admission CoreSoundness

private theorem installableProtected {xs : List Declaration} {Γ : Context} (h : Admits xs Γ) :
    ∀ p, Declaration.point p ∈ xs → p.name ∈ Reserved.protectedNames → PointInstallName p.name := by
  induction h with
  | empty => intro p mem; cases mem
  | @point prior before after d previous names step ih =>
    intro p mem protectedName
    rcases List.mem_cons.mp mem with eq | mem
    · obtain rfl := Declaration.point.inj eq
      have authenticated : Reserved.pointMatches (canonical prior) p = true := by
        cases step with | admit _ auth => exact auth protectedName
      have supported : p.name ∈ [ConLeche.Name.str .anonymous "optParam", .str .anonymous "autoParam",
          .str .anonymous "outParam", .str .anonymous "semiOutParam", ConLeche.eagerReduceName] := by
        apply Classical.byContradiction
        intro absent
        simp only [List.mem_cons,List.mem_nil_iff,or_false,not_or] at absent
        have noRecord : Reserved.record p.name = none := by
          simp [Reserved.record,absent.1,absent.2.2.1,absent.2.2.2.1,absent.2.2.2.2]
        simp [Reserved.pointMatches,noRecord] at authenticated
      exact PointInstallName.wrapper supported
    · exact ih p mem protectedName

theorem soundness (V : Type _) [ConLeche.SetTheory V] (Γ : Context) (h : Admitted Γ)
    (ax : Sequential V h.declarations.reverse [] (fun _ _ => ConLeche.SetTheory.empty)) :
    ∃ (a : Nat → List Nat → V) (n : Names) (E : ConLeche.Env) (m : ConLeche.Model.EnvModel V E),
      Interprets V h.declarations n E m a ∧ PublishedTypes V Γ n E m ∧
      CoreSoundness.Agreements Γ.1 Γ.2 n E ∧
      (∀ φ r, CoreSoundness.FullClaims V Γ.1 Γ.2 n E m φ r) ∧
      ∀ e : Expr, e.fvb = 0 → ¬Core.Check Γ.1 Γ.2 e (.pi (.sort .zero) (.bvar 0)) := by
  obtain ⟨a,⟨s⟩⟩ := buildSequentialHistory h.reaches ax (installableProtected h.reaches)
  exact ⟨a,_,s.env,s.model,s.interprets,s.claims.1,s.agreements,s.claims.2⟩

open ConLeche.Model
open ConLeche.SetTheory hiding empty

private theorem admitAxiom {prior : List Declaration} {before : Context}
    (prev : Admits prior before) (p : Point) (ax : p.value = .axiomDecl)
    (names : NewNames prior (.point p)) (fresh : Fresh before p.index)
    (ordinary : p.name ∉ Reserved.protectedNames) (closed : Closed p.universes p.type)
    {u : Level} (formed : HasSort before p.type u) :
    Admits (.point p :: prior) (publishPoint before p) := by
  apply Admits.point prev names
  exact .admit fresh (fun h => (ordinary h).elim) closed u formed
    (by intro v h; simp [ax,PointValue.body?] at h)
    (by intro proof h; simp [ax] at h)

private theorem sortCheck (Γ : Context) (u : Level) :
    Core.Check Γ.1 Γ.2 (.sort u) (.sort (.succ u)) :=
  Recursive.baseFull (.check_sort _ ⟨rfl,rfl⟩)

/-- The choice for P allows a later choice at the dependent axiom h. -/
theorem dependentAxiomsWitness (V : Type _) [ConLeche.SetTheory V] :
    let P : Point := ⟨0,.str .anonymous "P",0,.sort .zero,.axiomDecl⟩
    let h : Point := ⟨1,.str .anonymous "h",0,.const 0 [],.axiomDecl⟩
    ∃ (Γ : Context) (run : Admitted Γ), run.declarations = [.point h,.point P] ∧
      Sequential V run.declarations.reverse [] (fun _ _ => ConLeche.SetTheory.empty) := by
  let P : Point := ⟨0,.str .anonymous "P",0,.sort .zero,.axiomDecl⟩
  let h : Point := ⟨1,.str .anonymous "h",0,.const 0 [],.axiomDecl⟩
  let B := publishPoint empty P
  have Pname : P.name ∉ Reserved.protectedNames := by decide
  have hname : h.name ∉ Reserved.protectedNames := by decide
  have pStep : Admits [.point P] B :=
    admitAxiom .empty P rfl (by simp [NewNames]) (fun _ _ _ h => h.elim) Pname ⟨rfl,rfl,by decide⟩
      ⟨_,sortCheck empty .zero,.inl rfl⟩
  have hCheck : Core.Check B.1 B.2 h.type (.sort .zero) :=
    Recursive.baseFull (.check_const 0 0 0 [] _ _ rfl (.inr ⟨rfl,rfl,rfl⟩)
      (.linsts_skip _ _ rfl rfl) ⟨rfl,rfl⟩)
  have last : Admits [.point h,.point P] (publishPoint B h) :=
    admitAxiom pStep h rfl (by simp [NewNames,Declaration.constants,P,h] <;> decide)
      (by rintro _ _ _ (old | ⟨same,_⟩) <;> contradiction) hname ⟨rfl,rfl,by decide⟩
      ⟨_,hCheck,.inl rfl⟩
  refine ⟨_,⟨_,last⟩,rfl,?_⟩
  change Sequential V [.point P,.point h] [] _
  unfold Sequential
  dsimp only [P,PointValue.body?,Option.isNone]
  simp only [ite_true]
  intro n E m interp
  refine ⟨fun _ => unitSet,?_,?_⟩
  · intro ps vs _ _ _
    change (unitSet : V) ∈ˢ univ 0
    exact unitSet_mem_univ 0
  unfold Sequential
  dsimp only [h,PointValue.body?,Option.isNone]
  simp only [ite_true]
  intro n' E' m' interp'
  obtain ⟨ci,hit,len,ty,value⟩ := interp'.2.2 P (.head _)
  have val : m'.M (n'.constant 0) [] = unitSet := value [] rfl
  refine ⟨fun _ => pt,?_,trivial⟩
  intro ps vs nd len arity
  change (pt : V) ∈ˢ m'.M (n'.constant 0) []
  rw [val]
  exact pt_mem_unitSet

/-- A type can pass admission as an axiom while having no possible value. -/
theorem universalAxiomCounterexample (V : Type _) [ConLeche.SetTheory V] :
    let bad : Point := ⟨0,.str .anonymous "Bad",0,.pi (.sort .zero) (.bvar 0),.axiomDecl⟩
    ∃ (Γ : Context) (run : Admitted Γ), run.declarations = [.point bad] ∧
      ¬ Sequential V run.declarations.reverse [] (fun _ _ => ConLeche.SetTheory.empty) := by
  let bad : Point := ⟨0,.str .anonymous "Bad",0,.pi (.sort .zero) (.bvar 0),.axiomDecl⟩
  have name : bad.name ∉ Reserved.protectedNames := by decide
  have formed : HasSort empty bad.type .zero :=
    ⟨_,Recursive.baseFull (.check_pi _ _ _ _ _ 0 _ _ _ (by decide)
      (.inst_var 0 _ _ _ rfl (by decide) (by decide) (.get_last [] _ _ rfl))
      (sortCheck empty .zero) (.inl rfl)
      (Recursive.baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) (.inl rfl)
      (.limax_zero_r _) ⟨rfl,rfl⟩),.inl rfl⟩
  have step : Admits [.point bad] (publishPoint empty bad) :=
    admitAxiom .empty bad rfl (by simp [NewNames]) (fun _ _ _ h => h.elim)
      name ⟨rfl,rfl,by decide⟩ formed
  refine ⟨_,⟨_,step⟩,rfl,?_⟩
  change ¬ Sequential V [.point bad] [] _
  unfold Sequential
  dsimp only [bad,PointValue.body?,Option.isNone]
  simp only [ite_true]
  intro impossible
  let n : Names := ⟨.num .anonymous,.num .anonymous⟩
  let m : EnvModel V .empty := EnvModel.base
  let s := HistoryModel.empty (n := n) (fun _ _ eq => (ConLeche.Name.num.inj eq).2)
    (fun _ _ => ConLeche.SetTheory.empty) m (lfpCover_empty EnvModel.base_lfpBlocks)
  obtain ⟨v,member,_⟩ := impossible n .empty m s.interprets
  have every := member [] [] List.nodup_nil rfl rfl
  change v [] ∈ˢ ConLeche.SetModel.piV (univ 0) (fun x : V => x) at every
  exact not_mem_empty _ (ConLeche.SetModel.app_mem_piV every (empty_mem_univ 0))

theorem protectedPointWitness (V : Type _) [ConLeche.SetTheory V] (k : ConLeche.Name)
    (supported : k ∈ [ConLeche.Name.str .anonymous "optParam", .str .anonymous "outParam",
      .str .anonymous "semiOutParam", ConLeche.eagerReduceName]) :
    ∃ (w : Point) (Γ : Context) (h : Admitted Γ),
      let alias : Point := ⟨1,.str .anonymous "Alias",1,w.type,.definition (.const 0 [.param 0])⟩
      h.declarations = [.point alias,.point w] ∧ w.index = 0 ∧ w.name = k ∧ w.universes = 1 ∧
      canonical h.declarations 0 = some k ∧ Γ.1.eagerReduce 0 = decide (k = ConLeche.eagerReduceName) ∧
      Sequential V h.declarations.reverse [] (fun _ _ => ConLeche.SetTheory.empty) ∧
      ∃ q, Γ.1.constValue 1 (.const 0 [.param 0]) q := ProtectedPoints.witness V k supported

end VLean.TermAdmission
