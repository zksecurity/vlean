import Proof.TermAdmission.SequentialFamily
import Proof.Families.IndexedHistory
import Proof.TermAdmission.EnumerationElimination
import Proof.TermAdmission.ReservedEquality
import Proof.TermAdmission.ReservedNatural
import Proof.TermAdmission.IndexedExample
import Proof.TermAdmission.PropFamily
import Proof.TermAdmission.ProtectedPoints
import Proof.TermAdmission.Enumeration
import Proof.TermAdmission.QuotientExample
import Spec.TermAdmission.Semantics
import Proof.CoreSoundness.RecursorConversion
import ConLeche.SetTheory.Derive.Univ

set_option autoImplicit false
namespace VLean.TermAdmission
open Core Core.Admission CoreSoundness

theorem soundness (V : Type _) [ConLeche.SetTheory V] (Γ : Families.Context) (h : Admitted Γ)
    (coverage : ∀ d ∈ h.declarations, Covered d)
    (ax : Sequential V h.declarations.reverse [] (fun _ _ => ConLeche.SetTheory.empty)) :
    ∃ (a : Nat → List Nat → V) (n : Names) (E : ConLeche.Env) (m : ConLeche.Model.EnvModel V E),
      Interprets V h.declarations n E m a ∧ PublishedTypes V Γ n E m ∧
      CoreSoundness.Agreements Γ.1 Γ.2 n E ∧
      (∀ φ r, CoreSoundness.FullClaims V Γ.1 Γ.2 n E m φ r) ∧
      ∀ e : Expr, e.fvb = 0 → ¬Core.Check Γ.1 Γ.2 e (.pi (.sort .zero) (.bvar 0)) := by
  obtain ⟨a,⟨s⟩⟩ := buildSequentialHistory h.reaches ax (fun p mem protectedName => by
    rcases List.mem_cons.mp (coverage (.point p) mem protectedName) with eq | tail
    · exact PointInstallName.wrapper (List.mem_cons.mpr (.inl eq))
    · exact PointInstallName.wrapper (.tail _ (.tail _ tail))) (fun valuation =>
      familyExtensionsOfPlain h.reaches (fun b mem => (coverage (.family b) mem).2)
        Families.extendNonrecursiveFamily valuation)
  obtain ⟨types,full,consistent⟩ := s.claims
  exact ⟨a,_,s.env,s.model,s.interprets,types,s.agreements,full,consistent⟩

open ConLeche.Model
open ConLeche.SetTheory hiding empty

private theorem admitAxiom {prior : List Declaration} {before : Families.Context}
    (prev : Admits prior before) (p : Point) (ax : p.value = .axiomDecl)
    (names : NewNames prior (.point p)) (fresh : Fresh before p.index)
    (ordinary : p.name ∉ Reserved.protectedNames) (closed : Families.Closed p.universes p.type)
    {u : Level} (formed : Families.HasSort before p.type u) :
    Admits (.point p :: prior) (publishPoint before p) := by
  apply Admits.point prev names
  exact .admit fresh (fun h => (ordinary h).elim) closed u formed
    (by intro v h; simp [ax,PointValue.body?] at h)
    (by intro proof h; simp [ax] at h)

private theorem sortCheck (Γ : Families.Context) (u : Level) :
    Core.Check Γ.1 Γ.2 (.sort u) (.sort (.succ u)) :=
  Recursive.baseFull (.check_sort _ ⟨rfl,rfl⟩)

/-- The choice for P allows a later choice at the dependent axiom h. -/
theorem dependentAxiomsWitness (V : Type _) [ConLeche.SetTheory V] :
    let P : Point := ⟨0,.str .anonymous "P",0,.sort .zero,.axiomDecl⟩
    let h : Point := ⟨1,.str .anonymous "h",0,.const 0 [],.axiomDecl⟩
    ∃ (Γ : Families.Context) (run : Admitted Γ), run.declarations = [.point h,.point P] ∧
      (∀ d ∈ run.declarations, Covered d) ∧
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
  refine ⟨_,⟨_,last⟩,rfl,?_,?_⟩
  · intro d mem
    change d ∈ [Declaration.point h,Declaration.point P] at mem
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with rfl | rfl
    · exact fun prot => (hname prot).elim
    · exact fun prot => (Pname prot).elim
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
  obtain ⟨ci,hit,len,ty,value⟩ := interp'.2.2.2.2 P (.head _)
  have val : m'.M (n'.constant 0) [] = unitSet := value [] rfl
  refine ⟨fun _ => pt,?_,trivial⟩
  intro ps vs nd len arity
  change (pt : V) ∈ˢ m'.M (n'.constant 0) []
  rw [val]
  exact pt_mem_unitSet

/-- A type can pass admission as an axiom while having no possible value. -/
theorem universalAxiomCounterexample (V : Type _) [ConLeche.SetTheory V] :
    let bad : Point := ⟨0,.str .anonymous "Bad",0,.pi (.sort .zero) (.bvar 0),.axiomDecl⟩
    ∃ (Γ : Families.Context) (run : Admitted Γ), run.declarations = [.point bad] ∧
      (∀ d ∈ run.declarations, Covered d) ∧
      ¬ Sequential V run.declarations.reverse [] (fun _ _ => ConLeche.SetTheory.empty) := by
  let bad : Point := ⟨0,.str .anonymous "Bad",0,.pi (.sort .zero) (.bvar 0),.axiomDecl⟩
  have name : bad.name ∉ Reserved.protectedNames := by decide
  have formed : Families.HasSort empty bad.type .zero :=
    ⟨_,Recursive.baseFull (.check_pi _ _ _ _ _ 0 _ _ _ (by decide)
      (.inst_var 0 _ _ _ rfl (by decide) (by decide) (.get_last [] _ _ rfl))
      (sortCheck empty .zero) (.inl rfl)
      (Recursive.baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) (.inl rfl)
      (.limax_zero_r _) ⟨rfl,rfl⟩),.inl rfl⟩
  have step : Admits [.point bad] (publishPoint empty bad) :=
    admitAxiom .empty bad rfl (by simp [NewNames]) (fun _ _ _ h => h.elim)
      name ⟨rfl,rfl,by decide⟩ formed
  refine ⟨_,⟨_,step⟩,rfl,?_,?_⟩
  · intro d mem
    obtain rfl : d = .point bad := List.mem_singleton.mp mem
    exact fun prot => (name prot).elim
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

theorem outParamWitness (V : Type _) [ConLeche.SetTheory V] :
    let A : Expr := .sort (.param 0)
    let w : Point := ⟨0,.str .anonymous "outParam",1,.pi A A,.definition (.lam A (.bvar 0))⟩
    let alias : Point := ⟨1,.str .anonymous "Alias",1,w.type,.definition (.const 0 [.param 0])⟩
    ∃ (Γ : Families.Context) (h : Admitted Γ), h.declarations = [.point alias,.point w] ∧
      canonical h.declarations 0 = some w.name ∧ Reserved.annotations (canonical h.declarations) 0 = some 1 ∧
      Sequential V h.declarations.reverse [] (fun _ _ => ConLeche.SetTheory.empty) ∧
      ∃ q, Γ.1.constValue 1 (.const 0 [.param 0]) q := by
  let A : Expr := .sort (.param 0)
  let w : Point := ⟨0,.str .anonymous "outParam",1,.pi A A,.definition (.lam A (.bvar 0))⟩
  let d : Point := ⟨1,.str .anonymous "Alias",1,w.type,.definition (.const 0 [.param 0])⟩
  let B := publishPoint empty w
  have sort (G : Families.Context) : Core.Check G.1 G.2 A (.sort (.succ (.param 0))) :=
    Recursive.baseFull (.check_sort _ ⟨rfl,rfl⟩)
  have formation (G : Families.Context) : Families.HasSort G w.type (.succ (.param 0)) :=
    ⟨_,Recursive.baseFull (.check_pi A A A _ _ 0 _ _ _ (by decide)
      (.inst_skip _ _ _ rfl (by decide)) (sort G) (.inl rfl) (sort G) (.inl rfl)
      (.limax_same _) ⟨rfl,rfl⟩),.inl rfl⟩
  have first : Admits [.point w] B := by
    apply Admits.point .empty
    · simp [NewNames]
    apply PointStep.admit (u := .succ (.param 0))
    · exact fun _ _ _ h => h.elim
    · exact fun _ => rfl
    · exact ⟨rfl,rfl,by decide⟩
    · exact formation empty
    · intro v hv
      obtain rfl : v = .lam A (.bvar 0) := (Option.some.inj hv).symm
      refine ⟨⟨rfl,rfl,by decide⟩,w.type,Recursive.baseFull ?_,.inl rfl⟩
      exact .check_lam A (.bvar 0) (.fvar 0 A) A A _ 0 _ (by decide)
        (.inst_var 0 _ _ _ rfl (by decide) (by decide) (.get_last [] _ _ rfl))
        (sort empty) (.inl rfl) (Recursive.baseFull (.check_fvar _ _ ⟨rfl,rfl⟩))
        (.abs_skip _ _ _ _ (.snoc [] 0 A (.nil _)) (by decide)) (by decide) ⟨rfl,rfl⟩
    · intro _ h; contradiction
  have second : Admits [.point d,.point w] (publishPoint B d) := by
    apply Admits.point first
    · intro c hc prev hp old ho
      obtain rfl := List.mem_singleton.mp hp
      obtain rfl := List.mem_singleton.mp hc
      obtain rfl := List.mem_singleton.mp ho
      change ConLeche.Name.str .anonymous "Alias" ≠ .str .anonymous "outParam"
      decide
    apply PointStep.admit (u := .succ (.param 0))
    · rintro u t q (h | ⟨he,_⟩)
      · exact h.elim
      · contradiction
    · intro h
      exact (of_decide_eq_false (by dsimp only [d]; decide : decide (d.name ∈ Reserved.protectedNames) = false) h).elim
    · exact ⟨rfl,rfl,by decide⟩
    · exact formation B
    · intro v hv
      obtain rfl : v = .const 0 [.param 0] := (Option.some.inj hv).symm
      have inst : LInstS A [.param 0] A :=
        .linsts_sort _ _ _ rfl (.linstls_param _ _ _ (.lget_last [] _ _ rfl))
      exact ⟨⟨rfl,rfl,by decide⟩,w.type,Recursive.baseFull
        (.check_const 0 1 0 _ w.type _ rfl (.inr ⟨rfl,rfl,rfl⟩)
          (.linsts_pi _ _ _ _ _ rfl inst inst) ⟨rfl,rfl⟩),.inl rfl⟩
    · intro _ h; contradiction
  refine ⟨_,⟨_,second⟩,rfl,rfl,rfl,?_,0,.inr ⟨rfl,rfl⟩⟩
  trivial

theorem protectedPointWitness (V : Type _) [ConLeche.SetTheory V] (k : ConLeche.Name)
    (supported : k ∈ [ConLeche.Name.str .anonymous "optParam", .str .anonymous "outParam",
      .str .anonymous "semiOutParam", ConLeche.eagerReduceName]) :
    ∃ (w : Point) (Γ : Families.Context) (h : Admitted Γ),
      let alias : Point := ⟨1,.str .anonymous "Alias",1,w.type,.definition (.const 0 [.param 0])⟩
      h.declarations = [.point alias,.point w] ∧ w.index = 0 ∧ w.name = k ∧ w.universes = 1 ∧
      canonical h.declarations 0 = some k ∧ Γ.1.eagerReduce 0 = decide (k = ConLeche.eagerReduceName) ∧
      Sequential V h.declarations.reverse [] (fun _ _ => ConLeche.SetTheory.empty) ∧
      ∃ q, Γ.1.constValue 1 (.const 0 [.param 0]) q := ProtectedPoints.witness V k supported

theorem quotientWitness (V : Type _) [ConLeche.SetTheory V] :
    let decl (i : Nat) (k : Core.Admission.QuotientPackage.Part) : QuotientEntry := ⟨i,k,0,1,2⟩
    let known (count i : Nat) := ([ConLeche.eqName,ConLeche.quotName,ConLeche.quotMkName,
      ConLeche.quotLiftName].take count)[i]?
    ∃ (g₀ g₁ g₂ g₃ g₄ : Families.Context) (n : Names) (E : ConLeche.Env) (m : ConLeche.Model.EnvModel V E),
      QuotientStep (known 1) g₀ (decl 1 .former) g₁ ∧ QuotientStep (known 2) g₁ (decl 2 .ctor) g₂ ∧
      QuotientStep (known 3) g₂ (decl 3 .lift) g₃ ∧ QuotientStep (known 4) g₃ (decl 4 .ind) g₄ ∧
      E.find? (n.constant 0) = some ConLeche.eqI ∧
      (∀ i k, (i,k) ∈ [(1,.former),(2,.ctor),(3,.lift),(4,.ind)] →
        E.find? (n.constant i) = some (ConLeche.quotPin (decl i k).quotKind)) ∧
      PublishedTypes V g₄ n E m ∧ ∀ φ r, CoreSoundness.FullClaims V g₄.1 g₄.2 n E m φ r := QuotientExample.witness V

theorem familyWitness :
    ∃ (Γ : Families.Context) (h : Admitted Γ) (b : Families.Block) (m : Families.Member) (l r : Families.Constructor),
      h.declarations = [.family b] ∧ b.members = [m] ∧ m.ctors = [l,r] ∧ l.index ≠ r.index ∧
      Γ.2.recItem m.recursor.index 0 l.numFields l.index l.rhs ∧
      Γ.2.recItem m.recursor.index 1 r.numFields r.index r.rhs := Enumeration.witness

theorem reservedBoolWitness :
    ∃ (Γ : Families.Context) (h : Admitted Γ) (b : Families.Block),
      h.declarations = [.family b] ∧ canonical h.declarations 0 = some ConLeche.boolName ∧
      Γ.1.boolCtorAddress 1 = some false ∧ Γ.1.boolCtorAddress 2 = some true :=
  Enumeration.reservedBoolWitness

end VLean.TermAdmission
