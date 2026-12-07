import Proof.TermAdmission.NaturalAxiomMajor
import Proof.TermAdmission.PublicModelCounterexample
import Proof.TermAdmission.AccLargeEliminationExample
import Proof.TermAdmission.BinaryTreeElimination
import Proof.TermAdmission.NaturalLiteralExample
import Proof.TermAdmission.ReservedList
import Proof.TermAdmission.PeanoLEExample
import Proof.TermAdmission.FunctionFieldElimination
import Proof.TermAdmission.UserListElimination
import Proof.TermAdmission.MixedDirectRecursive
import Proof.TermAdmission.QuotientLiftExample
import Proof.TermAdmission.EqualityAxiomMajor
import Proof.TermAdmission.BasisHistory
import Proof.TermAdmission.BooleanElimination
import Proof.TermAdmission.EqualityElimination
import Proof.Families.IndexedHistory
import Proof.TermAdmission.EnumerationElimination
import Proof.TermAdmission.ReservedEquality
import Proof.TermAdmission.ReservedNatural
import Proof.TermAdmission.IndexedExample
import Proof.TermAdmission.PropFamily
import Proof.TermAdmission.ProtectedPoints
import Proof.TermAdmission.Enumeration
import Proof.TermAdmission.QuotientHistoryExample
import Proof.TermAdmission.UserRecursiveExample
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
  obtain ⟨a,⟨s⟩⟩ := SmallBasis.buildSequentialOnBasis h.reaches ax
    (fun p mem => coverage (.point p) mem)
    (SmallBasis.familyExtensions h.reaches (fun b mem => coverage (.family b) mem))
    (fun p mem => coverage (.nested p) mem)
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
    let two : Level := .succ (.succ .zero)
    let carrier : Expr := .sort (.succ .zero)
    let relation : Expr := .app (.const 0 [two]) carrier
    let quotient : Expr := .app (.app (.const 3 [two]) carrier) relation
    let mkHead : Expr := .app (.app (.const 4 [two]) carrier) relation
    let rep : Expr := .app mkHead (.sort .zero)
    let eqOn (x y : Expr) := Expr.app (.app (.app (.const 0 [two]) quotient) x) y
    let motive : Expr := .lam quotient (eqOn (.bvar 0) (.bvar 0))
    let minor : Expr := .lam carrier (.app (.app (.const 1 [two]) quotient) (.app mkHead (.bvar 0)))
    let body : Expr := .app (.app (.app (.app (.app (.const 6 [two]) carrier) relation) motive) minor) rep
    let refl : Expr := .app (.app (.const 1 [two]) quotient) rep
    let d : Point := ⟨7,.str .anonymous "quotIndRefl",0,eqOn rep rep,.definition body⟩
    let decl (i : Nat) (k : Core.Admission.QuotientPackage.Part) : QuotientEntry := ⟨i,k,0,3,4⟩
    ∃ (Γ : Families.Context) (h : Admitted Γ) (b : Families.Block),
      h.declarations = [.point d,.quotient (decl 6 .ind),.quotient (decl 5 .lift),
        .quotient (decl 4 .ctor),.quotient (decl 3 .former),.family b] ∧
      canonical h.declarations 0 = some ConLeche.eqName ∧
      canonical h.declarations 3 = some ConLeche.quotName ∧
      canonical h.declarations 4 = some ConLeche.quotMkName ∧
      canonical h.declarations 5 = some ConLeche.quotLiftName ∧
      canonical h.declarations 6 = some ConLeche.quotIndName ∧
      (∀ x ∈ h.declarations, Covered x) ∧
      Sequential V h.declarations.reverse [] (fun _ _ => ConLeche.SetTheory.empty) ∧
      Core.Red Γ.1 Γ.2 body refl ∧
      ∃ (n : Names) (E : ConLeche.Env) (m : ConLeche.Model.EnvModel V E),
        PublishedTypes V Γ n E m ∧ CoreSoundness.Agreements Γ.1 Γ.2 n E ∧
        ∀ φ r, CoreSoundness.FullClaims V Γ.1 Γ.2 n E m φ r := by
  let h : Admitted QuotientHistoryExample.c5 := ⟨_,QuotientHistoryExample.history⟩
  have covers : ∀ x ∈ h.declarations, Covered x := by
    intro x mem
    change x ∈ [_,_,_,_,_,_] at mem
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact fun pin => (of_decide_eq_false (by decide) pin).elim
    · trivial
    · trivial
    · trivial
    · trivial
    · exact .inr (.inl ⟨rfl,Core.Families.Example.Equality.member,.head _,.inl rfl⟩)
  have seq : Sequential V h.declarations.reverse [] (fun _ _ => ConLeche.SetTheory.empty) := trivial
  obtain ⟨_,n,E,m,_,types,agreements,claims,_⟩ := soundness V _ h covers seq
  exact ⟨_,h,_,rfl,rfl,rfl,rfl,rfl,rfl,covers,seq,QuotientHistoryExample.reduces,n,E,m,types,agreements,claims⟩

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

theorem reservedEqEliminationWitness (V : Type _) [ConLeche.SetTheory V] :
    let one : Level := .succ .zero
    let prop : Expr := .sort .zero
    let point : Expr := .pi prop (.bvar 0)
    let eqE (α a b : Expr) := Expr.app (.app (.app (.const 0 [one]) α) a) b
    let statement := eqE prop point point
    let proof : Expr := .app (.app (.const 1 [one]) prop) point
    let motive : Expr := .lam prop (.lam (eqE prop point (.bvar 0)) statement)
    let body : Expr := .app (.app (.app (.app (.app (.app (.const 2 [.zero,one]) prop) point) motive) proof) point) proof
    let d : Point := ⟨3,.str .anonymous "eqK",0,statement,.theoremDecl body⟩
    ∃ (Γ : Families.Context) (h : Admitted Γ) (b : Families.Block),
      h.declarations = [.point d,.family b] ∧
      canonical h.declarations 0 = some ConLeche.eqName ∧
      (∀ x ∈ h.declarations, Covered x) ∧
      Sequential V h.declarations.reverse [] (fun _ _ => ConLeche.SetTheory.empty) ∧
      Core.Red Γ.1 Γ.2 body proof := by
  refine ⟨_,⟨_,EqualityElimination.reaches⟩,_,rfl,rfl,?_,trivial,EqualityElimination.reduceBody⟩
  intro x mem
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
  rcases mem with rfl | rfl
  · exact fun pin => (of_decide_eq_false (by decide) pin).elim
  · exact .inr (.inl ⟨rfl,Core.Families.Example.Equality.member,.head _,.inl rfl⟩)

theorem reservedBoolEliminationWitness (V : Type _) [ConLeche.SetTheory V] :
    let B : Expr := .const 0 []
    let low : Expr := .const 1 []
    let high : Expr := .const 2 []
    let motive : Expr := .lam B B
    let body : Expr := .app (.app (.app (.app (.const 3 [.succ .zero]) motive) high) low) high
    let d : Point := ⟨4,.str .anonymous "select",0,B,.definition body⟩
    ∃ (Γ : Families.Context) (h : Admitted Γ) (b : Families.Block),
      h.declarations = [.point d,.family b] ∧
      canonical h.declarations 0 = some ConLeche.boolName ∧
      canonical h.declarations 2 = some ConLeche.boolTrueName ∧
      (∀ x ∈ h.declarations, Covered x) ∧
      Sequential V h.declarations.reverse [] (fun _ _ => ConLeche.SetTheory.empty) ∧
      Core.Red Γ.1 Γ.2 body low := by
  refine ⟨_,⟨_,BooleanElimination.reachesSelect⟩,_,rfl,rfl,rfl,?_,trivial,BooleanElimination.reduceCall⟩
  intro x mem
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
  rcases mem with rfl | rfl
  · exact fun pin => (of_decide_eq_false (by decide) pin).elim
  · exact .inr (.inl ⟨rfl,BooleanElimination.member,.head _,.inr rfl⟩)

theorem reservedBoolBothArmsWitness (V : Type _) [ConLeche.SetTheory V] :
    let roles := Reserved.roles (canonical [])
    let annotations := Reserved.annotations (canonical [])
    ∃ (Γ : Families.Context) (h : Admitted Γ) (b : Families.Block) (m : Families.Member),
      h.declarations = [.family b] ∧ b.members = [m] ∧
      Γ = Families.published roles Core.Admission.empty b ∧
      canonical h.declarations 0 = some ConLeche.boolName ∧
      Γ.1.boolCtorAddress 1 = some false ∧ Γ.1.boolCtorAddress 2 = some true ∧
      Families.IndexedMember roles annotations (Families.withColumns Core.Admission.empty b roles) b m ∧
      Families.DirectMember roles annotations (Families.withColumns Core.Admission.empty b roles) b m ∧
      (∀ d ∈ h.declarations, Covered d) ∧
      Sequential V h.declarations.reverse [] (fun _ _ => ConLeche.SetTheory.empty) := by
  dsimp only
  let roles := Reserved.roles (canonical [])
  let ann := Reserved.annotations (canonical [])
  obtain ⟨m, plain, _⟩ :=
    Core.Families.Example.Enumeration.exampleAdmission true roles ann empty
  have picked : m = BooleanElimination.member := by
    have one := plain.single
    change [BooleanElimination.member] = [m] at one
    exact (List.singleton_inj.mp one).symm
  subst m
  refine ⟨_,⟨_,BooleanElimination.reachesBool⟩,_,_,rfl,rfl,rfl,rfl,rfl,rfl,plain.toIndexed,
    Core.Families.Example.Enumeration.exampleDirectCertificate true roles ann empty,?_,trivial⟩
  intro d hd
  obtain rfl : d = .family BooleanElimination.block := List.mem_singleton.mp hd
  exact .inr (.inl ⟨rfl,BooleanElimination.member,.head _,.inr rfl⟩)

theorem userRecursiveEliminationWitness (V : Type _) [ConLeche.SetTheory V] :
    let N : Expr := .const 0 []
    let Z : Expr := .const 1 []
    let S : Expr := .const 2 []
    let major : Expr := .app S Z
    let typeOne : Expr := .sort (.succ .zero)
    let typeMotive : Expr := .lam N typeOne
    let typeMinor : Expr := .lam N (.lam typeOne N)
    let computed : Expr := .app (.app (.app (.app (.const 3 [.succ (.succ .zero)]) typeMotive) N) typeMinor) major
    let motive : Expr := .lam N N
    let pred : Expr := .lam N (.lam N (.bvar 1))
    let body : Expr := .app (.app (.app (.app (.const 3 [.succ .zero]) motive) Z) pred) major
    let d : Point := ⟨4,.str .anonymous "pred",0,computed,.definition body⟩
    ∃ (Γ : Families.Context) (h : Admitted Γ) (b : Families.Block),
      h.declarations = [.point d,.family b] ∧ b.recursive = true ∧
      canonical h.declarations 0 = none ∧
      (∀ x ∈ h.declarations, Covered x) ∧
      Sequential V h.declarations.reverse [] (fun _ _ => ConLeche.SetTheory.empty) ∧
      Core.Red Γ.1 Γ.2 computed N ∧ Core.Red Γ.1 Γ.2 body Z := by
  refine ⟨_,⟨_,UserRecursive.reachesPred⟩,_,rfl,rfl,rfl,?_,trivial,UserRecursive.reduceTypeAfter,
    UserRecursive.reduceBody⟩
  intro x mem
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
  rcases mem with rfl | rfl
  · exact fun pin => (of_decide_eq_false (by decide) pin).elim
  · exact .inl UserRecursive.unprotected

theorem reservedEqKWitness (V : Type _) [ConLeche.SetTheory V] :
    let one : Level := .succ .zero
    let prop : Expr := .sort .zero
    let point : Expr := .pi prop (.bvar 0)
    let eqE (α a b : Expr) := Expr.app (.app (.app (.const 0 [one]) α) a) b
    let statement := eqE prop point point
    let proof : Expr := .app (.app (.const 1 [one]) prop) point
    let motive : Expr := .lam prop (.lam (eqE prop point (.bvar 0)) statement)
    let major : Expr := .const 3 []
    let axiomPoint : Point := ⟨3,.str .anonymous "eqProof",0,statement,.axiomDecl⟩
    let body : Expr := .app (.app (.app (.app (.app (.app (.const 2 [.zero,one]) prop) point) motive) proof) point) major
    let d : Point := ⟨4,.str .anonymous "eqK",0,statement,.theoremDecl body⟩
    ∃ (Γ : Families.Context) (h : Admitted Γ) (b : Families.Block),
      h.declarations = [.point d,.point axiomPoint,.family b] ∧
      canonical h.declarations 0 = some ConLeche.eqName ∧
      (∀ x ∈ h.declarations, Covered x) ∧
      Sequential V h.declarations.reverse [] (fun _ _ => ConLeche.SetTheory.empty) ∧
      Γ.1.kind 3 = .axiomSlot ∧
      ∃ reduct, Core.Recursive.UsesIota Γ.1 Γ.2 .k body reduct ∧
      Core.Red Γ.1 Γ.2 reduct proof :=
  EqualityAxiomMajor.witness V

theorem quotientLiftHistoryWitness (V : Type _) [ConLeche.SetTheory V] :
    let one : Level := .succ .zero
    let prop : Expr := .sort .zero
    let point : Expr := .pi prop (.bvar 0)
    let carrier : Expr := .app (.app (.app (.const 0 [one]) prop) point) point
    let value : Expr := .app (.app (.const 1 [one]) prop) point
    let relation : Expr := .app (.const 0 [.zero]) carrier
    let rep : Expr := .app (.app (.app (.const 4 [.zero]) carrier) relation) value
    let fn : Expr := .lam carrier point
    let related : Expr := .app (.app relation (.bvar 1)) (.bvar 0)
    let respects : Expr := .lam carrier (.lam carrier (.lam related value))
    let body : Expr := .app (.app (.app (.app (.app (.app (.const 5 [.zero,one]) carrier)
      relation) prop) fn) respects) rep
    let decl (i : Nat) (k : QuotientPackage.Part) : QuotientEntry := ⟨i,k,0,3,4⟩
    ∃ (Γ : Families.Context) (h : Admitted Γ) (b : Families.Block),
      h.declarations =
        [.quotient (decl 6 .ind),.quotient (decl 5 .lift),.quotient (decl 4 .ctor),
          .quotient (decl 3 .former),.family b] ∧
      canonical h.declarations 0 = some ConLeche.eqName ∧
      canonical h.declarations 5 = some ConLeche.quotLiftName ∧
      (∀ d ∈ h.declarations, Covered d) ∧
      Sequential V h.declarations.reverse [] (fun _ _ => ConLeche.SetTheory.empty) ∧
      Core.Check Γ.1 Γ.2 value carrier ∧
      Core.Red Γ.1 Γ.2 body point :=
  QuotientLiftExample.witness V

theorem mixedDirectRecursiveWitness (V : Type _) [ConLeche.SetTheory V] :
    let familyType : Expr := .const 0 []
    ∃ (Γ : Families.Context) (h : Admitted Γ) (b : Families.Block) (m : Families.Member)
      (load next : Families.Constructor),
      h.declarations = [.family b] ∧ b.members = [m] ∧ b.recursive = true ∧
      m.former.index = 0 ∧ m.former.type = .sort (.succ .zero) ∧
      m.ctors = [load,next] ∧ load.numFields = 1 ∧ next.numFields = 1 ∧
      load.type = .pi (.sort .zero) familyType ∧ next.type = .pi familyType familyType ∧
      (∀ d ∈ h.declarations, Covered d) ∧
      Sequential V h.declarations.reverse [] (fun _ _ => ConLeche.SetTheory.empty) :=
  MixedDirectRecursive.mixedDirectRecursiveWitness V

theorem userListEliminationWitness (V : Type _) [ConLeche.SetTheory V] :
    let one : Level := .succ .zero
    let prop : Expr := .sort .zero
    let point : Expr := .pi prop (.bvar 0)
    let listType : Expr := .app (.const 0 [.zero]) prop
    let nil : Expr := .app (.const 1 [.zero]) prop
    let cons : Expr := Families.apps (.const 2 [.zero]) [prop,point,nil]
    let motive : Expr := .lam listType (.sort one)
    let minor : Expr := .lam prop (.lam listType (.lam (.sort one) (.bvar 0)))
    let arguments : List Expr := [prop,motive,prop,minor]
    let recursor : Expr := .const 3 [.succ one,.zero]
    let computed : Expr := Families.apps recursor (arguments ++ [cons])
    let recursiveCall : Expr := Families.apps recursor (arguments ++ [nil])
    let declaration : Point := ⟨4,.str .anonymous "listFoldType",0,computed,.definition point⟩
    let listAt (i : Nat) : Expr := .app (.const 0 [.param 0]) (.bvar i)
    let parameter : Expr := .sort (.succ (.param 0))
    ∃ (Γ : Families.Context) (h : Admitted Γ) (b : Families.Block) (m : Families.Member)
      (nilCtor consCtor : Families.Constructor),
      h.declarations = [.point declaration,.family b] ∧ b.members = [m] ∧
      b.numParams = 1 ∧ b.numUniverses = 1 ∧ b.recursive = true ∧ b.large = true ∧
      m.numIndices = 0 ∧ m.former.index = 0 ∧ m.recursor.index = 3 ∧
      m.former.type = .pi parameter parameter ∧
      m.ctors = [nilCtor,consCtor] ∧ nilCtor.index = 1 ∧ consCtor.index = 2 ∧
      nilCtor.type = .pi parameter (listAt 0) ∧
      consCtor.type = .pi parameter (.pi (.bvar 0) (.pi (listAt 1) (listAt 2))) ∧
      (∀ e ∈ b.entries, e.constant.name ∉ Reserved.protectedNames) ∧
      (∀ d ∈ h.declarations, Covered d) ∧
      Sequential V h.declarations.reverse [] (fun _ _ => ConLeche.SetTheory.empty) ∧
      Core.Red Γ.1 Γ.2 computed recursiveCall ∧ Core.Red Γ.1 Γ.2 recursiveCall prop :=
  UserListElimination.witness V

theorem functionFieldEliminationWitness (V : Type _) [ConLeche.SetTheory V] :
    let tag : Expr := .const 0 []
    let left : Expr := .const 1 []
    let tree : Expr := .const 4 []
    let fieldType : Expr := .pi tag tree
    let motive : Expr := .lam tree (.sort (.succ .zero))
    let minor : Expr := .lam fieldType (.lam tag
      (.lam (.pi tag (.sort (.succ .zero))) (.app (.bvar 0) (.bvar 1))))
    let recursor : Expr := .const 6 [.succ (.succ .zero)]
    let compute (f : Expr) := Families.apps recursor
      [motive,minor,Families.apps (.const 5 []) [f,left]]
    let recur (f : Expr) := Families.apps recursor [motive,minor,.app f left]
    let type : Expr := .pi fieldType (.pi (compute (.bvar 0)) (recur (.bvar 1)))
    let body : Expr := .lam fieldType (.lam (compute (.bvar 0)) (.bvar 0))
    let declaration : Point := ⟨7,.str .anonymous "treeFieldId",0,type,.definition body⟩
    ∃ (Γ : Families.Context) (h : Admitted Γ) (tagBlock b : Families.Block)
      (tagMember m : Families.Member) (tagLeft tagRight ctor : Families.Constructor),
      h.declarations = [.point declaration,.family b,.family tagBlock] ∧
      tagBlock.members = [tagMember] ∧ tagMember.ctors = [tagLeft,tagRight] ∧
      tagMember.former.index = 0 ∧ tagMember.former.type = .sort (.succ .zero) ∧
      tagLeft.index = 1 ∧ tagRight.index = 2 ∧ tagLeft.type = tag ∧ tagRight.type = tag ∧
      b.members = [m] ∧ m.ctors = [ctor] ∧ b.recursive = true ∧
      m.former.index = 4 ∧ m.former.type = .sort (.succ .zero) ∧
      m.recursor.index = 6 ∧ ctor.index = 5 ∧
      ctor.type = .pi fieldType (.pi tag tree) ∧
      (∀ d ∈ h.declarations, Covered d) ∧
      Sequential V h.declarations.reverse [] (fun _ _ => ConLeche.SetTheory.empty) ∧
      Core.Red Γ.1 Γ.2 (compute (.fvar 0 fieldType)) (recur (.fvar 0 fieldType)) :=
  FunctionFieldElimination.witness V

theorem userRecursiveIndexedWitness (V : Type _) [ConLeche.SetTheory V] :
    let N : Expr := .const 0 []
    let Z : Expr := .const 1 []
    let S : Expr := .const 2 []
    let le (a b : Expr) : Expr := .app (.app (.const 4 []) a) b
    let reflZ : Expr := .app (.const 5 []) Z
    let stepZZ : Expr := .app (.app (.app (.const 6 []) Z) Z) reflZ
    let motive : Expr := .lam N (.lam (le Z (.bvar 0)) (le Z Z))
    let stepMinor : Expr := .lam N (.lam (le Z (.bvar 0)) (.lam (le Z Z) (.bvar 0)))
    let body : Expr := Families.apps (.const 7 []) [Z,motive,reflZ,stepMinor,.app S Z,stepZZ]
    let d : Point := ⟨8,.str .anonymous "leRefl",0,le Z Z,.theoremDecl body⟩
    ∃ (Γ : Families.Context) (h : Admitted Γ) (peano b : Families.Block) (pm m : Families.Member)
      (zero succ refl step : Families.Constructor),
      h.declarations = [.point d,.family b,.family peano] ∧
      peano.recursive = true ∧ peano.members = [pm] ∧ pm.ctors = [zero,succ] ∧
      pm.former.index = 0 ∧ pm.former.type = .sort (.succ .zero) ∧
      zero.index = 1 ∧ zero.type = N ∧ succ.index = 2 ∧ succ.type = .pi N N ∧
      canonical h.declarations 0 = none ∧
      b.recursive = true ∧ b.numUniverses = 0 ∧ b.numParams = 1 ∧ b.large = false ∧
      b.members = [m] ∧ m.numIndices = 1 ∧ m.ctors = [refl,step] ∧
      m.former.index = 4 ∧ refl.index = 5 ∧ step.index = 6 ∧ m.recursor.index = 7 ∧
      refl.numFields = 0 ∧ step.numFields = 2 ∧
      m.former.type = .pi N (.pi N (.sort .zero)) ∧
      refl.type = .pi N (le (.bvar 0) (.bvar 0)) ∧
      step.type = .pi N (.pi N (.pi (le (.bvar 1) (.bvar 0)) (le (.bvar 2) (.app S (.bvar 1))))) ∧
      (∀ x ∈ h.declarations, Covered x) ∧
      Sequential V h.declarations.reverse [] (fun _ _ => ConLeche.SetTheory.empty) ∧
      (∃ reduct, Core.Recursive.UsesIota Γ.1 Γ.2 .ordinary body reduct ∧
        Core.Red Γ.1 Γ.2 reduct reflZ) :=
  PeanoLEExample.witness V

theorem reservedListWitness :
    ∃ (Γ : Families.Context) (h : Admitted Γ) (b : Families.Block) (m : Families.Member)
      (nil cons : Families.Constructor),
      h.declarations = [.family b] ∧ b.members = [m] ∧ m.ctors = [nil,cons] ∧
      b.numParams = 1 ∧ b.numUniverses = 1 ∧ b.recursive = true ∧
      canonical h.declarations m.former.index = some ConLeche.listName ∧
      canonical h.declarations nil.index = some ConLeche.listNilName ∧
      canonical h.declarations cons.index = some ConLeche.listConsName ∧
      Γ.1.stringAddress nil.index = some .listNil ∧ Γ.1.stringAddress cons.index = some .listCons :=
  ReservedList.witness

theorem reservedNatLiteralWitness (V : Type _) [ConLeche.SetTheory V] :
    let N : Expr := .const 0 []
    let Z : Expr := .const 1 []
    let S : Expr := .const 2 []
    let motive : Expr := .lam N N
    let pred : Expr := .lam N (.lam N (.bvar 1))
    let body : Expr := .app (.app (.app (.app (.const 3 [.succ .zero]) motive) Z) pred) (.natLit 2)
    let d : Point := ⟨4,.str .anonymous "predTwo",0,N,.definition body⟩
    ∃ (Γ : Families.Context) (h : Admitted Γ) (b : Families.Block),
      h.declarations = [.point d,.family b] ∧
      canonical h.declarations 0 = some ConLeche.natName ∧
      canonical h.declarations 1 = some ConLeche.natZeroName ∧
      canonical h.declarations 2 = some ConLeche.natSuccName ∧
      (∀ e ∈ h.declarations, Covered e) ∧
      Sequential V h.declarations.reverse [] (fun _ _ => ConLeche.SetTheory.empty) ∧
      Core.Check Γ.1 Γ.2 (.natLit 2) N ∧ Core.Recursive.Full Γ.1 Γ.2 (.infer (.natLit 2) N) ∧
      Core.Red Γ.1 Γ.2 (.natLit 0) Z ∧
      Core.Red Γ.1 Γ.2 (.natLit 2) (.app S (.natLit 1)) ∧
      Core.Red Γ.1 Γ.2 (.app S (.natLit 1)) (.natLit 2) ∧
      (∃ reduct, Core.Recursive.UsesIota Γ.1 Γ.2 .succ body reduct ∧
        Core.Red Γ.1 Γ.2 reduct (.natLit 1)) := by
  open NaturalLiteral in
  refine ⟨afterPred,⟨_,reachesPred⟩,_,rfl,?_,?_,?_,?_,trivial,
    checkLiteral columnsAfter 2 boundedTwo,inferLiteral columnsAfter 2 boundedTwo,
    zeroLaw columnsAfter,succLawTwo columnsAfter,packTwo columnsAfter,⟨_,usesIotaSucc,reduceFired⟩⟩
  · decide
  · decide
  · decide
  · intro e mem
    change e ∈ [.point predPoint,.family Core.Families.Example.Natural.block] at mem
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with rfl | rfl
    · exact fun off => False.elim ((by decide : predPoint.name ∉ Reserved.protectedNames) off)
    · exact .inr (.inr ⟨rfl,Core.Families.Example.Natural.member,.head _,rfl⟩)

/-- A single-constructor recursive Prop family can eliminate into Type.
The recursive field points to an earlier-accessibility proof for each
possible predecessor. The chosen relation is constantly false. -/
theorem nonLiteralSuccessorIotaWitness (V : Type _) [ConLeche.SetTheory V] :
    let N : Expr := .const 0 []
    let Z : Expr := .const 1 []
    let S : Expr := .const 2 []
    let motive : Expr := .lam N N
    let pred : Expr := .lam N (.lam N (.bvar 1))
    let major : Expr := .app S (.natLit 1)
    let body : Expr := .app (.app (.app (.app (.const 3 [.succ .zero]) motive) Z) pred) major
    let d : Point := ⟨4,.str .anonymous "predSuccOne",0,N,.definition body⟩
    ∃ (Γ : Families.Context) (h : Admitted Γ) (b : Families.Block),
      h.declarations = [.point d,.family b] ∧
      canonical h.declarations 0 = some ConLeche.natName ∧
      canonical h.declarations 1 = some ConLeche.natZeroName ∧
      canonical h.declarations 2 = some ConLeche.natSuccName ∧
      (∀ e ∈ h.declarations, Covered e) ∧
      Sequential V h.declarations.reverse [] (fun _ _ => ConLeche.SetTheory.empty) ∧
      (∃ reduct, Core.Recursive.UsesIota Γ.1 Γ.2 .succ body reduct ∧
        Core.Red Γ.1 Γ.2 reduct (.natLit 1)) :=
  NaturalAxiomMajor.nonLiteralSuccessorIotaWitness V

theorem naturalAxiomWitness (V : Type _) [ConLeche.SetTheory V] :
    let N : Expr := .const 0 []
    let d : Point := ⟨4,.str .anonymous "n",0,N,.axiomDecl⟩
    ∃ (Γ : Families.Context) (h : Admitted Γ) (b : Families.Block),
      h.declarations = [.point d,.family b] ∧
      canonical h.declarations 0 = some ConLeche.natName ∧
      canonical h.declarations 1 = some ConLeche.natZeroName ∧
      canonical h.declarations 2 = some ConLeche.natSuccName ∧
      (∀ e ∈ h.declarations, Covered e) ∧
      Sequential V h.declarations.reverse [] (fun _ _ => ConLeche.SetTheory.empty) :=
  NaturalAxiomMajor.naturalAxiomWitness V

theorem recursivePropLargeEliminationWitness (V : Type _) [ConLeche.SetTheory V] :
    let N : Expr := .const 0 []
    let Z : Expr := .const 1 []
    let prop : Expr := .sort .zero
    let one : Level := .succ .zero
    let falseProp : Expr := .pi prop (.bvar 0)
    let acc (i : Expr) := Expr.app (.const 4 []) i
    let fieldType : Expr := .pi N (.pi falseProp (acc (.bvar 1)))
    let field : Expr := .lam N (.lam falseProp (.app (.bvar 0) (acc (.bvar 1))))
    let motive : Expr := .lam N (.lam (acc (.bvar 0)) (.sort one))
    let minor : Expr := .lam N (.lam fieldType (.lam (.pi N (.pi falseProp (.sort one))) prop))
    let major : Expr := Families.apps (.const 5 []) [Z,field]
    let computed : Expr := Families.apps (.const 6 [.succ one]) [motive,minor,Z,major]
    let declaration : Point := ⟨7,.str .anonymous "accLarge",0,computed,.definition falseProp⟩
    ∃ (Γ : Families.Context) (h : Admitted Γ) (peano b : Families.Block)
      (pm m : Families.Member) (zero succ ctor : Families.Constructor),
      h.declarations = [.point declaration,.family b,.family peano] ∧
      peano.recursive = true ∧ peano.members = [pm] ∧ pm.ctors = [zero,succ] ∧
      pm.former.index = 0 ∧ pm.former.type = .sort one ∧
      zero.index = 1 ∧ zero.type = N ∧ succ.index = 2 ∧ succ.type = .pi N N ∧
      b.numParams = 0 ∧ b.numUniverses = 0 ∧ b.recursive = true ∧ b.large = true ∧
      b.members = [m] ∧ m.ctors = [ctor] ∧ m.numIndices = 1 ∧ ctor.numFields = 2 ∧
      m.former.index = 4 ∧ ctor.index = 5 ∧ m.recursor.index = 6 ∧
      m.former.type = .pi N prop ∧ ctor.type = .pi N (.pi fieldType (acc (.bvar 1))) ∧
      (∀ d ∈ h.declarations, Covered d) ∧
      Sequential V h.declarations.reverse [] (fun _ _ => ConLeche.SetTheory.empty) ∧
      Core.Red Γ.1 Γ.2 computed prop := AccLargeElimination.witness V

/-- A binary tree's node equation supplies two recursive calls as the
domain and codomain of a computed function type used in admission. -/
theorem binaryTreeEliminationWitness (V : Type _) [ConLeche.SetTheory V] :
    let tree : Expr := .const 0 []
    let leaf : Expr := .const 1 []
    let node (a b : Expr) := Families.apps (.const 2 []) [a,b]
    let prop : Expr := .sort .zero
    let one : Level := .succ .zero
    let motive : Expr := .lam tree (.sort one)
    let minor : Expr := .lam tree (.lam tree (.lam (.sort one) (.lam (.sort one) (.pi (.bvar 1) (.bvar 1)))))
    let call (major : Expr) := Families.apps (.const 3 [.succ one]) [motive,prop,minor,major]
    let right : Expr := node leaf leaf
    let computed : Expr := call (node leaf right)
    let declaration : Point := ⟨4,.str .anonymous "treeFoldType",0,computed,.definition
      (.lam prop (.lam prop (.bvar 1)))⟩
    ∃ (Γ : Families.Context) (h : Admitted Γ) (b : Families.Block)
      (m : Families.Member) (tip branch : Families.Constructor),
      h.declarations = [.point declaration,.family b] ∧
      b.numParams = 0 ∧ b.numUniverses = 0 ∧ b.recursive = true ∧ b.large = true ∧
      b.members = [m] ∧ m.ctors = [tip,branch] ∧ m.numIndices = 0 ∧
      m.former.index = 0 ∧ tip.index = 1 ∧ branch.index = 2 ∧ m.recursor.index = 3 ∧
      tip.numFields = 0 ∧ branch.numFields = 2 ∧
      m.former.type = .sort one ∧ tip.type = tree ∧ branch.type = .pi tree (.pi tree tree) ∧
      (∀ d ∈ h.declarations, Covered d) ∧
      Sequential V h.declarations.reverse [] (fun _ _ => ConLeche.SetTheory.empty) ∧
      Core.Red Γ.1 Γ.2 computed (.pi (call leaf) (call right)) ∧
      Core.Red Γ.1 Γ.2 (call leaf) prop ∧
      Core.Red Γ.1 Γ.2 (call right) (.pi (call leaf) (call leaf)) := BinaryTreeElimination.witness V

end VLean.TermAdmission
