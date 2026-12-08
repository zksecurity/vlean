/- The exported outer well-founded Nat fixpoint forces the initial fuel
   and then invokes its checked recursive implementation at that fuel. -/
import Proof.TermAdmission.NatWitnessFixProofs

set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace VLean.TermAdmission.NatWitnessFixPoint
open Core Core.Admission Core.Families Core.Families.Example
open Core.Recursive (baseFull)
open Core.Families.Example.Natural (N L)
open NatAddWitness.PUnitBlock (piAt)
open NatAddWitnessCases (checkN fixedConst)
open NatWitnessFixTypes (result recur worker inv fixTypeAt goTypeAt)
open NatDec (ltApp)
open NatDivFuel (add oneTerm)
open EqualityElimination (lamCheck)

private abbrev u : Level := .param 0
private abbrev v : Level := .param 1
private abbrev Mu := NatWitnessFixTypes.measure
private def A := Expr.fvar 0 (.sort u)
private def M := Expr.fvar 1 (result A v)
private def f := Expr.fvar 2 (Mu A)
private def F := Expr.fvar 3 (worker u A M f)
private def x := Expr.fvar 4 A
private def y := Expr.fvar 5 A
private def fuel (z : Expr) := Expr.app (.const 235 []) (add (Expr.app f z) oneTerm)
private def proof := apps (.const 240 [u]) [A,f,x]
private def body := apps (.const 242 [u,v]) [A,M,f,F,fuel x,x,proof]

def value : Expr :=
  .lam (.sort u) (.lam (result (.bvar 0) v) (.lam (Mu (.bvar 1)) (.lam (NatWitnessFixTypes.workerBody u)
    (.lam (.bvar 3) (apps (.const 242 [u,v]) [.bvar 4,.bvar 3,.bvar 2,.bvar 1,
      .app (.const 235 []) (add (.app (.bvar 2) (.bvar 0)) oneTerm),.bvar 0,
      apps (.const 240 [u]) [.bvar 4,.bvar 2,.bvar 0]])))))
def point : Point := ⟨243,NatWitnessFixProofs.key,2,fixTypeAt u v,.definition value⟩

structure Slots (G : Context) : Prop where
  basis : NatWitnessFixProofs.Slots G
  go : G.1.constType 242 2 (goTypeAt u v) 0
  start : G.1.constType 240 1 NatWitnessFixProofs.startType 0

private theorem typeA (G : Context) : Core.Check G.1 G.2 A (.sort u) :=
  baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
private theorem typeSort (G : Context) (w : Level) : Core.Check G.1 G.2 (.sort w) (.sort (.succ w)) :=
  baseFull (.check_sort _ ⟨rfl,rfl⟩)
private theorem typeX (G : Context) : Core.Check G.1 G.2 x A :=
  baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
private theorem typeY (G : Context) : Core.Check G.1 G.2 y A :=
  baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
private theorem typeM (G : Context) : Core.Check G.1 G.2 M (result A v) :=
  baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
private theorem typeF (G : Context) : Core.Check G.1 G.2 f (Mu A) :=
  baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
private theorem typeWorker (G : Context) : Core.Check G.1 G.2 F (worker u A M f) :=
  baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
private theorem typeMx (G : Context) : Core.Check G.1 G.2 (.app M x) (.sort v) :=
  appCheck (Γ := G) (A := A) (B := .sort v) (typeM G) (typeX G) rfl (by decide) ⟨rfl,rfl⟩
private theorem typeMy (G : Context) : Core.Check G.1 G.2 (.app M y) (.sort v) :=
  appCheck (Γ := G) (A := A) (B := .sort v) (typeM G) (typeY G) rfl (by decide) ⟨rfl,rfl⟩

private abbrev wR := Level.max u (.succ v)
private abbrev wM := Level.max u L
private abbrev wF := Level.imax u (.imax (.imax u v) v)

private theorem motiveFormed (G : Context) : Core.Check G.1 G.2 (result A v) (.sort wR) :=
  piAt (Γ := G) (d := 8) (typeA G) (typeSort G v) (by unfold wR; familyImaxFact)
    (by decide) (by decide) rfl rfl

private theorem measFormed {G : Context} (s : Slots G) : Core.Check G.1 G.2 (Mu A) (.sort wM) :=
  piAt (Γ := G) (d := 8) (typeA G) (checkN s.basis.basis.nat) (by unfold wM; familyImaxFact)
    (by decide) (by decide) rfl rfl

private theorem formedWorker {G : Context} (s : Slots G) :
    Core.Check G.1 G.2 (worker u A M f) (.sort wF) := by
  have iy := NatWitnessFixTypes.invTyped s.basis.basis u (typeA G) (typeF G) (typeY G) (typeX G) rfl rfl rfl rfl
  have p := piAt (Γ := G) (d := 6) iy (typeMy G) (.limax_zero_l _) (by decide) (by decide) rfl rfl
  have r : Core.Check G.1 G.2 (recur u A M f x) (.sort (.imax u v)) :=
    piAt (Γ := G) (d := 5) (typeA G) p (by familyImaxFact) (by decide) (by decide) rfl rfl
  have g := piAt (Γ := G) (d := 5) r (typeMx G) (k := .imax (.imax u v) v)
    (by familyImaxFact) (by decide) (by decide) rfl rfl
  exact piAt (Γ := G) (d := 4) (typeA G) g (k := wF) (by unfold wF; familyImaxFact)
    (by decide) (by decide) rfl rfl

theorem formed {G : Context} (s : Slots G) : ∃ w, HasSort G (fixTypeAt u v) w := by
  let c₄ := Level.imax u v
  let c₃ := Level.imax wF c₄
  let c₂ := Level.imax wM c₃
  let c₁ := Level.imax wR c₂
  let c₀ := Level.imax (.succ u) c₁
  have q₄ := piAt (Γ := G) (d := 4) (typeA G) (typeMx G) (k := c₄)
    (by dsimp [c₄]; familyImaxFact) (by decide) (by decide) rfl rfl
  have q₃ := piAt (Γ := G) (d := 3) (formedWorker s) q₄ (k := c₃)
    (by dsimp [c₃,c₄,wF]; familyImaxFact) (by decide) (by decide) rfl rfl
  have q₂ := piAt (Γ := G) (d := 2) (measFormed s) q₃ (k := c₂)
    (by dsimp [c₂,c₃,c₄,wM,wF]; familyImaxFact) (by decide) (by decide) rfl rfl
  have q₁ := piAt (Γ := G) (d := 1) (motiveFormed G) q₂ (k := c₁)
    (by dsimp [c₁,c₂,c₃,c₄,wR,wM,wF]; familyImaxFact) (by decide) (by decide) rfl rfl
  exact ⟨c₀,_,piAt (Γ := G) (d := 0) (typeSort G u) q₁
    (by dsimp [c₀,c₁,c₂,c₃,c₄,wR,wM,wF]; familyImaxFact) (by decide) (by decide) rfl rfl,.inl rfl⟩

private theorem goLevels : LInstS (goTypeAt u v) [u,v] (goTypeAt u v) := by
  unfold goTypeAt result NatWitnessFixTypes.measure NatWitnessFixTypes.workerBody inv apps
  repeat' first
  | exact .linsts_skip _ _ rfl rfl
  | exact .lget_prev [_] _ _ 0 (by decide) (.lget_last [] _ _ rfl)
  | exact .lget_last [_] _ _ rfl
  | exact .linstls_skip _ _ rfl
  | refine LInstAS.linstas_snoc [] [] _ _ _ (.linstas_nil _) ?_
  | refine LInstAS.linstas_snoc [_] [_] _ _ _ ?_ ?_
  | apply LInstS.linsts_pi <;> try rfl
  | apply LInstS.linsts_app <;> try rfl
  | apply LInstS.linsts_sort <;> try rfl
  | apply LInstS.linsts_const <;> try rfl
  | apply LInstLS.linstls_param

theorem checkedBody {G : Context} (s : Slots G) : Core.Check G.1 G.2 body (.app M x) := by
  have fx := appCheck (Γ := G) (A := A) (B := N) (typeF G) (typeX G) rfl (by decide) ⟨rfl,rfl⟩
  have sum := NatWitnessBinary.checked s.basis.basis.nat s.basis.add fx s.basis.numOne rfl rfl
  have fr := appCheck (Γ := G) (A := N) (B := N) (fixedConst s.basis.eager rfl rfl rfl) sum
    rfl (by decide) ⟨rfl,rfl⟩
  have h : Core.Check G.1 G.2 (.const 240 [u]) NatWitnessFixProofs.startType :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.start NatWitnessFixProofs.startLevels ⟨rfl,rfl⟩)
  have h₀ := appCheck (Γ := G) (A := .sort u) (B := _) h (typeA G) rfl (by decide) ⟨rfl,rfl⟩
  have h₁ := appCheck (Γ := G) (A := Mu A) (B := _) h₀ (typeF G) rfl (by decide) ⟨rfl,rfl⟩
  have h₂ : Core.Check G.1 G.2 proof (ltApp (.app f x) (fuel x)) :=
    appCheck (Γ := G) (A := A) (B := ltApp (.app f (.bvar 0)) (fuel (.bvar 0))) h₁
      (typeX G) rfl (by decide) ⟨rfl,rfl⟩
  have g : Core.Check G.1 G.2 (.const 242 [u,v]) (goTypeAt u v) :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.go goLevels ⟨rfl,rfl⟩)
  have g₀ := appCheck (Γ := G) (A := .sort u) (B := _) g (typeA G) rfl (by decide) ⟨rfl,rfl⟩
  have g₁ := appCheck (Γ := G) (A := result A v) (B := _) g₀ (typeM G) rfl (by decide) ⟨rfl,rfl⟩
  have g₂ := appCheck (Γ := G) (A := Mu A) (B := _) g₁ (typeF G) rfl (by decide) ⟨rfl,rfl⟩
  have g₃ := appCheck (Γ := G) (A := worker u A M f) (B := _) g₂ (typeWorker G) rfl (by decide) ⟨rfl,rfl⟩
  have g₄ := appCheck (Γ := G) (A := N) (B := _) g₃ fr rfl (by decide) ⟨rfl,rfl⟩
  have g₅ := appCheck (Γ := G) (A := A) (B := _) g₄ (typeX G) rfl (by decide) ⟨rfl,rfl⟩
  exact appCheck (Γ := G) (A := ltApp (.app f x) (fuel x)) (B := .app M x) g₅ h₂ rfl (by decide) ⟨rfl,rfl⟩

private def b₄ := Example.bind 4 0 body
private def b₃ := Example.bind 3 0 (.lam A b₄)
private def b₂ := Example.bind 2 0 (.lam (worker u A M f) b₃)
private def b₁ := Example.bind 1 0 (.lam (Mu A) b₂)
private def b₀ := Example.bind 0 0 (.lam (result A v) b₁)

local macro "closeFix" : tactic => `(tactic|
  simp [agrees,Example.bind,A,M,f,x,worker,recur,inv,Mu,NatWitnessFixTypes.measure,NatWitnessFixTypes.order,result,apps,ltApp,N])

theorem checked {G : Context} (s : Slots G) : Core.Check G.1 G.2 value (fixTypeAt u v) := by
  have q₄ := lamCheck (Γ := G) (d := 4) (D := A) (b := b₄) (typeA G) (by exact checkedBody s)
    (by decide) ⟨rfl,rfl⟩ (by closeFix) (by decide)
  have q₃ := lamCheck (Γ := G) (d := 3) (D := worker u A M f) (b := b₃) (formedWorker s) (by exact q₄)
    (by decide) ⟨rfl,rfl⟩ (by closeFix) (by decide)
  have q₂ := lamCheck (Γ := G) (d := 2) (D := Mu A) (b := b₂) (measFormed s) (by exact q₃)
    (by decide) ⟨rfl,rfl⟩ (by closeFix) (by decide)
  have q₁ := lamCheck (Γ := G) (d := 1) (D := result A v) (b := b₁) (motiveFormed G) (by exact q₂)
    (by decide) ⟨rfl,rfl⟩ (by closeFix) (by decide)
  exact lamCheck (Γ := G) (d := 0) (D := .sort u) (b := b₀) (typeSort G u) (by exact q₁)
    (by decide) ⟨rfl,rfl⟩ (by closeFix) (by decide)

theorem step {G : Context} {auth : Point → Prop} (s : Slots G)
    (fresh : Fresh G 243) (matched : auth point) : PointStep auth G point (publishPoint G point) := by
  obtain ⟨k,formed⟩ := formed s
  refine .admit fresh matched ⟨rfl,rfl,by decide⟩ k formed ?_ (fun _ h => nomatch h)
  intro body h
  obtain rfl : value = body := Option.some.inj h
  exact ⟨⟨rfl,rfl,by decide⟩,_,checked s,.inl rfl⟩

private def hist : Reserved.History := fun i =>
  match i with
  | 0 => some ConLeche.natName
  | 31 => some (.str (.str .anonymous "OfNat") "ofNat")
  | 32 => some (.str .anonymous "instOfNatNat")
  | 79 => some (.str (.str .anonymous "LT") "lt")
  | 80 => some (.str .anonymous "instLTNat")
  | 96 => some (.str .anonymous "instAddNat")
  | 100 => some (.str (.str .anonymous "HAdd") "hAdd")
  | 101 => some (.str .anonymous "instHAdd")
  | 234 => some (.str .anonymous "InvImage")
  | 235 => some NatWitnessFixEager.name
  | 240 => some NatWitnessFixProofs.startKey
  | 242 => some (NatWitnessFixProofs.key.str "go")
  | _ => none

theorem authenticated : Reserved.pointMatches hist point = true := by decide

end VLean.TermAdmission.NatWitnessFixPoint
