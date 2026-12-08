/- The exported Nat.div.go wrapper is Nat.brecOn with a motive indexed by
   a fuel bound. Its worker is read at the exact exported type. -/
import Proof.TermAdmission.NatDivisionPoint

set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace VLean.TermAdmission.NatDivGo
open Core Core.Admission Core.Families Core.Families.Example
open Core.Recursive (baseFull)
open Core.Families.Example.Natural (N L)
open NatAddWitnessCases (NatSlots checkN fixedConst)
open NatAddWitnessCases.MatchOne (appCheckC piDefEq)
open NatAddWitness.PUnitBlock (piAt)
open EqualityElimination (lamCheck)
open NatDivPoint (positive zeroTerm goType)
open NatDec (ltApp)

private abbrev P : Expr := .sort .zero
def result (f : Expr) : Expr := .pi N (.pi (ltApp (.bvar 0) f) N)
def motive : Expr := .lam N (result (.bvar 1))
def below (t : Expr) := apps (.const 10 [L]) [motive,t]

def helperType : Expr :=
  .pi N (.pi (positive (.bvar 0)) (.pi N (.pi (below (.bvar 0)) (result (.bvar 2)))))
def goValueAt (worker : Nat) : Expr :=
  .lam N (.lam (positive (.bvar 0)) (.lam N (.lam N (.lam (ltApp (.bvar 0) (.bvar 1))
    (apps (.const 14 [L]) [motive,.bvar 2,apps (.const worker []) [.bvar 4,.bvar 3],.bvar 1,.bvar 0])))))
abbrev goValue := goValueAt 185
def point : Point := ⟨186,ConLeche.natDivName.str "go",0,goType,.definition goValue⟩
def modPoint : Point := ⟨135,(ConLeche.natName.str "modCore").str "go",0,goType,.definition (goValueAt 134)⟩

private def y : Expr := .fvar 0 N
private def py : Expr := .fvar 1 (positive y)
private def fuel : Expr := .fvar 2 N
private def x : Expr := .fvar 3 N
private def h : Expr := .fvar 4 (ltApp x fuel)

structure WorkerSlots (worker bl : Nat) (G : Context) : Prop where
  nat : NatSlots G
  order : NatDec.LtSlots bl G
  zeroTyped : Core.Check G.1 G.2 zeroTerm N
  helper : G.1.constType worker 0 helperType 0
  brec : G.1.constType 14 1 NatAddBrecOn.brecType 0

abbrev Slots := WorkerSlots 185

private theorem typeNat (G : Context) (i : Nat) : Core.Check G.1 G.2 (.fvar i N) N :=
  baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)

private theorem typeMotive {G : Context} {worker bl : Nat} (s : WorkerSlots worker bl G) :
    Core.Check G.1 G.2 motive (.pi N (.sort L)) := by
  let f := Expr.fvar 0 N
  let v := Expr.fvar 1 N
  have ty := NatDec.typeLt s.order (typeNat G 1) (typeNat G 0) rfl rfl
  have j := piAt (Γ := G) (d := 2) ty (checkN s.nat) (.limax_zero_l _) (by first | rfl | decide) (by first | rfl | decide) rfl rfl
  have k := piAt (Γ := G) (d := 1) (checkN s.nat) j (.limax_same _) (by first | rfl | decide) (by first | rfl | decide) rfl rfl
  exact lamCheck (Γ := G) (d := 0) (D := N) (b := result (.bvar 1)) (checkN s.nat) k
    (by first | rfl | decide) ⟨rfl,rfl⟩ True.intro (by first | rfl | decide)

theorem formed {G : Context} {worker bl : Nat} (s : WorkerSlots worker bl G) : HasSort G goType L := by
  have pos := NatDec.typeLt s.order s.zeroTyped (typeNat G 0) rfl rfl
  have last := NatDec.typeLt s.order (typeNat G 3) (typeNat G 2) rfl rfl
  have h₄ := piAt (Γ := G) (d := 4) last (checkN s.nat) (.limax_zero_l _) (by first | rfl | decide) (by first | rfl | decide) rfl rfl
  have h₃ := piAt (Γ := G) (d := 3) (checkN s.nat) h₄ (.limax_same _) (by first | rfl | decide) (by first | rfl | decide) rfl rfl
  have h₂ := piAt (Γ := G) (d := 2) (checkN s.nat) h₃ (.limax_same _) (by first | rfl | decide) (by first | rfl | decide) rfl rfl
  have h₁ := piAt (Γ := G) (d := 1) pos h₂ (.limax_zero_l _) (by first | rfl | decide) (by first | rfl | decide) rfl rfl
  exact ⟨_,piAt (Γ := G) (d := 0) (checkN s.nat) h₁ (.limax_same _) (by first | rfl | decide) (by first | rfl | decide) rfl rfl,.inl rfl⟩

private def workerIn : Expr := .pi N (.pi (below (.bvar 0)) (result (.bvar 2)))
private def workerOut : Expr := .pi N (.pi (below (.bvar 0)) (.app motive (.bvar 1)))

private theorem workerConversion (G : Context) : Core.DefEq G.1 G.2 workerIn workerOut true := by
  apply piDefEq (d := 5) (by first | rfl | decide) (by first | rfl | decide) (by first | rfl | decide) (by first | rfl | decide) rfl rfl
  apply piDefEq (d := 6) (by first | rfl | decide) (by first | rfl | decide) (by first | rfl | decide) (by first | rfl | decide) rfl rfl
  have red : Core.Red G.1 G.2 (.app motive (.fvar 5 N)) (result (.fvar 5 N)) :=
    Recursive.betaStepRow rfl ⟨rfl,rfl⟩
  exact baseFull (.defeq_symm _ _ true true (baseFull (.defeq_red _ _ _ true true false red
    (fun h => nomatch h) (fun _ => rfl)
    (fun _ => .shape_other _ _ [] (.spine_head _ (fun _ _ h => nomatch h)) trivial)
    ⟨rfl,rfl,.inr rfl⟩)) ⟨rfl,rfl,.inr rfl⟩)

private def call (worker : Nat) : Expr := apps (.const 14 [L]) [motive,fuel,apps (.const worker []) [y,py],x,h]

private theorem body {G : Context} {worker bl : Nat} (s : WorkerSlots worker bl G) : Core.Check G.1 G.2 (call worker) N := by
  have g : Core.Check G.1 G.2 (.const 14 [L]) NatAddPoint.brecTypeAt :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.brec NatAddPoint.brecLevels ⟨rfl,rfl⟩)
  have f₁ := appCheck (Γ := G) (B := .pi N (.pi
    (.pi N (.pi (.app (.app (.const 10 [L]) (.bvar 2)) (.bvar 0)) (.app (.bvar 3) (.bvar 1))))
    (.app (.bvar 2) (.bvar 1)))) g (typeMotive s) rfl (by first | rfl | decide) ⟨rfl,rfl⟩
  have f₂ := appCheck (Γ := G) (B := .pi workerOut (.app motive (.bvar 1)))
    f₁ (typeNat G 2) rfl (by first | rfl | decide) ⟨rfl,rfl⟩
  have s₁ := appCheck (Γ := G) (B := .pi (positive (.bvar 0)) workerIn)
    (fixedConst s.helper rfl rfl rfl) (typeNat G 0) rfl (by first | rfl | decide) ⟨rfl,rfl⟩
  have s₂ := appCheck (Γ := G) (B := workerIn) s₁ (baseFull (.check_fvar 1 (positive y) ⟨rfl,rfl⟩))
    rfl (by first | rfl | decide) ⟨rfl,rfl⟩
  have r₁ := appCheckC (Γ := G) (B := .app motive fuel) f₂ s₂ (fun _ => workerConversion G)
    rfl (by first | rfl | decide) ⟨rfl,rfl⟩
  have r₂ : Core.Check G.1 G.2 (apps (.const 14 [L]) [motive,fuel,apps (.const worker []) [y,py],x])
      (.pi (ltApp x fuel) N) :=
    baseFull (.check_app _ _ _ _ _ _ _ r₁ (.inr (Recursive.betaStepRow rfl ⟨rfl,rfl⟩ : Core.Red G.1 G.2
      (.app motive fuel) (result fuel))) (typeNat G 3) (fun ne => (ne rfl).elim)
      (plugCorrect [x] rfl (.pi (ltApp (.bvar 0) fuel) N) 0 (by first | rfl | decide)) ⟨rfl,rfl⟩)
  exact appCheck (Γ := G) (B := N) r₂ (baseFull (.check_fvar 4 (ltApp x fuel) ⟨rfl,rfl⟩))
    rfl (by first | rfl | decide) ⟨rfl,rfl⟩

private theorem lamBind {G : Context} {d : Nat} {D e T : Expr} {k : Level}
    (dom : Core.Check G.1 G.2 D (.sort k)) (val : Core.Check G.1 G.2 e T)
    (opened : plug [.fvar d D] 0 (Example.bind d 0 e) = e)
    (fresh : (Expr.lam D (Example.bind d 0 e)).fvb ≤ d)
    (closed : closedPair (.lam D (Example.bind d 0 e)) (.pi D (Example.bind d 0 T)))
    (scope : agrees d D T) (small : (Example.bind d 0 T).fvb ≤ d) :
    Core.Check G.1 G.2 (.lam D (Example.bind d 0 e)) (.pi D (Example.bind d 0 T)) :=
  lamCheck (b := Example.bind d 0 e) dom (by rw [opened]; exact val) fresh closed scope small

set_option maxHeartbeats 600000 in
theorem checkedAt {G : Context} {worker bl : Nat} (s : WorkerSlots worker bl G) : Core.Check G.1 G.2 (goValueAt worker) goType := by
  have pos := NatDec.typeLt s.order s.zeroTyped (typeNat G 0) rfl rfl
  have last := NatDec.typeLt s.order (typeNat G 3) (typeNat G 2) rfl rfl
  have h₄ := lamBind (d := 4) last (body s) rfl (of_decide_eq_true rfl) ⟨rfl,rfl⟩ (by simp [agrees,N]) (of_decide_eq_true rfl)
  have h₃ := lamBind (d := 3) (checkN s.nat) h₄ rfl (of_decide_eq_true rfl) ⟨rfl,rfl⟩
    (by simp [agrees,Example.bind,N,x,fuel,ltApp,apps]) (of_decide_eq_true rfl)
  have h₂ := lamBind (d := 2) (checkN s.nat) h₃ rfl (of_decide_eq_true rfl) ⟨rfl,rfl⟩
    (by simp [agrees,Example.bind,N,x,fuel,ltApp,apps]) (of_decide_eq_true rfl)
  have h₁ := lamBind (d := 1) pos h₂ rfl (of_decide_eq_true rfl) ⟨rfl,rfl⟩
    (by simp [agrees,Example.bind,N,x,fuel,ltApp,apps]) (of_decide_eq_true rfl)
  exact lamBind (d := 0) (checkN s.nat) h₁ rfl (of_decide_eq_true rfl) ⟨rfl,rfl⟩
    (by simp [agrees,Example.bind,N,NatDivPoint.positive,y,x,fuel,ltApp,zeroTerm,NatWitnessOfNat.numeral,apps]) (of_decide_eq_true rfl)

theorem step {G : Context} {auth : Point → Prop} {bl : Nat}
    (s : Slots bl G) (fresh : Fresh G 186) (authentic : auth point) :
    PointStep auth G point (publishPoint G point) := by
  refine .admit fresh authentic ⟨rfl,rfl,by decide⟩ L (formed s) ?_ (fun _ h => nomatch h)
  intro body h
  obtain rfl : goValue = body := Option.some.inj h
  exact ⟨⟨rfl,rfl,by decide⟩,goType,checkedAt s,.inl rfl⟩

private def reference : Reserved.History := fun i =>
  match i with
  | 0 => some ConLeche.natName
  | 14 => some (ConLeche.natName.str "brecOn")
  | 31 => some (.str (.str .anonymous "OfNat") "ofNat")
  | 32 => some (.str .anonymous "instOfNatNat")
  | 79 => some (.str (.str .anonymous "LT") "lt")
  | 80 => some (.str .anonymous "instLTNat")
  | 185 => some ((ConLeche.natDivName.str "go").str "_f")
  | _ => none

set_option maxRecDepth 100000 in
theorem authenticated : Reserved.pointMatches reference point = true := by decide

theorem modStep {G : Context} {auth : Point → Prop} {bl : Nat}
    (s : WorkerSlots 134 bl G) (fresh : Fresh G 135) (authentic : auth modPoint) :
    PointStep auth G modPoint (publishPoint G modPoint) := by
  refine .admit fresh authentic ⟨rfl,rfl,by decide⟩ L (formed s) ?_
    (fun _ h => nomatch h)
  intro body h
  obtain rfl : goValueAt 134 = body := Option.some.inj h
  exact ⟨⟨rfl,rfl,by decide⟩,goType,checkedAt s,.inl rfl⟩

set_option maxRecDepth 100000 in
theorem modAuthenticated : Reserved.pointMatches
    (fun i => if i = 134 then some (((ConLeche.natName.str "modCore").str "go").str "_f") else reference i)
    modPoint = true := by decide

end VLean.TermAdmission.NatDivGo
