/- The exported proofs of `Nat.le_refl`, `Nat.lt_add_one` and `Nat.lt_succ_self`:
   `Nat.le_refl n = Nat.le.refl n`, `Nat.lt_add_one n = Nat.le_refl (n+1)` and
   `Nat.lt_succ_self n = Nat.lt_add_one n`. The steps read only the order and `Nat.add`
   class slots of the history and the equation `succ n = n + 1` for a local `n`. -/
import Proof.TermAdmission.NatDivisionFuel
import Proof.TermAdmission.NatAddClassReduction

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace VLean.TermAdmission.NatDivLtSucc
open Core Core.Admission Core.Families CoreSoundness
open Core.Recursive (baseFull)
open Core.Families.Example.Natural (N S L)
open Core.Primitive (app₂)
open NatAddWitness.PUnitBlock (piAt)
open NatAddWitnessCases (checkN checkS)
open Core.Families.Example (piCheck appCheck plug plugCorrect close)
open NatAddWitnessCases.MatchOne (piDefEq)
open NatDec (ltApp leApp)
open NatOrderUnfold (natLeApp natLtApp)

def leReflType : Expr := .pi N (leApp (.bvar 0) (.bvar 0))
def leReflValue : Expr := .lam N (.app (.const 66 []) (.bvar 0))
def leReflName : ConLeche.Name := ConLeche.natName.str "le_refl"
def leReflPoint (i : Nat) : Point := ⟨i,leReflName,0,leReflType,.theoremDecl leReflValue⟩

def ltAddType : Expr := .pi N (ltApp (.bvar 0) (NatDivFuel.add (.bvar 0) NatDivFuel.oneTerm))
def ltAddValue (leRefl : Nat) : Expr := .lam N (.app (.const leRefl []) (.app S (.bvar 0)))
def ltAddName : ConLeche.Name := ConLeche.natName.str "lt_add_one"
def ltAddPoint (i leRefl : Nat) : Point := ⟨i,ltAddName,0,ltAddType,.theoremDecl (ltAddValue leRefl)⟩

def ltSuccValue (ltAdd : Nat) : Expr := .lam N (.app (.const ltAdd []) (.bvar 0))
def ltSuccName : ConLeche.Name := ConLeche.natName.str "lt_succ_self"
def ltSuccPoint (i ltAdd : Nat) : Point :=
  ⟨i,ltSuccName,0,NatDivPoint.ltSuccType,.theoremDecl (ltSuccValue ltAdd)⟩

/-- What the three proofs read. `plain` is the equation `succ n = Nat.add n 1` at a local `n`
(`NatAddOne.addOne`). -/
structure Reads (G : Context) : Prop where
  fuel : NatDivFuel.Slots G
  refl : G.1.constType 66 0 NatLeFamily.reflType 0
  add : NatAddClassReduction.Reads G
  plain : ∀ i : Nat, Core.DefEq G.1 G.2 (.app S (.fvar i N)) (app₂ 50 (.fvar i N) NatDivFuel.oneTerm) true

variable {G : Context}

private theorem lamBind {d : Nat} {D e T : Expr} {k : Level}
    (dom : Core.Check G.1 G.2 D (.sort k)) (val : Core.Check G.1 G.2 e T)
    (fresh : (Expr.lam D (Example.bind d 0 e)).fvb ≤ d)
    (closed : closedPair (.lam D (Example.bind d 0 e)) (.pi D (Example.bind d 0 T)))
    (scope : Example.agrees d D T) (small : (Example.bind d 0 T).fvb ≤ d)
    (opened : plug [.fvar d D] 0 (Example.bind d 0 e) = e) :
    Core.Check G.1 G.2 (.lam D (Example.bind d 0 e)) (.pi D (Example.bind d 0 T)) :=
  EqualityElimination.lamCheck (b := Example.bind d 0 e) dom
    (by rw [opened]; exact val) fresh closed scope small

theorem shapeNatLe (s : NatDec.LtSlots 21 G) (x y : Expr) : Core.Shape G.1 (natLeApp x y) :=
  .shape_const _ 65 [] [x,y] (IotaWitness.spine 65 [] [x,y]) s.leElim (fun h => (h s.leClass).elim)
    (fun h => by rw [s.leClass] at h; cases h)

/-- `x < y` and `x + 1 ≤ y` agree for a local `x` and a closed `y`. -/
theorem ltEqLe (s : NatDec.LtSlots 21 G) (a : Nat) {y : Expr} (ly : y.lbr = 0) :
    Core.DefEq G.1 G.2 (ltApp (.fvar a N) y) (natLeApp (.app S (.fvar a N)) y) true := by
  have red := baseFull (.red_trans _ _ _ (NatOrderUnfold.redLt s.ltUnfold (x := .fvar a N) (y := y) rfl ly)
    (NatOrderUnfold.redNatLt s.natLtValue s.natLtType s.natLtClass s.natLtElim a ly)
    ⟨by simp [Expr.lbr,ltApp,NatOrderUnfold.ltApp,apps,ly,N,Core.Families.Example.Natural.N],
     by simp [Expr.lbr,NatOrderUnfold.natLeApp,ly,S,Core.Families.Example.Natural.S]⟩)
  exact baseFull (.defeq_red _ _ _ true true false red (fun h => nomatch h) (fun _ => rfl)
    (fun _ => shapeNatLe s _ _)
    ⟨by simp [Expr.lbr,ltApp,NatOrderUnfold.ltApp,apps,ly,N,Core.Families.Example.Natural.N],
     by simp [Expr.lbr,natLeApp,ly,S,Core.Families.Example.Natural.S],.inr rfl⟩)

/-- `x ≤ y` unfolds to `Nat.le x y` for closed `x y`. -/
theorem leEqLe (s : NatDec.LtSlots 21 G) {x y : Expr} (lx : x.lbr = 0) (ly : y.lbr = 0) :
    Core.DefEq G.1 G.2 (leApp x y) (natLeApp x y) true :=
  baseFull (.defeq_red _ _ _ true true false (NatOrderUnfold.redLe s.leUnfold lx ly) (fun h => nomatch h)
    (fun _ => rfl) (fun _ => shapeNatLe s _ _)
    ⟨by simp [Expr.lbr,leApp,apps,lx,ly,N,Core.Families.Example.Natural.N],
     by simp [Expr.lbr,natLeApp,lx,ly],.inr rfl⟩)

/-! ## `Nat.le_refl` -/

theorem leReflFormed (s : Reads G) : HasSort G leReflType .zero := by
  have hn : Core.Check G.1 G.2 (.fvar 0 N) N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  exact ⟨_,piCheck (Γ := G) (B := leApp (.bvar 0) (.bvar 0)) (checkN s.fuel.nat)
    (NatDec.typeLe s.fuel.order.dec.le hn hn rfl rfl) (.limax_zero_r _) rfl,.inl rfl⟩

theorem symm {a b : Expr} (h : Core.DefEq G.1 G.2 a b true) (la : a.lbr = 0) (lb : b.lbr = 0) :
    Core.DefEq G.1 G.2 b a true :=
  baseFull (.defeq_symm _ _ true true h ⟨lb,la,.inr rfl⟩)

theorem leReflChecked (s : Reads G) :
    ∃ inferred, Core.Check G.1 G.2 leReflValue inferred ∧ Converts G inferred leReflType := by
  have c0 : Core.Check G.1 G.2 (.const 66 []) NatLeFamily.reflType :=
    NatAddWitnessCases.fixedConst s.refl rfl rfl rfl
  have hx : Core.Check G.1 G.2 (.fvar 0 N) N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have body := appCheck (Γ := G) (A := N) (B := NatLeFamily.leAt (.bvar 0) (.bvar 0)) c0 hx rfl (by decide) ⟨rfl,rfl⟩
  have v := lamBind (G := G) (d := 0) (checkN s.fuel.nat) body (by decide) ⟨by decide,by decide⟩
    (by simp [Example.agrees,Example.bind,Example.plug,close,N,Core.Families.Example.Natural.N,NatLeFamily.leAt,
      NatLeFamily.F,Expr.lbr,plug]) (by decide) rfl
  refine ⟨_,v,.inr (piDefEq (d := 0) (mode := false) (by decide) (by decide) (by decide) (by decide) rfl rfl ?_)⟩
  exact symm (leEqLe s.fuel.order (x := .fvar 0 N) (y := .fvar 0 N) rfl rfl) (by decide) (by decide)

/-! ## Conversions -/

theorem succEqAdd (s : Reads G) (i : Nat) :
    Core.DefEq G.1 G.2 (.app S (.fvar i N)) (NatDivFuel.add (.fvar i N) NatDivFuel.oneTerm) true := by
  have red := NatAddClassReduction.reduces s.add (a := .fvar i N) (b := NatDivFuel.oneTerm) rfl rfl
  exact baseFull (.defeq_symm _ _ true true
    (baseFull (.defeq_red _ _ _ true true true red
      (fun _ => baseFull (.defeq_symm _ _ true true (s.plain i) ⟨rfl,rfl,.inr rfl⟩))
      (fun h => nomatch h) (fun h => nomatch h) ⟨rfl,rfl,.inr rfl⟩)) ⟨rfl,rfl,.inr rfl⟩)

theorem addEqSucc (s : Reads G) (i : Nat) :
    Core.DefEq G.1 G.2 (NatDivFuel.add (.fvar i N) NatDivFuel.oneTerm) (.app S (.fvar i N)) true := by
  have red := NatAddClassReduction.reduces s.add (a := .fvar i N) (b := NatDivFuel.oneTerm) rfl rfl
  exact baseFull (.defeq_red _ _ _ true true true red (fun _ => baseFull (.defeq_symm _ _ true true (s.plain i) ⟨rfl,rfl,.inr rfl⟩))
      (fun h => nomatch h) (fun h => nomatch h) ⟨rfl,rfl,.inr rfl⟩)

/-- `Nat.le x y` and `Nat.le x z` agree when `y` and `z` do. -/
theorem leArg (s : NatDec.LtSlots 21 G) {x y z : Expr} (h : y ≠ z → Core.DefEq G.1 G.2 y z true)
    (lx : x.lbr = 0) (ly : y.lbr = 0) (lz : z.lbr = 0) :
    Core.DefEq G.1 G.2 (natLeApp x y) (natLeApp x z) true :=
  baseFull (.defeq_app _ _ _ _ true true (fun h => (h rfl).elim) h (shapeNatLe s _ _) (shapeNatLe s _ _)
    ⟨by simp [Expr.lbr,natLeApp,lx,ly],by simp [Expr.lbr,natLeApp,lx,lz],.inr rfl⟩)

/-- `x < y` unfolds to `x + 1 ≤ y`, which is then compared with `b`. -/
theorem ltTo (s : NatDec.LtSlots 21 G) (a : Nat) {y b : Expr} (ly : y.lbr = 0) (lb : b.lbr = 0)
    (tail : Core.DefEq G.1 G.2 (natLeApp (.app S (.fvar a N)) y) b true) :
    Core.DefEq G.1 G.2 (ltApp (.fvar a N) y) b true := by
  have red := baseFull (.red_trans _ _ _ (NatOrderUnfold.redLt s.ltUnfold (x := .fvar a N) (y := y) rfl ly)
    (NatOrderUnfold.redNatLt s.natLtValue s.natLtType s.natLtClass s.natLtElim a ly)
    ⟨by simp [Expr.lbr,ltApp,NatOrderUnfold.ltApp,apps,ly,N,Core.Families.Example.Natural.N],
     by simp [Expr.lbr,NatOrderUnfold.natLeApp,ly,S,Core.Families.Example.Natural.S]⟩)
  exact baseFull (.defeq_red _ _ _ true true true red (fun _ => tail) (fun h => nomatch h) (fun h => nomatch h)
    ⟨by simp [Expr.lbr,ltApp,NatOrderUnfold.ltApp,apps,ly,N,Core.Families.Example.Natural.N],lb,.inr rfl⟩)

theorem lbrAdd (i : Nat) : (NatDivFuel.add (.fvar i N) NatDivFuel.oneTerm).lbr = 0 := by
  simp [NatDivFuel.add,NatWitnessBinary.call,NatDivFuel.addPin,NatDivFuel.oneTerm,NatWitnessOfNat.numeral,apps,Expr.lbr,N]

/-- `x ≤ y` unfolds to `Nat.le x y`, which is then compared with `b`. -/
theorem leTo (s : NatDec.LtSlots 21 G) {x y b : Expr} (lx : x.lbr = 0) (ly : y.lbr = 0) (lb : b.lbr = 0)
    (tail : Core.DefEq G.1 G.2 (natLeApp x y) b true) : Core.DefEq G.1 G.2 (leApp x y) b true :=
  baseFull (.defeq_red _ _ _ true true true (NatOrderUnfold.redLe s.leUnfold lx ly) (fun _ => tail)
    (fun h => nomatch h) (fun h => nomatch h)
    ⟨by simp [Expr.lbr,leApp,apps,lx,ly,N,Core.Families.Example.Natural.N],lb,.inr rfl⟩)

/-! ## `Nat.lt_add_one` -/

local macro "closeSimp" : tactic => `(tactic|
  simp [Expr.fvb,Expr.lbr,Example.bind,Example.plug,plug,leApp,ltApp,NatOrderUnfold.ltApp,NatDivFuel.add,
    NatWitnessBinary.call,NatDivFuel.addPin,NatDivFuel.oneTerm,NatWitnessOfNat.numeral,apps,N,S,natLeApp,
    Core.Families.Example.Natural.N,Core.Families.Example.Natural.S])

theorem ltAddFormed (s : Reads G) : HasSort G ltAddType .zero := by
  have hn : Core.Check G.1 G.2 (.fvar 0 N) N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have a1 := NatWitnessBinary.checked s.fuel.nat s.fuel.add hn s.fuel.one rfl rfl
  exact ⟨_,piCheck (Γ := G) (B := ltApp (.bvar 0) (NatDivFuel.add (.bvar 0) NatDivFuel.oneTerm)) (checkN s.fuel.nat)
    (NatDec.typeLt s.fuel.order hn a1 rfl rfl) (.limax_zero_r _) rfl,.inl rfl⟩

theorem ltAddChecked (s : Reads G) {lr : Nat} (r : G.1.constType lr 0 leReflType 0) :
    ∃ inferred, Core.Check G.1 G.2 (ltAddValue lr) inferred ∧ Converts G inferred ltAddType := by
  have c0 : Core.Check G.1 G.2 (.const lr []) leReflType := NatAddWitnessCases.fixedConst r rfl rfl rfl
  have hx : Core.Check G.1 G.2 (.fvar 0 N) N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have sx := appCheck (Γ := G) (A := N) (B := N) (checkS s.fuel.nat) hx rfl (by closeSimp) ⟨rfl,rfl⟩
  have body := appCheck (Γ := G) (A := N) (B := leApp (.bvar 0) (.bvar 0)) c0 sx rfl (by closeSimp) ⟨rfl,rfl⟩
  have v := lamBind (G := G) (d := 0) (checkN s.fuel.nat) body (by closeSimp) ⟨by closeSimp,by closeSimp⟩
    (by simp [Example.agrees,Example.bind,Example.plug,close,N,S,Core.Families.Example.Natural.N,
      Core.Families.Example.Natural.S,leApp,apps,Expr.lbr,plug]) (by closeSimp) rfl
  refine ⟨_,v,.inr (piDefEq (d := 0) (mode := false) (by decide) (by decide) (by decide) (by decide) rfl rfl ?_)⟩
  have ly := lbrAdd 0
  have toLt : Core.DefEq G.1 G.2 (ltApp (.fvar 0 N) (NatDivFuel.add (.fvar 0 N) NatDivFuel.oneTerm))
      (natLeApp (.app S (.fvar 0 N)) (.app S (.fvar 0 N))) true :=
    ltTo s.fuel.order 0 ly (by closeSimp) (leArg s.fuel.order (fun _ => addEqSucc s 0) rfl ly rfl)
  exact leTo s.fuel.order (by decide) (by decide) (by decide)
    (symm toLt (by decide) (by decide))

/-! ## `Nat.lt_succ_self` -/

theorem ltSuccChecked (s : Reads G) {la : Nat} (r : G.1.constType la 0 ltAddType 0) :
    ∃ inferred, Core.Check G.1 G.2 (ltSuccValue la) inferred ∧ Converts G inferred NatDivPoint.ltSuccType := by
  have c0 : Core.Check G.1 G.2 (.const la []) ltAddType := NatAddWitnessCases.fixedConst r rfl rfl rfl
  have hx : Core.Check G.1 G.2 (.fvar 0 N) N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have body := appCheck (Γ := G) (A := N) (B := ltApp (.bvar 0) (NatDivFuel.add (.bvar 0) NatDivFuel.oneTerm)) c0 hx rfl
    (by decide) ⟨rfl,rfl⟩
  have v := lamBind (G := G) (d := 0) (checkN s.fuel.nat) body (by closeSimp) ⟨by closeSimp,by closeSimp⟩
    (by simp [Example.agrees,Example.bind,Example.plug,close,N,S,Core.Families.Example.Natural.N,
      Core.Families.Example.Natural.S,ltApp,NatOrderUnfold.ltApp,NatDivFuel.add,NatWitnessBinary.call,
      NatDivFuel.addPin,NatDivFuel.oneTerm,NatWitnessOfNat.numeral,apps,Expr.lbr,plug]) (by closeSimp) rfl
  refine ⟨_,v,.inr (piDefEq (d := 0) (mode := false) (by decide) (by decide) (by decide) (by decide) rfl rfl ?_)⟩
  have ly := lbrAdd 0
  have lS : (Expr.app S (.fvar 0 N)).lbr = 0 := by decide
  have back : Core.DefEq G.1 G.2 (ltApp (.fvar 0 N) (.app S (.fvar 0 N)))
      (natLeApp (.app S (.fvar 0 N)) (NatDivFuel.add (.fvar 0 N) NatDivFuel.oneTerm)) true :=
    ltTo s.fuel.order 0 lS (by simp [Expr.lbr,natLeApp,ly,S,Core.Families.Example.Natural.S])
      (leArg s.fuel.order (fun _ => succEqAdd s 0) rfl lS ly)
  exact ltTo s.fuel.order 0 ly (by decide)
    (symm back (by decide) (by decide))

/-! ## The three points -/

theorem leReflClosed : Closed 0 leReflType := ⟨rfl,rfl,by decide⟩
theorem ltAddClosed : Closed 0 ltAddType := ⟨rfl,rfl,by decide⟩
theorem ltSuccClosed : Closed 0 NatDivPoint.ltSuccType := ⟨rfl,rfl,by decide⟩
theorem leReflValueClosed : Closed 0 leReflValue := ⟨rfl,rfl,by decide⟩
theorem ltAddValueClosed (lr : Nat) : Closed 0 (ltAddValue lr) :=
  ⟨by simp [ltAddValue,Expr.fvb,N,S,Core.Families.Example.Natural.N,Core.Families.Example.Natural.S],
   by simp [ltAddValue,Expr.lbr,N,S,Core.Families.Example.Natural.N,Core.Families.Example.Natural.S],
   by simp [ltAddValue,exprLpb,N,S,Core.Families.Example.Natural.N,Core.Families.Example.Natural.S]⟩
theorem ltSuccValueClosed (la : Nat) : Closed 0 (ltSuccValue la) :=
  ⟨by simp [ltSuccValue,Expr.fvb,N,Core.Families.Example.Natural.N],
   by simp [ltSuccValue,Expr.lbr,N,Core.Families.Example.Natural.N],
   by simp [ltSuccValue,exprLpb,N,Core.Families.Example.Natural.N]⟩

theorem leReflStep {reserved : Point → Prop} (s : Reads G) {i : Nat} (fresh : Fresh G i)
    (authentic : reserved (leReflPoint i)) :
    PointStep reserved G (leReflPoint i) (publishPoint G (leReflPoint i)) := by
  obtain ⟨inferred,check,conv⟩ := leReflChecked s
  refine .admit fresh authentic leReflClosed .zero (leReflFormed s) ?_ (fun _ _ => rfl)
  intro v h
  obtain rfl := Option.some.inj h
  exact ⟨leReflValueClosed,inferred,check,conv⟩

theorem ltAddStep {reserved : Point → Prop} (s : Reads G) {i lr : Nat} (fresh : Fresh G i)
    (r : G.1.constType lr 0 leReflType 0) (authentic : reserved (ltAddPoint i lr)) :
    PointStep reserved G (ltAddPoint i lr) (publishPoint G (ltAddPoint i lr)) := by
  obtain ⟨inferred,check,conv⟩ := ltAddChecked s r
  refine .admit fresh authentic ltAddClosed .zero (ltAddFormed s) ?_ (fun _ _ => rfl)
  intro v h
  obtain rfl := Option.some.inj h
  exact ⟨ltAddValueClosed lr,inferred,check,conv⟩

theorem ltSuccStep {reserved : Point → Prop} (s : Reads G) {i la : Nat} (fresh : Fresh G i)
    (r : G.1.constType la 0 ltAddType 0) (authentic : reserved (ltSuccPoint i la)) :
    PointStep reserved G (ltSuccPoint i la) (publishPoint G (ltSuccPoint i la)) := by
  obtain ⟨inferred,check,conv⟩ := ltSuccChecked s r
  refine .admit fresh authentic ltSuccClosed .zero (NatDivPoint.formedLtSucc s.fuel.order s.fuel.nat) ?_ (fun _ _ => rfl)
  intro v h
  obtain rfl := Option.some.inj h
  exact ⟨ltSuccValueClosed la,inferred,check,conv⟩

end VLean.TermAdmission.NatDivLtSucc
