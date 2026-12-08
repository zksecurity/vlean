/- The top-level exported Nat.div is a dependent conditional between its
   checked worker and the zero numeral. Its ordinary and zero-divisor
   rows use the operation's authenticated publication class. -/
import Proof.TermAdmission.NatDecWitness
import Proof.TermAdmission.DiteWitness
import Proof.TermAdmission.NatMulWitness

set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace VLean.TermAdmission.NatDivPoint
open Core Core.Admission Core.Families Core.Families.Example
open Core.Recursive (baseFull)
open Core.Families.Example.Natural (N S L)
open NatAddWitnessCases (NatSlots checkN checkS fixedConst)
open EqualityElimination (lamCheck)
open NatDec (ltApp)
open Core.Primitive Core.Arithmetic
open NaturalLiteral (zeroLiteral oneLiteral boundedOne)

private abbrev P : Expr := .sort .zero
private abbrev T : Expr := .sort L
def zeroTerm := NatWitnessOfNat.numeral 0
def positive (b : Expr) := ltApp zeroTerm b
def goType : Expr :=
  .pi N (.pi (positive (.bvar 0)) (.pi N (.pi N (.pi (ltApp (.bvar 0) (.bvar 1)) N))))
def ltSuccType : Expr := .pi N (ltApp (.bvar 0) (.app S (.bvar 0)))
private def n := Expr.fvar 0 N
private def k := Expr.fvar 1 N
private def yes := Expr.fvar 2 (positive k)
private def not (p : Expr) := Expr.app (.const 155 []) p
private def condTypeAt : Expr :=
  .pi T (.pi P (.pi (.app (.const 162 []) (.bvar 0))
    (.pi (.pi (.bvar 1) (.bvar 3)) (.pi (.pi (not (.bvar 2)) (.bvar 4)) (.bvar 4)))))
private def yesBody (goId : Nat) : Expr :=
  apps (.const goId []) [k,.bvar 0,.app S n,n,.app (.const 188 []) n]
private def yesBranch (goId : Nat) : Expr := .lam (positive k) (yesBody goId)
private def fallback (remainder : Bool) (x : Expr) := if remainder then x else zeroTerm
private def noBranch (remainder : Bool) : Expr := .lam (not (positive k)) (fallback remainder n)

def divType := NatAddPoint.addType
def bodyAt (goId : Nat) (remainder : Bool) : Expr :=
  .lam N (.lam N (apps (.const 166 [L]) [N,positive (.bvar 0),apps (.const 178 []) [zeroTerm,.bvar 0],
    .lam (positive (.bvar 0)) (apps (.const goId []) [.bvar 1,.bvar 0,.app S (.bvar 2),.bvar 2,
      .app (.const 188 []) (.bvar 2)]),.lam (not (positive (.bvar 0))) (fallback remainder (.bvar 2))]))
abbrev divValue := bodyAt 186 false
def point : Point := ⟨187,ConLeche.natDivName,0,divType,.definition divValue⟩
def modCore : Point := ⟨136,ConLeche.natName.str "modCore",0,divType,.definition (bodyAt 135 true)⟩

structure OpSlots (goId bl : Nat) (G : Context) : Prop where
  nat : NatSlots G
  order : NatDec.LtSlots bl G
  zeroTyped : Core.Check G.1 G.2 zeroTerm N
  cond : G.1.constType 166 1 (DiteWitness.diteType 155) 0
  not : G.1.constType 155 0 (.pi P P) 0
  go : G.1.constType goId 0 goType 0
  ltSucc : G.1.constType 188 0 ltSuccType 0
  decLt : G.1.constType 178 0 NatDec.decLtType 0

abbrev Slots := OpSlots 186

private theorem condLevels : LInstS (DiteWitness.diteType 155) [L] condTypeAt := by
  repeat' first
  | exact .linsts_skip _ _ rfl rfl
  | exact .lget_last [] _ _ rfl
  | apply LInstS.linsts_pi <;> try rfl
  | apply LInstS.linsts_sort <;> try rfl
  | apply LInstLS.linstls_param

theorem formedLtSucc {G : Context} {bl : Nat} (s : NatDec.LtSlots bl G) (ns : NatSlots G) :
    HasSort G ltSuccType .zero := by
  have hn : Core.Check G.1 G.2 n N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have ss := appCheck (Γ := G) (B := N) (checkS ns) hn rfl (by decide) ⟨rfl,rfl⟩
  exact ⟨_,piCheck (Γ := G) (B := ltApp (.bvar 0) (.app S (.bvar 0))) (checkN ns)
    (NatDec.typeLt s hn ss rfl rfl) (.limax_zero_r _) rfl,.inl rfl⟩

private theorem yesTyped {G : Context} {goId bl : Nat} (s : OpSlots goId bl G)
    (hk : Core.Check G.1 G.2 k N) (hn : Core.Check G.1 G.2 n N)
    (pos : Core.Check G.1 G.2 (positive k) P) :
    Core.Check G.1 G.2 (yesBranch goId) (.pi (positive k) N) := by
  have g₁ := appCheck (Γ := G) (B := .pi (positive (.bvar 0))
    (.pi N (.pi N (.pi (ltApp (.bvar 0) (.bvar 1)) N)))) (fixedConst s.go rfl rfl rfl) hk
    rfl (of_decide_eq_true rfl) ⟨rfl,rfl⟩
  have g₂ := appCheck (Γ := G) (B := .pi N (.pi N (.pi (ltApp (.bvar 0) (.bvar 1)) N)))
    g₁ (baseFull (.check_fvar 2 (positive k) ⟨rfl,rfl⟩)) rfl (of_decide_eq_true rfl) ⟨rfl,rfl⟩
  let sn := Expr.app S n
  have hs : Core.Check G.1 G.2 sn N := appCheck (Γ := G) (B := N) (checkS s.nat) hn rfl (of_decide_eq_true rfl) ⟨rfl,rfl⟩
  have g₃ := appCheck (Γ := G) (B := .pi N (.pi (ltApp (.bvar 0) (.bvar 1)) N)) g₂ hs
    rfl (of_decide_eq_true rfl) ⟨rfl,rfl⟩
  have g₄ := appCheck (Γ := G) (B := .pi (ltApp (.bvar 0) sn) N) g₃ hn rfl (of_decide_eq_true rfl) ⟨rfl,rfl⟩
  have p := appCheck (Γ := G) (B := ltApp (.bvar 0) (.app S (.bvar 0)))
    (fixedConst s.ltSucc rfl rfl rfl) hn rfl (of_decide_eq_true rfl) ⟨rfl,rfl⟩
  have body : Core.Check G.1 G.2 (apps (.const goId []) [k,yes,sn,n,.app (.const 188 []) n]) N :=
    appCheck (Γ := G) (B := N) g₄ p rfl (of_decide_eq_true rfl) ⟨rfl,rfl⟩
  exact lamCheck (Γ := G) (d := 2) (D := positive k) (b := yesBody goId) pos body (of_decide_eq_true rfl) ⟨rfl,rfl⟩
    (by simp [agrees,N]) (of_decide_eq_true rfl)

local macro "closeBody" G:ident goId:ident s:ident hit:ident noTyped:ident r:term : tactic => `(tactic|
  (
    let body := apps (.const 166 [L]) [N,positive k,apps (.const 178 []) [zeroTerm,k],yesBranch $goId,noBranch $r]
    have result : Core.Check ($G).1 ($G).2 body N :=
      appCheck (Γ := $G) (B := N) $hit $noTyped rfl (of_decide_eq_true rfl) ⟨rfl,rfl⟩
    have second := lamCheck (Γ := $G) (d := 1) (D := N) (b := Example.bind 1 0 body) (checkN ($s).nat)
      (by exact result) (of_decide_eq_true rfl) ⟨rfl,rfl⟩ (by simp [agrees,N]) (of_decide_eq_true rfl)
    exact lamCheck (Γ := $G) (d := 0) (D := N) (b := Example.bind 0 0 (.lam N (Example.bind 1 0 body)))
      (checkN ($s).nat) (by exact second) (of_decide_eq_true rfl) ⟨rfl,rfl⟩ (by simp [agrees,Example.bind,N]) (of_decide_eq_true rfl)))

theorem checkedAt {G : Context} {goId bl : Nat} (s : OpSlots goId bl G) (remainder : Bool) :
    Core.Check G.1 G.2 (bodyAt goId remainder) divType := by
  have hn : Core.Check G.1 G.2 n N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have hk : Core.Check G.1 G.2 k N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have pos := NatDec.typeLt s.order s.zeroTyped hk rfl rfl
  have givenNot := appCheck (Γ := G) (B := P) (fixedConst s.not rfl rfl rfl) pos rfl (of_decide_eq_true rfl) ⟨rfl,rfl⟩
  have noTyped : Core.Check G.1 G.2 (noBranch remainder) (.pi (not (positive k)) N) := by
    cases remainder
    · exact lamCheck (Γ := G) (d := 2) (D := not (positive k)) (b := zeroTerm) givenNot
        s.zeroTyped (of_decide_eq_true rfl) ⟨rfl,rfl⟩ (by simp [agrees,N]) (of_decide_eq_true rfl)
    · exact lamCheck (Γ := G) (d := 2) (D := not (positive k)) (b := n) givenNot
        hn (of_decide_eq_true rfl) ⟨rfl,rfl⟩ (by simp [agrees,N]) (of_decide_eq_true rfl)
  have dec₁ := appCheck (Γ := G) (B := .pi N (.app (.const 162 []) (ltApp (.bvar 1) (.bvar 0))))
    (fixedConst s.decLt rfl rfl rfl) s.zeroTyped rfl (of_decide_eq_true rfl) ⟨rfl,rfl⟩
  have dec₂ := appCheck (Γ := G) (B := .app (.const 162 []) (ltApp zeroTerm (.bvar 0))) dec₁ hk
    rfl (of_decide_eq_true rfl) ⟨rfl,rfl⟩
  have call : Core.Check G.1 G.2 (.const 166 [L]) condTypeAt :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.cond condLevels ⟨rfl,rfl⟩)
  have f := appCheck (Γ := G) (B := .pi P (.pi (.app (.const 162 []) (.bvar 0))
    (.pi (.pi (.bvar 1) (.bvar 3)) (.pi (.pi (not (.bvar 2)) (.bvar 4)) (.bvar 4)))))
    call (checkN s.nat) rfl (of_decide_eq_true rfl) ⟨rfl,rfl⟩
  have g := appCheck (Γ := G) (B := .pi (.app (.const 162 []) (.bvar 0))
    (.pi (.pi (.bvar 1) N) (.pi (.pi (not (.bvar 2)) N) N))) f pos rfl (of_decide_eq_true rfl) ⟨rfl,rfl⟩
  have h := appCheck (Γ := G) (B := .pi (.pi (positive k) N) (.pi (.pi (not (positive k)) N) N))
    g dec₂ rfl (of_decide_eq_true rfl) ⟨rfl,rfl⟩
  have hit := appCheck (Γ := G) (B := .pi (.pi (not (positive k)) N) N) h (yesTyped s hk hn pos)
    rfl (of_decide_eq_true rfl) ⟨rfl,rfl⟩
  cases remainder
  · closeBody G goId s hit noTyped false
  · closeBody G goId s hit noTyped true

theorem step {G : Context} {prior : List Declaration} {bl : Nat} (s : Slots bl G)
    (fresh : Fresh G 187) (auth : Reserved.pointMatches (canonical prior) point = true) :
    PointStep (fun p => p.name ∈ Reserved.protectedNames → Reserved.pointMatches (canonical prior) p = true)
      G point (publishPoint G point) := by
  refine .admit fresh (fun _ => auth) ⟨rfl,rfl,by decide⟩ L (NatAddPoint.formed s.nat) ?_
    (fun _ h => nomatch h)
  intro body h
  obtain rfl : divValue = body := Option.some.inj h
  exact ⟨⟨rfl,rfl,by decide⟩,divType,checkedAt s false,.inl rfl⟩

theorem modCoreStep {G : Context} {auth : Point → Prop} {bl : Nat} (s : OpSlots 135 bl G)
    (fresh : Fresh G 136) (authentic : auth modCore) : PointStep auth G modCore (publishPoint G modCore) := by
  refine .admit fresh authentic ⟨rfl,rfl,by decide⟩ L (NatAddPoint.formed s.nat) ?_ (fun _ h => nomatch h)
  intro body h
  obtain rfl : bodyAt 135 true = body := Option.some.inj h
  exact ⟨⟨rfl,rfl,by decide⟩,divType,checkedAt s true,.inl rfl⟩

private def reads : ReadFlags := ⟨false,false⟩

private theorem skips (l : Literal) : reads.skips l.expr l.expr l.expr := by
  intro b _; cases b <;> rfl
private theorem steps (G : Context) (l : Literal) :
    reads.steps (Core.Red G.1 G.2) l.expr l.expr l.expr := by
  intro b h; cases b <;> contradiction

theorem divZero (G : Context) :
    Core.Red (publishPoint G point).1 (publishPoint G point).2 (app₂ 187 (.natLit 1) (.natLit 0)) (.natLit 0) :=
  baseFull (.red_nat_div_zero 187 0 divType oneLiteral.expr zeroLiteral.expr oneLiteral.expr zeroLiteral.expr
    oneLiteral zeroLiteral zeroLiteral (by unfold natBounded; decide) rfl (.inr ⟨rfl,rfl,rfl⟩)
    reads reads (steps _ _) (skips _) (steps _ _) (skips _) rfl rfl ⟨rfl,rfl⟩)

private theorem oneProduct : NatProduct oneLiteral.digits oneLiteral.digits oneLiteral.digits := by
  refine .nat_product_small (by decide) (by decide) (by decide) ?_
  exact ⟨1,0,1,0,0,0,0,by decide,by decide,by decide,by decide,by decide,by decide,by decide,
    by decide,by decide,rfl,rfl,rfl,rfl,rfl⟩

private theorem sumOneZero : Sum oneLiteral zeroLiteral oneLiteral :=
  .nat_add_snoc 0 false false .nat_add_nil (by decide)

private theorem sumZeroOne : Sum zeroLiteral oneLiteral oneLiteral :=
  .nat_add_snoc 0 false false .nat_add_nil (by decide)

theorem divOne (G : Context) :
    Core.Red (publishPoint G point).1 (publishPoint G point).2 (app₂ 187 (.natLit 1) (.natLit 1)) (.natLit 1) :=
  baseFull (.red_nat_div 187 0 divType oneLiteral.expr oneLiteral.expr oneLiteral.expr oneLiteral.expr
    oneLiteral oneLiteral oneLiteral oneLiteral zeroLiteral oneLiteral oneLiteral
    boundedOne rfl (.inr ⟨rfl,rfl,rfl⟩) reads reads (steps _ _) (skips _) (steps _ _) (skips _)
    (by decide) oneProduct sumOneZero sumZeroOne rfl ⟨rfl,rfl⟩)

private def reference : Reserved.History := fun i =>
  match i with
  | 0 => some ConLeche.natName
  | 2 => some ConLeche.natSuccName
  | 31 => some (.str (.str .anonymous "OfNat") "ofNat")
  | 32 => some (.str .anonymous "instOfNatNat")
  | 79 => some (.str (.str .anonymous "LT") "lt")
  | 80 => some (.str .anonymous "instLTNat")
  | 155 => some (.str .anonymous "Not")
  | 166 => some (.str .anonymous "dite")
  | 178 => some (ConLeche.natName.str "decLt")
  | 186 => some (ConLeche.natDivName.str "go")
  | 188 => some (ConLeche.natName.str "lt_succ_self")
  | _ => none

set_option maxRecDepth 100000 in
theorem authenticated : Reserved.pointMatches reference point = true := by decide

set_option maxRecDepth 100000 in
theorem modCoreAuthenticated : Reserved.pointMatches
    (fun i => if i = 135 then some ((ConLeche.natName.str "modCore").str "go") else reference i)
    modCore = true := by decide

end VLean.TermAdmission.NatDivPoint
