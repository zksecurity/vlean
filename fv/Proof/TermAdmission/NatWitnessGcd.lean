/- The exported gcd worker, pair wrapper and literal row. All value
   checks read only the earlier declarations of the admitted prefix. -/
import Proof.TermAdmission.NatWitnessBitwise

set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace VLean.TermAdmission.NatWitnessGcd
open Core Core.Admission Core.Families Core.Families.Example
open Core.Primitive Core.Arithmetic
open Core.Recursive (baseFull)
open Core.Families.Example.Natural (N L)
open NatAddWitnessCases (checkN fixedConst)
open NatAddWitnessCases.MatchOne (appCheckC piDefEq)
open NatAddWitness.PUnitBlock (piAt)
open EqualityElimination (lamCheck)
open NatWitnessPSigmaNat (pairs pair cases fibers minorType)
open NatWitnessPairFix (M size workerType fixCall)
open NatWitnessBitwise (recTy motive pl recP ihW workerInferT piDefEq2 piOfRed' lamBind)
open NatWitnessPairRecursion
open NatWitnessFixTypes (inv)
open NatDivMatch (appCheckR)

private abbrev P : Expr := .sort .zero
-- The decreasing hypothesis returns Nat directly, as in the exported worker.
def recur (p : Expr) := Expr.pi pairs (.pi (inv L pairs size (.bvar 0) p) N)
def unaryType : Expr := .pi pairs N
def value : Expr := .lam N (.lam N (.app (.const 246 []) (pair (.bvar 1) (.bvar 0))))
def point : Point := ⟨247,ConLeche.natGcdName,0,NatDivPoint.divType,.definition value⟩

structure Slots (G : Context) : Prop where
  base : NatWitnessPairRecursion.Slots G
  proof : G.1.constType 244 0 (proofType false) 0

private def x := natLocal 0
private def y := natLocal 1
private def pairXY := pair x y
private def pr := zeroEq x
private def rec := Expr.fvar 2 (recur pairXY)
private def yesBody := Expr.lam pr y
private def noProof := Expr.fvar 3 (neg pr)
private def noBody := Expr.lam (neg pr) (.app (.app rec (gNext x y)) (apps (.const 244 []) [x,y,.bvar 0]))
private def minorBody := dite pr (apps (.const 194 []) [x,zeroTerm]) yesBody noBody

private theorem typeNeg {G : Context} (s : Slots G) : Core.Check G.1 G.2 (neg pr) P :=
  notTyped s.base (eqTyped s.base (typeLocal G 0) s.base.zero rfl rfl) rfl

private theorem recurCall {G : Context} (s : Slots G) :
    Core.Check G.1 G.2 (.app (.app rec (gNext x y)) (apps (.const 244 []) [x,y,noProof]))
      N := by
  have n := s.base.fix.pairs.nat
  have m := NatWitnessBinary.checked n s.base.mod (typeLocal G 1) (typeLocal G 0) rfl rfl
  have target : Core.Check G.1 G.2 (gNext x y) pairs :=
    NatWitnessPSigmaNat.typedPair s.base.fix.pairs m (typeLocal G 0) rfl rfl
  have r : Core.Check G.1 G.2 rec (recur pairXY) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have f := appCheck (Γ := G) (A := pairs) (B := .pi (inv L pairs size (.bvar 0) pairXY) N)
    r target rfl (by decide) ⟨rfl,rfl⟩
  have p := fixedConst s.proof rfl rfl rfl
  have p₁ := appCheck (Γ := G) (A := N) (B := _) p (typeLocal G 0) rfl (by decide) ⟨rfl,rfl⟩
  have p₂ := appCheck (Γ := G) (A := N) (B := _) p₁ (typeLocal G 1) rfl (by decide) ⟨rfl,rfl⟩
  have p₃ : Core.Check G.1 G.2 (apps (.const 244 []) [x,y,noProof]) (decrease false x y) :=
    appCheck (Γ := G) (A := neg pr) (B := decrease false x y) p₂
      (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) rfl (by decide) ⟨rfl,rfl⟩
  exact appCheck (Γ := G) (A := decrease false x y) (B := N) f p₃
    rfl (by decide) ⟨rfl,rfl⟩

private theorem checkedMinorBody {G : Context} (s : Slots G) :
    Core.Check G.1 G.2 minorBody N := by
  have p := eqTyped s.base (typeLocal G 0) s.base.zero rfl rfl
  have yb : Core.Check G.1 G.2 yesBody (.pi pr N) :=
    lamCheck (Γ := G) (d := 3) (D := pr) (b := y) (T := N) p (typeLocal G 1)
      (by decide) ⟨rfl,rfl⟩ (by simp [agrees,N]) (by decide)
  have nb : Core.Check G.1 G.2 noBody (.pi (neg pr) N) :=
    lamCheck (Γ := G) (d := 3) (D := neg pr)
      (b := .app (.app rec (gNext x y)) (apps (.const 244 []) [x,y,.bvar 0]))
      (T := N) (typeNeg s) (recurCall s) (by decide) ⟨rfl,rfl⟩
      (by simp [agrees,gNext,modulo,modPin,NatWitnessBinary.call,x,y,natLocal,pair,apps,M,pairs,fibers,N])
      (by decide)
  exact typedDite s.base p (typedDecNat s.base (typeLocal G 0) s.base.zero rfl rfl)
    yb nb rfl rfl rfl rfl

private theorem ihSort {G : Context} (s : Slots G) : Core.Check G.1 G.2 (recur pairXY) (.sort L) := by
  have iv := NatWitnessFixTypes.invTypedC s.base.inv L (NatWitnessPSigmaNat.typePairs s.base.fix.pairs)
    (NatWitnessPairFix.sizeTyped s.base.fix) (fun _ => NatWitnessPairFix.sizeConv s.base.fix)
    (baseFull (.check_fvar 5 pairs ⟨rfl,rfl⟩) : Core.Check G.1 G.2 (.fvar 5 pairs) pairs)
    (NatWitnessPSigmaNat.typedPair s.base.fix.pairs (typeLocal G 0) (typeLocal G 1) rfl rfl) rfl rfl rfl rfl
  have c := piAt (Γ := G) (d := 6) (A := inv L pairs size (.fvar 5 pairs) pairXY)
    (B := N) iv (checkN s.base.fix.pairs.nat) (.limax_zero_l _) (by decide) (by decide) rfl rfl
  exact piAt (Γ := G) (d := 5) (A := pairs) (NatWitnessPSigmaNat.typePairs s.base.fix.pairs) c
    (.limax_same _) (by decide) (by decide) rfl rfl

def minor : Expr :=
  .lam N (Example.bind 0 0 (.lam N (Example.bind 1 0
    (.lam (recur pairXY) (Example.bind 2 0 minorBody)))))
def worker : Expr :=
  .lam pairs (.lam recTy (.app (cases L motive (.bvar 1) minor) (.bvar 0)))
def unary : Point := ⟨246,ConLeche.natGcdName.str "_unary",0,unaryType,.definition (fixCall worker)⟩
def minorInferT : Expr := .pi N (Example.bind 0 0 (.pi N (Example.bind 1 0 (.pi (recur pairXY) N))))

local macro "scopeProof" : tactic => `(tactic|
  simp [agrees,Example.bind,N,x,y,natLocal,pairXY,recur,inv,size,pairs,fibers,pair,
    NatWitnessFixTypes.inv,NatWitnessFixTypes.order,NatDec.ltApp,
    NatWitnessPairFix.size,M,NatWitnessPairFix.pick,cases,apps,Expr.fvb,Expr.lbr,
    pl,recP,recTy,minor,motive,NatWitnessBitwise.motive,NatWitnessBitwise.recTy,NatWitnessBitwise.pl,
    NatWitnessBitwise.recP])

private theorem minorChecked {G : Context} (s : Slots G) : Core.Check G.1 G.2 minor minorInferT := by
  have n := checkN s.base.fix.pairs.nat
  have c₂ := lamBind (d := 2) (T := N) (ihSort s) (checkedMinorBody s)
    (by decide) ⟨by decide,by decide⟩ (by simp [agrees,N]) (by decide) rfl
  have c₁ := lamBind (d := 1) n c₂ (by decide) ⟨by decide,by decide⟩
    (by scopeProof) (by decide) rfl
  exact lamBind (d := 0) n c₁ (by decide) ⟨by decide,by decide⟩
    (by scopeProof) (by decide) rfl

private theorem minorConv {G : Context} (s : Slots G) :
    Core.DefEq G.1 G.2 minorInferT (minorType motive) true := by
  apply piDefEq (d := 0) (by decide) (by decide) (by decide) (by decide) rfl rfl
  refine piDefEq2 (d := 1) ?_ (by decide) (by decide) (by decide) (by decide) rfl rfl ?_
  · exact NatWitnessPSigmaNat.toFiber s.base.fix.pairs x rfl
  · exact piOfRed' (e := .app motive pairXY) (a := recur pairXY) (b := N)
      (Recursive.betaChainRow (k := 0) rfl rfl) (by decide) (by decide)

private theorem workerChecked {G : Context} (s : Slots G) : Core.Check G.1 G.2 worker workerInferT := by
  have typeP := NatWitnessPSigmaNat.typePairs s.base.fix.pairs
  have casesChecked := NatWitnessPSigmaNat.typedCasesC (x := pl) s.base.fix.pairs
    (NatWitnessBitwise.motiveChecked s.base) (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩))
    (minorChecked s) (fun _ => minorConv s) (by decide) (by decide) (by decide)
  have body : Core.Check G.1 G.2 (.app (cases L motive pl minor) ihW) N :=
    appCheckR (Γ := G) (A := recP) (A' := recP) (B := N) casesChecked
      (Recursive.betaChainRow (k := 0) (t := .pi recP N) rfl rfl)
      (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) (fun h => (h rfl).elim) (by decide) (by decide) ⟨rfl,rfl⟩
  have w := lamBind (d := 2) (T := N) (NatWitnessBitwise.recSort s.base) body
    (by decide) ⟨by decide,by decide⟩ (by simp [agrees,N]) (by decide) rfl
  exact lamBind (d := 1) typeP w (by decide) ⟨by decide,by decide⟩
    (by scopeProof) (by decide) rfl

theorem unaryStep {G : Context} {auth : Point → Prop} (s : Slots G)
    (fresh : Fresh G 246) (matched : auth unary) : PointStep auth G unary (publishPoint G unary) := by
  have formed : Core.Check G.1 G.2 unaryType (.sort L) :=
    piAt (Γ := G) (d := 0) (NatWitnessPSigmaNat.typePairs s.base.fix.pairs)
      (checkN s.base.fix.pairs.nat) (.limax_same _) (by decide) (by decide) rfl rfl
  refine .admit fresh matched ⟨rfl,rfl,by decide⟩ L ⟨_,formed,.inl rfl⟩ ?_ (fun _ h => nomatch h)
  intro v hv
  obtain rfl := Option.some.inj hv
  refine ⟨⟨rfl,rfl,by decide⟩,_,NatWitnessBitwise.typedFixC s.base (workerChecked s)
    (fun _ => NatWitnessBitwise.workerConv s.base) (by decide),.inr ?_⟩
  apply piDefEq (d := 0) (by decide) (by decide) (by decide) (by decide) rfl rfl
  exact NatWitnessPairFix.fromM s.base.fix (.fvar 0 pairs) rfl

theorem step {G : Context} {auth : Point → Prop} (s : NatWitnessPSigmaNat.Slots G)
    (ty : G.1.constType 246 0 unaryType 0) (fresh : Fresh G 247) (matched : auth point) :
    PointStep auth G point (publishPoint G point) := by
  have n := checkN s.nat
  have formed : Core.Check G.1 G.2 NatDivPoint.divType (.sort L) :=
    piAt (Γ := G) (d := 0) n (piAt (d := 1) n n (.limax_same _) (by decide) (by decide) rfl rfl)
      (.limax_same _) (by decide) (by decide) rfl rfl
  have vals := NatWitnessPSigmaNat.typedPair s (typeLocal G 0) (typeLocal G 1) rfl rfl
  have f : Core.Check G.1 G.2 (.app (.const 246 []) pairXY) N :=
    appCheck (Γ := G) (A := pairs) (B := N) (fixedConst ty rfl rfl rfl) vals rfl (by decide) ⟨rfl,rfl⟩
  have l := lamBind (d := 1) n f (by decide) ⟨by decide,by decide⟩ (by simp [agrees,N]) (by decide) rfl
  have v : Core.Check G.1 G.2 value NatDivPoint.divType :=
    lamBind (d := 0) n l (by decide) ⟨by decide,by decide⟩ (by scopeProof) (by decide) rfl
  refine .admit fresh matched ⟨rfl,rfl,by decide⟩ L ⟨_,formed,.inl rfl⟩ ?_ (fun _ h => nomatch h)
  intro _ hv
  obtain rfl := Option.some.inj hv
  exact ⟨⟨rfl,rfl,by decide⟩,_,v,.inl rfl⟩

private def hist : Reserved.History := fun i =>
  match i with
  | 0 => some ConLeche.natName
  | 31 => some (.str (.str .anonymous "OfNat") "ofNat")
  | 32 => some (.str .anonymous "instOfNatNat")
  | 79 => some (.str (.str .anonymous "LT") "lt")
  | 80 => some (.str .anonymous "instLTNat")
  | 155 => some (.str .anonymous "Not")
  | 166 => some (.str .anonymous "dite")
  | 170 => some ConLeche.eqName
  | 194 => some (.str .anonymous "instDecidableEqNat")
  | 230 => some PSigmaBlock.name
  | 231 => some (PSigmaBlock.name.str "mk")
  | 233 => some PSigmaCasesOn.casesName
  | 234 => some (.str .anonymous "InvImage")
  | 243 => some (.str (.str (.str .anonymous "WellFounded") "Nat") "fix")
  | 304 => some (ConLeche.natName.str "instMod")
  | 308 => some (.str (.str .anonymous "HMod") "hMod")
  | 309 => some (.str .anonymous "instHMod")
  | 244 => some (proofKey false)
  | 246 => some unary.name
  | _ => none

theorem authenticated : Reserved.pointMatches hist unary = true ∧ Reserved.pointMatches hist point = true := by
  decide

open NaturalLiteral (oneLiteral zeroLiteral boundedOne)

private def reads : ReadFlags := ⟨false,false⟩
private theorem steps (G : Context) :
    reads.steps (Core.Red G.1 G.2) oneLiteral.expr oneLiteral.expr oneLiteral.expr := by
  intro b yes; cases b <;> contradiction
private theorem skips : reads.skips oneLiteral.expr oneLiteral.expr oneLiteral.expr := by
  intro b _; cases b <;> rfl
private theorem oneProduct : NatProduct oneLiteral.digits oneLiteral.digits oneLiteral.digits := by
  refine .nat_product_small (by decide) (by decide) (by decide) ?_
  exact ⟨1,0,1,0,0,0,0,by decide,by decide,by decide,by decide,by decide,by decide,by decide,
    by decide,by decide,rfl,rfl,rfl,rfl,rfl⟩
private theorem zeroProduct : NatProduct zeroLiteral.digits oneLiteral.digits zeroLiteral.digits :=
  .nat_product_complete false (fun _ => .nat_product_start _ _ rfl rfl) (by intro h; contradiction)
private theorem sumZeroOne : Sum zeroLiteral oneLiteral oneLiteral :=
  .nat_add_snoc 0 false false .nat_add_nil (by decide)

/-- Nonzero operands and result use the left Bézout row with coefficients one and zero. -/
theorem reduces (G : Context) :
    Core.Red (publishPoint G point).1 (publishPoint G point).2 (app₂ 247 (.natLit 1) (.natLit 1)) (.natLit 1) :=
  baseFull (.red_nat_gcd_left 247 0 point.type oneLiteral.expr oneLiteral.expr oneLiteral.expr oneLiteral.expr
    oneLiteral oneLiteral oneLiteral oneLiteral oneLiteral oneLiteral zeroLiteral oneLiteral zeroLiteral
    boundedOne rfl (.inr ⟨rfl,rfl,rfl⟩) reads reads (steps _) skips (steps _) skips
    oneProduct oneProduct oneProduct zeroProduct sumZeroOne ⟨rfl,rfl⟩)

end VLean.TermAdmission.NatWitnessGcd
