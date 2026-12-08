/- `UInt32.size` converts to `2 ^ 32`: the left side is the numeral `4294967296` by the delta of slot 330, and
`HPow.hPow Nat Nat Nat inst 2 32` unfolds through the two instance projections and the delta of `Nat.pow` to the
literal row at `(2, 32)`. Both sides reduce to the literal `4294967296`. -/
import Proof.TermAdmission.NatWitnessCharConv

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace VLean.TermAdmission.NatWitnessCharSize
open Core Core.Admission Core.Families Core.Families.Example CoreSoundness
open Core.Recursive (baseFull)
open Core.Families.Example.Natural (N)
open NatDec (ltApp)
open NatWitnessOfNat (numeral)
open NatWitnessCharConv
open NatWitnessBitVec (powTwo)

private abbrev Z : Level := .zero
private abbrev one : Level := .succ .zero

/-! ## The levels-instantiated values -/

def outZ : Expr := NatWitnessOutParam.outP Z

def hPowVal0 : Expr :=
  .lam (.sort one) (.lam (.sort one) (.lam outZ
    (.lam (.app (.app (.app (.const 318 [Z,Z,Z]) (.bvar 2)) (.bvar 1)) (.bvar 0)) (.proj 318 0 (.bvar 0)))))

def instHPowVal0 : Expr :=
  .lam (.sort one) (.lam (.sort one) (.lam (.app (.app (.const 314 [Z,Z]) (.bvar 1)) (.bvar 0))
    (.app (.app (.app (.app (.const 319 [Z,Z,Z]) (.bvar 2)) (.bvar 1)) (.bvar 2))
      (.lam (.bvar 2) (.lam (.bvar 2)
        (.app (.app (.app (.app (.app (.const 324 [Z,Z]) (.bvar 4)) (.bvar 3)) (.bvar 2)) (.bvar 1)) (.bvar 0)))))))

def powPowVal0 : Expr :=
  .lam (.sort one) (.lam (.sort one) (.lam (.app (.app (.const 314 [Z,Z]) (.bvar 1)) (.bvar 0)) (.proj 314 0 (.bvar 0))))

def instPowNatVal0 : Expr :=
  .lam (.sort one) (.lam (.app (.const 310 [Z]) (.bvar 0))
    (.app (.app (.app (.const 315 [Z,Z]) (.bvar 1)) N)
      (.lam (.bvar 1) (.lam N (.app (.app (.app (.app (.const 323 [Z]) (.bvar 3)) (.bvar 2)) (.bvar 1)) (.bvar 0))))))

def natPowPowVal0 : Expr :=
  .lam (.sort one) (.lam (.app (.const 310 [Z]) (.bvar 0)) (.proj 310 0 (.bvar 0)))

local macro "zeroLevels" : tactic => `(tactic|
  repeat' first
  | exact .linsts_skip _ _ rfl rfl
  | exact .lget_last [] _ _ rfl
  | exact .lget_last [_] _ _ rfl
  | exact .lget_last [_,_] _ _ rfl
  | exact .lget_prev [_] _ _ 0 (by decide) (.lget_last [] _ _ rfl)
  | exact .lget_prev [_,_] _ _ 1 (by decide) (.lget_last [_] _ _ rfl)
  | exact .lget_prev [_,_] _ _ 0 (by decide) (.lget_prev [_] _ _ 0 (by decide) (.lget_last [] _ _ rfl))
  | apply LInstS.linsts_pi <;> try rfl
  | apply LInstS.linsts_lam <;> try rfl
  | apply LInstS.linsts_app <;> try rfl
  | apply LInstS.linsts_const <;> try rfl
  | apply LInstS.linsts_sort <;> try rfl
  | refine LInstAS.linstas_snoc [] [] _ _ _ (.linstas_nil _) ?_
  | refine LInstAS.linstas_snoc [_] [_] _ _ _ ?_ ?_
  | refine LInstAS.linstas_snoc [_,_] [_,_] _ _ _ ?_ ?_
  | apply LInstLS.linstls_succ
  | exact .linstls_skip _ _ rfl
  | apply LInstLS.linstls_param)

theorem hPowLv : LInstS NatWitnessHPow.projValue [Z,Z,Z] hPowVal0 := by
  unfold NatWitnessHPow.projValue hPowVal0 outZ NatWitnessOutParam.outP
  zeroLevels

theorem instHPowLv : LInstS (NatWitnessHPow.instValue 324) [Z,Z] instHPowVal0 := by
  unfold NatWitnessHPow.instValue instHPowVal0
  zeroLevels

theorem powPowLv : LInstS NatWitnessPow.projValue [Z,Z] powPowVal0 := by
  unfold NatWitnessPow.projValue powPowVal0
  zeroLevels

theorem instPowNatLv : LInstS (NatWitnessPow.instValue 323) [Z] instPowNatVal0 := by
  unfold NatWitnessPow.instValue instPowNatVal0
  zeroLevels

theorem natPowPowLv : LInstS NatWitnessNatPow.projValue [Z] natPowPowVal0 := by
  unfold NatWitnessNatPow.projValue natPowPowVal0
  zeroLevels

/-! ## Common reductions at levels -/

variable {G : Context}

/-- The slot reads of a delta at `n` universe levels. -/
structure DeltaReadL (G : Context) (c n : Nat) (v T : Expr) : Prop where
  cls : G.1.natOpClass c = 0
  elim : G.1.eliminator c = false
  value : G.1.constValue c v 0
  type : G.1.constType c n T 0

theorem redCallL {c n : Nat} {us : List Level} {v vi T : Expr} (d : DeltaReadL G c n v T) (arity : us.length = n)
    (inst : LInstS v us vi) (lb : vi.lbr = 0) (args : List Expr) (ha : ∀ a ∈ args, a.lbr = 0) {k : Nat} {out : Expr}
    (hb : Recursive.betaChain (k+1) (apps vi args) = some out) (endCl : out.lbr = 0) :
    Core.Red G.1 G.2 (apps (.const c us) args) out :=
  baseFull (.red_trans _ _ _
    (redSpine (baseFull (.red_delta c n 0 us v T vi arity d.cls d.elim d.value d.type inst ⟨rfl,lb⟩)) rfl lb args ha)
    (Recursive.betaChainRow hb endCl) ⟨lbrApps rfl ha,endCl⟩)

theorem redDeltaL {c n : Nat} {us : List Level} {v vi T : Expr} (d : DeltaReadL G c n v T) (arity : us.length = n)
    (inst : LInstS v us vi) (lb : vi.lbr = 0) : Core.Red G.1 G.2 (.const c us) vi :=
  baseFull (.red_delta c n 0 us v T vi arity d.cls d.elim d.value d.type inst ⟨rfl,lb⟩)

/-- A projection of a constructor application at levels reduces to the field. -/
theorem redProjCtorL {c i k np nf q : Nat} {us : List Level} {x major out : Expr} {args : List Expr} {flag : Nat}
    (step : x = major ∨ Core.Red G.1 G.2 x major) (fields : G.2.ctorData k np nf q) (hi : i < nf)
    (parent : G.2.ctorOf k c 0) (spine : Spine major (.const k us) args) (get : Get args (np + i) out)
    (data : G.2.indData c np 0 1 flag) (hl : args.length = np + nf) (univ : us.length = G.2.universeCount c)
    (cl : closedPair (.proj c i x) out) : Core.Red G.1 G.2 (.proj c i x) out := by
  apply Recursive.deriveFull
  refine .core (.reduce (.red_proj c i x major out step ?_ cl))
  exact ⟨k,np,nf,0,q,us,args,fields,hi,parent,spine,get,⟨rfl,⟨flag,data⟩,hl,univ⟩⟩

theorem shapeConstL (c : Nat) (us : List Level) (xs : List Expr) (he : G.1.eliminator c = false)
    (hc : G.1.natOpClass c = 0) : Core.Shape G.1 (apps (.const c us) xs) :=
  .shape_const _ c us xs (IotaWitness.spine c us xs) he (fun h => (h hc).elim) (fun h => by rw [hc] at h; cases h)

/-! ## `HPow.hPow Nat Nat Nat inst 2 32` reduces to `Nat.pow 2 32` -/

def two : Expr := numeral 2
def n32 : Expr := numeral 32
def instNP : Expr := .const 313 []
def instP : Expr := apps (.const 317 [Z]) [N,instNP]
def instH : Expr := apps (.const 322 [Z,Z]) [N,N,instP]
def fieldH : Expr :=
  .lam N (.lam N (apps (.const 324 [Z,Z]) [N,N,instP,.bvar 1,.bvar 0]))
def fieldP : Expr :=
  .lam N (.lam N (apps (.const 323 [Z]) [N,instNP,.bvar 1,.bvar 0]))

structure PowReads (G : Context) : Prop where
  hPow : DeltaReadL G 321 3 NatWitnessHPow.projValue NatWitnessHPow.projType
  instHPow : DeltaReadL G 322 2 (NatWitnessHPow.instValue 324) NatWitnessHPow.instType
  powPow : DeltaReadL G 324 2 NatWitnessPow.projValue NatWitnessPow.projType
  instPowNat : DeltaReadL G 317 1 (NatWitnessPow.instValue 323) NatWitnessPow.instType
  natPowPow : DeltaReadL G 323 1 NatWitnessNatPow.projValue NatWitnessNatPow.projType
  instNatPow : DeltaReadL G 313 0 (NatWitnessNatPow.instValue 44) NatWitnessNatPow.instType
  hpowS : NatWitnessHPow.Slots G
  powS : NatWitnessPow.Slots G
  npS : NatWitnessNatPow.Slots G

theorem redToNatPow (s : PowReads G) :
    Core.Red G.1 G.2 (powTwo (numeral 32)) (apps (.const 44 []) [two,n32]) := by
  -- the head `HPow.hPow` and its projection of the instance
  have p1 : Core.Red G.1 G.2 (apps (.const 321 [Z,Z,Z]) [N,N,N,instH,two,n32])
      (apps (.proj 318 0 instH) [two,n32]) :=
    redCallL s.hPow rfl hPowLv (by decide) [N,N,N,instH,two,n32] (by decide) (k := 3) rfl (by decide)
  have i1 : Core.Red G.1 G.2 instH (apps (.const 319 [Z,Z,Z]) [N,N,N,fieldH]) :=
    redCallL s.instHPow rfl instHPowLv (by decide) [N,N,instP] (by decide) (k := 2) rfl (by decide)
  have f1 : Core.Red G.1 G.2 (.proj 318 0 instH) fieldH :=
    redProjCtorL (major := apps (.const 319 [Z,Z,Z]) [N,N,N,fieldH]) (args := [N,N,N,fieldH]) (.inr i1)
      s.hpowS.fields (by decide) s.hpowS.parent (IotaWitness.spine 319 [Z,Z,Z] [N,N,N,fieldH]) (getOfLookup rfl)
      s.hpowS.data rfl s.hpowS.universes.symm ⟨by decide,by decide⟩
  have p2 := redSpine f1 (by decide) (by decide) [two,n32] (by decide)
  have p3 : Core.Red G.1 G.2 (apps fieldH [two,n32]) (apps (.const 324 [Z,Z]) [N,N,instP,two,n32]) :=
    Recursive.betaChainRow (k := 1) rfl (by decide)
  have p4 : Core.Red G.1 G.2 (apps (.const 324 [Z,Z]) [N,N,instP,two,n32]) (apps (.proj 314 0 instP) [two,n32]) :=
    redCallL s.powPow rfl powPowLv (by decide) [N,N,instP,two,n32] (by decide) (k := 2) rfl (by decide)
  have i2 : Core.Red G.1 G.2 instP (apps (.const 315 [Z,Z]) [N,N,fieldP]) :=
    redCallL s.instPowNat rfl instPowNatLv (by decide) [N,instNP] (by decide) (k := 1) rfl (by decide)
  have f2 : Core.Red G.1 G.2 (.proj 314 0 instP) fieldP :=
    redProjCtorL (major := apps (.const 315 [Z,Z]) [N,N,fieldP]) (args := [N,N,fieldP]) (.inr i2)
      s.powS.fields (by decide) s.powS.parent (IotaWitness.spine 315 [Z,Z] [N,N,fieldP]) (getOfLookup rfl)
      s.powS.data rfl s.powS.universes.symm ⟨by decide,by decide⟩
  have p5 := redSpine f2 (by decide) (by decide) [two,n32] (by decide)
  have p6 : Core.Red G.1 G.2 (apps fieldP [two,n32]) (apps (.const 323 [Z]) [N,instNP,two,n32]) :=
    Recursive.betaChainRow (k := 1) rfl (by decide)
  have p7 : Core.Red G.1 G.2 (apps (.const 323 [Z]) [N,instNP,two,n32]) (apps (.proj 310 0 instNP) [two,n32]) :=
    redCallL s.natPowPow rfl natPowPowLv (by decide) [N,instNP,two,n32] (by decide) (k := 1) rfl (by decide)
  have i3 : Core.Red G.1 G.2 instNP (apps (.const 311 [Z]) [N,.const 44 []]) :=
    redDeltaL s.instNatPow rfl (.linsts_skip _ _ (by decide) (by decide)) (by decide)
  have f3 : Core.Red G.1 G.2 (.proj 310 0 instNP) (.const 44 []) :=
    redProjCtorL (major := apps (.const 311 [Z]) [N,.const 44 []]) (args := [N,.const 44 []]) (.inr i3)
      s.npS.fields (by decide) s.npS.parent (IotaWitness.spine 311 [Z] [N,.const 44 []]) (getOfLookup rfl)
      s.npS.data rfl s.npS.universes.symm ⟨by decide,by decide⟩
  have p8 := redSpine f3 (by decide) (by decide) [two,n32] (by decide)
  exact redTrans p1 (redTrans p2 (redTrans p3 (redTrans p4 (redTrans p5 (redTrans p6 (redTrans p7 p8
    (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide))
    (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)

/-! ## The literal row at `(2, 32)` -/

open Core.Arithmetic Core.Primitive
open NaturalLiteral (twoLiteral)

def lit32 : Literal := ⟨[32],by decide⟩
def litBig : Literal := ⟨[0,256],by decide⟩

private theorem bigBounded : natBounded (decode litBig.digits) := by unfold natBounded; decide

private theorem small (x y v : Digits) (ha : x.length ≤ 1) (hb : y.length ≤ 1) (hv : v.length ≤ 1)
    (al bl : Nat) (h1 : al < 4096) (h2 : bl < 4096) (hx : digit x 0 = al) (hy : digit y 0 = bl)
    (hz : digit v 0 = al * bl) (hbound : al * bl < base) : NatProduct x y v := by
  refine .nat_product_small ha hb hv ?_
  rw [hx,hy,hz]
  exact ⟨al,0,bl,0,0,0,0,h1,by decide,h2,by decide,by decide,by decide,by decide,by decide,by decide,
    by simp,by simp,by simp,by simp,by simp⟩

private theorem pwStep (lo hi p q : Nat) (carry odd : Bool) (h : PowerStep lo hi p q carry odd) :
    PowerStep lo hi p q carry odd := h

/-- `2 ^ 32` as a product chain: `2, 4, 16, 256, 65536` and the final two-limb square. -/
theorem power32 : NatPower twoLiteral.digits 32 0 litBig.digits := by
  have a2 : twoLiteral.digits = [2] := rfl
  rw [a2]
  have pw0 : NatPower [2] 0 0 [1] := .nat_power_zero _ rfl rfl
  have pw1 : NatPower [2] 1 0 [2] :=
    .nat_power_odd 1 0 0 0 false [1] [1] [2] (by unfold PowerStep; decide) pw0
      (small _ _ _ (by decide) (by decide) (by decide) 1 1 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide))
      (small _ _ _ (by decide) (by decide) (by decide) 1 2 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide))
  have pw2 : NatPower [2] 2 0 [4] :=
    .nat_power_even 2 0 1 0 false [2] [4] (by unfold PowerStep; decide) pw1
      (small _ _ _ (by decide) (by decide) (by decide) 2 2 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide))
  have pw4 : NatPower [2] 4 0 [16] :=
    .nat_power_even 4 0 2 0 false [4] [16] (by unfold PowerStep; decide) pw2
      (small _ _ _ (by decide) (by decide) (by decide) 4 4 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide))
  have pw8 : NatPower [2] 8 0 [256] :=
    .nat_power_even 8 0 4 0 false [16] [256] (by unfold PowerStep; decide) pw4
      (small _ _ _ (by decide) (by decide) (by decide) 16 16 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide))
  have pw16 : NatPower [2] 16 0 [65536] :=
    .nat_power_even 16 0 8 0 false [256] [65536] (by unfold PowerStep; decide) pw8
      (small _ _ _ (by decide) (by decide) (by decide) 256 256 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide))
  refine .nat_power_even 32 0 16 0 false [65536] [0,256] (by unfold PowerStep; decide) pw16 ?_
  refine .nat_product_complete false (fun _ => ?_) (fun h => nomatch h)
  refine .nat_product_step [] [0,256] 0 (by decide) (.nat_product_start _ 1 (by decide) (by decide)) ?_
  have inner0 : NatProductInner [65536] [] [0,256] 65536 1 256 :=
    .nat_product_inner_step 0 0 256 (by decide) (.nat_product_inner_start (by decide))
      ⟨0,16,0,16,0,0,0,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,
        by decide,by decide,by decide,by decide,by decide⟩
  exact .nat_product_inner_step 1 256 0 (by decide) inner0
    ⟨0,16,0,0,0,0,0,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,
      by decide,by decide,by decide,by decide,by decide⟩

structure RowReads (G : Context) : Prop where
  numerals : NatWitnessOfNat.NumeralSlots G
  powClass : G.1.natOpClass 44 = 7
  powType : G.1.constType 44 0 NatAddPoint.addType 0

theorem redNatPow (s : RowReads G) :
    Core.Red G.1 G.2 (apps (.const 44 []) [two,n32]) (.natLit 4294967296) := by
  let flags : ReadFlags := ⟨true,false⟩
  have steps2 : flags.steps (Core.Red G.1 G.2) two (NaturalLiteral.twoLiteral.expr) (.natLit 2) := by
    intro bit hit
    cases bit
    · exact NatWitnessOfNat.numeralRed s.numerals 2
    · cases hit
  have skips2 : flags.skips two (NaturalLiteral.twoLiteral.expr) (.natLit 2) := by
    intro bit hit
    cases bit
    · cases hit
    · rfl
  have steps32 : flags.steps (Core.Red G.1 G.2) n32 lit32.expr (.natLit 32) := by
    intro bit hit
    cases bit
    · exact NatWitnessOfNat.numeralRed s.numerals 32
    · cases hit
  have skips32 : flags.skips n32 lit32.expr (.natLit 32) := by
    intro bit hit
    cases bit
    · cases hit
    · rfl
  exact baseFull (.red_nat_pow 44 0 NatAddPoint.addType two n32 (.natLit 2) (.natLit 32) twoLiteral lit32 litBig
    bigBounded s.powClass s.powType flags flags steps2 skips2 steps32 skips32 (by decide) (by decide)
    (by unfold PowerSize; decide) power32 ⟨by decide,by decide⟩)

/-! ## The conversion -/

structure SizeReads (G : Context) : Prop where
  pow : PowReads G
  row : RowReads G
  size : DeltaReadL G 330 0 NatWitnessBitVecOps.sizeValue N
  ltClass : G.1.natOpClass 79 = 0
  ltElim : G.1.eliminator 79 = false

theorem redSize (s : SizeReads G) : Core.Red G.1 G.2 (.const 330 []) (.natLit 4294967296) :=
  redTrans (redDeltaL s.size rfl (.linsts_skip _ _ (by decide) (by decide)) (by decide))
    (NatWitnessOfNat.numeralRed s.row.numerals 4294967296) (by decide) (by decide)

theorem redPow (s : SizeReads G) : Core.Red G.1 G.2 (powTwo (numeral 32)) (.natLit 4294967296) :=
  redTrans (redToNatPow s.pow) (redNatPow s.row) (by decide) (by decide)

/-- `UInt32.size` converts to `2 ^ 32` under the order. -/
theorem convSize (s : SizeReads G) :
    Core.DefEq G.1 G.2 (ltApp NatWitnessCharOfNat.n0 NatWitnessCharAux.sizeC)
      (ltApp NatWitnessCharOfNat.n0 (powTwo (numeral 32))) true := by
  have lit : Core.Shape G.1 (.natLit 4294967296) := .shape_other _ _ [] (.spine_head _ (fun _ _ h => nomatch h)) trivial
  have dSize : Core.DefEq G.1 G.2 NatWitnessCharAux.sizeC (.natLit 4294967296) true :=
    baseFull (.defeq_red _ _ _ true true false (redSize s) (fun h => nomatch h) (fun _ => rfl) (fun _ => lit)
      ⟨by decide,by decide,.inr rfl⟩)
  have dPow : Core.DefEq G.1 G.2 (powTwo (numeral 32)) (.natLit 4294967296) true :=
    baseFull (.defeq_red _ _ _ true true false (redPow s) (fun h => nomatch h) (fun _ => rfl) (fun _ => lit)
      ⟨by decide,by decide,.inr rfl⟩)
  have dPowSymm : Core.DefEq G.1 G.2 (.natLit 4294967296) (powTwo (numeral 32)) true :=
    baseFull (.defeq_symm _ _ true true dPow ⟨by decide,by decide,.inr rfl⟩)
  have arg : Core.DefEq G.1 G.2 NatWitnessCharAux.sizeC (powTwo (numeral 32)) true :=
    baseFull (.defeq_red _ _ _ true true true (redSize s) (fun _ => dPowSymm) (fun h => nomatch h)
      (fun h => nomatch h) ⟨by decide,by decide,.inr rfl⟩)
  exact baseFull (.defeq_app (apps (.const 79 [Z]) [N,.const 80 [],NatWitnessCharOfNat.n0]) NatWitnessCharAux.sizeC
    (apps (.const 79 [Z]) [N,.const 80 [],NatWitnessCharOfNat.n0]) (powTwo (numeral 32)) true true
    (fun h => (h rfl).elim) (fun _ => arg)
    (shapeConstL 79 [Z] [N,.const 80 [],NatWitnessCharOfNat.n0,NatWitnessCharAux.sizeC] s.ltElim s.ltClass)
    (shapeConstL 79 [Z] [N,.const 80 [],NatWitnessCharOfNat.n0,powTwo (numeral 32)] s.ltElim s.ltClass)
    ⟨by decide,by decide,.inr rfl⟩)

end VLean.TermAdmission.NatWitnessCharSize
