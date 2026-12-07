/- The first nested checks of the exact Nat.brecOn.go point. This file proves
the successor equation of Nat.below once and for all: below p (S x) reduces to
PProd (p x) residual by one delta step, two beta steps, the successor iota rule
and two more beta steps. -/
import Proof.TermAdmission.NatAddWitnessBelow
import Proof.TermAdmission.NatAddWitnessCases
import Proof.TermAdmission.StructuralFamilyShape
import Proof.TermAdmission.EqualityElimination

set_option autoImplicit false
namespace VLean.TermAdmission.NatAddGo
open Core Core.Admission Core.Families CoreSoundness
open Core.Recursive (baseFull)
open Core.Families.Example
open Core.Families.Example.Natural (N Z S L U recType zType sType succBody zeroBody wrap)
open NaturalLiteral (levelAt shiftedRhsAt rhsLevelsAt)
open NatAddBelow (resultLevel)
open NatAddWitnessCases (NatSlots)
open CoreSoundness.IotaWitness (spine)

/-- The successor recursor row of the natural block, as columns of the
context. Everything here is published by the natural family at slots 0 to 3. -/
structure RecFacts (G : Context) : Prop where
  nat : NatSlots G
  kindRec : G.1.kind 3 = .recursorSlot
  kindCtor : G.1.kind 2 = .ctorSlot
  privRec : G.1.slotPrivate 3 = false
  privCtor : G.1.slotPrivate 2 = false
  privRhs : G.2.exprPrivate (wrap succBody) = false
  univRec : G.2.universeCount 3 = 1
  recData : G.1.recData 3 3 0 0
  recItem : G.2.recItem 3 1 1 2 (wrap succBody)
  ctorOf : G.2.ctorOf 2 0 1
  ctorData : G.2.ctorData 2 0 1 0
  succClass : G.1.natOpClass 2 = 15
  succElim : G.1.eliminator 2 = false

/-- The Nat.below definition at slot 10. -/
structure BelowFacts (G : Context) : Prop where
  declared : G.1.constType 10 1 NatAddBelow.declType 0
  value : G.1.constValue 10 NatAddBelow.body 0
  plain : G.1.natOpClass 10 = 0
  noElim : G.1.eliminator 10 = false

/-- Nat.below.{u} p k with its stored level. -/
def belowAt (u : Level) (p k : Expr) : Expr := .app (.app (.const 10 [u]) p) k
def prodAt (u r : Level) (a b : Expr) : Expr := .app (.app (.const 7 [u,r]) a) b

/-- The exported body at the instantiated level. -/
def bodyAt (u r : Level) : Expr :=
  .lam (.pi N (.sort u)) (.lam N
    (.app (.app (.app (.app (.const 3 [.succ r]) (.lam N (.sort r))) (.const 4 [r]))
      (.lam N (.lam (.sort r) (.app (.app (.const 7 [u,r]) (.app (.bvar 3) (.bvar 1))) (.bvar 0)))))
      (.bvar 0)))

/-- The branch after the parameter is opened. -/
def branchAt (u r : Level) (p : Expr) : Expr :=
  .lam N (.lam (.sort r) (.app (.app (.const 7 [u,r]) (.app p (.bvar 1))) (.bvar 0)))

/-- The recursive call Nat.below leaves behind. -/
def residualAt (u r : Level) (p x : Expr) : Expr :=
  .app (.app (.app (.app (.const 3 [.succ r]) (.lam N (.sort r))) (.const 4 [r])) (branchAt u r p)) x

private theorem lgetFirst (u : Level) : LGet [u] 0 u := .lget_last [] _ _ rfl

theorem bodyLevels (u r : Level) (hr : LInstLS resultLevel [u] r) :
    LInstS NatAddBelow.body [u] (bodyAt u r) := by
  have a : LInstLS (.param 0) [u] u := levelAt u
  have s : LInstLS (.succ resultLevel) [u] (.succ r) := .linstls_succ _ _ _ hr
  have c4 : LInstS NatAddBelow.punit [u] (.const 4 [r]) :=
    .linsts_const _ _ _ _ rfl (.linstas_snoc [] [] _ _ _ (.linstas_nil _) hr)
  have c7 : LInstS NatAddBelow.pprod [u] (.const 7 [u,r]) :=
    .linsts_const _ _ _ _ rfl (.linstas_snoc [_] [_] _ _ _
      (.linstas_snoc [] [] _ _ _ (.linstas_nil _) a) hr)
  have c3 : LInstS (.const 3 [.succ resultLevel]) [u] (.const 3 [.succ r]) :=
    .linsts_const _ _ _ _ rfl (.linstas_snoc [] [] _ _ _ (.linstas_nil _) s)
  have carrier : LInstS NatAddBelow.carrier [u] (.sort r) := .linsts_sort _ _ _ rfl hr
  have motive : LInstS NatAddBelow.motive [u] (.lam N (.sort r)) :=
    .linsts_lam _ _ _ _ _ rfl (.linsts_skip _ _ rfl rfl) carrier
  have branch : LInstS NatAddBelow.branch [u]
      (.lam N (.lam (.sort r) (.app (.app (.const 7 [u,r]) (.app (.bvar 3) (.bvar 1))) (.bvar 0)))) :=
    .linsts_lam _ _ _ _ _ rfl (.linsts_skip _ _ rfl rfl)
      (.linsts_lam _ _ _ _ _ rfl carrier
        (.linsts_app _ _ _ _ _ rfl
          (.linsts_app _ _ _ _ _ rfl c7 (.linsts_skip _ _ rfl rfl)) (.linsts_skip _ _ rfl rfl)))
  have motiveTy : LInstS NatAddBelow.motiveTy [u] (.pi N (.sort u)) :=
    .linsts_pi _ _ _ _ _ rfl (.linsts_skip _ _ rfl rfl) (.linsts_sort _ _ _ rfl a)
  unfold NatAddBelow.body bodyAt
  exact .linsts_lam _ _ _ _ _ rfl motiveTy
    (.linsts_lam _ _ _ _ _ rfl (.linsts_skip _ _ rfl rfl)
      (.linsts_app _ _ _ _ _ rfl
        (.linsts_app _ _ _ _ _ rfl
          (.linsts_app _ _ _ _ _ rfl
            (.linsts_app _ _ _ _ _ rfl c3 motive) c4) branch) (.linsts_skip _ _ rfl rfl)))


section Reduction
variable {G : Context}

theorem lbrN' : N.lbr = 0 := rfl
theorem lbrZ' : Z.lbr = 0 := rfl
theorem lbrS' : S.lbr = 0 := rfl
private theorem lbrN : N.lbr = 0 := rfl

private theorem openBelow (v : Expr) {a : Expr} {k : Nat} (h : a.lbr ≤ k) : Recursive.openOne v k a = a := by
  induction a generalizing k <;> simp_all [Recursive.openOne,Expr.lbr]
  case bvar i => omega
  all_goals grind

theorem openClosed (v : Expr) {a : Expr} (h : a.lbr = 0) (j : Nat) : Recursive.openOne v j a = a :=
  openBelow v (by omega)

theorem redTrans {a b c : Expr} (h₁ : Core.Red G.1 G.2 a b) (h₂ : Core.Red G.1 G.2 b c)
    (cl : closedPair a c) : Core.Red G.1 G.2 a c :=
  baseFull (.red_trans _ _ _ h₁ h₂ cl)

private theorem betaOnce {e t : Expr} (h : Recursive.betaStep e = some t) (cl : closedPair e t) :
    Core.Red G.1 G.2 e t :=
  Recursive.betaStepRow h cl

theorem belowDelta (b : BelowFacts G) (u r : Level) (hr : LInstLS resultLevel [u] r) :
    Core.Red G.1 G.2 (.const 10 [u]) (bodyAt u r) :=
  baseFull (.red_delta 10 1 0 [u] NatAddBelow.body NatAddBelow.declType (bodyAt u r) rfl b.plain
    b.noElim b.value b.declared (bodyLevels u r hr) ⟨rfl,by simp [bodyAt,Expr.lbr,lbrN]⟩)

/-- The delta step and the two parameter betas. -/
theorem belowOpen (b : BelowFacts G) (u r : Level) (hr : LInstLS resultLevel [u] r) {p k : Expr}
    (hp : p.lbr = 0) (hk : k.lbr = 0) :
    Core.Red G.1 G.2 (belowAt u p k)
      (.app (.app (.app (.app (.const 3 [.succ r]) (.lam N (.sort r))) (.const 4 [r])) (branchAt u r p)) k) := by
  have d := belowDelta b u r hr
  have s₁ : Core.Red G.1 G.2 (.app (.const 10 [u]) p) (.app (bodyAt u r) p) :=
    baseFull (.red_app _ _ _ d ⟨by simp [Expr.lbr,hp],by simp [bodyAt,Expr.lbr,hp,lbrN]⟩)
  have s₂ : Core.Red G.1 G.2 (belowAt u p k) (.app (.app (bodyAt u r) p) k) :=
    baseFull (.red_app _ _ _ s₁ ⟨by simp [Expr.lbr,hp,hk],by simp [bodyAt,Expr.lbr,hp,hk,lbrN]⟩)
  let mid : Expr := .app (.lam N (.app (.app (.app (.app (.const 3 [.succ r]) (.lam N (.sort r)))
    (.const 4 [r])) (branchAt u r p)) (.bvar 0))) k
  have e₁ : Core.Red G.1 G.2 (.app (.app (bodyAt u r) p) k) mid :=
    betaOnce rfl ⟨by simp [bodyAt,Expr.lbr,hp,hk,lbrN],by simp [mid,branchAt,Expr.lbr,hp,hk,lbrN]⟩
  have e₂ : Core.Red G.1 G.2 mid
      (.app (.app (.app (.app (.const 3 [.succ r]) (.lam N (.sort r))) (.const 4 [r])) (branchAt u r p)) k) :=
    betaOnce (by simp [mid,Recursive.betaStep,Recursive.openOne,branchAt,openClosed k hp,openClosed k lbrN]) ⟨by simp [mid,branchAt,Expr.lbr,hp,hk,lbrN],by simp [branchAt,Expr.lbr,hp,hk,lbrN]⟩
  exact redTrans s₂ (redTrans e₁ e₂ ⟨by simp [bodyAt,Expr.lbr,hp,hk,lbrN],by simp [branchAt,Expr.lbr,hp,hk,lbrN]⟩)
    ⟨by simp [belowAt,Expr.lbr,hp,hk],by simp [branchAt,Expr.lbr,hp,hk,lbrN]⟩

/-- The successor equation of Nat.rec at any level, before any beta step. -/
theorem recSuccFires (f : RecFacts G) (l : Level) {motive z minor x : Expr}
    (cm : motive.lbr = 0) (cz : z.lbr = 0) (cn : minor.lbr = 0) (cx : x.lbr = 0)
    (safe : Core.Recursive.NatSafe (Core.Recursive.Full G.1 G.2) (.app S x) x) :
    Core.Red G.1 G.2 (.app (.app (.app (.app (.const 3 [l]) motive) z) minor) (.app S x))
      (.app (.app (.app (.app (shiftedRhsAt l) motive) z) minor) x) := by
  let row : RecursorRows.Row :=
    ⟨3,2,0,1,[l],[],[motive,z,minor],[],[],.app S x,.app S x,[],[x],wrap succBody,shiftedRhsAt l⟩
  have lbrShifted : (shiftedRhsAt l).lbr = 0 := rfl
  have lbrS : S.lbr = 0 := rfl
  apply Recursive.deriveFull
  apply Recursive.FullRow.iota
  apply Recursive.IotaStep.red_iota_succ _ _ x row
  · exact ⟨f.kindRec,f.univRec.symm,spine 3 [l] [motive,z,minor,.app S x],f.recData⟩
  · exact .inl rfl
  · exact ⟨f.kindCtor,f.privRec,f.privCtor,f.privRhs⟩
  · exact f.succClass
  · exact safe
  · exact spine 2 [] [x]
  · exact ⟨rfl,rfl,(by show exprLpb (wrap succBody) ≤ G.2.universeCount 3; rw [f.univRec]; decide),f.recItem,rhsLevelsAt l,rfl⟩
  · left
    refine ⟨0,1,0,0,0,0,recType,.app (.bvar 3) (.bvar 0),.sort L,L,f.ctorOf,f.ctorData,
      f.nat.recursor,?_,f.nat.former,.pi_tail_nil _,.lp_succ _⟩
    repeat' first | apply PiTail.pi_tail_step | exact .pi_tail_nil _
  · exact ⟨by simp [Expr.lbr,lbrS,cm,cz,cn,cx],by simp [Expr.lbr,lbrShifted,cm,cz,cn,cx]⟩

/-- Nat.below at a successor reduces to the product of the motive and the
recursive call, reading the successor equation and the four betas. -/
theorem belowSucc (b : BelowFacts G) (f : RecFacts G) (u r : Level) (hr : LInstLS resultLevel [u] r)
    {p x : Expr} (hp : p.lbr = 0) (hx : x.lbr = 0)
    (safe : Core.Recursive.NatSafe (Core.Recursive.Full G.1 G.2) (.app S x) x) :
    Core.Red G.1 G.2 (belowAt u p (.app S x)) (prodAt u r (.app p x) (residualAt u r p x)) := by
  have lbrS : S.lbr = 0 := rfl
  have hs : (Expr.app S x).lbr = 0 := by simp [Expr.lbr,lbrS,hx]
  have open₁ := belowOpen b u r hr hp hs
  have cb : (branchAt u r p).lbr = 0 := by simp [branchAt,Expr.lbr,hp,lbrN]
  have fire := recSuccFires f (.succ r) (motive := .lam N (.sort r)) (z := .const 4 [r])
    (minor := branchAt u r p) (x := x) (by simp [Expr.lbr,lbrN]) rfl cb hx safe
  have chain : Recursive.betaChain 6 (.app (.app (.app (.app (shiftedRhsAt (.succ r)) (.lam N (.sort r)))
      (.const 4 [r])) (branchAt u r p)) x) = some (prodAt u r (.app p x) (residualAt u r p x)) := by
    have openN (v : Expr) (j : Nat) : Recursive.openOne v j N = N := rfl
    have openS (v : Expr) (j : Nat) : Recursive.openOne v j S = S := rfl
    have openZ (v : Expr) (j : Nat) : Recursive.openOne v j Z = Z := rfl
    have lbrZ : Z.lbr = 0 := rfl
    simp [Recursive.betaChain,Recursive.betaStep,Recursive.openOne,shiftedRhsAt,NaturalLiteral.instMotiveAt,
      zType,sType,directRecursiveMinor,branchAt,prodAt,residualAt,openClosed _ hp,openClosed _ hx,Expr.lbr,hp,hx,lbrN,lbrZ,lbrS,openN,openZ,openS]
  have endCl : (prodAt u r (.app p x) (residualAt u r p x)).lbr = 0 := by
    simp [prodAt,residualAt,branchAt,Expr.lbr,hp,hx,lbrN]
  have tail := Recursive.betaChainRow (s := G.1) (ds := G.2) (k := 5) chain endCl
  have inClosed : (Expr.app (.app (.app (.app (.const 3 [.succ r]) (.lam N (.sort r))) (.const 4 [r]))
      (branchAt u r p)) (.app S x)).lbr = 0 := by
    simp [Expr.lbr,hx,lbrN,lbrS,cb]
  have leftCl : (belowAt u p (.app S x)).lbr = 0 := by simp [belowAt,Expr.lbr,hp,hx,lbrS]
  have midCl : (Expr.app (.app (.app (.app (shiftedRhsAt (.succ r)) (.lam N (.sort r)))
      (.const 4 [r])) (branchAt u r p)) x).lbr = 0 := by
    have : (shiftedRhsAt (.succ r)).lbr = 0 := rfl
    simp [Expr.lbr,this,hx,lbrN,cb]
  exact redTrans open₁ (redTrans fire tail ⟨inClosed,endCl⟩) ⟨leftCl,endCl⟩

/-- The successor of a local is safe: it is stuck on the local. -/
theorem natSafeFvar (f : RecFacts G) (i : Nat) (T : Expr) :
    Core.Recursive.NatSafe (Core.Recursive.Full G.1 G.2) (.app S (.fvar i T)) (.fvar i T) := by
  have halt : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) (.fvar i T) true :=
    baseFull (.stuck_fvar _ T i [] rfl (.spine_head _ (fun _ _ h => nomatch h)))
  have neutral : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) (.app (.const 2 []) (.fvar i T)) false :=
    baseFull (.stuck_succ 2 (.fvar i T) (.fvar i T) true rfl f.succClass f.succElim false
      (fun h => nomatch h) (fun _ => rfl) halt)
  exact baseFull (.nat_safe_stuck (.const 2 []) (.fvar i T) neutral ⟨rfl,rfl⟩)

/-- The complete successor equation for a local predecessor. -/
theorem belowSuccFvar (b : BelowFacts G) (f : RecFacts G) (u r : Level) (hr : LInstLS resultLevel [u] r)
    {p : Expr} (hp : p.lbr = 0) (i : Nat) (T : Expr) :
    Core.Red G.1 G.2 (belowAt u p (.app S (.fvar i T)))
      (prodAt u r (.app p (.fvar i T)) (residualAt u r p (.fvar i T))) :=
  belowSucc b f u r hr hp rfl (natSafeFvar f i T)

theorem RecFacts.point {G : Context} (h : RecFacts G) (d : Point) (h2 : d.index ≠ 2) (h3 : d.index ≠ 3) :
    RecFacts (publishPoint G d) := by
  refine ⟨h.nat.point d,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    simp [publishPoint,publish,Ne.symm h2,Ne.symm h3,h.kindRec,h.kindCtor,h.privRec,h.privCtor,
      h.privRhs,h.univRec,h.succClass,h.succElim,h.recData,h.recItem,h.ctorOf,h.ctorData]

theorem BelowFacts.point {G : Context} (h : BelowFacts G) (d : Point) (h10 : d.index ≠ 10) :
    BelowFacts (publishPoint G d) := by
  refine ⟨?_,?_,?_,?_⟩ <;> simp [publishPoint,publish,Ne.symm h10,h.declared,h.value,h.plain,h.noElim]

theorem BelowFacts.of_point (G : Context) : BelowFacts (publishPoint G NatAddBelow.point) := by
  refine ⟨.inr ⟨rfl,rfl,rfl⟩,.inr ⟨rfl,rfl⟩,?_,?_⟩
  · have e : NatAddBelow.point.index = 10 := rfl
    simp only [publishPoint,publish,e,↓reduceIte]; decide
  · have e : NatAddBelow.point.index = 10 := rfl
    simp only [publishPoint,publish,e,↓reduceIte]

/-- The zero rule of Nat.rec, and the facts the stuck guard reads about the family. -/
structure ZeroFacts (G : Context) : Prop where
  kindCtor : G.1.kind 1 = .ctorSlot
  privCtor : G.1.slotPrivate 1 = false
  privRhs : G.2.exprPrivate (wrap zeroBody) = false
  recItem : G.2.recItem 3 0 0 1 (wrap zeroBody)
  ctorOf : G.2.ctorOf 1 0 0
  ctorData : G.2.ctorData 1 0 0 0
  notSucc : G.1.natOpClass 1 ≠ 15

structure FamilyFacts (G : Context) : Prop where
  isInd : G.2.isInd 0 = true
  priv : G.1.slotPrivate 0 = false
  indData : G.2.indData 0 0 0 2 1

def zeroShiftedAt (l : Level) : Expr :=
  .lam (NaturalLiteral.instMotiveAt l) (.lam zType (.lam sType (.bvar 1)))

theorem zeroRhsLevelsAt (l : Level) : LInstS (wrap zeroBody) [l] (zeroShiftedAt l) :=
  .linsts_lam _ _ _ _ _ rfl (NaturalLiteral.motiveLevelsAt l)
    (.linsts_lam _ _ _ _ _ rfl (.linsts_skip _ _ rfl rfl)
      (.linsts_lam _ _ _ _ _ rfl (.linsts_skip _ _ rfl rfl) (.linsts_skip _ _ rfl rfl)))

theorem recZeroFires {G : Context} (f : RecFacts G) (z : ZeroFacts G) (l : Level) {motive zr minor : Expr}
    (cm : motive.lbr = 0) (cz : zr.lbr = 0) (cn : minor.lbr = 0) :
    Core.Red G.1 G.2 (.app (.app (.app (.app (.const 3 [l]) motive) zr) minor) Z)
      (.app (.app (.app (zeroShiftedAt l) motive) zr) minor) := by
  let row : RecursorRows.Row :=
    ⟨3,1,0,0,[l],[],[motive,zr,minor],[],[],Z,Z,[],[],wrap zeroBody,zeroShiftedAt l⟩
  have lbrShifted : (zeroShiftedAt l).lbr = 0 := rfl
  apply Recursive.deriveFull
  apply Recursive.FullRow.iota
  apply Recursive.IotaStep.red_iota _ _ row
  · exact ⟨f.kindRec,f.univRec.symm,spine 3 [l] [motive,zr,minor,Z],f.recData⟩
  · exact .inl rfl
  · exact ⟨z.kindCtor,f.privRec,z.privCtor,z.privRhs⟩
  · exact fun h => absurd h z.notSucc
  · exact spine 1 [] []
  · exact ⟨rfl,rfl,(by show exprLpb (wrap zeroBody) ≤ G.2.universeCount 3; rw [f.univRec]; decide),
      z.recItem,zeroRhsLevelsAt l,rfl⟩
  · left
    refine ⟨0,0,0,0,0,0,recType,.app (.bvar 3) (.bvar 0),.sort L,L,z.ctorOf,z.ctorData,
      f.nat.recursor,?_,f.nat.former,.pi_tail_nil _,.lp_succ _⟩
    repeat' first | apply PiTail.pi_tail_step | exact .pi_tail_nil _
  · exact ⟨by simp [Expr.lbr,cm,cz,cn,lbrZ'],by simp [Expr.lbr,lbrShifted,cm,cz,cn]⟩

/-- Nat.below at zero reduces to PUnit. -/
theorem belowZero {G : Context} (b : BelowFacts G) (f : RecFacts G) (z : ZeroFacts G) (u r : Level)
    (hr : LInstLS resultLevel [u] r) {p : Expr} (hp : p.lbr = 0) :
    Core.Red G.1 G.2 (belowAt u p Z) (.const 4 [r]) := by
  have lbrZ : Z.lbr = 0 := rfl
  have open₁ := belowOpen b u r hr hp lbrZ
  have cb : (branchAt u r p).lbr = 0 := by simp [branchAt,Expr.lbr,hp,lbrN']
  have fire := recZeroFires f z (.succ r) (motive := .lam N (.sort r)) (zr := .const 4 [r])
    (minor := branchAt u r p) (by simp [Expr.lbr,lbrN']) rfl cb
  have chain : Recursive.betaChain 3 (.app (.app (.app (zeroShiftedAt (.succ r)) (.lam N (.sort r)))
      (.const 4 [r])) (branchAt u r p)) = some (.const 4 [r]) := by
    have openN (v : Expr) (j : Nat) : Recursive.openOne v j N = N := rfl
    have openZ (v : Expr) (j : Nat) : Recursive.openOne v j Z = Z := rfl
    have openS (v : Expr) (j : Nat) : Recursive.openOne v j S = S := rfl
    have lbrS : S.lbr = 0 := rfl
    simp [Recursive.betaChain,Recursive.betaStep,Recursive.openOne,zeroShiftedAt,NaturalLiteral.instMotiveAt,
      zType,sType,directRecursiveMinor,branchAt,Expr.lbr,hp,lbrN',lbrZ,lbrS,openN,openZ,openS]
  have tail := Recursive.betaChainRow (s := G.1) (ds := G.2) (k := 2) chain rfl
  have inClosed : (Expr.app (.app (.app (.app (.const 3 [.succ r]) (.lam N (.sort r))) (.const 4 [r]))
      (branchAt u r p)) Z).lbr = 0 := by simp [Expr.lbr,lbrN',lbrZ,cb]
  have leftCl : (belowAt u p Z).lbr = 0 := by simp [belowAt,Expr.lbr,hp,lbrZ]
  have midCl : (Expr.app (.app (.app (zeroShiftedAt (.succ r)) (.lam N (.sort r)))
      (.const 4 [r])) (branchAt u r p)).lbr = 0 := by
    have : (zeroShiftedAt (.succ r)).lbr = 0 := rfl
    simp [Expr.lbr,this,lbrN',cb]
  exact redTrans open₁ (redTrans fire tail ⟨inClosed,rfl⟩) ⟨leftCl,rfl⟩

/-- The recursive call that Nat.below leaves on a local natural is stuck. -/
theorem stuckResidual {G : Context} (f : RecFacts G) (fam : FamilyFacts G) (u r : Level) {p : Expr}
    (hp : p.lbr = 0) (i : Nat) :
    Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) (residualAt u r p (.fvar i N)) true := by
  have cb : (branchAt u r p).lbr = 0 := by simp [branchAt,Expr.lbr,hp,lbrN']
  apply Recursive.deriveFull
  apply Recursive.FullRow.guard
  refine ⟨.many,.stuck_rec _ (.fvar i N) (.fvar i N) N 3 0 0 0 2 1
    ⟨by simp [residualAt,Expr.lbr,cb,lbrN'],[.succ r],
      [.lam N (.sort r),.const 4 [r],branchAt u r p,.fvar i N],
      [.lam N (.sort r),.const 4 [r],branchAt u r p],[],[],0,spine 3 [.succ r] [.lam N (.sort r),.const 4 [r],branchAt u r p,.fvar i N],f.kindRec,f.privRec,
      f.recData,rfl,.inl rfl⟩
    (baseFull (.stuck_fvar _ _ i [] rfl (.spine_head _ (fun _ _ h => nomatch h))))
    ⟨N,[],[],baseFull (.infer_fvar _ _ ⟨rfl,rfl⟩),.inl rfl,spine 0 [] [],fam.isInd,fam.priv,fam.indData⟩
    (by decide)⟩

/-- Nat.below at a local converts to its unfolded recursive call: the call is normal. -/
theorem belowResidual {G : Context} (b : BelowFacts G) (f : RecFacts G) (fam : FamilyFacts G) (u r : Level)
    (hr : LInstLS resultLevel [u] r) {p : Expr} (hp : p.lbr = 0) (i : Nat) :
    Core.DefEq G.1 G.2 (belowAt u p (.fvar i N)) (residualAt u r p (.fvar i N)) true := by
  have red := belowOpen b u r hr hp (k := .fvar i N) rfl
  have cb : (branchAt u r p).lbr = 0 := by simp [branchAt,Expr.lbr,hp,lbrN']
  exact baseFull (.defeq_red_ev _ _ _ (residualAt u r p (.fvar i N)) (residualAt u r p (.fvar i N))
    N N N .zero true true false false red (fun h => nomatch h) (fun _ => rfl) (fun h => nomatch h)
    (fun h => (h ⟨rfl,rfl⟩).elim) (.inl rfl) (.inr ⟨rfl,fun h => h.2.2.1 rfl⟩)
    (fun _ => baseFull (.normal_stuck _ 2 true (.inr rfl) (stuckResidual f fam u r hp i)))
    (fun h => nomatch h) (fun h => nomatch h) (fun h => nomatch h) (fun _ => rfl) (.inl rfl)
    (fun h => nomatch h) (fun h => nomatch h)
    ⟨by simp [belowAt,Expr.lbr,hp,lbrN'],by simp [residualAt,Expr.lbr,cb,lbrN'],.inr rfl⟩)

end Reduction

/-! ## Conversions -/

section Conversions

/-- Head facts for the product and unit types. -/
structure ShapeFacts (G : Context) : Prop where
  prodElim : G.1.eliminator 7 = false
  prodClass : G.1.natOpClass 7 = 0
  unitElim : G.1.eliminator 4 = false
  unitClass : G.1.natOpClass 4 = 0

theorem shapeConst {G : Context} {e : Expr} {c : Nat} {us : List Level} {args : List Expr}
    (sp : Spine e (.const c us) args) (el : G.1.eliminator c = false) (cl : G.1.natOpClass c = 0) :
    Shape G.1 e :=
  .shape_const e c us args sp el (fun h => absurd cl h) (fun h => by rw [cl] at h; cases h)

theorem shapeProd {G : Context} (s : ShapeFacts G) (u r : Level) (a b : Expr) :
    Shape G.1 (prodAt u r a b) :=
  shapeConst (spine 7 [u,r] [a,b]) s.prodElim s.prodClass

theorem shapeUnit {G : Context} (s : ShapeFacts G) (r : Level) : Shape G.1 (.const 4 [r]) :=
  shapeConst (spine 4 [r] []) s.unitElim s.unitClass

variable {G : Context}

/-- Nat.below at zero converts to PUnit. -/
theorem belowZeroConv (b : BelowFacts G) (f : RecFacts G) (z : ZeroFacts G) (sh : ShapeFacts G)
    (u r : Level) (hr : LInstLS resultLevel [u] r) {p : Expr} (hp : p.lbr = 0) :
    Core.DefEq G.1 G.2 (belowAt u p Z) (.const 4 [r]) true :=
  baseFull (.defeq_red _ _ _ true true false (belowZero b f z u r hr hp) (fun h => nomatch h)
    (fun _ => rfl) (fun _ => shapeUnit sh r) ⟨by simp [belowAt,Expr.lbr,hp,lbrZ'],rfl,.inr rfl⟩)

theorem unitConvBelow (b : BelowFacts G) (f : RecFacts G) (z : ZeroFacts G) (sh : ShapeFacts G)
    (u r : Level) (hr : LInstLS resultLevel [u] r) {p : Expr} (hp : p.lbr = 0) :
    Core.DefEq G.1 G.2 (.const 4 [r]) (belowAt u p Z) true :=
  baseFull (.defeq_symm _ _ true true (belowZeroConv b f z sh u r hr hp)
    ⟨rfl,by simp [belowAt,Expr.lbr,hp,lbrZ'],.inr rfl⟩)

/-- Nat.below at a successor converts to the product of the motive and Nat.below. -/
theorem belowSuccConv (b : BelowFacts G) (f : RecFacts G) (fam : FamilyFacts G) (sh : ShapeFacts G)
    (u r : Level) (hr : LInstLS resultLevel [u] r) {p : Expr} (hp : p.lbr = 0) (i : Nat) :
    Core.DefEq G.1 G.2 (belowAt u p (.app S (.fvar i N)))
      (prodAt u r (.app p (.fvar i N)) (belowAt u p (.fvar i N))) true := by
  have cb : (branchAt u r p).lbr = 0 := by simp [branchAt,Expr.lbr,hp,lbrN']
  have lbrS : S.lbr = 0 := rfl
  have tail : Core.DefEq G.1 G.2 (prodAt u r (.app p (.fvar i N)) (residualAt u r p (.fvar i N)))
      (prodAt u r (.app p (.fvar i N)) (belowAt u p (.fvar i N))) true :=
    baseFull (.defeq_app _ _ _ _ true true (fun h => (h rfl).elim)
      (fun _ => baseFull (.defeq_symm _ _ true true (belowResidual b f fam u r hr hp i)
        ⟨by simp [residualAt,Expr.lbr,cb,lbrN'],by simp [belowAt,Expr.lbr,hp],.inr rfl⟩))
      (shapeProd sh u r _ _) (shapeProd sh u r _ _)
      ⟨by simp [prodAt,residualAt,Expr.lbr,cb,hp,lbrN'],by simp [prodAt,belowAt,Expr.lbr,hp],.inr rfl⟩)
  exact baseFull (.defeq_red _ _ _ true true true
    (belowSuccFvar b f u r hr hp i N) (fun _ => tail) (fun h => nomatch h)
    (fun h => nomatch h) ⟨by simp [belowAt,Expr.lbr,hp,lbrS],by simp [prodAt,belowAt,Expr.lbr,hp],.inr rfl⟩)

theorem succConvBelow (b : BelowFacts G) (f : RecFacts G) (fam : FamilyFacts G) (sh : ShapeFacts G)
    (u r : Level) (hr : LInstLS resultLevel [u] r) {p : Expr} (hp : p.lbr = 0) (i : Nat) :
    Core.DefEq G.1 G.2 (prodAt u r (.app p (.fvar i N)) (belowAt u p (.fvar i N)))
      (belowAt u p (.app S (.fvar i N))) true :=
  baseFull (.defeq_symm _ _ true true (belowSuccConv b f fam sh u r hr hp i)
    ⟨by simp [prodAt,belowAt,Expr.lbr,hp],by simp [belowAt,Expr.lbr,hp,lbrS'],.inr rfl⟩)

end Conversions

/-! ## The exact point

Nat.brecOn.go at slot 13, as exported: the structural fold computing the
product of the motive and Nat.below by Nat.rec. -/

open NatAddBelow (motiveTy carrier)

def below (p k : Expr) := Expr.app (.app (.const 10 [U]) p) k
def prod (a b : Expr) := Expr.app (.app (.const 7 [U,resultLevel]) a) b
def mk (a b c d : Expr) := Expr.app (.app (.app (.app (.const 8 [U,resultLevel]) a) b) c) d
def unitType : Expr := .const 4 [resultLevel]
def unitValue : Expr := .const 5 [resultLevel]
def stepType (pUnderBinder pUnderTwoBinders : Expr) :=
  Expr.pi N (.pi (below pUnderBinder (.bvar 0)) (.app pUnderTwoBinders (.bvar 1)))

def goType : Expr := .pi motiveTy (.pi N (.pi (stepType (.bvar 2) (.bvar 3))
  (prod (.app (.bvar 2) (.bvar 1)) (below (.bvar 2) (.bvar 1)))))

/-- The Nat.rec motive and minors, read under the three lambdas. -/
def recMotive : Expr := .lam N (prod (.app (.bvar 3) (.bvar 0)) (below (.bvar 3) (.bvar 0)))
def zeroMinor : Expr :=
  mk (.app (.bvar 2) Z) unitType (.app (.app (.bvar 0) Z) unitValue) unitValue
def succMinor : Expr :=
  .lam N (.lam (prod (.app (.bvar 3) (.bvar 0)) (below (.bvar 3) (.bvar 0)))
    (mk (.app (.bvar 4) (.app S (.bvar 1))) (prod (.app (.bvar 4) (.bvar 1)) (below (.bvar 4) (.bvar 1)))
      (.app (.app (.bvar 2) (.app S (.bvar 1))) (.bvar 0)) (.bvar 0)))

def goValue : Expr := .lam motiveTy (.lam N (.lam (stepType (.bvar 2) (.bvar 3))
  (.app (.app (.app (.app (.const 3 [resultLevel]) recMotive) zeroMinor) succMinor) (.bvar 1))))

def goPoint : Point := ⟨13,(ConLeche.natName.str "brecOn").str "go",1,goType,.definition goValue⟩


/-- A history naming the slots the exported record mentions. -/
def reference : Reserved.History := fun i =>
  if i = 0 then some ConLeche.natName else if i = 1 then some ConLeche.natZeroName
  else if i = 2 then some ConLeche.natSuccName else if i = 3 then some (ConLeche.natName.str "rec")
  else if i = 4 then some (.str .anonymous "PUnit")
  else if i = 5 then some ((ConLeche.Name.str .anonymous "PUnit").str "unit")
  else if i = 7 then some (.str .anonymous "PProd")
  else if i = 8 then some ((ConLeche.Name.str .anonymous "PProd").str "mk")
  else if i = 10 then some (ConLeche.natName.str "below") else none

set_option maxRecDepth 100000 in
theorem reference_go : Reserved.pointMatches reference goPoint = true := by decide

/-- The reserved record of `Nat.brecOn.go` identifies it under any history naming its nine slots. -/
theorem goPointMatches {h : Reserved.History} (n0 : h 0 = some ConLeche.natName)
    (n1 : h 1 = some ConLeche.natZeroName) (n2 : h 2 = some ConLeche.natSuccName)
    (n3 : h 3 = some (ConLeche.natName.str "rec")) (n4 : h 4 = some (.str .anonymous "PUnit"))
    (n5 : h 5 = some ((ConLeche.Name.str .anonymous "PUnit").str "unit"))
    (n7 : h 7 = some (.str .anonymous "PProd"))
    (n8 : h 8 = some ((ConLeche.Name.str .anonymous "PProd").str "mk"))
    (n10 : h 10 = some (ConLeche.natName.str "below")) :
    Reserved.pointMatches h goPoint = true := by
  rw [NatAddWitnessCases.pointMatches_congr (h' := reference) (v := goValue) rfl ?_ ?_]
  · exact reference_go
  all_goals
    intro c hc
    try simp [NatAddWitnessCases.constIdx,goPoint,goType,goValue,recMotive,zeroMinor,succMinor,mk,prod,below,
      stepType,unitType,unitValue,motiveTy,N,Z,S] at hc
    have : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 7 ∨ c = 8 ∨ c = 10 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [reference,n0,n1,n2,n3,n4,n5,n7,n8,n10]

end VLean.TermAdmission.NatAddGo
