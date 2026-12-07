/- The first nested checks of the exact Nat.brecOn.go point. This file proves
the successor equation of Nat.below once and for all: below p (S x) reduces to
PProd (p x) residual by one delta step, two beta steps, the successor iota rule
and two more beta steps. -/
import Proof.TermAdmission.NatAddWitnessBelow
import Proof.TermAdmission.NatAddWitnessPrefix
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
open NatAddBelow (resultLevel motiveTy carrier)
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


/-! ## Typing -/

section Typing
open NatAddWitness.PUnitBlock (piAt)
open NatAddWitnessCases.MatchOne (appCheckC)
open Core.Families.Example (appCheck piCheck)

/-- Everything the Go point reads from the context. -/
structure GoSlots (G : Context) : Prop where
  basis : NatAddBelow.Slots G
  unitTy : G.1.constType 5 1 (.const 4 [.param 0]) 0
  mkTy : G.1.constType 8 2 (StructuralShape.pprodCtor 7) 0
  below : BelowFacts G
  recur : RecFacts G
  zero : ZeroFacts G
  fam : FamilyFacts G
  shapes : ShapeFacts G

abbrev pp := Expr.fvar 0 motiveTy
abbrev kk := Expr.fvar 1 N
abbrev FF := stepType pp pp
abbrev ff := Expr.fvar 2 FF

theorem typeNat {G : Context} (s : GoSlots G) : Core.Check G.1 G.2 N (.sort L) :=
  baseFull (.check_const _ _ 0 _ _ _ rfl s.basis.nat (.linsts_skip _ _ rfl rfl) ⟨rfl,rfl⟩)

theorem sortAt {G : Context} (u : Level) : Core.Check G.1 G.2 (.sort u) (.sort (.succ u)) :=
  baseFull (.check_sort _ ⟨rfl,rfl⟩)

theorem typeMotive {G : Context} (s : GoSlots G) :
    Core.Check G.1 G.2 motiveTy (.sort (.max L (.succ U))) :=
  piCheck (Γ := G) (A := N) (B := .sort U) (typeNat s) (sortAt U) (by familyImaxFact) rfl

theorem appMotive {G : Context} {x : Expr} (hx : Core.Check G.1 G.2 x N) (cl : x.lbr = 0) :
    Core.Check G.1 G.2 (.app pp x) (.sort U) :=
  appCheck (Γ := G) (B := .sort U) (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) hx cl (by decide)
    ⟨by simp [Expr.lbr,cl],rfl⟩

local syntax "idLevel" : tactic
local macro_rules | `(tactic| idLevel) => `(tactic|
  first | exact .linstls_skip _ _ rfl
        | exact .linstls_param _ _ _ (.lget_last [] _ _ rfl)
        | exact .linstls_max _ _ _ _ _ _ (by decide) (by idLevel) (by idLevel) (by familyMaxFact))
local syntax "idLevels" : tactic
local macro_rules | `(tactic| idLevels) => `(tactic|
  first | exact .linsts_skip _ _ rfl rfl
        | apply LInstS.linsts_sort <;> first | rfl | idLevel
        | exact .linsts_const _ _ _ _ rfl (.linstas_snoc [] [] _ _ _ (.linstas_nil _) (by idLevel))
        | exact .linsts_const _ _ _ _ rfl (.linstas_snoc [_] [_] _ _ _
            (.linstas_snoc [] [] _ _ _ (.linstas_nil _) (by idLevel)) (by idLevel))
        | apply LInstS.linsts_pi <;> first | rfl | idLevels
        | apply LInstS.linsts_app <;> first | rfl | idLevels)

theorem typeBelow {G : Context} (s : GoSlots G) {x : Expr}
    (hx : Core.Check G.1 G.2 x N) (cl : x.lbr = 0) : Core.Check G.1 G.2 (below pp x) carrier := by
  have hh : Core.Check G.1 G.2 (.const 10 [U]) NatAddBelow.declType :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.below.declared
      (by unfold NatAddBelow.declType motiveTy carrier resultLevel U L; idLevels) ⟨rfl,rfl⟩)
  have h := appCheck (Γ := G) (x := pp) (B := .pi N carrier) hh (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) rfl
    (by decide) ⟨rfl,rfl⟩
  exact appCheck (Γ := G) (B := carrier) h hx cl (by decide)
    ⟨by simp [Expr.lbr,cl],rfl⟩

local macro "stepIMax" : tactic => `(tactic|
  apply LIMaxS.limax_plain <;> first | rfl | (intro h; cases h) | familyDistinctFact)

theorem stepFormed {G : Context} (s : GoSlots G) :
    Core.Check G.1 G.2 FF (.sort (.imax resultLevel U)) := by
  let j := Expr.fvar 1 N
  have arg : Core.Check G.1 G.2 j N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have A := typeBelow s arg rfl
  have B := appMotive arg rfl
  have inner := piAt (Γ := G) (d := 2) A B (k := .imax resultLevel U)
    (by stepIMax) (by decide) (by decide) rfl rfl
  exact piAt (Γ := G) (d := 1) (typeNat s) inner (k := .imax resultLevel U)
    (.limax_one_l _ rfl) (by decide) (by decide) rfl rfl

theorem lgetFirstU : LGet [U,resultLevel] 0 U :=
  .lget_prev [U] _ _ 0 (by decide) (.lget_last [] _ _ rfl)
theorem lgetSecondR : LGet [U,resultLevel] 1 resultLevel := .lget_last [U] _ _ rfl

def prodShifted : Expr := .pi (.sort U) (.pi carrier carrier)

theorem prodLevels : LInstS StructuralShape.pprodFormer [U,resultLevel] prodShifted := by
  have a : LInstLS (.param 0) [U,resultLevel] U := .linstls_param _ _ _ lgetFirstU
  have b : LInstLS (.param 1) [U,resultLevel] resultLevel := .linstls_param _ _ _ lgetSecondR
  have out : LInstLS (.max (.max L (.param 0)) (.param 1)) [U,resultLevel] resultLevel :=
    .linstls_max _ _ _ _ _ _ (by decide)
      (.linstls_max _ _ _ _ _ _ (by decide) (.linstls_skip _ _ rfl) a (by familyMaxFact))
      b (.lmax_same _)
  exact .linsts_pi _ _ _ _ _ rfl (.linsts_sort _ _ _ rfl a)
    (.linsts_pi _ _ _ _ _ rfl (.linsts_sort _ _ _ rfl b) (.linsts_sort _ _ _ rfl out))

theorem typePProd {G : Context} (s : GoSlots G) :
    Core.Check G.1 G.2 (.const 7 [U,resultLevel]) prodShifted :=
  baseFull (.check_const 7 2 0 _ _ _ rfl s.basis.pprod prodLevels ⟨rfl,rfl⟩)

theorem checkProd {G : Context} (s : GoSlots G) {a b : Expr} (ha : Core.Check G.1 G.2 a (.sort U))
    (hb : Core.Check G.1 G.2 b carrier) (cla : a.lbr = 0) (clb : b.lbr = 0) :
    Core.Check G.1 G.2 (prod a b) carrier :=
  appCheck (Γ := G) (B := carrier)
    (appCheck (Γ := G) (B := .pi carrier carrier) (typePProd s) ha cla (by decide)
      ⟨by simp [Expr.lbr,cla],rfl⟩) hb clb (by decide) ⟨by simp [Expr.lbr,cla,clb],rfl⟩

theorem formed {G : Context} (s : GoSlots G) : ∃ u, HasSort G goType u := by
  have kArg : Core.Check G.1 G.2 kk N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have last : Core.Check G.1 G.2 (prod (.app pp kk) (below pp kk)) carrier :=
    checkProd s (appMotive kArg rfl) (typeBelow s kArg rfl) rfl rfl
  have A := stepFormed s
  have inn := piAt (Γ := G) (d := 2) A last
    (by familyImaxFact) (by decide) (by decide) rfl rfl
  have mid := piAt (Γ := G) (d := 1) (typeNat s) inn
    (by familyImaxFact) (by decide) (by decide) rfl rfl
  have out := piAt (Γ := G) (d := 0) (typeMotive s) mid
    (by familyImaxFact) (by decide) (by decide) rfl rfl
  exact ⟨_,_,out,.inl rfl⟩

def mkShifted : Expr := .pi (.sort U) (.pi carrier
  (.pi (.bvar 1) (.pi (.bvar 1) (prod (.bvar 3) (.bvar 2)))))

theorem mkLevels : LInstS (StructuralShape.pprodCtor 7) [U,resultLevel] mkShifted := by
  unfold StructuralShape.pprodCtor mkShifted prod carrier
  repeat' first
  | exact .linsts_skip _ _ rfl rfl
  | exact .linsts_sort _ _ _ rfl (.linstls_param 0 _ _ lgetFirstU)
  | exact .linsts_sort _ _ _ rfl (.linstls_param 1 _ _ lgetSecondR)
  | apply LInstS.linsts_pi <;> try rfl
  | apply LInstS.linsts_app <;> try rfl
  | apply LInstS.linsts_const <;> try rfl
  | refine LInstAS.linstas_snoc [_] [_] _ _ _ ?_ ?_
  | refine LInstAS.linstas_snoc [] [] _ _ _ (.linstas_nil _) ?_
  | exact .linstls_param 0 _ _ lgetFirstU
  | exact .linstls_param 1 _ _ lgetSecondR

theorem typeMk {G : Context} (s : GoSlots G) :
    Core.Check G.1 G.2 (.const 8 [U,resultLevel]) mkShifted :=
  baseFull (.check_const 8 2 0 _ _ _ rfl s.mkTy mkLevels ⟨rfl,rfl⟩)

private theorem plugBelow (xs : List Expr) {a : Expr} {k : Nat} (h : a.lbr ≤ k) : plug xs k a = a := by
  induction a generalizing k <;> simp_all [plug,Expr.lbr]
  all_goals grind

theorem plugClosed (xs : List Expr) {a : Expr} (h : a.lbr = 0) (k : Nat) : plug xs k a = a :=
  plugBelow xs (by omega)

/-- A pair built by PProd.mk. -/
theorem checkMk {G : Context} (s : GoSlots G) {a b c d : Expr} (ha : Core.Check G.1 G.2 a (.sort U))
    (hb : Core.Check G.1 G.2 b carrier) (hc : Core.Check G.1 G.2 c a) (hd : Core.Check G.1 G.2 d b)
    (cla : a.lbr = 0) (clb : b.lbr = 0) (clc : c.lbr = 0) (cld : d.lbr = 0) :
    Core.Check G.1 G.2 (mk a b c d) (prod a b) := by
  have h1 := appCheck (Γ := G) (x := a) (A := .sort U)
    (B := .pi carrier (.pi (.bvar 1) (.pi (.bvar 1) (prod (.bvar 3) (.bvar 2))))) (typeMk s) ha cla
    (by simp [Expr.lbr,prod,carrier]) ⟨by simp [Expr.lbr,cla],by simp [plug,Expr.lbr,prod,carrier,cla,plugClosed _ cla]⟩
  have e1 : plug [a] 0 (Expr.pi carrier (.pi (.bvar 1) (.pi (.bvar 1) (prod (.bvar 3) (.bvar 2)))))
      = .pi carrier (.pi a (.pi (.bvar 1) (prod a (.bvar 2)))) := by
    simp [plug,prod,carrier,plugClosed _ cla]
  rw [e1] at h1
  have h2 := appCheck (Γ := G) (x := b) (A := carrier) (B := .pi a (.pi (.bvar 1) (prod a (.bvar 2)))) h1 hb clb
    (by simp [Expr.lbr,prod,cla]) ⟨by simp [Expr.lbr,cla,clb,mk],by simp [plug,Expr.lbr,prod,cla,clb,plugClosed _ cla]⟩
  have e2 : plug [b] 0 (Expr.pi a (.pi (.bvar 1) (prod a (.bvar 2)))) = .pi a (.pi b (prod a b)) := by
    simp [plug,prod,plugClosed _ cla]
  rw [e2] at h2
  have h3 := appCheck (Γ := G) (x := c) (A := a) (B := .pi b (prod a b)) h2 hc clc
    (by simp [Expr.lbr,prod,cla,clb]) ⟨by simp [Expr.lbr,cla,clb,clc,mk],by simp [plug,Expr.lbr,prod,cla,clb,plugClosed _ cla,plugClosed _ clb]⟩
  have e3 : plug [c] 0 (Expr.pi b (prod a b)) = .pi b (prod a b) := by
    simp [plug,prod,plugClosed _ cla,plugClosed _ clb]
  rw [e3] at h3
  have h4 := appCheck (Γ := G) (x := d) (A := b) (B := prod a b) h3 hd cld
    (by simp [Expr.lbr,prod,cla,clb]) ⟨by simp [Expr.lbr,cla,clb,clc,cld,mk],by simp [plug,Expr.lbr,prod,cla,clb,plugClosed _ cla,plugClosed _ clb]⟩
  have e4 : plug [d] 0 (prod a b) = prod a b := by simp [plug,prod,plugClosed _ cla,plugClosed _ clb]
  rw [e4] at h4
  exact h4


/-! ### The pieces of the body -/

open NatAddWitnessCases (checkN checkZ checkS)
open EqualityElimination (lamCheck)

def motiveO : Expr := .lam N (prod (.app pp (.bvar 0)) (below pp (.bvar 0)))
def zeroO : Expr := mk (.app pp Z) unitType (.app (.app ff Z) unitValue) unitValue
def succO : Expr := .lam N (.lam (prod (.app pp (.bvar 0)) (below pp (.bvar 0)))
  (mk (.app pp (.app S (.bvar 1))) (prod (.app pp (.bvar 1)) (below pp (.bvar 1)))
    (.app (.app ff (.app S (.bvar 1))) (.bvar 0)) (.bvar 0)))

theorem hrU : LInstLS resultLevel [U] resultLevel := by unfold resultLevel U L; idLevel

theorem natLocal {G : Context} (i : Nat) : Core.Check G.1 G.2 (.fvar i N) N :=
  baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)

theorem checkSucc' {G : Context} (s : GoSlots G) {x : Expr} (hx : Core.Check G.1 G.2 x N) (cl : x.lbr = 0) :
    Core.Check G.1 G.2 (.app S x) N :=
  appCheck (Γ := G) (A := N) (B := N) (checkS s.recur.nat) hx cl (by decide) ⟨by simp [Expr.lbr,cl,lbrS'],rfl⟩

theorem typeUnit {G : Context} (s : GoSlots G) : Core.Check G.1 G.2 unitType carrier :=
  baseFull (.check_const 4 1 0 _ _ _ rfl s.basis.punit (.linsts_sort _ _ _ rfl (levelAt _)) ⟨rfl,rfl⟩)

theorem typeUnitValue {G : Context} (s : GoSlots G) : Core.Check G.1 G.2 unitValue unitType :=
  baseFull (.check_const 5 1 0 _ _ _ rfl s.unitTy
    (.linsts_const _ _ _ _ rfl (.linstas_snoc [] [] _ _ _ (.linstas_nil _) (levelAt _))) ⟨rfl,rfl⟩)

theorem checkMotiveO {G : Context} (s : GoSlots G) :
    Core.Check G.1 G.2 motiveO (.pi N carrier) :=
  lamCheck (Γ := G) (d := 3) (D := N) (b := prod (.app pp (.bvar 0)) (below pp (.bvar 0))) (T := carrier)
    (typeNat s) (checkProd s (appMotive (natLocal 3) rfl) (typeBelow s (natLocal 3) rfl) rfl rfl)
    (by decide) ⟨rfl,rfl⟩ trivial (by decide)

theorem checkFF {G : Context} : Core.Check G.1 G.2 ff FF := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)

theorem checkZeroO {G : Context} (s : GoSlots G) :
    Core.Check G.1 G.2 zeroO (prod (.app pp Z) unitType) := by
  have z : Core.Check G.1 G.2 Z N := checkZ s.recur.nat
  have h1 := appCheck (Γ := G) (A := N) (B := .pi (below pp (.bvar 0)) (.app pp (.bvar 1)))
    (f := ff) checkFF z rfl (by decide) ⟨rfl,rfl⟩
  have h2 := appCheckC (Γ := G) (A := below pp Z) (A' := unitType) (B := .app pp Z) h1 (typeUnitValue s)
    (fun _ => unitConvBelow s.below s.recur s.zero s.shapes U resultLevel hrU rfl) rfl (by decide) ⟨rfl,rfl⟩
  exact checkMk s (appMotive z rfl) (typeUnit s) h2 (typeUnitValue s) rfl rfl rfl rfl


theorem motiveRed {G : Context} {x : Expr} (hx : x.lbr = 0) :
    Core.Red G.1 G.2 (.app motiveO x) (prod (.app pp x) (below pp x)) :=
  Recursive.beta hx (a := N) (b := prod (.app pp (.bvar 0)) (below pp (.bvar 0))) (by decide)
    ⟨by simp [motiveO,prod,below,Expr.lbr,hx,lbrN'],by simp [Recursive.openOne,prod,below,Expr.lbr,hx]⟩

theorem motiveConv {G : Context} (s : ShapeFacts G) {x : Expr} (hx : x.lbr = 0) (mode : Bool) :
    Core.DefEq G.1 G.2 (.app motiveO x) (prod (.app pp x) (below pp x)) mode :=
  baseFull (.defeq_red _ _ _ mode mode false (motiveRed hx) (fun h => nomatch h) (fun _ => rfl)
    (fun _ => shapeProd s U resultLevel _ _)
    ⟨by simp [motiveO,prod,below,Expr.lbr,hx,lbrN'],by simp [prod,below,Expr.lbr,hx],by cases mode <;> simp⟩)

theorem motiveConvRev {G : Context} (s : ShapeFacts G) {x : Expr} (hx : x.lbr = 0) :
    Core.DefEq G.1 G.2 (prod (.app pp x) (below pp x)) (.app motiveO x) true :=
  baseFull (.defeq_symm _ _ true true (motiveConv s hx true)
    ⟨by simp [prod,below,Expr.lbr,hx],by simp [motiveO,prod,below,Expr.lbr,hx,lbrN'],.inr rfl⟩)

theorem zeroConv {G : Context} (s : GoSlots G) :
    Core.DefEq G.1 G.2 (prod (.app pp Z) unitType) (.app motiveO Z) true := by
  have tail : Core.DefEq G.1 G.2 (prod (.app pp Z) (below pp Z)) (prod (.app pp Z) unitType) true :=
    baseFull (.defeq_app _ _ _ _ true true (fun h => (h rfl).elim)
      (fun _ => belowZeroConv s.below s.recur s.zero s.shapes U resultLevel hrU rfl)
      (shapeProd s.shapes U resultLevel _ _) (shapeProd s.shapes U resultLevel _ _)
      ⟨by simp [prod,below,Expr.lbr,lbrZ'],by simp [prod,unitType,Expr.lbr,lbrZ'],.inr rfl⟩)
  have fwd : Core.DefEq G.1 G.2 (.app motiveO Z) (prod (.app pp Z) unitType) true :=
    baseFull (.defeq_red _ _ _ true true true (motiveRed rfl) (fun _ => tail) (fun h => nomatch h)
      (fun h => nomatch h) ⟨by simp [motiveO,prod,below,Expr.lbr,lbrN',lbrZ'],by simp [prod,unitType,Expr.lbr,lbrZ'],.inr rfl⟩)
  exact baseFull (.defeq_symm _ _ true true fwd
    ⟨by simp [prod,unitType,Expr.lbr,lbrZ'],by simp [motiveO,prod,below,Expr.lbr,lbrN',lbrZ'],.inr rfl⟩)

def succT : Expr := .pi N (.pi (prod (.app pp (.bvar 0)) (below pp (.bvar 0)))
  (prod (.app pp (.app S (.bvar 1))) (prod (.app pp (.bvar 1)) (below pp (.bvar 1)))))

theorem checkSuccO {G : Context} (s : GoSlots G) : Core.Check G.1 G.2 succO succT := by
  let x := Expr.fvar 3 N
  let P := prod (.app pp x) (below pp x)
  let h := Expr.fvar 4 P
  have hx : Core.Check G.1 G.2 x N := natLocal 3
  have hSx := checkSucc' s hx rfl
  have hP : Core.Check G.1 G.2 P carrier := checkProd s (appMotive hx rfl) (typeBelow s hx rfl) rfl rfl
  have hh : Core.Check G.1 G.2 h P := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have f1 := appCheck (Γ := G) (A := N) (B := .pi (below pp (.bvar 0)) (.app pp (.bvar 1)))
    (f := ff) checkFF hSx rfl (by decide) ⟨rfl,rfl⟩
  have f2 := appCheckC (Γ := G) (A := below pp (.app S x)) (A' := P) (B := .app pp (.app S x)) f1 hh
    (fun _ => succConvBelow s.below s.recur s.fam s.shapes U resultLevel hrU rfl 3) rfl (by decide) ⟨rfl,rfl⟩
  have mkc := checkMk s (a := .app pp (.app S x)) (b := P) (c := .app (.app ff (.app S x)) h) (d := h)
    (appMotive hSx rfl) hP f2 hh rfl rfl rfl rfl
  have inner := lamCheck (Γ := G) (d := 4) (D := P)
    (b := mk (.app pp (.app S x)) P (.app (.app ff (.app S x)) (.bvar 0)) (.bvar 0))
    (T := prod (.app pp (.app S x)) P) hP mkc (by decide) ⟨rfl,rfl⟩ (by simp [agrees,prod,below,mk,N,Z,S,P,x]) (by decide)
  exact lamCheck (Γ := G) (d := 3) (D := N)
    (b := .lam (prod (.app pp (.bvar 0)) (below pp (.bvar 0)))
      (mk (.app pp (.app S (.bvar 1))) (prod (.app pp (.bvar 1)) (below pp (.bvar 1)))
        (.app (.app ff (.app S (.bvar 1))) (.bvar 0)) (.bvar 0)))
    (T := .pi P (prod (.app pp (.app S x)) P)) (typeNat s) inner (by decide) ⟨rfl,rfl⟩
    (by simp [agrees,prod,below,N,Z,S,P,x]) (by decide)


theorem succBodyConv {G : Context} (s : GoSlots G) (i : Nat) :
    Core.DefEq G.1 G.2 (prod (.app pp (.app S (.fvar i N))) (prod (.app pp (.fvar i N)) (below pp (.fvar i N))))
      (.app motiveO (.app S (.fvar i N))) true := by
  have hSx : (Expr.app S (.fvar i N)).lbr = 0 := rfl
  have tail : Core.DefEq G.1 G.2 (prod (.app pp (.app S (.fvar i N))) (below pp (.app S (.fvar i N))))
      (prod (.app pp (.app S (.fvar i N))) (prod (.app pp (.fvar i N)) (below pp (.fvar i N)))) true :=
    baseFull (.defeq_app _ _ _ _ true true (fun h => (h rfl).elim)
      (fun _ => belowSuccConv s.below s.recur s.fam s.shapes U resultLevel hrU rfl i)
      (shapeProd s.shapes U resultLevel _ _) (shapeProd s.shapes U resultLevel _ _)
      ⟨by simp [prod,below,Expr.lbr,lbrS'],by simp [prod,below,Expr.lbr,lbrS'],.inr rfl⟩)
  have fwd : Core.DefEq G.1 G.2 (.app motiveO (.app S (.fvar i N)))
      (prod (.app pp (.app S (.fvar i N))) (prod (.app pp (.fvar i N)) (below pp (.fvar i N)))) true :=
    baseFull (.defeq_red _ _ _ true true true (motiveRed hSx) (fun _ => tail) (fun h => nomatch h)
      (fun h => nomatch h) ⟨by simp [motiveO,prod,below,Expr.lbr,lbrS',lbrN'],
        by simp [prod,below,Expr.lbr,lbrS'],.inr rfl⟩)
  exact baseFull (.defeq_symm _ _ true true fwd
    ⟨by simp [prod,below,Expr.lbr,lbrS'],by simp [motiveO,prod,below,Expr.lbr,lbrS',lbrN'],.inr rfl⟩)

theorem succMinorConv {G : Context} (s : GoSlots G) :
    Core.DefEq G.1 G.2 succT
      (.pi N (.pi (.app motiveO (.bvar 0)) (.app motiveO (.app S (.bvar 1))))) true := by
  let x := Expr.fvar 3 N
  have inner : Core.DefEq G.1 G.2
      (.pi (prod (.app pp x) (below pp x)) (prod (.app pp (.app S x)) (prod (.app pp x) (below pp x))))
      (.pi (.app motiveO x) (.app motiveO (.app S x))) true :=
    baseFull (.defeq_pi _ _ _ _ _ _ 4 true true (fun _ => motiveConvRev s.shapes rfl) (by decide) (by decide)
      (.inst_skip _ _ _ rfl (by decide)) (.inst_skip _ _ _ rfl (by decide))
      (fun _ => succBodyConv s 3) ⟨rfl,rfl,.inr rfl⟩)
  exact baseFull (.defeq_pi _ _ _ _ _ _ 3 true true (fun h => (h rfl).elim) (by decide) (by decide)
    (plugCorrect _ rfl _ 0 (by decide)) (plugCorrect _ rfl _ 0 (by decide))
    (fun _ => inner) ⟨rfl,rfl,.inr rfl⟩)


theorem applyMinor {G : Context} {f x A A' B : Expr} (fn : Core.Check G.1 G.2 f (.pi A B))
    (typed : Core.Check G.1 G.2 x A') (conv : Core.DefEq G.1 G.2 A' A true)
    (inst : Inst B [x] 0 B) (cl : closedPair (.app f x) B) :
    Core.Check G.1 G.2 (.app f x) B :=
  baseFull (.check_app _ _ _ _ _ _ _ fn (.inl rfl) typed (fun _ => conv) inst cl)

def recApp (zero succ major : Expr) : Expr :=
  .app (.app (.app (.app (.const 3 [resultLevel]) motiveO) zero) succ) major

theorem checkRecBody {G : Context} (s : GoSlots G) :
    Core.Check G.1 G.2 (recApp zeroO succO kk) (.app motiveO kk) := by
  have hc : Core.Check G.1 G.2 (.const 3 [resultLevel]) (NaturalLiteral.instRecTypeAt resultLevel) :=
    baseFull (.check_const 3 1 0 _ _ _ rfl s.basis.recursor (NaturalLiteral.recLevelsAt _) ⟨rfl,rfl⟩)
  have f := appCheck (Γ := G) (B := .pi zType (.pi sType (.pi N (.app (.bvar 3) (.bvar 0)))))
    hc (checkMotiveO s) rfl (by decide) ⟨rfl,rfl⟩
  have g : Core.Check G.1 G.2 (.app (.app (.const 3 [resultLevel]) motiveO) zeroO)
      (.pi (.pi N (.pi (.app motiveO (.bvar 0)) (.app motiveO (.app S (.bvar 1)))))
        (.pi N (.app motiveO (.bvar 0)))) :=
    applyMinor f (checkZeroO s) (zeroConv s) (.inst_skip _ _ _ rfl (by decide)) ⟨rfl,rfl⟩
  have j : Core.Check G.1 G.2 (.app (.app (.app (.const 3 [resultLevel]) motiveO) zeroO) succO)
      (.pi N (.app motiveO (.bvar 0))) :=
    applyMinor g (checkSuccO s) (succMinorConv s) (.inst_skip _ _ _ rfl (by decide)) ⟨rfl,rfl⟩
  exact appCheck (Γ := G) (B := .app motiveO (.bvar 0)) j (natLocal 1) rfl (by decide) ⟨rfl,rfl⟩


def zeroB : Expr := mk (.app pp Z) unitType (.app (.app (.bvar 0) Z) unitValue) unitValue
def succB : Expr := .lam N (.lam (prod (.app pp (.bvar 0)) (below pp (.bvar 0)))
  (mk (.app pp (.app S (.bvar 1))) (prod (.app pp (.bvar 1)) (below pp (.bvar 1)))
    (.app (.app (.bvar 2) (.app S (.bvar 1))) (.bvar 0)) (.bvar 0)))

theorem checkedBody {G : Context} (s : GoSlots G) :
    Core.Check G.1 G.2 goValue
      (.pi motiveTy (bind 0 0 (.pi N (bind 1 0 (.pi FF (.app motiveO kk)))))) := by
  have inn := lamCheck (Γ := G) (d := 2) (D := FF)
    (b := .app (.app (.app (.app (.const 3 [resultLevel]) motiveO) zeroB) succB) kk) (T := .app motiveO kk)
    (stepFormed s) (checkRecBody s) (by decide) ⟨rfl,rfl⟩
    (by simp [agrees,motiveO,prod,below,mk,N,kk,pp,FF,stepType]) (by decide)
  have mid := lamCheck (Γ := G) (d := 1) (D := N)
    (b := .lam FF (.app (.app (.app (.app (.const 3 [resultLevel]) motiveO) zeroB) succB) (.bvar 1)))
    (T := .pi FF (.app motiveO kk)) (typeNat s) inn (by decide) ⟨rfl,rfl⟩
    (by simp [agrees,motiveO,prod,below,mk,N,kk,pp,FF,stepType]) (by decide)
  exact lamCheck (Γ := G) (d := 0) (D := motiveTy)
    (b := .lam N (.lam (stepType (.bvar 2) (.bvar 3)) (.app (.app (.app (.app (.const 3 [resultLevel])
      recMotive) zeroMinor) succMinor) (.bvar 1))))
    (T := .pi N (bind 1 0 (.pi FF (.app motiveO kk)))) (typeMotive s) mid (by decide) ⟨rfl,rfl⟩
    (by simp [agrees,Example.bind,motiveO,prod,below,mk,N,kk,pp,FF,stepType,motiveTy]) (by decide)


theorem typeConversion {G : Context} (s : GoSlots G) :
    Converts G (.pi motiveTy (bind 0 0 (.pi N (bind 1 0 (.pi FF (.app motiveO kk)))))) goType := by
  have l2 : Core.DefEq G.1 G.2 (.pi FF (.app motiveO kk)) (.pi FF (prod (.app pp kk) (below pp kk))) false :=
    baseFull (.defeq_pi _ _ _ _ _ _ 2 false false (fun h => (h rfl).elim) (by decide) (by decide)
      (.inst_skip _ _ _ rfl (by decide)) (.inst_skip _ _ _ rfl (by decide))
      (fun _ => motiveConv s.shapes rfl false) ⟨rfl,rfl,.inl rfl⟩)
  have l1 : Core.DefEq G.1 G.2 (.pi N (bind 1 0 (.pi FF (.app motiveO kk))))
      (.pi N (.pi FF (prod (.app pp (.bvar 1)) (below pp (.bvar 1))))) false :=
    baseFull (.defeq_pi _ _ _ _ _ _ 1 false false (fun h => (h rfl).elim) (by decide) (by decide)
      (plugCorrect _ rfl _ 0 (by decide)) (plugCorrect _ rfl _ 0 (by decide))
      (fun _ => l2) ⟨rfl,rfl,.inl rfl⟩)
  exact .inr (baseFull (.defeq_pi _ _ _ _ _ _ 0 false false (fun h => (h rfl).elim) (by decide) (by decide)
    (plugCorrect _ rfl _ 0 (by decide)) (plugCorrect _ rfl _ 0 (by decide))
    (fun _ => l1) ⟨rfl,rfl,.inl rfl⟩))


theorem goStep {G : Context} (s : GoSlots G) {prior : List Declaration} (fresh : Fresh G goPoint.index) :
    PointStep (fun p => p.name ∈ Reserved.protectedNames → Reserved.pointMatches (canonical prior) p = true)
      G goPoint (publishPoint G goPoint) := by
  obtain ⟨u,ht⟩ := formed s
  refine .admit fresh (fun h => ((by decide : goPoint.name ∉ Reserved.protectedNames) h).elim)
    ⟨rfl,rfl,by decide⟩ u ht ?_ ?_
  · intro w e
    have same : goValue = w := Option.some.inj e
    subst w
    exact ⟨⟨rfl,rfl,by decide⟩,_,checkedBody s,typeConversion s⟩
  · intro _ h
    contradiction

end Typing


/-! ## Around the step -/

def goName : ConLeche.Name := (ConLeche.natName.str "brecOn").str "go"

theorem goNew {prior : List Declaration}
    (absent : ∀ prev ∈ prior, ∀ old ∈ prev.constants, old.2 ≠ goName) :
    NewNames prior (.point goPoint) := by
  intro c hc prev hp old ho
  obtain rfl : c = (13,goName) := List.mem_singleton.mp hc
  exact (absent prev hp old ho).symm

/-- After the step, index 13 has `Nat.brecOn.go`'s type at one universe. -/
theorem goAfter (before : Context) : (publishPoint before goPoint).1.constType 13 1 goType 0 :=
  .inr ⟨rfl,rfl,rfl⟩

theorem ZeroFacts.point {G : Context} (h : ZeroFacts G) (d : Point) (h1 : d.index ≠ 1) (h3 : d.index ≠ 3) :
    ZeroFacts (publishPoint G d) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;>
    simp [publishPoint,publish,Ne.symm h1,Ne.symm h3,h.kindCtor,h.privCtor,h.privRhs,h.recItem,h.ctorOf,
      h.ctorData,h.notSucc]

theorem FamilyFacts.point {G : Context} (h : FamilyFacts G) (d : Point) (h0 : d.index ≠ 0) :
    FamilyFacts (publishPoint G d) := by
  refine ⟨?_,?_,?_⟩ <;> simp [publishPoint,publish,Ne.symm h0,h.isInd,h.priv,h.indData]

theorem ShapeFacts.point {G : Context} (h : ShapeFacts G) (d : Point) (h4 : d.index ≠ 4) (h7 : d.index ≠ 7) :
    ShapeFacts (publishPoint G d) := by
  refine ⟨?_,?_,?_,?_⟩ <;> simp [publishPoint,publish,Ne.symm h4,Ne.symm h7,h.prodElim,h.prodClass,
    h.unitElim,h.unitClass]

end VLean.TermAdmission.NatAddGo
