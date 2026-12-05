import Proof.Families.MutualTreeForestSyntax
import Spec.Rules.Families.Mutual
import Spec.TermAdmission.Admitted

/-!
A concrete mutual block of two propositions, Lean's

```
mutual
  inductive SampleMutualPropA : Prop where
    | intro : SampleMutualPropB → SampleMutualPropA
  inductive SampleMutualPropB : Prop where
    | intro : SampleMutualPropA → SampleMutualPropB
end
```

Indices: formers 0 (A) and 1 (B), constructors 2 (A.intro) and 3 (B.intro),
recursors 4 (A.rec) and 5 (B.rec). There are no universes and no parameters.
Each recursor eliminates only into Prop (no large elimination), and K is off.

The shared recursor prefix is `[mA, mB, hA, hB]`: one motive per member and
the minors member by member. Each constructor's field is local 4 and its
induction hypothesis local 5. Each recursor's major premise is local 4.
-/

set_option autoImplicit false
namespace VLean.Core.Families.Example.MutualProp
open CoreSoundness
open Core.Recursive (baseFull)
open TreeForest (checkPiAt localsAfter tailAt)

/-! ## Syntax -/

def P := Expr.sort .zero
def AT := Expr.const 0 []
def BT := Expr.const 1 []
def introAAt (x : Expr) : Expr := .app (.const 2 []) x
def introBAt (x : Expr) : Expr := .app (.const 3 []) x
def RA := Expr.const 4 []
def RB := Expr.const 5 []

def formerType := P
def introAType := Expr.pi BT AT
def introBType := Expr.pi AT BT

def motAType := Expr.pi AT P
def motBType := Expr.pi BT P
def mA := Expr.fvar 0 motAType
def mB := Expr.fvar 1 motBType

/-- The `B` field of `A.intro` and its hypothesis. -/
def xB := Expr.fvar 4 BT
def ihA := Expr.fvar 5 (.app mB xB)
def resultA := Expr.app mA (introAAt xB)
def hAType := close true [ihA,xB] resultA
def hA := Expr.fvar 2 hAType

/-- The `A` field of `B.intro` and its hypothesis. -/
def yA := Expr.fvar 4 AT
def ihB := Expr.fvar 5 (.app mA yA)
def resultB := Expr.app mB (introBAt yA)
def hBType := close true [ihB,yA] resultB
def hB := Expr.fvar 3 hBType

def prefixVars := [mA,mB,hA,hB]
def motives := [mA,mB]
def minors := [hA,hB]

def aMajor := Expr.fvar 4 AT
def bMajor := Expr.fvar 4 BT
def aRecType := close true [aMajor,hB,hA,mB,mA] (.app mA aMajor)
def bRecType := close true [bMajor,hB,hA,mB,mA] (.app mB bMajor)

def aCall (x : Expr) : Expr := .app (apps RA prefixVars) x
def bCall (x : Expr) : Expr := .app (apps RB prefixVars) x
def openedA := apps hA [xB,bCall xB]
def openedB := apps hB [yA,aCall yA]
def aBody := close false [xB,hB,hA,mB,mA] openedA
def bBody := close false [yA,hB,hA,mB,mA] openedB

def aName := ConLeche.Name.str .anonymous "SampleMutualPropA"
def bName := ConLeche.Name.str .anonymous "SampleMutualPropB"

def introA : Constructor := ⟨⟨2,aName.str "intro",introAType⟩,1,aBody⟩
def introB : Constructor := ⟨⟨3,bName.str "intro",introBType⟩,1,bBody⟩
def memberA : Member := ⟨⟨0,aName,formerType⟩,0,[introA],⟨4,aName.str "rec",aRecType⟩,false⟩
def memberB : Member := ⟨⟨1,bName,formerType⟩,0,[introB],⟨5,bName.str "rec",bRecType⟩,false⟩
def block : Block := ⟨0,0,[memberA,memberB],true,false⟩

/-! ## Simple block checks -/

theorem entriesEq : block.entries =
    [⟨memberA.former,.former 0,0⟩,⟨memberB.former,.former 1,0⟩,
     ⟨introA.toConstant,.ctor 0 0,0⟩,⟨introB.toConstant,.ctor 1 0,0⟩,
     ⟨memberA.recursor,.recursor 0,0⟩,⟨memberB.recursor,.recursor 1,0⟩] := rfl

theorem formersEq : block.formers = [⟨memberA.former,.former 0,0⟩,⟨memberB.former,.former 1,0⟩] := rfl

theorem recPrefixEq : block.recPrefix = 4 := rfl

theorem indexNames : (block.entries.map (·.constant.index)).Nodup := by decide
theorem declNames : (block.entries.map (·.constant.name)).Nodup := by decide

theorem recNames : ∀ m ∈ block.members, m.recursor.name = .str m.former.name "rec" := by
  intro m hm
  change m ∈ [memberA,memberB] at hm
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hm
  rcases hm with rfl | rfl <;> rfl

theorem typeBounds : ∀ e ∈ block.entries, Closed e.universes e.constant.type := by
  intro e he
  rw [entriesEq] at he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide,by decide,by decide⟩

theorem ruleBounds : ∀ m ∈ block.members, ∀ c ∈ m.ctors,
    Closed (block.numUniverses+block.large.toNat) c.rhs := by
  intro m hm c hc
  change m ∈ [memberA,memberB] at hm
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hm
  rcases hm with rfl | rfl
  · change c ∈ [introA] at hc
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hc
    subst hc; exact ⟨by decide,by decide,by decide⟩
  · change c ∈ [introB] at hc
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hc
    subst hc; exact ⟨by decide,by decide,by decide⟩

/-! ## Staged contexts and stored types -/

abbrev ΓF (Γ : Context) (roles : Roles) := withTypes Γ block roles block.formers
abbrev ΓR (Γ : Context) (roles : Roles) := withTypes Γ block roles block.entries

variable {Γ : Context} {roles : Roles} {ann : Nat → Option Nat}

local macro "propLevels" : tactic => `(tactic|
  repeat' first
  | exact .linst_skip _ _ rfl rfl
  | exact .linsts_skip _ _ rfl rfl
  | exact .linsta_nil _
  | exact .linstas_nil _
  | apply LInst.linst_pi <;> try rfl
  | apply LInst.linst_lam <;> try rfl
  | apply LInst.linst_app <;> try rfl
  | apply LInst.linst_const <;> try rfl
  | apply LInst.linst_sort <;> try rfl
  | apply LInstS.linsts_pi <;> try rfl
  | apply LInstS.linsts_lam <;> try rfl
  | apply LInstS.linsts_app <;> try rfl
  | apply LInstS.linsts_const <;> try rfl
  | apply LInstS.linsts_sort <;> try rfl
  | apply LInstL.linstl_zero
  | apply LInstLS.linstls_zero)

theorem substFormer : LInstS formerType [] formerType := by propLevels
theorem substIntroA : LInstS introAType [] introAType := by propLevels
theorem substIntroB : LInstS introBType [] introBType := by propLevels
theorem shiftFormer : LInst formerType (universes 0 0) formerType := by propLevels
theorem shiftIntroA : LInst introAType (universes 0 0) introAType := by propLevels
theorem shiftIntroB : LInst introBType (universes 0 0) introBType := by propLevels

theorem storedF (e : Entry) (mem : e ∈ block.formers) :
    (ΓF Γ roles).1.constType e.constant.index e.universes e.constant.type 0 :=
  .inr ⟨e,mem,rfl,rfl,rfl⟩

theorem storedR (e : Entry) (mem : e ∈ block.entries) :
    (ΓR Γ roles).1.constType e.constant.index e.universes e.constant.type 0 :=
  .inr ⟨e,mem,rfl,rfl,rfl⟩

theorem aF : (ΓF Γ roles).1.constType 0 0 formerType 0 :=
  storedF ⟨memberA.former,.former 0,0⟩ (by rw [formersEq]; exact .head _)
theorem bF : (ΓF Γ roles).1.constType 1 0 formerType 0 :=
  storedF ⟨memberB.former,.former 1,0⟩ (by rw [formersEq]; exact .tail _ (.head _))

theorem aR : (ΓR Γ roles).1.constType 0 0 formerType 0 :=
  storedR ⟨memberA.former,.former 0,0⟩ (by rw [entriesEq]; exact .head _)
theorem bR : (ΓR Γ roles).1.constType 1 0 formerType 0 :=
  storedR ⟨memberB.former,.former 1,0⟩ (by rw [entriesEq]; exact .tail _ (.head _))
theorem introAR : (ΓR Γ roles).1.constType 2 0 introAType 0 :=
  storedR ⟨introA.toConstant,.ctor 0 0,0⟩ (by rw [entriesEq]; repeat' first | exact .head _ | apply List.Mem.tail)
theorem introBR : (ΓR Γ roles).1.constType 3 0 introBType 0 :=
  storedR ⟨introB.toConstant,.ctor 1 0,0⟩ (by rw [entriesEq]; repeat' first | exact .head _ | apply List.Mem.tail)
theorem aRecR : (ΓR Γ roles).1.constType 4 0 aRecType 0 :=
  storedR ⟨memberA.recursor,.recursor 0,0⟩ (by rw [entriesEq]; repeat' first | exact .head _ | apply List.Mem.tail)
theorem bRecR : (ΓR Γ roles).1.constType 5 0 bRecType 0 :=
  storedR ⟨memberB.recursor,.recursor 1,0⟩ (by rw [entriesEq]; repeat' first | exact .head _ | apply List.Mem.tail)

/-- A member former is a proposition. -/
theorem checkFamily {G : Context} {c : Nat} (stored : G.1.constType c 0 formerType 0) :
    Core.Check G.1 G.2 (.const c []) P :=
  baseFull (.check_const _ _ 0 _ _ _ rfl stored substFormer ⟨rfl,rfl⟩)

theorem formedFormer (G : Context) : HasSort G formerType (.succ .zero) :=
  ⟨_,baseFull (.check_sort _ ⟨rfl,rfl⟩),.inl rfl⟩

/-! ## Constructor types are formed -/

theorem formedIntroA : HasSort (ΓF Γ roles) introAType .zero :=
  ⟨_,piCheck (Γ := ΓF Γ roles) (A := BT) (B := AT) (checkFamily bF) (checkFamily aF) (.limax_same _) rfl,.inl rfl⟩
theorem formedIntroB : HasSort (ΓF Γ roles) introBType .zero :=
  ⟨_,piCheck (Γ := ΓF Γ roles) (A := AT) (B := BT) (checkFamily aF) (checkFamily bF) (.limax_same _) rfl,.inl rfl⟩

/-! ## Terms in the recursor context -/

theorem checkedA : Core.Check (ΓR Γ roles).1 (ΓR Γ roles).2 AT P := checkFamily aR
theorem checkedB : Core.Check (ΓR Γ roles).1 (ΓR Γ roles).2 BT P := checkFamily bR

theorem checkedIntroA {x : Expr} (hx : Core.Check (ΓR Γ roles).1 (ΓR Γ roles).2 x BT) (cl : x.lbr = 0) :
    Core.Check (ΓR Γ roles).1 (ΓR Γ roles).2 (introAAt x) AT :=
  appCheck (Γ := ΓR Γ roles) (B := AT)
    (baseFull (.check_const _ _ 0 _ _ _ rfl introAR substIntroA ⟨rfl,rfl⟩)) hx cl (by decide)
    ⟨by simp [Expr.lbr,cl],rfl⟩

theorem checkedIntroB {x : Expr} (hx : Core.Check (ΓR Γ roles).1 (ΓR Γ roles).2 x AT) (cl : x.lbr = 0) :
    Core.Check (ΓR Γ roles).1 (ΓR Γ roles).2 (introBAt x) BT :=
  appCheck (Γ := ΓR Γ roles) (B := BT)
    (baseFull (.check_const _ _ 0 _ _ _ rfl introBR substIntroB ⟨rfl,rfl⟩)) hx cl (by decide)
    ⟨by simp [Expr.lbr,cl],rfl⟩

theorem checkedMotA {x : Expr} (hx : Core.Check (ΓR Γ roles).1 (ΓR Γ roles).2 x AT) (cl : x.lbr = 0) :
    Core.Check (ΓR Γ roles).1 (ΓR Γ roles).2 (.app mA x) P :=
  appCheck (Γ := ΓR Γ roles) (B := P) (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) hx cl (by decide)
    ⟨by simp [Expr.lbr,mA,motAType,AT,P,cl],rfl⟩

theorem checkedMotB {x : Expr} (hx : Core.Check (ΓR Γ roles).1 (ΓR Γ roles).2 x BT) (cl : x.lbr = 0) :
    Core.Check (ΓR Γ roles).1 (ΓR Γ roles).2 (.app mB x) P :=
  appCheck (Γ := ΓR Γ roles) (B := P) (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) hx cl (by decide)
    ⟨by simp [Expr.lbr,mB,motBType,BT,P,cl],rfl⟩

theorem sortHAType : Core.Check (ΓR Γ roles).1 (ΓR Γ roles).2 hAType (.sort .zero) := by
  let G := ΓR Γ roles
  have x : Core.Check G.1 G.2 xB BT := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have r : Core.Check G.1 G.2 resultA P := checkedMotA (checkedIntroA x rfl) rfl
  have s1 : Core.Check G.1 G.2 (close true [ihA] resultA) (.sort .zero) :=
    checkPiAt (G := G) (d := 5) (checkedMotB x rfl) r (.limax_same _) (by decide) (by decide) rfl rfl
  exact checkPiAt (G := G) (d := 4) checkedB s1 (.limax_same _) (by decide) (by decide) rfl rfl

theorem sortHBType : Core.Check (ΓR Γ roles).1 (ΓR Γ roles).2 hBType (.sort .zero) := by
  let G := ΓR Γ roles
  have y : Core.Check G.1 G.2 yA AT := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have r : Core.Check G.1 G.2 resultB P := checkedMotB (checkedIntroB y rfl) rfl
  have s1 : Core.Check G.1 G.2 (close true [ihB] resultB) (.sort .zero) :=
    checkPiAt (G := G) (d := 5) (checkedMotA y rfl) r (.limax_same _) (by decide) (by decide) rfl rfl
  exact checkPiAt (G := G) (d := 4) checkedA s1 (.limax_same _) (by decide) (by decide) rfl rfl

theorem sortMotA : Core.Check (ΓR Γ roles).1 (ΓR Γ roles).2 motAType (.sort (.succ .zero)) :=
  piCheck (Γ := ΓR Γ roles) checkedA (baseFull (.check_sort _ ⟨rfl,rfl⟩)) (by familyImaxFact) rfl
theorem sortMotB : Core.Check (ΓR Γ roles).1 (ΓR Γ roles).2 motBType (.sort (.succ .zero)) :=
  piCheck (Γ := ΓR Γ roles) checkedB (baseFull (.check_sort _ ⟨rfl,rfl⟩)) (by familyImaxFact) rfl

theorem sortARec : ∃ k, Core.Check (ΓR Γ roles).1 (ΓR Γ roles).2 aRecType (.sort k) := by
  let G := ΓR Γ roles
  have m : Core.Check G.1 G.2 aMajor AT := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have e1 : Core.Check G.1 G.2 (close true [aMajor] (.app mA aMajor)) (.sort .zero) :=
    checkPiAt (G := G) (d := 4) checkedA (checkedMotA m rfl) (.limax_same _) (by decide) (by decide) rfl rfl
  have e2 : Core.Check G.1 G.2 (close true [aMajor,hB] (.app mA aMajor)) (.sort .zero) :=
    checkPiAt (G := G) (d := 3) sortHBType e1 (.limax_same _) (by decide) (by decide) rfl rfl
  have e3 : Core.Check G.1 G.2 (close true [aMajor,hB,hA] (.app mA aMajor)) (.sort .zero) :=
    checkPiAt (G := G) (d := 2) sortHAType e2 (.limax_same _) (by decide) (by decide) rfl rfl
  have e4 : Core.Check G.1 G.2 (close true [aMajor,hB,hA,mB] (.app mA aMajor)) (.sort .zero) :=
    checkPiAt (G := G) (d := 1) sortMotB e3 (by familyImaxFact) (by decide) (by decide) rfl rfl
  exact ⟨_,checkPiAt (G := G) (d := 0) (k := .zero) sortMotA e4 (by familyImaxFact) (by decide) (by decide) rfl rfl⟩

theorem sortBRec : ∃ k, Core.Check (ΓR Γ roles).1 (ΓR Γ roles).2 bRecType (.sort k) := by
  let G := ΓR Γ roles
  have m : Core.Check G.1 G.2 bMajor BT := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have e1 : Core.Check G.1 G.2 (close true [bMajor] (.app mB bMajor)) (.sort .zero) :=
    checkPiAt (G := G) (d := 4) checkedB (checkedMotB m rfl) (.limax_same _) (by decide) (by decide) rfl rfl
  have e2 : Core.Check G.1 G.2 (close true [bMajor,hB] (.app mB bMajor)) (.sort .zero) :=
    checkPiAt (G := G) (d := 3) sortHBType e1 (.limax_same _) (by decide) (by decide) rfl rfl
  have e3 : Core.Check G.1 G.2 (close true [bMajor,hB,hA] (.app mB bMajor)) (.sort .zero) :=
    checkPiAt (G := G) (d := 2) sortHAType e2 (.limax_same _) (by decide) (by decide) rfl rfl
  have e4 : Core.Check G.1 G.2 (close true [bMajor,hB,hA,mB] (.app mB bMajor)) (.sort .zero) :=
    checkPiAt (G := G) (d := 1) sortMotB e3 (by familyImaxFact) (by decide) (by decide) rfl rfl
  exact ⟨_,checkPiAt (G := G) (d := 0) (k := .zero) sortMotA e4 (by familyImaxFact) (by decide) (by decide) rfl rfl⟩

/-! ## Recursor equations -/

theorem inferARec :
    Core.Infer (ΓR Γ roles).1 (ΓR Γ roles).2 (apps RA prefixVars) (.pi AT (.app mA (.bvar 0))) := by
  let G := ΓR Γ roles
  have r : Core.Infer G.1 G.2 RA aRecType :=
    baseFull (.infer_const _ _ 0 _ _ _ rfl aRecR (by propLevels) ⟨rfl,rfl⟩)
  have a := appInfer (Γ := G) (x := mA) r rfl (by decide) ⟨rfl,rfl⟩
  have b := appInfer (Γ := G) (x := mB) a rfl (by decide) ⟨rfl,rfl⟩
  have c := appInfer (Γ := G) (x := hA) b rfl (by decide) ⟨rfl,rfl⟩
  exact appInfer (Γ := G) (x := hB) c rfl (by decide) ⟨rfl,rfl⟩

theorem inferBRec :
    Core.Infer (ΓR Γ roles).1 (ΓR Γ roles).2 (apps RB prefixVars) (.pi BT (.app mB (.bvar 0))) := by
  let G := ΓR Γ roles
  have r : Core.Infer G.1 G.2 RB bRecType :=
    baseFull (.infer_const _ _ 0 _ _ _ rfl bRecR (by propLevels) ⟨rfl,rfl⟩)
  have a := appInfer (Γ := G) (x := mA) r rfl (by decide) ⟨rfl,rfl⟩
  have b := appInfer (Γ := G) (x := mB) a rfl (by decide) ⟨rfl,rfl⟩
  have c := appInfer (Γ := G) (x := hA) b rfl (by decide) ⟨rfl,rfl⟩
  exact appInfer (Γ := G) (x := hB) c rfl (by decide) ⟨rfl,rfl⟩

theorem inferOpenedA : Core.Infer (ΓR Γ roles).1 (ΓR Γ roles).2 openedA resultA := by
  let G := ΓR Γ roles
  have r : Core.Infer G.1 G.2 hA hAType := baseFull (.infer_fvar _ _ ⟨rfl,rfl⟩)
  have a := appInfer (Γ := G) (x := xB) r rfl (by decide) ⟨rfl,rfl⟩
  exact appInfer (Γ := G) (x := bCall xB) a rfl (by decide) ⟨rfl,rfl⟩

theorem inferOpenedB : Core.Infer (ΓR Γ roles).1 (ΓR Γ roles).2 openedB resultB := by
  let G := ΓR Γ roles
  have r : Core.Infer G.1 G.2 hB hBType := baseFull (.infer_fvar _ _ ⟨rfl,rfl⟩)
  have a := appInfer (Γ := G) (x := yA) r rfl (by decide) ⟨rfl,rfl⟩
  exact appInfer (Γ := G) (x := aCall yA) a rfl (by decide) ⟨rfl,rfl⟩

local macro "lamTails" : tactic => `(tactic|
  (repeat' apply LamTail.lam_tail_step) <;> exact tailAt rfl)

def recApplied (head : Nat) : Expr :=
  .app (apps (.const head []) [.bvar 4,.bvar 3,.bvar 2,.bvar 1]) (.bvar 0)

theorem aTail : LamTail aBody 5 (apps (.bvar 2) [.bvar 0,recApplied 5]) := by lamTails
theorem bTail : LamTail bBody 5 (apps (.bvar 1) [.bvar 0,recApplied 4]) := by lamTails

theorem aEquation :
    IndexedEquation (ΓR Γ roles) 0 prefixVars [xB] [] RA (introAAt xB) aBody := by
  constructor
  refine ⟨aBody,_,openedA,resultA,resultA,?_,aTail,?_,?_,inferOpenedA,.inl rfl⟩
  · propLevels
  · exact plugCorrect _ rfl _ 0 (by decide)
  · exact appInfer (Γ := ΓR Γ roles) (A := AT) (B := .app mA (.bvar 0)) inferARec rfl (by decide) ⟨rfl,rfl⟩

theorem bEquation :
    IndexedEquation (ΓR Γ roles) 0 prefixVars [yA] [] RB (introBAt yA) bBody := by
  constructor
  refine ⟨bBody,_,openedB,resultB,resultB,?_,bTail,?_,?_,inferOpenedB,.inl rfl⟩
  · propLevels
  · exact plugCorrect _ rfl _ 0 (by decide)
  · exact appInfer (Γ := ΓR Γ roles) (A := BT) (B := .app mB (.bvar 0)) inferBRec rfl (by decide) ⟨rfl,rfl⟩

/-! ## Telescope openings, field sorts and closures -/

/-- A member family is kept when its former is not a nullary wrapper. -/
theorem familyStrip (c : Nat) (kept : ann c ≠ some 0) :
    Strips ann (.const c []) (.const c []) := by
  refine .keep (.spine_head _ (fun _ _ h => by cases h)) ?_
  intro c' us eq
  obtain ⟨rfl,rfl⟩ := Expr.const.inj eq
  exact kept

theorem openIntroA (bKept : ann 1 ≠ some 0) :
    Opens ann (ΓF Γ roles) true 0 introAType [xB] [BT] AT :=
  .pi (.inl rfl) (fun _ => familyStrip 1 bKept) (.inl rfl) (.inl rfl) ⟨by decide,by decide⟩
    (by simp [Core.TermScoped,BT,Expr.fvb,Expr.lbr]) rfl (plugCorrect _ rfl _ 0 (by decide)) (.nil _ rfl)

theorem openIntroB (aKept : ann 0 ≠ some 0) :
    Opens ann (ΓF Γ roles) true 0 introBType [yA] [AT] BT :=
  .pi (.inl rfl) (fun _ => familyStrip 0 aKept) (.inl rfl) (.inl rfl) ⟨by decide,by decide⟩
    (by simp [Core.TermScoped,AT,Expr.fvb,Expr.lbr]) rfl (plugCorrect _ rfl _ 0 (by decide)) (.nil _ rfl)

theorem oneFieldSorts {x X : Expr} {c : Nat} (stored : (ΓF Γ roles).1.constType c 0 formerType 0)
    (eq : X = .const c []) :
    IndexedFieldSorts (ΓF Γ roles) [x] [X] [] .zero [.zero] true := by
  subst eq
  refine ⟨rfl,?_,?_⟩
  · intro i a q ha hq
    match i, ha, hq with
    | 0, ha, hq =>
      obtain rfl := Option.some.inj ha; obtain rfl := Option.some.inj hq
      exact ⟨⟨_,checkFamily stored,.inl rfl⟩,.inl .lz_zero⟩
  · simp only [true_iff]
    intro i y l hy hl
    match i, hy, hl with
    | 0, hy, hl => obtain rfl := Option.some.inj hl; exact .inl rfl

local macro "closeProp" : tactic => `(tactic|
  simp [closable,agrees,close,bind,apps,prefixVars,hA,hB,hAType,hBType,mA,mB,motAType,motBType,
    aMajor,bMajor,xB,yA,ihA,ihB,resultA,resultB,AT,BT,P,introAAt,introBAt,RA,RB,aCall,bCall,
    openedA,openedB,Expr.fvb,Expr.lbr])

theorem aMinorShape : ClosePi Abs resultA [xB,ihA] hAType := closePis [ihA,xB] _ (by closeProp)
theorem bMinorShape : ClosePi Abs resultB [yA,ihB] hBType := closePis [ihB,yA] _ (by closeProp)
theorem aBodyShape : CloseLam Abs openedA (prefixVars ++ [xB]) aBody :=
  closeLams [xB,hB,hA,mB,mA] _ (by closeProp)
theorem bBodyShape : CloseLam Abs openedB (prefixVars ++ [yA]) bBody :=
  closeLams [yA,hB,hA,mB,mA] _ (by closeProp)
theorem aRecShape : ClosePi Abs (.app mA aMajor) (prefixVars ++ [] ++ [aMajor]) aRecType :=
  closePis [aMajor,hB,hA,mB,mA] _ (by closeProp)
theorem bRecShape : ClosePi Abs (.app mB bMajor) (prefixVars ++ [] ++ [bMajor]) bRecType :=
  closePis [bMajor,hB,hA,mB,mA] _ (by closeProp)

/-! ## Block occurrences -/

def heads : List Expr := [AT,BT]

theorem headsMember (slot : Nat) :
    IndMember slot heads (decide (slot = 1) || (decide (slot = 0) || false)) :=
  .ind_member_snoc slot 1 [] [AT] _ (.ind_member_snoc slot 0 [] [] _ (.ind_member_nil slot))

theorem aIndApp : IndApp AT heads 0 [] [] 0 :=
  .ind_app _ _ _ _ _ _ _ _ _ (.spine_head _ (fun _ _ h => by cases h)) (atIndex rfl) (.ind_args_base _ _) rfl
theorem bIndApp : IndApp BT heads 1 [] [] 0 :=
  .ind_app _ _ _ _ _ _ _ _ _ (.spine_head _ (fun _ _ h => by cases h)) (atIndex rfl) (.ind_args_base _ _) rfl

theorem aOccurs : Occurs AT heads true := .occurs_const _ _ _ _ (headsMember 0)
theorem bOccurs : Occurs BT heads true := .occurs_const _ _ _ _ (headsMember 1)

/-! ## Layout -/

def introALayout : MutualConstructorLayout where
  shifted := introAType
  fields := [xB]
  paramDomains := []
  domains := [BT]
  resultIndices := []
  sorts := [.zero]
  erasable := true
  hyps := [ihA]
  calls := [bCall xB]
  walked := [BT]
  recursiveFields := [xB]
  recursive := true
  minorDepth := 2
  minorType := hAType

def introBLayout : MutualConstructorLayout where
  shifted := introBType
  fields := [yA]
  paramDomains := []
  domains := [AT]
  resultIndices := []
  sorts := [.zero]
  erasable := true
  hyps := [ihB]
  calls := [aCall yA]
  walked := [AT]
  recursiveFields := [yA]
  recursive := true
  minorDepth := 3
  minorType := hBType

def aLayout : MutualMemberLayout where
  shifted := formerType
  indices := []
  paramDomains := []
  indexDomains := []
  terminal := P
  result := .zero
  motiveDepth := 0
  motiveType := motAType
  majorDepth := 4
  ctors := [introALayout]

def bLayout : MutualMemberLayout where
  shifted := formerType
  indices := []
  paramDomains := []
  indexDomains := []
  terminal := P
  result := .zero
  motiveDepth := 1
  motiveType := motBType
  majorDepth := 4
  ctors := [introBLayout]

def layout : MutualLayout := ⟨[],.zero,[aLayout,bLayout]⟩

theorem layoutPrefix : layout.prefixVars = prefixVars := rfl
theorem layoutHeads : blockHeads block = heads := rfl

/-! ## Field folds -/

theorem bFieldView : MutualFieldView ann (ΓF Γ roles) block [] 5 BT BT [] [] BT :=
  ⟨bOccurs,.uniform_target _ _ _ _ 1 bIndApp,.locals_after_nil _,.nil _ rfl,.inl rfl,by simp⟩
theorem aFieldView : MutualFieldView ann (ΓF Γ roles) block [] 5 AT AT [] [] AT :=
  ⟨aOccurs,.uniform_target _ _ _ _ 0 aIndApp,.locals_after_nil _,.nil _ rfl,.inl rfl,by simp⟩

/-- `A.intro`: one recursive field targeting member 1. -/
theorem introAFold :
    MutualFields ann (ΓF Γ roles) block [] prefixVars motives 5 [xB] [BT] [ihA] [bCall xB] [BT] [xB] true :=
  .recursive [] [] [] [] [] [] [] [] [] xB BT BT BT (.app mB xB) (bCall xB) 5 false 1 memberB mB
    .nil bFieldView rfl rfl rfl bIndApp (.close_pi_nil _ rfl) (.close_lam_nil _ rfl)

/-- `B.intro`: one recursive field targeting member 0. -/
theorem introBFold :
    MutualFields ann (ΓF Γ roles) block [] prefixVars motives 5 [yA] [AT] [ihB] [aCall yA] [AT] [yA] true :=
  .recursive [] [] [] [] [] [] [] [] [] yA AT AT AT (.app mA yA) (aCall yA) 5 false 0 memberA mA
    .nil aFieldView rfl rfl rfl aIndApp (.close_pi_nil _ rfl) (.close_lam_nil _ rfl)

theorem oneSeparation {x X : Expr} : RecursiveSeparation [x] [X] [x] [] := by
  refine ⟨?_,by simp⟩
  intro i j depth Y D hi hr lt hj
  have : j < 1 := (List.getElem?_eq_some_iff.mp hj).1
  omega

/-! ## Constructors and members -/

theorem introACheck (bKept : ann 1 ≠ some 0) :
    MutualConstructor ann (ΓF Γ roles) (ΓR Γ roles) block layout memberA mA introA introALayout :=
  ⟨⟨_,formedIntroA⟩,
   ⟨shiftIntroA,openIntroA bKept,rfl,rfl,rfl,localsAfter (by decide),localsAfter (by decide),
     by simp [introALayout],by simp [introALayout]⟩,
   oneFieldSorts bF rfl,introAFold,oneSeparation,
   ⟨rfl,localsAfter (by decide),aMinorShape,aBodyShape⟩,aEquation⟩

theorem introBCheck (aKept : ann 0 ≠ some 0) :
    MutualConstructor ann (ΓF Γ roles) (ΓR Γ roles) block layout memberB mB introB introBLayout :=
  ⟨⟨_,formedIntroB⟩,
   ⟨shiftIntroB,openIntroB aKept,rfl,rfl,rfl,localsAfter (by decide),localsAfter (by decide),
     by simp [introBLayout],by simp [introBLayout]⟩,
   oneFieldSorts aF rfl,introBFold,oneSeparation,
   ⟨rfl,localsAfter (by decide),bMinorShape,bBodyShape⟩,bEquation⟩

theorem aCheck (bKept : ann 1 ≠ some 0) :
    MutualMemberCheck ann (ΓF Γ roles) (ΓR Γ roles) block layout 0 memberA aLayout := by
  refine ⟨⟨rfl,rfl,rfl,shiftFormer,.nil _ rfl,fun h => (h rfl).elim,by simp [aLayout],.inl rfl,.inl rfl⟩,
    rfl,?_,⟨localsAfter (by decide),.close_pi_nil _ rfl,aRecShape,sortARec⟩,rfl⟩
  intro j c cl hc hcl
  match j, hc, hcl with
  | 0, hc, hcl =>
    obtain rfl := Option.some.inj hc
    obtain rfl := Option.some.inj hcl
    exact introACheck bKept

theorem bCheck (aKept : ann 0 ≠ some 0) :
    MutualMemberCheck ann (ΓF Γ roles) (ΓR Γ roles) block layout 1 memberB bLayout := by
  refine ⟨⟨rfl,rfl,rfl,shiftFormer,.nil _ rfl,fun _ => by simp [bLayout],by simp [bLayout],.inl rfl,.inl rfl⟩,
    rfl,?_,⟨localsAfter (by decide),.close_pi_nil _ rfl,bRecShape,sortBRec⟩,rfl⟩
  intro j c cl hc hcl
  match j, hc, hcl with
  | 0, hc, hcl =>
    obtain rfl := Option.some.inj hc
    obtain rfl := Option.some.inj hcl
    exact introBCheck aKept

/-- The two-proposition block satisfies the mutual family relation over any
preceding context, given that neither former is a nullary wrapper. -/
theorem certificate (aKept : ann 0 ≠ some 0) (bKept : ann 1 ≠ some 0) :
    MutualFamily roles ann Γ block layout := by
  refine ⟨by decide,?_,?_,rfl,?_,rfl,rfl⟩
  · intro m hm
    change m ∈ [memberA,memberB] at hm
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hm
    rcases hm with rfl | rfl <;> exact ⟨_,formedFormer Γ⟩
  · intro m hm
    change m ∈ [memberA,memberB] at hm
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hm
    rcases hm with rfl | rfl <;> exact .occurs_leaf _ _ rfl
  · intro i m ml hm hml
    match i, hm, hml with
    | 0, hm, hml =>
      obtain rfl := Option.some.inj hm
      obtain rfl := Option.some.inj hml
      exact aCheck bKept
    | 1, hm, hml =>
      obtain rfl := Option.some.inj hm
      obtain rfl := Option.some.inj hml
      exact bCheck aKept

/-! ## Admission after the empty history -/

open Core.Admission

abbrev historyRoles : Roles := Reserved.roles (canonical [])
abbrev historyAnnotations : Nat → Option Nat := Reserved.annotations (canonical [])

theorem canonicalEmpty : canonical [] = fun _ => none := rfl

theorem annotationsNone : historyAnnotations = fun _ => none := by
  funext i
  simp [historyAnnotations,Reserved.annotations,canonicalEmpty]

theorem aKept : historyAnnotations 0 ≠ some 0 := by rw [annotationsNone]; simp
theorem bKept : historyAnnotations 1 ≠ some 0 := by rw [annotationsNone]; simp

theorem historyCertificate :
    MutualFamily historyRoles historyAnnotations (withColumns empty block historyRoles) block layout :=
  certificate aKept bKept

theorem freshEntries : ∀ e ∈ block.entries, Fresh empty e.constant.index :=
  fun _ _ _ _ _ h => h.elim

theorem newNames : NewNames [] (.family block) := by simp [NewNames]

theorem authentic : ∀ e ∈ block.entries, e.constant.name ∈ Reserved.protectedNames →
    Reserved.blockMatches (canonical []) block = true := by
  intro e he
  rw [entriesEq] at he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact fun pin => (of_decide_eq_false (by decide) pin).elim

/-- The family step of the block at the empty history's roles and annotations. -/
theorem step : FamilyStep historyRoles historyAnnotations empty block (published historyRoles empty block) :=
  .mutual layout historyCertificate indexNames declNames recNames typeBounds ruleBounds

/-- The block is admitted after the empty history. -/
theorem admitted : Admits [.family block] (published historyRoles empty block) :=
  Admits.family .empty freshEntries newNames authentic step

/-! ## Witness -/

/-- The admitted two-proposition block, with every record pinned. -/
theorem witness :
    let roles := Reserved.roles (fun _ => none)
    let annotations := Reserved.annotations (fun _ => none)
    ∃ (b : Block) (L : MutualLayout) (a c : Member) (ia ic : Constructor),
      MutualFamily roles annotations (withColumns empty b roles) b L ∧
      Admits [.family b] (published roles empty b) ∧
      b.numUniverses = 0 ∧ b.numParams = 0 ∧ b.members = [a,c] ∧
      b.large = false ∧ b.recursive = true ∧ a.numIndices = 0 ∧ c.numIndices = 0 ∧
      a.isK = false ∧ c.isK = false ∧
      a.ctors = [ia] ∧ c.ctors = [ic] ∧ ia.numFields = 1 ∧ ic.numFields = 1 ∧
      a.former.name = ConLeche.Name.anonymous.str "SampleMutualPropA" ∧
      c.former.name = ConLeche.Name.anonymous.str "SampleMutualPropB" ∧
      ia.name = a.former.name.str "intro" ∧ ic.name = c.former.name.str "intro" ∧
      a.recursor.name = a.former.name.str "rec" ∧ c.recursor.name = c.former.name.str "rec" ∧
      (b.entries.map (·.constant.index)).Nodup ∧ (b.entries.map (·.constant.name)).Nodup ∧
      (∀ e ∈ b.entries, Closed e.universes e.constant.type) ∧
      (∀ m ∈ b.members, ∀ k ∈ m.ctors, Closed (b.numUniverses+b.large.toNat) k.rhs) ∧
      (
        let A := Expr.const a.former.index []
        let B := Expr.const c.former.index []
        let IA := Expr.const ia.index []
        let IB := Expr.const ic.index []
        let RA := Expr.const a.recursor.index []
        let RB := Expr.const c.recursor.index []
        let binderTypes := [Expr.pi A (.sort .zero),
          .pi B (.sort .zero),
          .pi B (.pi (.app (.bvar 1) (.bvar 0)) (.app (.bvar 3) (.app IA (.bvar 1)))),
          .pi A (.pi (.app (.bvar 3) (.bvar 0)) (.app (.bvar 3) (.app IB (.bvar 1))))]
        let front := [Expr.bvar 4,.bvar 3,.bvar 2,.bvar 1]
        a.former.type = .sort .zero ∧ c.former.type = .sort .zero ∧
        ia.type = .pi B A ∧ ic.type = .pi A B ∧
        a.recursor.type = binderTypes.foldr Expr.pi (.pi A (.app (.bvar 4) (.bvar 0))) ∧
        c.recursor.type = binderTypes.foldr Expr.pi (.pi B (.app (.bvar 3) (.bvar 0))) ∧
        ia.rhs = binderTypes.foldr Expr.lam (.lam B (apps (.bvar 2) [.bvar 0,apps RB (front ++ [.bvar 0])])) ∧
        ic.rhs = binderTypes.foldr Expr.lam (.lam A (apps (.bvar 1) [.bvar 0,apps RA (front ++ [.bvar 0])]))) := by
  dsimp only
  exact ⟨block,layout,memberA,memberB,introA,introB,historyCertificate,admitted,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,indexNames,declNames,typeBounds,ruleBounds,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end VLean.Core.Families.Example.MutualProp
