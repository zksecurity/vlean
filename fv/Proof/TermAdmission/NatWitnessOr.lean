/- The exported `Or` family at slots 337 (former), 338 (`Or.inl`), 339 (`Or.inr`) and 340 (`Or.rec`): two
constructors in `Prop` over two `Prop` parameters with one proof field each. It eliminates only into `Prop`.
It reads no slot of the history, and its recursor and both equations agree with `ReservedOrShape`. -/
import Proof.TermAdmission.NatWitnessAnd
import Proof.TermAdmission.OrReplayShape

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace VLean.TermAdmission.NatWitnessOr
open Core Core.Admission Core.Families Core.Families.Example CoreSoundness
open Core.Recursive (baseFull)
open NatAddWitness.PProdBlock (piAt publishedType)
open NatLeFamily (constAt fvarChecked)
open CoreSoundness.IotaWitness (spine)

def name : ConLeche.Name := .str .anonymous "Or"
private abbrev one : Level := .succ .zero
private abbrev pr : Expr := .sort .zero
def F : Expr := .const 337 []
def Lc : Expr := .const 338 []
def Rc : Expr := .const 339 []

def a : Expr := .fvar 0 pr
def b : Expr := .fvar 1 pr
def atAB : Expr := .app (.app F a) b
def formerType : Expr := .pi pr (.pi pr pr)
def inlType : Expr := .pi pr (.pi pr (.pi (.bvar 1) (.app (.app F (.bvar 2)) (.bvar 1))))
def inrType : Expr := .pi pr (.pi pr (.pi (.bvar 0) (.app (.app F (.bvar 2)) (.bvar 1))))

def motiveTy : Expr := .pi atAB pr
def motive : Expr := .fvar 2 motiveTy
def hL : Expr := .fvar 5 a
def hR : Expr := .fvar 5 b
def valL : Expr := apps Lc [a,b,hL]
def valR : Expr := apps Rc [a,b,hR]
def minorLTy : Expr := close true [hL] (.app motive valL)
def minorRTy : Expr := close true [hR] (.app motive valR)
def minorL : Expr := .fvar 3 minorLTy
def minorR : Expr := .fvar 4 minorRTy
def major : Expr := .fvar 5 atAB
def pre : List Expr := [a,b,motive,minorL,minorR]

def recType : Expr := close true [major,minorR,minorL,motive,b,a] (.app motive major)
def rhsL : Expr := close false [hL,minorR,minorL,motive,b,a] (apps minorL [hL])
def rhsR : Expr := close false [hR,minorR,minorL,motive,b,a] (apps minorR [hR])
def ctorL : Constructor := ⟨⟨338,name.str "inl",inlType⟩,1,rhsL⟩
def ctorR : Constructor := ⟨⟨339,name.str "inr",inrType⟩,1,rhsR⟩
def member : Member := ⟨⟨337,name,formerType⟩,0,[ctorL,ctorR],⟨340,name.str "rec",recType⟩,false⟩
def block : Block := ⟨0,2,[member],false,false⟩

def fe : Entry := ⟨member.former,.former 0,0⟩
def ceL : Entry := ⟨ctorL.toConstant,.ctor 0 0,0⟩
def ceR : Entry := ⟨ctorR.toConstant,.ctor 0 1,0⟩
def re : Entry := ⟨member.recursor,.recursor 0,0⟩

/-- The recursor and both equations are the canonical `Or` ones. -/
theorem recType_shape : recType = ReservedOrShape.recTypeAt 337 338 339 := rfl
theorem rhsL_shape : rhsL = ReservedOrShape.inlRhsAt 337 338 339 := rfl
theorem rhsR_shape : rhsR = ReservedOrShape.inrRhsAt 337 338 339 := rfl
theorem inl_shape : inlType = ReservedOrShape.inlTypeAt 337 := rfl
theorem inr_shape : inrType = ReservedOrShape.inrTypeAt 337 := rfl

open NatWitnessAnd (checkPr checkA checkB)

variable {G : Context}

theorem typeF {H : Context} (t : H.1.constType 337 0 formerType 0) : Core.Check H.1 H.2 F formerType :=
  constAt t rfl rfl rfl

theorem typeAtAB {H : Context} (t : H.1.constType 337 0 formerType 0) : Core.Check H.1 H.2 atAB pr := by
  have f1 := appCheck (Γ := H) (A := pr) (B := .pi pr pr) (typeF t) checkA rfl (by decide) ⟨rfl,rfl⟩
  exact appCheck (Γ := H) (A := pr) (B := pr) f1 checkB rfl (by decide) ⟨rfl,rfl⟩

theorem formedFormer {H : Context} : HasSort H formerType one :=
  ⟨_,piAt (Γ := H) (d := 1) (A := pr) (B := pr) (k := one) checkPr checkPr (.limax_same _)
    (by decide) (by decide) rfl rfl |> fun inner =>
      piAt (Γ := H) (d := 0) (A := pr) (k := one) checkPr inner (.limax_same _) (by decide) (by decide) rfl rfl,.inl rfl⟩

theorem formedInl {H : Context} (t : H.1.constType 337 0 formerType 0) : ∃ k, HasSort H inlType k := by
  have py := piAt (Γ := H) (d := 5) (A := a) (B := atAB) (k := .zero) checkA (typeAtAB t) (.limax_zero_l _)
    (by decide) (by decide) rfl rfl
  have pb := piAt (Γ := H) (d := 1) (A := pr) (k := .zero) checkPr py (.limax_zero_r _) (by decide) (by decide) rfl rfl
  exact ⟨_,_,piAt (Γ := H) (d := 0) (A := pr) (k := .zero) checkPr pb (.limax_zero_r _) (by decide) (by decide) rfl rfl,
    .inl rfl⟩

theorem formedInr {H : Context} (t : H.1.constType 337 0 formerType 0) : ∃ k, HasSort H inrType k := by
  have py := piAt (Γ := H) (d := 5) (A := b) (B := atAB) (k := .zero) checkB (typeAtAB t) (.limax_zero_l _)
    (by decide) (by decide) rfl rfl
  have pb := piAt (Γ := H) (d := 1) (A := pr) (k := .zero) checkPr py (.limax_zero_r _) (by decide) (by decide) rfl rfl
  exact ⟨_,_,piAt (Γ := H) (d := 0) (A := pr) (k := .zero) checkPr pb (.limax_zero_r _) (by decide) (by decide) rfl rfl,
    .inl rfl⟩

theorem typedValL {H : Context} (ct : H.1.constType 338 0 inlType 0) : Core.Check H.1 H.2 valL atAB := by
  have c1 := appCheck (Γ := H) (A := pr) (constAt ct rfl rfl rfl) checkA rfl (by decide) ⟨rfl,rfl⟩
  have c2 := appCheck (Γ := H) (A := pr) c1 checkB rfl (by decide) ⟨rfl,rfl⟩
  exact appCheck (Γ := H) (A := a) c2 (fvarChecked 5 a rfl) rfl (by decide) ⟨rfl,rfl⟩

theorem typedValR {H : Context} (ct : H.1.constType 339 0 inrType 0) : Core.Check H.1 H.2 valR atAB := by
  have c1 := appCheck (Γ := H) (A := pr) (constAt ct rfl rfl rfl) checkA rfl (by decide) ⟨rfl,rfl⟩
  have c2 := appCheck (Γ := H) (A := pr) c1 checkB rfl (by decide) ⟨rfl,rfl⟩
  exact appCheck (Γ := H) (A := b) c2 (fvarChecked 5 b rfl) rfl (by decide) ⟨rfl,rfl⟩

variable (roles : Roles) (ann : Nat → Option Nat)

theorem recFormed (G : Context) :
    let R := withTypes G block roles block.entries
    ∃ k, Core.Check R.1 R.2 recType (.sort k) := by
  let R := withTypes G block roles block.entries
  have ff : R.1.constType 337 0 formerType 0 := publishedType roles G _ fe (.head _)
  have fl : R.1.constType 338 0 inlType 0 := publishedType roles G _ ceL (.tail _ (.head _))
  have fr : R.1.constType 339 0 inrType 0 := publishedType roles G _ ceR (.tail _ (.tail _ (.head _)))
  have fN : Core.Check R.1 R.2 atAB pr := typeAtAB ff
  have mo : Core.Check R.1 R.2 motive motiveTy := fvarChecked 2 motiveTy rfl
  have tyM := piCheck (Γ := R) (A := atAB) (B := pr) fN checkPr (w := one) (.limax_zero_l _) rfl
  have moL := appCheck (Γ := R) (B := pr) mo (typedValL fl) rfl (by decide) ⟨rfl,rfl⟩
  have moR := appCheck (Γ := R) (B := pr) mo (typedValR fr) rfl (by decide) ⟨rfl,rfl⟩
  have moMaj := appCheck (Γ := R) (B := pr) mo (fvarChecked 5 atAB rfl) rfl (by decide) ⟨rfl,rfl⟩
  have mL := piAt (Γ := R) (d := 5) (A := a) checkA moL (.limax_zero_l _) (by decide) (by decide) rfl rfl
  have mR := piAt (Γ := R) (d := 5) (A := b) checkB moR (.limax_zero_l _) (by decide) (by decide) rfl rfl
  have tail := piAt (Γ := R) (d := 5) fN moMaj (.limax_zero_l _) (by decide) (by decide) rfl rfl
  have iR := piAt (Γ := R) (d := 4) mR tail (.limax_same _) (by decide) (by decide) rfl rfl
  have iL := piAt (Γ := R) (d := 3) mL iR (.limax_same _) (by decide) (by decide) rfl rfl
  have mt := piAt (Γ := R) (d := 2) tyM iL (.limax_zero_r _) (by decide) (by decide) rfl rfl
  have bb := piAt (Γ := R) (d := 1) (A := pr) checkPr mt (.limax_zero_r _) (by decide) (by decide) rfl rfl
  exact ⟨_,piAt (Γ := R) (d := 0) (A := pr) checkPr bb (.limax_zero_r _) (by decide) (by decide) rfl rfl⟩

theorem recLevels : LInstS recType [] recType := .linsts_skip _ _ (by decide) (by decide)
theorem rhsLLevels : LInstS rhsL [] rhsL := .linsts_skip _ _ (by decide) (by decide)
theorem rhsRLevels : LInstS rhsR [] rhsR := .linsts_skip _ _ (by decide) (by decide)

theorem equationL (G : Context) :
    let R := withTypes G block roles block.entries
    Core.Infer R.1 R.2 (.app (apps (.const 340 []) pre) valL) (.app motive valL) ∧
    Core.Infer R.1 R.2 (apps minorL [hL]) (.app motive valL) := by
  let R := withTypes G block roles block.entries
  have r : Core.Infer R.1 R.2 (.const 340 []) recType :=
    baseFull (.infer_const _ _ 0 _ _ _ rfl
      (publishedType roles G _ re (.tail _ (.tail _ (.tail _ (.head _))))) recLevels ⟨rfl,rfl⟩)
  have p1 := appInfer (Γ := R) (x := a) r rfl (by decide) ⟨rfl,rfl⟩
  have p2 := appInfer (Γ := R) (x := b) p1 rfl (by decide) ⟨rfl,rfl⟩
  have m := appInfer (Γ := R) (x := motive) p2 rfl (by decide) ⟨rfl,rfl⟩
  have i1 := appInfer (Γ := R) (x := minorL) m rfl (by decide) ⟨rfl,rfl⟩
  have i2 := appInfer (Γ := R) (x := minorR) i1 rfl (by decide) ⟨rfl,rfl⟩
  have left := appInfer (Γ := R) (x := valL) i2 rfl (by decide) ⟨rfl,rfl⟩
  have im : Core.Infer R.1 R.2 minorL minorLTy := baseFull (.infer_fvar _ _ ⟨rfl,rfl⟩)
  exact ⟨left,appInfer (Γ := R) (x := hL) im rfl (by decide) ⟨rfl,rfl⟩⟩

theorem equationR (G : Context) :
    let R := withTypes G block roles block.entries
    Core.Infer R.1 R.2 (.app (apps (.const 340 []) pre) valR) (.app motive valR) ∧
    Core.Infer R.1 R.2 (apps minorR [hR]) (.app motive valR) := by
  let R := withTypes G block roles block.entries
  have r : Core.Infer R.1 R.2 (.const 340 []) recType :=
    baseFull (.infer_const _ _ 0 _ _ _ rfl
      (publishedType roles G _ re (.tail _ (.tail _ (.tail _ (.head _))))) recLevels ⟨rfl,rfl⟩)
  have p1 := appInfer (Γ := R) (x := a) r rfl (by decide) ⟨rfl,rfl⟩
  have p2 := appInfer (Γ := R) (x := b) p1 rfl (by decide) ⟨rfl,rfl⟩
  have m := appInfer (Γ := R) (x := motive) p2 rfl (by decide) ⟨rfl,rfl⟩
  have i1 := appInfer (Γ := R) (x := minorL) m rfl (by decide) ⟨rfl,rfl⟩
  have i2 := appInfer (Γ := R) (x := minorR) i1 rfl (by decide) ⟨rfl,rfl⟩
  have right := appInfer (Γ := R) (x := valR) i2 rfl (by decide) ⟨rfl,rfl⟩
  have im : Core.Infer R.1 R.2 minorR minorRTy := baseFull (.infer_fvar _ _ ⟨rfl,rfl⟩)
  exact ⟨right,appInfer (Γ := R) (x := hR) im rfl (by decide) ⟨rfl,rfl⟩⟩

theorem formerOpen : Opens ann G false 0 formerType [a,b] [pr,pr] pr := by
  refine .pi (A := pr) (X := pr) (B := .pi pr pr) (.inl rfl) (fun _ => NatAddWitness.PProdBlock.sortKept ann _)
    (.inl rfl) (.inl rfl) ⟨by decide,by decide⟩ ⟨trivial,rfl,by decide,trivial⟩ rfl
    (plugCorrect [a] rfl _ 0 (by decide)) ?_
  exact .pi (A := pr) (X := pr) (B := pr) (.inl rfl) (fun _ => NatAddWitness.PProdBlock.sortKept ann _)
    (.inl rfl) (.inl rfl) ⟨by decide,by decide⟩ ⟨trivial,rfl,by decide,trivial⟩ rfl
    (.inst_skip _ _ _ rfl (by decide)) (.nil _ rfl)

theorem inlOpen : Opens ann G true 2 inlType [a,b,hL] [pr,pr,a] atAB := by
  refine .pi (A := pr) (X := pr) (B := .pi pr (.pi (.bvar 1) (.app (.app F (.bvar 2)) (.bvar 1))))
    (.inl rfl) (fun _ => NatAddWitness.PProdBlock.sortKept ann _) (.inl rfl) (.inl rfl) ⟨by decide,by decide⟩
    ⟨trivial,rfl,by decide,trivial⟩ rfl (plugCorrect [a] rfl _ 0 (by decide)) ?_
  refine .pi (A := pr) (X := pr) (B := .pi a (.app (.app F a) (.bvar 1)))
    (.inl rfl) (fun _ => NatAddWitness.PProdBlock.sortKept ann _) (.inl rfl) (.inl rfl) ⟨by decide,by decide⟩
    ⟨trivial,rfl,by decide,trivial⟩ rfl (plugCorrect [b] rfl _ 0 (by decide)) ?_
  exact .pi (A := a) (X := a) (B := atAB) (.inl rfl) (fun _ => NatAddWitness.PProdBlock.localKept ann _ _)
    (.inl rfl) (.inl rfl) ⟨by decide,by decide⟩ (by simp [Core.TermScoped,a,pr,Expr.lbr,Expr.fvb]) rfl
    (.inst_skip _ _ _ rfl (by decide)) (.nil _ rfl)

theorem inrOpen : Opens ann G true 2 inrType [a,b,hR] [pr,pr,b] atAB := by
  refine .pi (A := pr) (X := pr) (B := .pi pr (.pi (.bvar 0) (.app (.app F (.bvar 2)) (.bvar 1))))
    (.inl rfl) (fun _ => NatAddWitness.PProdBlock.sortKept ann _) (.inl rfl) (.inl rfl) ⟨by decide,by decide⟩
    ⟨trivial,rfl,by decide,trivial⟩ rfl (plugCorrect [a] rfl _ 0 (by decide)) ?_
  refine .pi (A := pr) (X := pr) (B := .pi (.bvar 0) (.app (.app F a) (.bvar 1)))
    (.inl rfl) (fun _ => NatAddWitness.PProdBlock.sortKept ann _) (.inl rfl) (.inl rfl) ⟨by decide,by decide⟩
    ⟨trivial,rfl,by decide,trivial⟩ rfl (plugCorrect [b] rfl _ 0 (by decide)) ?_
  exact .pi (A := b) (X := b) (B := atAB) (.inl rfl) (fun _ => NatAddWitness.PProdBlock.localKept ann _ _)
    (.inl rfl) (.inl rfl) ⟨by decide,by decide⟩ (by simp [Core.TermScoped,b,pr,Expr.lbr,Expr.fvb]) rfl
    (.inst_skip _ _ _ rfl (by decide)) (.nil _ rfl)

theorem ordered : LocalsAfter (pre ++ [major]) 0 :=
  .locals_after_snoc pre _ _ _ (by decide) (by decide)
    (.locals_after_snoc [a,b,motive,minorL] _ _ _ (by decide) (by decide)
      (.locals_after_snoc [a,b,motive] _ _ _ (by decide) (by decide)
        (.locals_after_snoc [a,b] _ _ _ (by decide) (by decide)
          (.locals_after_snoc [a] _ _ _ (by decide) (by decide)
            (.locals_after_snoc [] _ _ _ (by decide) (by decide) (.locals_after_nil _))))))

theorem fieldOrderL : LocalsAfter [hL] (arrayFvb pre) :=
  .locals_after_snoc [] _ _ _ (by decide) (by decide) (.locals_after_nil _)
theorem fieldOrderR : LocalsAfter [hR] (arrayFvb pre) :=
  .locals_after_snoc [] _ _ _ (by decide) (by decide) (.locals_after_nil _)

local macro "closeFields" : tactic => `(tactic|
  simp [closable,agrees,close,Example.bind,apps,valL,valR,pre,minorL,minorR,minorLTy,minorRTy,motive,motiveTy,major,
    hL,hR,a,b,atAB,F,Lc,Rc,pr,Expr.fvb,Expr.lbr])

theorem minorLClosed : ClosePi Abs (.app motive valL) [hL] minorLTy := closePis [hL] _ (by closeFields)
theorem minorRClosed : ClosePi Abs (.app motive valR) [hR] minorRTy := closePis [hR] _ (by closeFields)
theorem recClosed : ClosePi Abs (.app motive major) (pre ++ [major]) recType :=
  closePis [major,minorR,minorL,motive,b,a] _ (by closeFields)
theorem ruleLClosed : CloseLam Abs (apps minorL [hL]) (pre ++ [hL]) rhsL :=
  closeLams [hL,minorR,minorL,motive,b,a] _ (by closeFields)
theorem ruleRClosed : CloseLam Abs (apps minorR [hR]) (pre ++ [hR]) rhsR :=
  closeLams [hR,minorR,minorL,motive,b,a] _ (by closeFields)

theorem inlAdmission {B : Context} :
    PlainConstructor ann (withTypes B block roles block.formers) (withTypes B block roles block.entries)
      block member ctorL [a,b] pre motive minorL .zero true := by
  let R := withTypes B block roles block.formers
  have decl : R.1.constType 337 0 formerType 0 := publishedType roles B _ fe (.head _)
  refine ⟨formedInl decl,?_⟩
  refine ⟨inlType,[hL],[pr,pr],[a],3,minorLTy,[.zero],.linst_skip _ _ rfl rfl,inlOpen ann,rfl,rfl,
    fieldOrderL,?_,rfl,?_,rfl,rfl,minorLClosed,ruleLClosed,
    rhsL,.app (.bvar 2) (.bvar 0),apps minorL [hL],.app motive valL,.app motive valL,
    rhsLLevels,?_,?_,(equationL roles B).1,(equationL roles B).2,.inl rfl⟩
  · intro t h
    change t ∈ [pr,pr,a] at h
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
    rcases h with rfl | rfl | rfl <;> exact .occurs_leaf _ _ rfl
  · intro i t l ht hl
    match i, ht, hl with
    | 0, ht, hl =>
      obtain rfl := Option.some.inj ht
      obtain rfl := Option.some.inj hl
      exact ⟨⟨_,checkA,.inl rfl⟩,.inl .lz_zero⟩
  · repeat' first | apply LamTail.lam_tail_step | exact .lam_tail_nil _
  · exact plugCorrect _ rfl (.app (.bvar 2) (.bvar 0)) 0 (by decide)

theorem inrAdmission {B : Context} :
    PlainConstructor ann (withTypes B block roles block.formers) (withTypes B block roles block.entries)
      block member ctorR [a,b] pre motive minorR .zero true := by
  let R := withTypes B block roles block.formers
  have decl : R.1.constType 337 0 formerType 0 := publishedType roles B _ fe (.head _)
  refine ⟨formedInr decl,?_⟩
  refine ⟨inrType,[hR],[pr,pr],[b],4,minorRTy,[.zero],.linst_skip _ _ rfl rfl,inrOpen ann,rfl,rfl,
    fieldOrderR,?_,rfl,?_,rfl,rfl,minorRClosed,ruleRClosed,
    rhsR,.app (.bvar 1) (.bvar 0),apps minorR [hR],.app motive valR,.app motive valR,
    rhsRLevels,?_,?_,(equationR roles B).1,(equationR roles B).2,.inl rfl⟩
  · intro t h
    change t ∈ [pr,pr,b] at h
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
    rcases h with rfl | rfl | rfl <;> exact .occurs_leaf _ _ rfl
  · intro i t l ht hl
    match i, ht, hl with
    | 0, ht, hl =>
      obtain rfl := Option.some.inj ht
      obtain rfl := Option.some.inj hl
      exact ⟨⟨_,checkB,.inl rfl⟩,.inl .lz_zero⟩
  · repeat' first | apply LamTail.lam_tail_step | exact .lam_tail_nil _
  · exact plugCorrect _ rfl (.app (.bvar 1) (.bvar 0)) 0 (by decide)

theorem plainMember {G : Context} : PlainMember roles ann (withColumns G block roles) block member := by
  refine ⟨rfl,rfl,rfl,⟨_,formedFormer⟩,
    .occurs_pi _ _ _ false false (.occurs_leaf _ _ rfl) (.occurs_pi _ _ _ false false (.occurs_leaf _ _ rfl) (.occurs_leaf _ _ rfl)),?_⟩
  refine ⟨.zero,.zero,[a,b],[pr,pr],[minorL,minorR],2,5,formerType,pr,[true,true],rfl,
    ordered,.linst_skip _ _ rfl rfl,formerOpen ann,.inl rfl,.inl rfl,rfl,rfl,rfl,rfl,?_,
    recClosed,recFormed roles _⟩
  intro i c z flag hc hz hf
  cases i with
  | zero =>
    obtain rfl := Option.some.inj hc
    obtain rfl := Option.some.inj hz
    obtain rfl := Option.some.inj hf
    exact inlAdmission roles ann
  | succ i =>
    cases i with
    | zero =>
      obtain rfl := Option.some.inj hc
      obtain rfl := Option.some.inj hz
      obtain rfl := Option.some.inj hf
      exact inrAdmission roles ann
    | succ i => cases hc

theorem familyStep {G : Context} : FamilyStep roles ann G block (published roles G block) :=
  FamilyStep.plain member (plainMember roles ann) (by decide) (by decide) rfl
    (by
      intro e he
      change e ∈ [fe,ceL,ceR,re] at he
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
      rcases he with rfl | rfl | rfl | rfl <;> exact ⟨rfl,rfl,by decide⟩)
    (by
      intro c hc
      change c ∈ [ctorL,ctorR] at hc
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hc
      rcases hc with rfl | rfl <;> exact ⟨rfl,rfl,by decide⟩)

/-- `Or` reads nothing from the history. -/
theorem blockIdentity (h : Reserved.History) : Reserved.blockMatches h block = true := by
  have : ∀ h' : Reserved.History, Reserved.blockMatches h' block = Reserved.blockMatches (fun _ => none) block := by
    intro h'; rfl
  rw [this]; decide

theorem unprotected : ∀ e ∈ block.entries, e.constant.name ∉ Reserved.protectedNames := by
  intro e he
  change e ∈ [fe,ceL,ceR,re] at he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl | rfl | rfl <;> decide

end VLean.TermAdmission.NatWitnessOr
