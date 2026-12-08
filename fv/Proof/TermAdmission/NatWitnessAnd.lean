/- The exported `And` family at slots 334 (former), 335 (`And.intro`) and 336 (`And.rec`): a one-constructor
structure in `Prop` over two `Prop` parameters with two proof fields. It eliminates into every sort. It reads
no slot of the history. -/
import Proof.TermAdmission.NatWitnessUInt32

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace VLean.TermAdmission.NatWitnessAnd
open Core Core.Admission Core.Families Core.Families.Example CoreSoundness
open Core.Recursive (baseFull)
open NatAddWitness.PProdBlock (piAt publishedType)
open NatLeFamily (constAt fvarChecked)
open CoreSoundness.IotaWitness (spine)

def name : ConLeche.Name := .str .anonymous "And"
private abbrev one : Level := .succ .zero
private abbrev u : Level := .param 0
private abbrev pr : Expr := .sort .zero
def F : Expr := .const 334 []
def C : Expr := .const 335 []

def a : Expr := .fvar 0 pr
def b : Expr := .fvar 1 pr
def atAB : Expr := .app (.app F a) b
def formerType : Expr := .pi pr (.pi pr pr)
def ctorType : Expr :=
  .pi pr (.pi pr (.pi (.bvar 1) (.pi (.bvar 1) (.app (.app F (.bvar 3)) (.bvar 2)))))

def x : Expr := .fvar 4 a
def y : Expr := .fvar 5 b
def val : Expr := apps C [a,b,x,y]
def motiveTy : Expr := .pi atAB (.sort u)
def motive : Expr := .fvar 2 motiveTy
def minorTy : Expr := close true [y,x] (.app motive val)
def minor : Expr := .fvar 3 minorTy
def major : Expr := .fvar 4 atAB
def pre : List Expr := [a,b,motive,minor]

def recType : Expr := close true [major,minor,motive,b,a] (.app motive major)
def rhs : Expr := close false [y,x,minor,motive,b,a] (apps minor [x,y])
def ctor : Constructor := ⟨⟨335,name.str "intro",ctorType⟩,2,rhs⟩
def member : Member := ⟨⟨334,name,formerType⟩,0,[ctor],⟨336,name.str "rec",recType⟩,false⟩
def block : Block := ⟨0,2,[member],false,true⟩

def fe : Entry := ⟨member.former,.former 0,0⟩
def ce : Entry := ⟨ctor.toConstant,.ctor 0 0,0⟩
def re : Entry := ⟨member.recursor,.recursor 0,1⟩

variable {G : Context}

theorem checkPr {H : Context} : Core.Check H.1 H.2 pr (.sort one) := baseFull (.check_sort _ ⟨rfl,rfl⟩)
theorem checkA {H : Context} : Core.Check H.1 H.2 a pr := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
theorem checkB {H : Context} : Core.Check H.1 H.2 b pr := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)

theorem formedFormer {H : Context} : HasSort H formerType one :=
  ⟨_,piAt (Γ := H) (d := 1) (A := pr) (B := pr) (k := one) checkPr checkPr (.limax_same _)
    (by decide) (by decide) rfl rfl |> fun inner =>
      piAt (Γ := H) (d := 0) (A := pr) (k := one) checkPr inner (.limax_same _) (by decide) (by decide) rfl rfl,.inl rfl⟩

theorem typeF {H : Context} (t : H.1.constType 334 0 formerType 0) :
    Core.Check H.1 H.2 F formerType := constAt t rfl rfl rfl

theorem typeAtAB {H : Context} (t : H.1.constType 334 0 formerType 0) : Core.Check H.1 H.2 atAB pr := by
  have f1 := appCheck (Γ := H) (A := pr) (B := .pi pr pr) (typeF t) checkA rfl (by decide) ⟨rfl,rfl⟩
  exact appCheck (Γ := H) (A := pr) (B := pr) f1 checkB rfl (by decide) ⟨rfl,rfl⟩

theorem formedCtor {H : Context} (t : H.1.constType 334 0 formerType 0) : ∃ k, HasSort H ctorType k := by
  have py := piAt (Γ := H) (d := 5) (A := b) (B := atAB) (k := .zero) checkB (typeAtAB t) (.limax_zero_l _)
    (by decide) (by decide) rfl rfl
  have px := piAt (Γ := H) (d := 4) (A := a) (k := .zero) checkA py (.limax_zero_l _) (by decide) (by decide) rfl rfl
  have pb := piAt (Γ := H) (d := 1) (A := pr) (k := .zero) checkPr px (.limax_one_l _ rfl) (by decide) (by decide) rfl rfl
  exact ⟨_,_,piAt (Γ := H) (d := 0) (A := pr) (k := .zero) checkPr pb (.limax_one_l _ rfl) (by decide) (by decide) rfl rfl,
    .inl rfl⟩

theorem typedValue {H : Context} (ct : H.1.constType 335 0 ctorType 0) : Core.Check H.1 H.2 val atAB := by
  have c1 := appCheck (Γ := H) (A := pr) (constAt ct rfl rfl rfl) checkA rfl (by decide) ⟨rfl,rfl⟩
  have c2 := appCheck (Γ := H) (A := pr) c1 checkB rfl (by decide) ⟨rfl,rfl⟩
  have c3 := appCheck (Γ := H) (A := a) c2 (fvarChecked 4 a rfl) rfl (by decide) ⟨rfl,rfl⟩
  exact appCheck (Γ := H) (A := b) c3 (fvarChecked 5 b rfl) rfl (by decide) ⟨rfl,rfl⟩

variable (roles : Roles) (ann : Nat → Option Nat)

theorem recFormed (G : Context) :
    let R := withTypes G block roles block.entries
    ∃ k, Core.Check R.1 R.2 recType (.sort k) := by
  let R := withTypes G block roles block.entries
  have ff : R.1.constType 334 0 formerType 0 := publishedType roles G _ fe (.head _)
  have fc : R.1.constType 335 0 ctorType 0 := publishedType roles G _ ce (.tail _ (.head _))
  have fN : Core.Check R.1 R.2 atAB pr := typeAtAB ff
  have mo : Core.Check R.1 R.2 motive motiveTy := fvarChecked 2 motiveTy rfl
  have tyM := piCheck (Γ := R) (A := atAB) (B := .sort u) fN (baseFull (.check_sort _ ⟨rfl,rfl⟩))
    (w := .succ u) (.limax_zero_l _) rfl
  have moVal := appCheck (Γ := R) (B := .sort u) mo (typedValue fc) rfl (by decide) ⟨rfl,rfl⟩
  have moMaj := appCheck (Γ := R) (B := .sort u) mo (fvarChecked 4 atAB rfl) rfl (by decide) ⟨rfl,rfl⟩
  have l := piAt (Γ := R) (d := 5) (A := b) checkB moVal (.limax_zero_l _) (by decide) (by decide) rfl rfl
  have m := piAt (Γ := R) (d := 4) (A := a) checkA l (.limax_zero_l _) (by decide) (by decide) rfl rfl
  have tail := piAt (Γ := R) (d := 4) fN moMaj (.limax_zero_l _) (by decide) (by decide) rfl rfl
  have mi := piAt (Γ := R) (d := 3) m tail (.limax_same _) (by decide) (by decide) rfl rfl
  have mt := piAt (Γ := R) (d := 2) tyM mi (k := .imax (.succ u) u) (by familyImaxFact) (by decide) (by decide) rfl rfl
  have bb := piAt (Γ := R) (d := 1) (A := pr) checkPr mt (.limax_one_l _ rfl) (by decide) (by decide) rfl rfl
  exact ⟨_,piAt (Γ := R) (d := 0) (A := pr) checkPr bb (.limax_one_l _ rfl) (by decide) (by decide) rfl rfl⟩

local macro "familyLevels" : tactic => `(tactic|
  repeat' first
  | exact .linsts_skip _ _ rfl rfl
  | exact .lget_last [] _ _ rfl
  | apply LInstS.linsts_pi <;> try rfl
  | apply LInstS.linsts_lam <;> try rfl
  | apply LInstS.linsts_sort <;> try rfl
  | apply LInstLS.linstls_param)

theorem recLevels : LInstS recType [u] recType := by familyLevels
theorem bodyLevels : LInstS rhs [u] rhs := by familyLevels

theorem equation (G : Context) :
    let R := withTypes G block roles block.entries
    Core.Infer R.1 R.2 (.app (apps (.const 336 [u]) pre) val) (.app motive val) ∧
    Core.Infer R.1 R.2 (apps minor [x,y]) (.app motive val) := by
  let R := withTypes G block roles block.entries
  have r : Core.Infer R.1 R.2 (.const 336 [u]) recType :=
    baseFull (.infer_const _ _ 0 _ _ _ rfl (publishedType roles G _ re (.tail _ (.tail _ (.head _))))
      recLevels ⟨rfl,rfl⟩)
  have p1 := appInfer (Γ := R) (x := a) r rfl (by decide) ⟨rfl,rfl⟩
  have p2 := appInfer (Γ := R) (x := b) p1 rfl (by decide) ⟨rfl,rfl⟩
  have m := appInfer (Γ := R) (x := motive) p2 rfl (by decide) ⟨rfl,rfl⟩
  have i := appInfer (Γ := R) (x := minor) m rfl (by decide) ⟨rfl,rfl⟩
  have left := appInfer (Γ := R) (x := val) i rfl (by decide) ⟨rfl,rfl⟩
  have im : Core.Infer R.1 R.2 minor minorTy := baseFull (.infer_fvar _ _ ⟨rfl,rfl⟩)
  have a₁ := appInfer (Γ := R) (x := x) im rfl (by decide) ⟨rfl,rfl⟩
  exact ⟨left,appInfer (Γ := R) (x := y) a₁ rfl (by decide) ⟨rfl,rfl⟩⟩

theorem formerOpen : Opens ann G false 0 formerType [a,b] [pr,pr] pr := by
  refine .pi (A := pr) (X := pr) (B := .pi pr pr) (.inl rfl) (fun _ => NatAddWitness.PProdBlock.sortKept ann _)
    (.inl rfl) (.inl rfl) ⟨by decide,by decide⟩ ⟨trivial,rfl,by decide,trivial⟩ rfl
    (plugCorrect [a] rfl _ 0 (by decide)) ?_
  exact .pi (A := pr) (X := pr) (B := pr) (.inl rfl) (fun _ => NatAddWitness.PProdBlock.sortKept ann _)
    (.inl rfl) (.inl rfl) ⟨by decide,by decide⟩ ⟨trivial,rfl,by decide,trivial⟩ rfl
    (.inst_skip _ _ _ rfl (by decide)) (.nil _ rfl)

theorem ctorOpen : Opens ann G true 2 ctorType [a,b,x,y] [pr,pr,a,b] atAB := by
  refine .pi (A := pr) (X := pr) (B := .pi pr (.pi (.bvar 1) (.pi (.bvar 1) (.app (.app F (.bvar 3)) (.bvar 2)))))
    (.inl rfl) (fun _ => NatAddWitness.PProdBlock.sortKept ann _) (.inl rfl) (.inl rfl) ⟨by decide,by decide⟩
    ⟨trivial,rfl,by decide,trivial⟩ rfl (plugCorrect [a] rfl _ 0 (by decide)) ?_
  refine .pi (A := pr) (X := pr) (B := .pi a (.pi (.bvar 1) (.app (.app F a) (.bvar 2))))
    (.inl rfl) (fun _ => NatAddWitness.PProdBlock.sortKept ann _) (.inl rfl) (.inl rfl) ⟨by decide,by decide⟩
    ⟨trivial,rfl,by decide,trivial⟩ rfl (plugCorrect [b] rfl _ 0 (by decide)) ?_
  refine .pi (A := a) (X := a) (B := .pi b atAB) (.inl rfl) (fun _ => NatAddWitness.PProdBlock.localKept ann _ _)
    (.inl rfl) (.inl rfl) ⟨by decide,by decide⟩ (by simp [Core.TermScoped,a,pr,Expr.lbr,Expr.fvb]) rfl
    (plugCorrect [x] rfl _ 0 (by decide)) ?_
  exact .pi (A := b) (X := b) (B := atAB) (.inl rfl) (fun _ => NatAddWitness.PProdBlock.localKept ann _ _)
    (.inl rfl) (.inl rfl) ⟨by decide,by decide⟩ (by simp [Core.TermScoped,b,pr,Expr.lbr,Expr.fvb]) rfl
    (.inst_skip _ _ _ rfl (by decide)) (.nil _ rfl)

theorem ordered : LocalsAfter (pre ++ [major]) 0 :=
  .locals_after_snoc pre _ _ _ (by decide) (by decide)
    (.locals_after_snoc [a,b,motive] _ _ _ (by decide) (by decide)
      (.locals_after_snoc [a,b] _ _ _ (by decide) (by decide)
        (.locals_after_snoc [a] _ _ _ (by decide) (by decide)
          (.locals_after_snoc [] _ _ _ (by decide) (by decide) (.locals_after_nil _)))))

theorem fieldOrder : LocalsAfter [x,y] (arrayFvb pre) :=
  .locals_after_snoc [x] _ _ _ (by decide) (by decide)
    (.locals_after_snoc [] _ _ _ (by decide) (by decide) (.locals_after_nil _))

local macro "closeFields" : tactic => `(tactic|
  simp [closable,agrees,close,Example.bind,apps,val,pre,minor,minorTy,motive,motiveTy,major,x,y,a,b,atAB,F,C,pr,
    Expr.fvb,Expr.lbr])

theorem minorClosed : ClosePi Abs (.app motive val) [x,y] minorTy := closePis [y,x] _ (by closeFields)
theorem recClosed : ClosePi Abs (.app motive major) (pre ++ [major]) recType :=
  closePis [major,minor,motive,b,a] _ (by closeFields)
theorem ruleClosed : CloseLam Abs (apps minor [x,y]) (pre ++ [x,y]) rhs :=
  closeLams [y,x,minor,motive,b,a] _ (by closeFields)

theorem constructorAdmission {B : Context} :
    PlainConstructor ann (withTypes B block roles block.formers) (withTypes B block roles block.entries)
      block member ctor [a,b] pre motive minor .zero true := by
  let R := withTypes B block roles block.formers
  have decl : R.1.constType 334 0 formerType 0 := publishedType roles B _ fe (.head _)
  refine ⟨formedCtor decl,?_⟩
  refine ⟨ctorType,[x,y],[pr,pr],[a,b],3,minorTy,[.zero,.zero],.linst_skip _ _ rfl rfl,ctorOpen ann,rfl,rfl,
    fieldOrder,?_,rfl,?_,rfl,rfl,minorClosed,ruleClosed,
    rhs,.app (.app (.bvar 2) (.bvar 1)) (.bvar 0),apps minor [x,y],.app motive val,.app motive val,
    bodyLevels,?_,?_,(equation roles B).1,(equation roles B).2,.inl rfl⟩
  · intro t h
    change t ∈ [pr,pr,a,b] at h
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> exact .occurs_leaf _ _ rfl
  · intro i t l ht hl
    match i, ht, hl with
    | 0, ht, hl =>
      obtain rfl := Option.some.inj ht
      obtain rfl := Option.some.inj hl
      exact ⟨⟨_,checkA,.inl rfl⟩,.inl .lz_zero⟩
    | 1, ht, hl =>
      obtain rfl := Option.some.inj ht
      obtain rfl := Option.some.inj hl
      exact ⟨⟨_,checkB,.inl rfl⟩,.inl .lz_zero⟩
  · repeat' first | apply LamTail.lam_tail_step | exact .lam_tail_nil _
  · exact plugCorrect _ rfl (.app (.app (.bvar 2) (.bvar 1)) (.bvar 0)) 0 (by decide)

theorem plainMember {G : Context} : PlainMember roles ann (withColumns G block roles) block member := by
  refine ⟨rfl,rfl,rfl,⟨_,formedFormer⟩,
    .occurs_pi _ _ _ false false (.occurs_leaf _ _ rfl) (.occurs_pi _ _ _ false false (.occurs_leaf _ _ rfl) (.occurs_leaf _ _ rfl)),?_⟩
  refine ⟨.zero,.zero,[a,b],[pr,pr],[minor],2,4,formerType,pr,[true],rfl,
    ordered,.linst_skip _ _ rfl rfl,formerOpen ann,.inl rfl,.inl rfl,rfl,rfl,rfl,rfl,?_,
    recClosed,recFormed roles _⟩
  intro i c z flag hc hz hf
  cases i with
  | zero =>
    obtain rfl := Option.some.inj hc
    obtain rfl := Option.some.inj hz
    obtain rfl := Option.some.inj hf
    exact constructorAdmission roles ann
  | succ i => cases hc

theorem familyStep {G : Context} : FamilyStep roles ann G block (published roles G block) :=
  FamilyStep.plain member (plainMember roles ann) (by decide) (by decide) rfl
    (by
      intro e he
      change e ∈ [fe,ce,re] at he
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
      rcases he with rfl | rfl | rfl <;> exact ⟨rfl,rfl,by decide⟩)
    (by
      intro c hc
      change c ∈ [ctor] at hc
      obtain rfl := List.mem_singleton.mp hc
      exact ⟨rfl,rfl,by decide⟩)

/-- `And` reads nothing from the history. -/
theorem blockIdentity (h : Reserved.History) : Reserved.blockMatches h block = true := by
  have : ∀ h' : Reserved.History, Reserved.blockMatches h' block = Reserved.blockMatches (fun _ => none) block := by
    intro h'; rfl
  rw [this]; decide

theorem unprotected : ∀ e ∈ block.entries, e.constant.name ∉ Reserved.protectedNames := by
  intro e he
  change e ∈ [fe,ce,re] at he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl | rfl <;> decide

end VLean.TermAdmission.NatWitnessAnd
