import Proof.TermAdmission.PointStepLift
import Proof.TermAdmission.QuotientSoundWitness
import Proof.TermAdmission.PublicSoundnessBridge
import Proof.Families.Equality
import Proof.Families.NestedLiteralRules

set_option autoImplicit false
namespace VLean.TermAdmission.PropextWitness
open Core Core.Admission Core.Families CoreSoundness
open Core.Families.Example (plug plugCorrect appCheck piCheck atIndex bind close closable closePis closeLams agrees)
open Core.Recursive (baseFull)

def prop : Expr := .sort .zero
def u : Level := .param 0
def A : Expr := .fvar 0 prop
def B : Expr := .fvar 1 prop
def iffAt (x y : Expr) : Expr := apps (.const 8 []) [x,y]
def motiveType : Expr := .pi (iffAt A B) (.sort u)
def motive : Expr := .fvar 2 motiveType
def mpType : Expr := .pi A B
def mprType : Expr := .pi B A
def mp : Expr := .fvar 4 mpType
def mpr : Expr := .fvar 5 mprType
def intro : Expr := apps (.const 9 []) [A,B,mp,mpr]
def minorType : Expr := close true [mpr,mp] (.app motive intro)
def minor : Expr := .fvar 3 minorType
def major : Expr := .fvar 4 (iffAt A B)
def pre : List Expr := [A,B,motive,minor]
def formerType : Expr := .pi prop (.pi prop prop)
def constructorType : Expr :=
  .pi prop (.pi prop (.pi (.pi (.bvar 1) (.bvar 1)) (.pi (.pi (.bvar 1) (.bvar 3))
    (apps (.const 8 []) [.bvar 3,.bvar 2]))))
def recursorType : Expr := close true [major,minor,motive,B,A] (.app motive major)
def rhs : Expr := close false [mpr,mp,minor,motive,B,A] (apps minor [mp,mpr])

def constructor : Constructor := ⟨⟨9,.str ConLeche.iffName "intro",constructorType⟩,2,rhs⟩
def member : Member :=
  ⟨⟨8,ConLeche.iffName,formerType⟩,0,[constructor],⟨10,.str ConLeche.iffName "rec",recursorType⟩,false⟩
def block : Block := ⟨0,2,[member],false,true⟩

def names : Names :=
  ⟨fun i => if i = 8 then ConLeche.iffName else if i = 9 then ConLeche.iffIntroName
    else if i = 10 then ConLeche.iffRecName else .num .anonymous i,
   fun i => if i = 0 then ConLeche.uN else .num .anonymous i⟩

theorem canonicalTypes :
    term (declarationNames names []) id formerType = ConLeche.iffA.toConstantVal.type ∧
    term (declarationNames names []) id constructorType = ConLeche.iffIntroA.toConstantVal.type ∧
    term (declarationNames names [ConLeche.uN]) id recursorType = ConLeche.iffRecA.toConstantVal.type := by
  exact ⟨rfl,rfl,rfl⟩


variable {Γ : Context}

private def one : Level := .succ .zero

private theorem sortChecked (l : Level) : Core.Check Γ.1 Γ.2 (.sort l) (.sort (.succ l)) :=
  baseFull (.check_sort _ ⟨rfl,rfl⟩)
private theorem aChecked : Core.Check Γ.1 Γ.2 A prop := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
private theorem bChecked : Core.Check Γ.1 Γ.2 B prop := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)

private theorem monoConst {i : Nat} {t : Expr} (hit : Γ.1.constType i 0 t 0)
    (fv : t.fvb = 0) (lv : exprLpb t = 0) (cl : t.lbr = 0) :
    Core.Check Γ.1 Γ.2 (.const i []) t :=
  baseFull (.check_const _ _ 0 _ _ _ rfl hit (.linsts_skip _ _ fv lv) ⟨rfl,cl⟩)

private theorem formerFormed : HasSort Γ formerType one := by
  have inner : Core.Check Γ.1 Γ.2 (.pi prop prop) (.sort one) :=
    piCheck (Γ := Γ) (A := prop) (B := prop) (sortChecked .zero) (sortChecked .zero) (.limax_same _) rfl
  exact ⟨_,piCheck (Γ := Γ) (A := prop) (B := .pi prop prop) (sortChecked .zero) inner (.limax_same _) rfl,.inl rfl⟩

private theorem mpChecked : Core.Check Γ.1 Γ.2 (.pi A B) prop :=
  piCheck (Γ := Γ) (A := A) (B := B) aChecked bChecked (.limax_zero_r _) rfl

private theorem former (g : Core.Check Γ.1 Γ.2 (.const 8 []) formerType) {x y : Expr}
    (cx : Core.Check Γ.1 Γ.2 x prop) (cy : Core.Check Γ.1 Γ.2 y prop) (sx : x.lbr = 0) (sy : y.lbr = 0) :
    Core.Check Γ.1 Γ.2 (iffAt x y) prop := by
  have h := appCheck (Γ := Γ) (A := prop) (B := .pi prop prop) g cx sx (by decide) ⟨by simp [Expr.lbr,sx],rfl⟩
  exact appCheck (Γ := Γ) (A := prop) (B := prop) h cy sy (by decide)
    ⟨by change max (max 0 x.lbr) y.lbr = 0; simp [sx,sy],rfl⟩


def bodyOf : Expr → Expr
  | .pi _ b => b
  | e => e

def open1 : Expr := plug [A] 0 (bodyOf constructorType)
def open2 : Expr := plug [B] 0 (bodyOf open1)
def open3 : Expr := plug [.fvar 2 mpType] 0 (bodyOf open2)
def open4 : Expr := plug [.fvar 3 mprType] 0 (bodyOf open3)

private theorem mprChecked : Core.Check Γ.1 Γ.2 (.pi B A) prop :=
  piCheck (Γ := Γ) (A := B) (B := A) bChecked aChecked (.limax_zero_r _) rfl

private theorem constructorFormed (g : Core.Check Γ.1 Γ.2 (.const 8 []) formerType) :
    HasSort Γ constructorType .zero := by
  have c4 : Core.Check Γ.1 Γ.2 open4 prop := former g aChecked bChecked rfl rfl
  have c3 : Core.Check Γ.1 Γ.2 open3 prop :=
    piCheck (Γ := Γ) (A := .pi B A) (B := bodyOf open3) (u := .zero) (v := .zero) mprChecked c4
      (.limax_zero_r _) (by decide)
  have c2 : Core.Check Γ.1 Γ.2 open2 prop :=
    piCheck (Γ := Γ) (A := .pi A B) (B := bodyOf open2) (u := .zero) (v := .zero) mpChecked c3
      (.limax_zero_r _) (by decide)
  have c1 : Core.Check Γ.1 Γ.2 open1 prop :=
    piCheck (Γ := Γ) (A := prop) (B := bodyOf open1) (u := one) (v := .zero) (sortChecked .zero) c2
      (.limax_zero_r _) (by decide)
  exact ⟨_,piCheck (Γ := Γ) (A := prop) (B := bodyOf constructorType) (u := one) (v := .zero)
    (sortChecked .zero) c1 (.limax_zero_r _) (by decide),.inl rfl⟩


private theorem closeOneChecked {d : Nat} {D C : Expr} {i j k : Level}
    (dom : Core.Check Γ.1 Γ.2 D (.sort i)) (cod : Core.Check Γ.1 Γ.2 C (.sort j))
    (imax : LIMaxS i j k) (fresh : (Expr.pi D (bind d 0 C)).fvb ≤ d)
    (bound : (bind d 0 C).lbr ≤ 1) (restore : plug [.fvar d D] 0 (bind d 0 C) = C)
    (cl : (Expr.pi D (bind d 0 C)).lbr = 0) : Core.Check Γ.1 Γ.2 (.pi D (bind d 0 C)) (.sort k) := by
  have opened := plugCorrect [.fvar d D] rfl (bind d 0 C) 0 bound
  rw [restore] at opened
  exact baseFull (.check_pi _ _ _ _ _ _ _ _ _ fresh opened dom (.inl rfl) cod (.inl rfl) imax ⟨cl,rfl⟩)

private theorem introChecked
    (build : Core.Check Γ.1 Γ.2 (.const 9 []) constructorType) :
    Core.Check Γ.1 Γ.2 intro (iffAt A B) := by
  have p1 := appCheck (Γ := Γ) (B := bodyOf constructorType) build aChecked rfl (by decide) ⟨rfl,rfl⟩
  have p2 := appCheck (Γ := Γ) (A := prop) (B := bodyOf open1) p1 bChecked rfl (by decide) ⟨rfl,rfl⟩
  have p3 := appCheck (Γ := Γ) (A := mpType) (B := bodyOf open2) (x := mp) p2
    (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) rfl (by decide) ⟨rfl,rfl⟩
  exact appCheck (Γ := Γ) (A := mprType) (B := bodyOf open3) (x := mpr) p3
    (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) rfl (by decide) ⟨rfl,rfl⟩

private theorem motiveAt {t : Expr} (check : Core.Check Γ.1 Γ.2 t (iffAt A B)) (cl : t.lbr = 0) :
    Core.Check Γ.1 Γ.2 (.app motive t) (.sort u) :=
  appCheck (Γ := Γ) (A := iffAt A B) (B := .sort u) (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) check
    cl (by decide) ⟨by simp [Expr.lbr,motive,cl],rfl⟩

private theorem recursorFormed (g : Core.Check Γ.1 Γ.2 (.const 8 []) formerType)
    (build : Core.Check Γ.1 Γ.2 (.const 9 []) constructorType) :
    ∃ l, Core.Check Γ.1 Γ.2 recursorType (.sort l) := by
  have applied : Core.Check Γ.1 Γ.2 (iffAt A B) prop := former g aChecked bChecked rfl rfl
  have mv := motiveAt (introChecked build) rfl
  have field₂ := closeOneChecked (Γ := Γ) (d := 5) mprChecked mv (.limax_zero_l _) (by decide) (by decide) rfl rfl
  have minorSort := closeOneChecked (Γ := Γ) (d := 4) mpChecked field₂ (.limax_zero_l _) (by decide) (by decide) rfl rfl
  have majorUse := motiveAt (Γ := Γ) (t := major) (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) rfl
  have majorPi := closeOneChecked (Γ := Γ) (d := 4) applied majorUse (.limax_zero_l _) (by decide) (by decide) rfl rfl
  have minorPi := closeOneChecked (Γ := Γ) (d := 3) minorSort majorPi (.limax_same u) (by decide) (by decide) rfl rfl
  have motiveSort : Core.Check Γ.1 Γ.2 motiveType (.sort (.succ u)) :=
    piCheck (Γ := Γ) (A := iffAt A B) (B := .sort u) applied (sortChecked u) (.limax_zero_l _) rfl
  have motivePi := closeOneChecked (Γ := Γ) (d := 2) motiveSort minorPi (k := .imax (.succ u) u)
    (by familyImaxFact) (by decide) (by decide) rfl rfl
  have second := closeOneChecked (Γ := Γ) (d := 1) (sortChecked .zero) motivePi
    (k := .imax (.succ u) u) (by familyImaxFact) (by decide) (by decide) rfl rfl
  exact ⟨_,closeOneChecked (Γ := Γ) (d := 0) (sortChecked .zero) second
    (k := .imax (.succ u) u) (by familyImaxFact) (by decide) (by decide) rfl rfl⟩


private theorem plainStrips {ann : Nat → Option Nat} {e : Expr} (notApp : ∀ f a, e ≠ .app f a)
    (notConst : ∀ c us, e ≠ .const c us) : Strips ann e e :=
  .keep (.spine_head e (fun f a eq => (notApp f a eq).elim)) (fun c us eq => (notConst c us eq).elim)

local macro "openBinders" : tactic => `(tactic|
  repeat' first
  | exact .nil _ rfl
  | refine .pi (.inl rfl) (fun _ => plainStrips (by intro f a h; cases h) (by intro c us h; cases h))
        (.inl rfl) (.inl rfl) ⟨by decide,by decide⟩
        (by simp [Core.TermScoped,prop,A,B,mpType,mprType,Expr.fvb,Expr.lbr]) rfl
        (plugCorrect _ rfl _ 0 (by decide)) ?_)

private theorem openFormer {ann : Nat → Option Nat} :
    Opens ann Γ false 0 formerType [A,B] [prop,prop] prop := by
  openBinders

private theorem openConstructor {ann : Nat → Option Nat} :
    Opens ann Γ true 2 constructorType [A,B,mp,mpr] [prop,prop,mpType,mprType] (iffAt A B) := by
  openBinders


local macro "closeBinders" : tactic => `(tactic|
  simp [closable,agrees,close,Example.bind,apps,pre,major,minor,minorType,motive,motiveType,intro,iffAt,
    A,B,mp,mpr,mpType,mprType,prop,u,Expr.fvb,Expr.lbr])

private theorem motiveClosed : ClosePi Abs (.pi (iffAt A B) (.sort u)) [] motiveType :=
  closePis [] _ (by closeBinders)

private theorem recursorClosed :
    ClosePi Abs (.app (apps motive []) major) (pre ++ [] ++ [major]) recursorType :=
  closePis [major,minor,motive,B,A] _ (by closeBinders)

private theorem minorClosed : ClosePi Abs (.app (apps motive []) intro) [mp,mpr] minorType :=
  closePis [mpr,mp] _ (by closeBinders)

private theorem rhsClosed : CloseLam Abs (apps minor [mp,mpr]) (pre ++ [mp,mpr]) rhs :=
  closeLams [mpr,mp,minor,motive,B,A] _ (by closeBinders)

private theorem binderOrder : LocalsAfter (pre ++ [] ++ [major]) 0 :=
  .locals_after_snoc (pre ++ []) _ _ _ (by decide) (by decide)
    (.locals_after_snoc [A,B,motive] _ _ _ (by decide) (by decide)
      (.locals_after_snoc [A,B] _ _ _ (by decide) (by decide)
        (.locals_after_snoc [A] _ _ _ (by decide) (by decide)
          (.locals_after_snoc [] _ _ _ (by decide) (by decide) (.locals_after_nil _)))))

private theorem fieldOrder : LocalsAfter [mp,mpr] (arrayFvb pre) :=
  .locals_after_snoc [mp] _ _ _ (by decide) (by decide)
    (.locals_after_snoc [] _ _ _ (by decide) (by decide) (.locals_after_nil _))

private theorem levelsRec : LInstS recursorType [u] recursorType := by
  repeat' first
    | exact .linsts_skip _ _ rfl rfl
    | exact .linsts_sort _ _ _ rfl (.linstls_param 0 _ _ (.lget_last [] _ _ rfl))
    | apply LInstS.linsts_pi <;> try rfl
    | apply LInstS.linsts_app <;> try rfl

private theorem levelsRhs : LInstS rhs [u] rhs := by
  repeat' first
    | exact .linsts_skip _ _ rfl rfl
    | exact .linsts_sort _ _ _ rfl (.linstls_param 0 _ _ (.lget_last [] _ _ rfl))
    | apply LInstS.linsts_pi <;> try rfl
    | apply LInstS.linsts_lam <;> try rfl
    | apply LInstS.linsts_app <;> try rfl


open Core.Families.Example (appInfer) in
private theorem equation (hit : Γ.1.constType 10 1 recursorType 0) :
    Core.Infer Γ.1 Γ.2 (.app (apps (.const 10 [u]) (pre ++ [])) intro) (.app motive intro) ∧
    Core.Infer Γ.1 Γ.2 (apps minor [mp,mpr]) (.app motive intro) := by
  have head : Core.Infer Γ.1 Γ.2 (.const 10 [u]) recursorType :=
    baseFull (.infer_const _ _ 0 _ _ _ rfl hit levelsRec ⟨rfl,rfl⟩)
  have f := appInfer (Γ := Γ) (x := A) head rfl (by decide) ⟨rfl,rfl⟩
  have g := appInfer (Γ := Γ) (x := B) f rfl (by decide) ⟨rfl,rfl⟩
  have h := appInfer (Γ := Γ) (x := motive) g rfl (by decide) ⟨rfl,rfl⟩
  have j := appInfer (Γ := Γ) (x := minor) h rfl (by decide) ⟨rfl,rfl⟩
  have ih : Core.Infer Γ.1 Γ.2 minor minorType := baseFull (.infer_fvar _ _ ⟨rfl,rfl⟩)
  have i1 := appInfer (Γ := Γ) (x := mp) ih rfl (by decide) ⟨rfl,rfl⟩
  exact ⟨appInfer (Γ := Γ) (x := intro) j rfl (by decide) ⟨rfl,rfl⟩,
    appInfer (Γ := Γ) (x := mpr) i1 rfl (by decide) ⟨rfl,rfl⟩⟩


private def formerEntry : Entry := ⟨member.former,.former 0,0⟩
private def constructorEntry : Entry := ⟨constructor.toConstant,.ctor 0 0,0⟩
private def recursorEntry : Entry := ⟨member.recursor,.recursor 0,1⟩

private theorem publishedEntry (Γ : Context) {roles : Roles} {es : List Entry} (e : Entry) (mem : e ∈ es) :
    (withTypes Γ block roles es).1.constType e.constant.index e.universes e.constant.type 0 :=
  Or.inr ⟨e,mem,rfl,rfl,rfl⟩

private theorem constructorAdmission (roles : Roles) (ann : Nat → Option Nat) (Γ : Context) :
    IndexedConstructor ann (withTypes Γ block roles block.formers)
      (withTypes Γ block roles block.entries) block member constructor [A,B] pre motive minor .zero true := by
  have former := monoConst (Γ := withTypes Γ block roles block.formers)
    (publishedEntry Γ formerEntry (.head _)) rfl rfl rfl
  constructor
  · exact ⟨.zero,constructorFormed former⟩
  · refine ⟨_,[mp,mpr],[prop,prop],[mpType,mprType],[],3,minorType,[.zero,.zero],
      ⟨.linst_skip _ _ rfl rfl,openConstructor,rfl,rfl,rfl,fieldOrder,?_,?_⟩,
      ⟨rfl,?_,?_⟩,⟨rfl,minorClosed,rhsClosed⟩,
      ⟨rhs,.app (.app (.bvar 2) (.bvar 1)) (.bvar 0),apps minor [mp,mpr],.app motive intro,.app motive intro,
        levelsRhs,?_,?_,?_,?_,.inl rfl⟩⟩
    · intro p hp
      change p ∈ [prop,prop,mpType,mprType] at hp
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact .occurs_leaf _ _ rfl
      · exact .occurs_leaf _ _ rfl
      · exact .occurs_pi _ _ _ false false (.occurs_leaf _ _ rfl) (.occurs_leaf _ _ rfl)
      · exact .occurs_pi _ _ _ false false (.occurs_leaf _ _ rfl) (.occurs_leaf _ _ rfl)
    · intro p hp; cases hp
    · intro i a l ha hl
      cases i with
      | zero =>
        obtain rfl := Option.some.inj ha; obtain rfl := Option.some.inj hl
        exact ⟨⟨prop,mpChecked,.inl rfl⟩,.inl .lz_zero⟩
      | succ i =>
        cases i with
        | zero =>
          obtain rfl := Option.some.inj ha; obtain rfl := Option.some.inj hl
          exact ⟨⟨prop,mprChecked,.inl rfl⟩,.inl .lz_zero⟩
        | succ i => cases ha
    · refine ⟨fun _ i x l hx hl => ?_,fun _ => rfl⟩
      cases i with
      | zero => obtain rfl := Option.some.inj hl; exact .inl rfl
      | succ i =>
        cases i with
        | zero => obtain rfl := Option.some.inj hl; exact .inl rfl
        | succ i => cases hx
    · repeat' first | exact .lam_tail_nil _ | apply LamTail.lam_tail_step
    · exact plugCorrect _ rfl _ 0 (by decide)
    · exact (equation (publishedEntry Γ recursorEntry (.tail _ (.tail _ (.head _))))).1
    · exact (equation (publishedEntry Γ recursorEntry (.tail _ (.tail _ (.head _))))).2


theorem certified (roles : Roles) (ann : Nat → Option Nat) (Γ : Context) :
    IndexedMember roles ann Γ block member := by
  refine ⟨rfl,rfl,⟨one,formerFormed⟩,?_,.zero,.zero,[A,B],[],[prop,prop],[],[minor],2,4,_,prop,
    motiveType,[true],⟨rfl,rfl,rfl,.linst_skip _ _ rfl rfl,openFormer,(fun a h => nomatch h),.inl rfl,.inl rfl⟩,
    ⟨rfl,rfl⟩,rfl,rfl,?_,⟨binderOrder,motiveClosed,recursorClosed,?_⟩⟩
  · exact .occurs_pi _ _ _ false false (.occurs_leaf _ _ rfl)
      (.occurs_pi _ _ _ false false (.occurs_leaf _ _ rfl) (.occurs_leaf _ _ rfl))
  · intro j c x flag hc hx hf
    cases j with
    | zero =>
      obtain rfl := Option.some.inj hc
      obtain rfl := Option.some.inj hx
      obtain rfl := Option.some.inj hf
      exact constructorAdmission roles ann Γ
    | succ j => cases hc
  · exact recursorFormed (monoConst (Γ := withTypes Γ block roles block.entries)
      (publishedEntry Γ formerEntry (.head _)) rfl rfl rfl)
      (monoConst (Γ := withTypes Γ block roles block.entries)
        (publishedEntry Γ constructorEntry (.tail _ (.head _))) rfl rfl rfl)

theorem admission (roles : Roles) (ann : Nat → Option Nat) (Γ : Context) :
    FamilyStep roles ann Γ block (published roles Γ block) := by
  apply FamilyStep.nonrecursive member (certified roles ann _)
  · decide
  · decide
  · rfl
  · intro e he
    change e ∈ [formerEntry,constructorEntry,recursorEntry] at he
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
    rcases he with rfl | rfl | rfl <;> exact ⟨rfl,rfl,by decide⟩
  · intro c hc
    change c ∈ [constructor] at hc
    obtain rfl := List.mem_singleton.mp hc
    exact ⟨rfl,rfl,by decide⟩


/-! The family after `Quot.sound` at slot 7, then `propext` at slot 11. -/

open QuotientSoundWitness (h6 c6)

abbrev h7 : List Declaration := .family block :: h6
abbrev c7 : Context := published (Reserved.roles (canonical h6)) c6 block

private theorem notProtected (e : Entry) (mem : e ∈ block.entries) :
    e.constant.name ∉ Reserved.protectedNames := by
  change e ∈ [formerEntry,constructorEntry,recursorEntry] at mem
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
  rcases mem with rfl | rfl | rfl <;> decide

/-- Only slots 0, 1 and 2 carry types after Eq. -/
private theorem freshAfterEq (i : Nat) (high : 2 < i) : Fresh QuotientHistoryExample.c0 i := by
  rintro n t q (old | ⟨e,he,eq,_,_⟩)
  · exact old.elim
  · change e ∈ [_,_,_] at he
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
    rcases he with rfl | rfl | rfl <;> (subst eq; exact absurd high (by decide))

/-- Only slots 0 to 7 carry types in the quotient history with `Quot.sound`. -/
private theorem freshAfterSound (i : Nat) (high : 7 < i) : Fresh c6 i := by
  rintro n t q (((((old | ⟨h,_⟩) | ⟨h,_⟩) | ⟨h,_⟩) | ⟨h,_⟩) | ⟨h,_⟩)
  · exact freshAfterEq i (by omega) _ _ _ old
  all_goals (subst h; exact absurd high (by decide))

theorem familyHistory : Admits h7 c7 :=
  .family QuotientSoundWitness.history
    (by
      intro e he
      change e ∈ [formerEntry,constructorEntry,recursorEntry] at he
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
      rcases he with rfl | rfl | rfl <;> exact freshAfterSound _ (by decide))
    (by unfold NewNames; decide)
    (fun e he pin => (notProtected e he pin).elim)
    (admission _ _ _)


/-- `propext (a b : Prop) : Iff a b → Eq.{1} Prop a b` at slot 11. -/
def propextType : Expr :=
  .pi prop (.pi prop (.pi (iffAt (.bvar 1) (.bvar 0)) (apps (.const 0 [one]) [prop,.bvar 2,.bvar 1])))

def propext : Point := ⟨11,ConLeche.propextName,0,propextType,.axiomDecl⟩

def eqOne : Expr := .pi (.sort one) (.pi (.bvar 0) (.pi (.bvar 1) prop))

private theorem eqInst : LInstS QuotientPackage.eqType [one] eqOne := by
  shiftedLevels


private theorem eqHit : c7.1.constType 0 1 QuotientPackage.eqType 0 :=
  .inl (.inl (.inl (.inl (.inl (.inl (.inr ⟨_,.head _,rfl,rfl,rfl⟩))))))

private theorem formerHit : c7.1.constType 8 0 formerType 0 := Or.inr ⟨formerEntry,.head _,rfl,rfl,rfl⟩

def open1' : Expr := plug [A] 0 (bodyOf propextType)
def open2' : Expr := plug [B] 0 (bodyOf open1')
def open3' : Expr := plug [.fvar 2 (iffAt A B)] 0 (bodyOf open2')

private theorem equalityChecked : Core.Check c7.1 c7.2 open3' prop := by
  have e0 : Core.Check c7.1 c7.2 (.const 0 [one]) eqOne :=
    baseFull (.check_const 0 1 0 [one] QuotientPackage.eqType eqOne rfl eqHit eqInst ⟨rfl,rfl⟩)
  have f := appCheck (Γ := c7) (A := .sort one) (B := .pi (.bvar 0) (.pi (.bvar 1) prop)) e0
    (sortChecked .zero) rfl (by decide) ⟨rfl,rfl⟩
  have g := appCheck (Γ := c7) (A := prop) (B := .pi prop prop) f aChecked rfl (by decide) ⟨rfl,rfl⟩
  exact appCheck (Γ := c7) (A := prop) (B := prop) g bChecked rfl (by decide) ⟨rfl,rfl⟩

theorem checkPropext : Core.Check c7.1 c7.2 propextType prop := by
  have applied := former (Γ := c7) (monoConst formerHit rfl rfl rfl) aChecked bChecked rfl rfl
  have c2 : Core.Check c7.1 c7.2 open2' prop :=
    piCheck (Γ := c7) (A := iffAt A B) (B := bodyOf open2') (u := .zero) (v := .zero) applied equalityChecked
      (.limax_same _) (by decide)
  have c1 : Core.Check c7.1 c7.2 open1' prop :=
    piCheck (Γ := c7) (A := prop) (B := bodyOf open1') (u := one) (v := .zero) (sortChecked .zero) c2
      (.limax_zero_r _) (by decide)
  exact piCheck (Γ := c7) (A := prop) (B := bodyOf propextType) (u := one) (v := .zero)
    (sortChecked .zero) c1 (.limax_zero_r _) (by decide)


abbrev h8 : List Declaration := .point propext :: h7
abbrev c8 : Context := publishPoint c7 propext

private theorem propextStep : PointStep
    (fun p => p.name ∈ Reserved.protectedNames → Reserved.pointMatches (canonical h7) p = true)
    c7 propext c8 := by
  refine .admit ?_ (fun p => (of_decide_eq_false (by decide) p).elim) ⟨rfl,rfl,by decide⟩ .zero
    ⟨_,checkPropext,.inl rfl⟩ ?_ ?_
  · rintro n t q (old | ⟨e,he,eq,_,_⟩)
    · exact freshAfterSound 11 (by decide) _ _ _ old
    · change e ∈ [formerEntry,constructorEntry,recursorEntry] at he
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
      rcases he with rfl | rfl | rfl <;> exact absurd eq (by decide)
  · intro v bad; cases bad
  · intro v bad; cases bad

theorem history : Admits h8 c8 :=
  .point familyHistory (by unfold NewNames; decide) propextStep.dispatch

theorem covered : ∀ x ∈ h8, Covered x := by
  intro x mem
  rcases List.mem_cons.mp mem with rfl | mem
  · exact fun h => (of_decide_eq_false (by decide) h).elim
  rcases List.mem_cons.mp mem with rfl | mem
  · exact .inl notProtected
  exact QuotientSoundWitness.covered x mem


/-! `propext` is standard after the family: the stored Eq and Iff records are the pins. -/

private theorem recordAt (i : Nat) (h : i < (ConLeche.constantsOf (translate h7)).length) :
    (ConLeche.constantsOf (translate h7))[i] ∈ ConLeche.constantsOf (translate h7) :=
  List.getElem_mem h

private theorem iffFormer : HasStandardRecord (ConLeche.constantsOf (translate h7)) ConLeche.iffA :=
  ⟨[],rfl,List.nodup_nil,_,recordAt 8 (by decide),by rfl,trivial⟩

private theorem iffConstructor : HasStandardRecord (ConLeche.constantsOf (translate h7)) ConLeche.iffIntroA :=
  ⟨[],rfl,List.nodup_nil,_,recordAt 9 (by decide),by rfl,⟨rfl,rfl,rfl⟩⟩

private theorem iffRecursor : HasStandardRecord (ConLeche.constantsOf (translate h7)) ConLeche.iffRecA :=
  ⟨[.num .anonymous 0],rfl,by decide,_,recordAt 10 (by decide),by rfl,⟨rfl,rfl⟩⟩

private theorem eqRecords :
    ∀ pin ∈ ConLeche.eqBasis, HasStandardRecord (ConLeche.constantsOf (translate h7)) pin := by
  intro pin hp
  simp only [ConLeche.eqBasis,List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨[.num .anonymous 0],rfl,by decide,_,recordAt 0 (by decide),by rfl,trivial⟩
  · exact ⟨[.num .anonymous 0],rfl,by decide,_,recordAt 1 (by decide),by rfl,⟨rfl,rfl,rfl⟩⟩
  · exact ⟨[.num .anonymous 0,.num .anonymous 1],rfl,by decide,_,recordAt 2 (by decide),by rfl,⟨rfl,rfl⟩⟩

theorem standardPropext : StandardAxiom h7 propext :=
  ⟨rfl,.inl ⟨⟨rfl,rfl⟩,eqRecords,iffFormer,iffConstructor,iffRecursor⟩⟩

private theorem consStandard {d : Declaration} {xs : List Declaration}
    (tail : StandardAxiomsOnly xs)
    (head : ∀ p, d = .point p → p.value = .axiomDecl → StandardAxiom xs p) :
    StandardAxiomsOnly (d :: xs) := by
  intro later p prior eq isAxiom
  cases later with
  | nil =>
    obtain ⟨hp,rfl⟩ := List.cons.inj eq.symm
    exact head p hp.symm isAxiom
  | cons x rest =>
    obtain ⟨_,rest_eq⟩ := List.cons.inj eq.symm
    exact tail rest p prior rest_eq.symm isAxiom

theorem standardAxiomsOnly : StandardAxiomsOnly h8 :=
  consStandard (d := .point propext) (consStandard (d := .family block) QuotientSoundWitness.standardAxiomsOnly
    (fun p hp => nomatch hp)) (fun p hp _ => by obtain rfl := Declaration.point.inj hp; exact standardPropext)

end VLean.TermAdmission.PropextWitness

namespace VLean.TermAdmission
open Core Core.Admission

/-- A standard history ending in the real `propext` axiom: the canonical Eq, the quotient
package with `Quot.sound`, the family `Iff` and then `propext`. -/
theorem propextWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (Γ : Families.Context) (h : Admitted Γ) (prior : List Declaration) (p : Point),
      h.declarations = .point p :: prior ∧ p.name = ConLeche.propextName ∧ p.value = .axiomDecl ∧
      (∀ d ∈ h.declarations, Covered d) ∧ StandardAxiomsOnly h.declarations ∧
      ∃ model, ConLeche.IsModel V model (· ∈ ConLeche.constantsOf (translate h.declarations)) :=
  ⟨_,⟨PropextWitness.h8,PropextWitness.history⟩,PropextWitness.h7,PropextWitness.propext,rfl,rfl,rfl,
    PropextWitness.covered,PropextWitness.standardAxiomsOnly,
    coveredSoundnessStandard V _ ⟨PropextWitness.h8,PropextWitness.history⟩ PropextWitness.covered
      PropextWitness.standardAxiomsOnly⟩

end VLean.TermAdmission
