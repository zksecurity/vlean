/- Char and String are data in Type with a data field and a dependent
   proof field. The pinned names are checked against the exact records;
   the family step reads the two dependency types supplied by the prefix. -/
import Proof.TermAdmission.DecidableWitness
import Proof.TermAdmission.StringWitnessPoint

set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace VLean.TermAdmission.WitnessStringFamilies
open Core Core.Admission Core.Families Core.Families.Example CoreSoundness
open Core.Recursive (baseFull)
open NatAddWitness.PProdBlock (piAt publishedType)
open NatLeFamily (constAt fvarChecked)
open CoreSoundness.IotaWitness (spine)

def key (ch : Bool) : ConLeche.Name := if ch then ConLeche.charName else ConLeche.stringName
def fslot (ch : Bool) : Nat := if ch then 201 else 202
def cslot (ch : Bool) : Nat := if ch then 212 else 216
def rslot (ch : Bool) : Nat := if ch then 213 else 217
def aslot (ch : Bool) : Nat := if ch then 214 else 203
def pslot (ch : Bool) : Nat := if ch then 215 else 204
def mkKey (ch : Bool) : ConLeche.Name := (key ch).str (if ch then "mk" else "ofByteArray")
private abbrev one : Level := .succ .zero
private abbrev u : Level := .param 0
private abbrev pr : Expr := .sort .zero
private def A (ch : Bool) : Expr := .const (aslot ch) []
private def T (ch : Bool) : Expr := .const (fslot ch) []
private def C (ch : Bool) : Expr := .const (cslot ch) []
private def pred (ch : Bool) (x : Expr) : Expr := .app (.const (pslot ch) []) x

def formerType : Expr := .sort one
def ctorType (ch : Bool) : Expr := .pi (A ch) (.pi (pred ch (.bvar 0)) (T ch))

private def a (ch : Bool) : Expr := .fvar 2 (A ch)
private def h (ch : Bool) : Expr := .fvar 3 (pred ch (a ch))
private def val (ch : Bool) : Expr := apps (C ch) [a ch,h ch]
private def motiveTy (ch : Bool) : Expr := .pi (T ch) (.sort u)
private def motive (ch : Bool) : Expr := .fvar 0 (motiveTy ch)
private def minorTy (ch : Bool) : Expr := close true [h ch,a ch] (.app (motive ch) (val ch))
private def minor (ch : Bool) : Expr := .fvar 1 (minorTy ch)
private def major (ch : Bool) : Expr := .fvar 2 (T ch)
private def pre (ch : Bool) := [motive ch,minor ch]

def recType (ch : Bool) : Expr := close true [major ch,minor ch,motive ch] (.app (motive ch) (major ch))
def rhs (ch : Bool) : Expr := close false [h ch,a ch,minor ch,motive ch] (apps (minor ch) [a ch,h ch])
def ctor (ch : Bool) : Constructor := ⟨⟨cslot ch,mkKey ch,ctorType ch⟩,2,rhs ch⟩
def member (ch : Bool) : Member := ⟨⟨fslot ch,key ch,formerType⟩,0,[ctor ch],⟨rslot ch,(key ch).str "rec",recType ch⟩,false⟩
def block (ch : Bool) : Block := ⟨0,0,[member ch],false,true⟩

private def fe (ch : Bool) : Entry := ⟨(member ch).former,.former 0,0⟩
private def ce (ch : Bool) : Entry := ⟨(ctor ch).toConstant,.ctor 0 0,0⟩
private def re (ch : Bool) : Entry := ⟨(member ch).recursor,.recursor 0,1⟩

structure Needs (ch : Bool) (G : Context) : Prop where
  dataTy : G.1.constType (aslot ch) 0 (.sort one) 0
  predTy : G.1.constType (pslot ch) 0 (.pi (A ch) pr) 0

variable {ch : Bool} {G : Context}

private theorem typeA (n : Needs ch G) : Core.Check G.1 G.2 (A ch) (.sort one) :=
  constAt n.dataTy rfl rfl rfl

private theorem typePred (n : Needs ch G) {x : Expr}
    (cx : Core.Check G.1 G.2 x (A ch)) (cl : x.lbr = 0) : Core.Check G.1 G.2 (pred ch x) pr :=
  appCheck (Γ := G) (B := pr) (constAt n.predTy rfl rfl rfl) cx cl (by decide)
    ⟨by simp [Expr.lbr,cl],rfl⟩

private theorem formedCtor (n : Needs ch G) (t : G.1.constType (fslot ch) 0 formerType 0) :
    HasSort G (ctorType ch) one := by
  have ty := typePred n (fvarChecked 0 (A ch) rfl) rfl
  have th := piAt (Γ := G) (d := 1) ty (constAt t rfl rfl rfl) (.limax_zero_l _)
    (by cases ch <;> decide) (by cases ch <;> decide) rfl rfl
  exact ⟨_,piAt (Γ := G) (d := 0) (typeA n) th (.limax_same _)
    (by cases ch <;> decide) (by cases ch <;> decide) rfl rfl,.inl rfl⟩

private theorem typedValue (ct : G.1.constType (cslot ch) 0 (ctorType ch) 0) :
    Core.Check G.1 G.2 (val ch) (T ch) := by
  have f := appCheck (Γ := G) (B := .pi (pred ch (.bvar 0)) (T ch))
    (constAt ct rfl rfl rfl) (fvarChecked 2 (A ch) rfl) rfl (by cases ch <;> decide) ⟨rfl,rfl⟩
  exact appCheck (Γ := G) (B := T ch) f (fvarChecked 3 (pred ch (a ch)) rfl)
    rfl (by cases ch <;> decide) ⟨rfl,rfl⟩

variable (roles : Roles) (ann : Nat → Option Nat)

private theorem recFormed (n : Needs ch G) :
    let R := withTypes G (block ch) roles (block ch).entries
    ∃ k, Core.Check R.1 R.2 (recType ch) (.sort k) := by
  let R := withTypes G (block ch) roles (block ch).entries
  have ff : R.1.constType (fslot ch) 0 formerType 0 := publishedType roles G _ (fe ch) (.head _)
  have fc : R.1.constType (cslot ch) 0 (ctorType ch) 0 := publishedType roles G _ (ce ch) (.tail _ (.head _))
  have nR : Needs ch R := ⟨.inl n.dataTy,.inl n.predTy⟩
  have fT : Core.Check R.1 R.2 (T ch) (.sort one) := constAt ff rfl rfl rfl
  have mo : Core.Check R.1 R.2 (motive ch) (motiveTy ch) := fvarChecked 0 (motiveTy ch) rfl
  have tyM := piCheck (Γ := R) (B := .sort u) fT (baseFull (.check_sort _ ⟨rfl,rfl⟩))
    (w := .max one (.succ u)) (by familyImaxFact) rfl
  have moVal := appCheck (Γ := R) (B := .sort u) mo (typedValue fc) rfl (by decide) ⟨rfl,rfl⟩
  have moMaj := appCheck (Γ := R) (B := .sort u) mo (fvarChecked 2 (T ch) rfl) rfl (by decide) ⟨rfl,rfl⟩
  have tyH := typePred nR (fvarChecked 2 (A ch) rfl) rfl
  have l := piAt (Γ := R) (d := 3) tyH moVal (.limax_zero_l _) (by cases ch <;> decide)
    (by cases ch <;> decide) rfl rfl
  have m := piAt (Γ := R) (d := 2) (typeA nR) l (.limax_one_l _ rfl)
    (by cases ch <;> decide) (by cases ch <;> decide) rfl rfl
  have tail := piAt (Γ := R) (d := 2) fT moMaj (.limax_one_l _ rfl)
    (by cases ch <;> decide) (by cases ch <;> decide) rfl rfl
  have mi := piAt (Γ := R) (d := 1) m tail (.limax_same _) (by cases ch <;> decide)
    (by cases ch <;> decide) rfl rfl
  exact ⟨_,piAt (Γ := R) (d := 0) tyM mi (k := .imax (.max one (.succ u)) u) (by familyImaxFact)
    (by cases ch <;> decide) (by cases ch <;> decide) rfl rfl⟩

local macro "familyLevels" : tactic => `(tactic|
  repeat' first
  | exact .linsts_skip _ _ rfl rfl
  | exact .lget_last [] _ _ rfl
  | apply LInstS.linsts_pi <;> try rfl
  | apply LInstS.linsts_lam <;> try rfl
  | apply LInstS.linsts_sort <;> try rfl
  | apply LInstLS.linstls_param)

private theorem recLevels : LInstS (recType ch) [u] (recType ch) := by familyLevels
private theorem bodyLevels : LInstS (rhs ch) [u] (rhs ch) := by familyLevels

private theorem equation (G : Context) (ch : Bool) :
    let R := withTypes G (block ch) roles (block ch).entries
    Core.Infer R.1 R.2 (.app (apps (.const (rslot ch) [u]) (pre ch)) (val ch)) (.app (motive ch) (val ch)) ∧
    Core.Infer R.1 R.2 (apps (minor ch) [a ch,h ch]) (.app (motive ch) (val ch)) := by
  let R := withTypes G (block ch) roles (block ch).entries
  have r : Core.Infer R.1 R.2 (.const (rslot ch) [u]) (recType ch) :=
    baseFull (.infer_const _ _ 0 _ _ _ rfl (publishedType roles G _ (re ch) (.tail _ (.tail _ (.head _))))
      recLevels ⟨rfl,rfl⟩)
  have m := appInfer (Γ := R) (x := motive ch) r rfl (by cases ch <;> decide) ⟨rfl,rfl⟩
  have i := appInfer (Γ := R) (x := minor ch) m rfl (by cases ch <;> decide) ⟨rfl,rfl⟩
  have left := appInfer (Γ := R) (x := val ch) i rfl (by cases ch <;> decide) ⟨rfl,rfl⟩
  have im : Core.Infer R.1 R.2 (minor ch) (minorTy ch) := baseFull (.infer_fvar _ _ ⟨rfl,rfl⟩)
  have a₁ := appInfer (Γ := R) (x := a ch) im rfl (by cases ch <;> decide) ⟨rfl,rfl⟩
  exact ⟨left,appInfer (Γ := R) (x := h ch) a₁ rfl (by cases ch <;> decide) ⟨rfl,rfl⟩⟩

private theorem ctorOpen (ha : ann (aslot ch) = none) (hp : ann (pslot ch) = none) :
    Opens ann G true 0 (ctorType ch) [a ch,h ch] [A ch,pred ch (a ch)] (T ch) := by
  refine .pi (A := A ch) (X := A ch) (B := .pi (pred ch (.bvar 0)) (T ch)) (.inl rfl)
    (fun _ => .keep (spine _ [] []) (fun c us eq => by cases eq; simp [ha]))
    (.inl rfl) (.inl rfl) ⟨by cases ch <;> decide,by cases ch <;> decide⟩
    ⟨trivial,rfl,by cases ch <;> decide,trivial⟩ rfl (plugCorrect [a ch] rfl _ 0 (by cases ch <;> decide)) ?_
  exact .pi (A := pred ch (a ch)) (X := pred ch (a ch)) (B := T ch) (.inl rfl)
    (fun _ => .keep (spine _ [] [a ch]) (fun c us eq => by cases eq; simp [hp]))
    (.inl rfl) (.inl rfl) ⟨by cases ch <;> decide,by cases ch <;> decide⟩
    (by cases ch <;> simp [Core.TermScoped,pred,a,A,aslot,Expr.lbr,Expr.fvb]) rfl
    (.inst_skip _ _ _ rfl (by cases ch <;> decide)) (.nil _ rfl)

private theorem ordered (ch : Bool) : LocalsAfter (pre ch ++ [major ch]) 0 :=
  .locals_after_snoc (pre ch) _ _ _ (by cases ch <;> decide) (by cases ch <;> decide)
    (.locals_after_snoc [motive ch] _ _ _ (by cases ch <;> decide) (by cases ch <;> decide)
      (.locals_after_snoc [] _ _ _ (by cases ch <;> decide) (by cases ch <;> decide) (.locals_after_nil _)))

private theorem fieldOrder (ch : Bool) : LocalsAfter [a ch,h ch] (arrayFvb (pre ch)) :=
  .locals_after_snoc [a ch] _ _ _ (by cases ch <;> decide) (by cases ch <;> decide)
    (.locals_after_snoc [] _ _ _ (by cases ch <;> decide) (by cases ch <;> decide) (.locals_after_nil _))

local macro "closeFields" : tactic => `(tactic|
  simp [closable,agrees,close,Example.bind,apps,val,pre,minor,minorTy,motive,motiveTy,major,a,h,pred,A,T,C,Expr.fvb,Expr.lbr])

private theorem minorClosed (ch : Bool) : ClosePi Abs (.app (motive ch) (val ch)) [a ch,h ch] (minorTy ch) :=
  closePis [h ch,a ch] _ (by closeFields)
private theorem recClosed (ch : Bool) : ClosePi Abs (.app (motive ch) (major ch)) (pre ch ++ [major ch]) (recType ch) :=
  closePis [major ch,minor ch,motive ch] _ (by closeFields)
private theorem ruleClosed (ch : Bool) : CloseLam Abs (apps (minor ch) [a ch,h ch]) (pre ch ++ [a ch,h ch]) (rhs ch) :=
  closeLams [h ch,a ch,minor ch,motive ch] _ (by closeFields)

private theorem leqOne : Leq one one :=
  .geq_eq _ _ _ NatAddWitness.PProdBlock.normOne NatAddWitness.PProdBlock.normOne
private theorem leqZero : Leq .zero one :=
  .geq_zero _ _ (.lnorm_atom _ _ 0 (.loffset_base _ NatAddWitness.PProdBlock.baseZero) (.inl rfl))

private theorem constructorAdmission (n : Needs ch G) (ha : ann (aslot ch) = none) (hp : ann (pslot ch) = none) :
    PlainConstructor ann (withTypes G (block ch) roles (block ch).formers)
      (withTypes G (block ch) roles (block ch).entries) (block ch) (member ch) (ctor ch)
      [] (pre ch) (motive ch) (minor ch) one false := by
  let R := withTypes G (block ch) roles (block ch).formers
  have nR : Needs ch R := ⟨.inl n.dataTy,.inl n.predTy⟩
  have decl : R.1.constType (fslot ch) 0 formerType 0 := publishedType roles G _ (fe ch) (.head _)
  refine ⟨⟨_,formedCtor nR decl⟩,?_⟩
  refine ⟨ctorType ch,[a ch,h ch],[],[A ch,pred ch (a ch)],1,minorTy ch,[one,.zero],.linst_skip _ _ rfl rfl,
    ctorOpen ann ha hp,rfl,rfl,fieldOrder ch,?_,rfl,?_,rfl,rfl,minorClosed ch,ruleClosed ch,
    rhs ch,.app (.app (.bvar 2) (.bvar 1)) (.bvar 0),apps (minor ch) [a ch,h ch],.app (motive ch) (val ch),
    .app (motive ch) (val ch),bodyLevels,?_,?_,(equation roles G ch).1,(equation roles G ch).2,.inl rfl⟩
  · intro t hT
    change t ∈ [A ch,pred ch (a ch)] at hT
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hT
    rcases hT with rfl | rfl
    · cases ch <;> exact .occurs_const _ [] _ false (.ind_member_snoc _ _ [] [] false (.ind_member_nil _))
    · cases ch <;> exact .occurs_app _ _ _ false false
        (.occurs_const _ [] _ false (.ind_member_snoc _ _ [] [] false (.ind_member_nil _))) (.occurs_leaf _ _ rfl)
  · intro i t l ht hl
    match i, ht, hl with
    | 0, ht, hl =>
      obtain rfl := Option.some.inj ht
      obtain rfl := Option.some.inj hl
      exact ⟨⟨_,typeA nR,.inl rfl⟩,.inr leqOne⟩
    | 1, ht, hl =>
      obtain rfl := Option.some.inj ht
      obtain rfl := Option.some.inj hl
      exact ⟨⟨_,typePred nR (fvarChecked 2 (A ch) rfl) rfl,.inl rfl⟩,.inr leqZero⟩
  · repeat' first | apply LamTail.lam_tail_step | exact .lam_tail_nil _
  · exact plugCorrect _ rfl (.app (.app (.bvar 2) (.bvar 1)) (.bvar 0)) 0 (by cases ch <;> decide)

private theorem plainMember (n : Needs ch G) (ha : ann (aslot ch) = none) (hp : ann (pslot ch) = none) :
    PlainMember roles ann (withColumns G (block ch) roles) (block ch) (member ch) := by
  have nC : Needs ch (withColumns G (block ch) roles) := ⟨n.dataTy,n.predTy⟩
  refine ⟨rfl,rfl,rfl,⟨_,_,baseFull (.check_sort _ ⟨rfl,rfl⟩),.inl rfl⟩,.occurs_leaf _ _ rfl,?_⟩
  refine ⟨one,one,[],[],[minor ch],0,2,formerType,.sort one,[false],rfl,
    ordered ch,.linst_skip _ _ rfl rfl,.nil _ rfl,.inl rfl,.inl rfl,rfl,rfl,rfl,rfl,?_,
    recClosed ch,recFormed roles nC⟩
  intro i c z flag hc hz hf
  cases i with
  | zero =>
    obtain rfl := Option.some.inj hc
    obtain rfl := Option.some.inj hz
    obtain rfl := Option.some.inj hf
    exact constructorAdmission roles ann nC ha hp
  | succ i => cases hc

theorem familyStep (n : Needs ch G) (ha : ann (aslot ch) = none) (hp : ann (pslot ch) = none) :
    FamilyStep roles ann G (block ch) (published roles G (block ch)) :=
  FamilyStep.plain (member ch) (plainMember roles ann n ha hp) (by cases ch <;> decide)
    (by cases ch <;> decide) rfl
    (by
      intro e he
      change e ∈ [fe ch,ce ch,re ch] at he
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
      rcases he with rfl | rfl | rfl <;> exact ⟨rfl,rfl,by cases ch <;> decide⟩)
    (by
      intro c hc
      change c ∈ [ctor ch] at hc
      obtain rfl := List.mem_singleton.mp hc
      exact ⟨rfl,rfl,by cases ch <;> decide⟩)

private def names (ch : Bool) : Reserved.History := fun i =>
  let bits := ConLeche.Name.str .anonymous "UInt32"
  let bytes := ConLeche.Name.str .anonymous "ByteArray"
  if i = aslot ch then some (if ch then bits else bytes)
  else if i = pslot ch then some (if ch then bits.str "isValidChar" else bytes.str "IsValidUTF8") else none

theorem blockIdentity (ch : Bool) : Reserved.blockMatches (names ch) (block ch) = true := by
  cases ch <;> decide

end VLean.TermAdmission.WitnessStringFamilies
