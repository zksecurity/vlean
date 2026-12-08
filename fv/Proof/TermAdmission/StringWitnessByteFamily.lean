/- The exact one-field ByteArray family over Array UInt8. -/
import Proof.TermAdmission.NatWitnessBitVec

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace VLean.TermAdmission.StringWitnessByteFamily
open Core Core.Admission Core.Families Core.Families.Example CoreSoundness
open Core.Recursive (baseFull)
open Core.Families.Example.Natural (N)
open NatAddWitness.PProdBlock (piAt publishedType)
open NatLeFamily (constAt fvarChecked)
open CoreSoundness.IotaWitness (spine)

def name : ConLeche.Name := .str .anonymous "ByteArray"
private abbrev one : Level := .succ .zero
private abbrev u : Level := .param 0

def F : Expr := .const 203 []
def C : Expr := .const 287 []
def buffer : Expr := .app (.const 281 [.zero]) (.const 284 [])

def formerType : Expr := .sort one
def ctorType : Expr := .pi buffer F

def x : Expr := .fvar 2 buffer
def val : Expr := .app C x
def motiveTy : Expr := .pi F (.sort u)
def motive : Expr := .fvar 0 motiveTy
def minorTy : Expr := close true [x] (.app motive val)
def minor : Expr := .fvar 1 minorTy
def major : Expr := .fvar 2 F
def pre : List Expr := [motive,minor]

def recType : Expr := close true [major,minor,motive] (.app motive major)
def rhs : Expr := close false [x,minor,motive] (apps minor [x])
def ctor : Constructor := ⟨⟨287,name.str "mk",ctorType⟩,1,rhs⟩
def member : Member := ⟨⟨203,name,formerType⟩,0,[ctor],⟨288,name.str "rec",recType⟩,false⟩
def block : Block := ⟨0,0,[member],false,true⟩

def fe : Entry := ⟨member.former,.former 0,0⟩
def ce : Entry := ⟨ctor.toConstant,.ctor 0 0,0⟩
def re : Entry := ⟨member.recursor,.recursor 0,1⟩

/-- The slot reads that type the field after publishing the block's own staged entries. -/
def FieldTyped (H : Context) : Prop := Core.Check H.1 H.2 buffer (.sort one)

variable (roles : Roles) (ann : Nat → Option Nat)

structure Needs (G : Context) : Prop where
  field : ∀ es, FieldTyped (withTypes (withColumns G block roles) block roles es)

variable {G : Context}

theorem typeF {H : Context} (t : H.1.constType 203 0 formerType 0) : Core.Check H.1 H.2 F (.sort one) :=
  constAt t rfl rfl rfl

theorem formedCtor {H : Context} (field : FieldTyped H)
    (t : H.1.constType 203 0 formerType 0) : ∃ k, HasSort H ctorType k :=
  ⟨_,_,piAt (Γ := H) (d := 0) (A := buffer) (B := F) field (typeF t) (.limax_same _)
    (by decide) (by decide) rfl rfl,.inl rfl⟩

theorem typedValue {H : Context} (ct : H.1.constType 287 0 ctorType 0) : Core.Check H.1 H.2 val F :=
  appCheck (Γ := H) (A := buffer) (B := F) (constAt ct rfl rfl rfl) (fvarChecked 2 buffer rfl) rfl
    (by decide) ⟨rfl,rfl⟩

theorem formerOpen : Opens ann G false 0 formerType [] [] (.sort one) := .nil _ rfl

theorem recFormed {B : Context} (pw : ∀ es, FieldTyped (withTypes B block roles es)) :
    let R := withTypes B block roles block.entries
    ∃ k, Core.Check R.1 R.2 recType (.sort k) := by
  let R := withTypes B block roles block.entries
  have ff : R.1.constType 203 0 formerType 0 := publishedType roles B _ fe (.head _)
  have fc : R.1.constType 287 0 ctorType 0 := publishedType roles B _ ce (.tail _ (.head _))
  have fN : Core.Check R.1 R.2 F (.sort one) := typeF ff
  have mo : Core.Check R.1 R.2 motive motiveTy := fvarChecked 0 motiveTy rfl
  have tyM := piCheck (Γ := R) (A := F) (B := .sort u) fN (baseFull (.check_sort _ ⟨rfl,rfl⟩))
    (w := .max one (.succ u)) (by familyImaxFact) rfl
  have moVal := appCheck (Γ := R) (B := .sort u) mo (typedValue fc) rfl (by decide) ⟨rfl,rfl⟩
  have moMaj := appCheck (Γ := R) (B := .sort u) mo (fvarChecked 2 F rfl) rfl (by decide) ⟨rfl,rfl⟩
  have m := piAt (Γ := R) (d := 2) (pw block.entries) moVal (.limax_one_l _ rfl)
    (by decide) (by decide) rfl rfl
  have tail := piAt (Γ := R) (d := 2) fN moMaj (.limax_one_l _ rfl) (by decide) (by decide) rfl rfl
  have mi := piAt (Γ := R) (d := 1) m tail (.limax_same _) (by decide) (by decide) rfl rfl
  exact ⟨_,piAt (Γ := R) (d := 0) tyM mi (k := .imax (.max one (.succ u)) u) (by familyImaxFact)
    (by decide) (by decide) rfl rfl⟩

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
    Core.Infer R.1 R.2 (.app (apps (.const 288 [u]) pre) val) (.app motive val) ∧
    Core.Infer R.1 R.2 (apps minor [x]) (.app motive val) := by
  let R := withTypes G block roles block.entries
  have r : Core.Infer R.1 R.2 (.const 288 [u]) recType :=
    baseFull (.infer_const _ _ 0 _ _ _ rfl (publishedType roles G _ re (.tail _ (.tail _ (.head _))))
      recLevels ⟨rfl,rfl⟩)
  have m := appInfer (Γ := R) (x := motive) r rfl (by decide) ⟨rfl,rfl⟩
  have i := appInfer (Γ := R) (x := minor) m rfl (by decide) ⟨rfl,rfl⟩
  have left := appInfer (Γ := R) (x := val) i rfl (by decide) ⟨rfl,rfl⟩
  have im : Core.Infer R.1 R.2 minor minorTy := baseFull (.infer_fvar _ _ ⟨rfl,rfl⟩)
  exact ⟨left,appInfer (Γ := R) (x := x) im rfl (by decide) ⟨rfl,rfl⟩⟩

theorem ctorOpen (h281 : ann 281 = none) : Opens ann G true 0 ctorType [x] [buffer] F :=
  .pi (A := buffer) (X := buffer) (B := F) (.inl rfl)
    (fun _ => .keep (spine _ [.zero] [.const 284 []]) (fun c us eq => by cases eq; simp [h281]))
    (.inl rfl) (.inl rfl) ⟨by decide,by decide⟩
    (by simp [Core.TermScoped,buffer,apps,N,Expr.lbr,Expr.fvb]) rfl
    (.inst_skip _ _ _ rfl (by decide)) (.nil _ rfl)

theorem ordered : LocalsAfter (pre ++ [major]) 0 :=
  .locals_after_snoc pre _ _ _ (by decide) (by decide)
    (.locals_after_snoc [motive] _ _ _ (by decide) (by decide)
      (.locals_after_snoc [] _ _ _ (by decide) (by decide) (.locals_after_nil _)))

theorem fieldOrder : LocalsAfter [x] (arrayFvb pre) :=
  .locals_after_snoc [] _ _ _ (by decide) (by decide) (.locals_after_nil _)

local macro "closeFields" : tactic => `(tactic|
  simp [closable,agrees,close,Example.bind,apps,val,pre,minor,minorTy,motive,motiveTy,major,x,F,C,buffer,N,
    Expr.fvb,Expr.lbr])

theorem minorClosed : ClosePi Abs (.app motive val) [x] minorTy := closePis [x] _ (by closeFields)
theorem recClosed : ClosePi Abs (.app motive major) (pre ++ [major]) recType :=
  closePis [major,minor,motive] _ (by closeFields)
theorem ruleClosed : CloseLam Abs (apps minor [x]) (pre ++ [x]) rhs :=
  closeLams [x,minor,motive] _ (by closeFields)

theorem leqOne : Leq one one :=
  .geq_eq _ _ _ NatAddWitness.PProdBlock.normOne NatAddWitness.PProdBlock.normOne

local macro "uOccurs" : tactic => `(tactic|
  repeat' first
  | exact .occurs_leaf _ _ rfl
  | exact .occurs_const _ _ _ false (.ind_member_snoc _ _ [] [] false (.ind_member_nil _))
  | apply Occurs.occurs_app _ _ _ false false
  | apply Occurs.occurs_pi _ _ _ false false)

theorem constructorAdmission {B : Context} (pw : ∀ es, FieldTyped (withTypes B block roles es)) (h281 : ann 281 = none) :
    PlainConstructor ann (withTypes B block roles block.formers)
      (withTypes B block roles block.entries) block member ctor
      [] pre motive minor one false := by
  let R := withTypes B block roles block.formers
  have decl : R.1.constType 203 0 formerType 0 := publishedType roles B _ fe (.head _)
  refine ⟨formedCtor (pw _) decl,?_⟩
  refine ⟨ctorType,[x],[],[buffer],1,minorTy,[one],.linst_skip _ _ rfl rfl,
    ctorOpen ann h281,rfl,rfl,fieldOrder,?_,rfl,?_,rfl,rfl,minorClosed,ruleClosed,
    rhs,.app (.bvar 1) (.bvar 0),apps minor [x],.app motive val,
    .app motive val,bodyLevels,?_,?_,(equation roles B).1,(equation roles B).2,.inl rfl⟩
  · intro t hT
    change t ∈ [buffer] at hT
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hT
    rcases hT with rfl
    simp only [buffer,apps,List.foldl,N]
    uOccurs
  · intro i t l ht hl
    match i, ht, hl with
    | 0, ht, hl =>
      obtain rfl := Option.some.inj ht
      obtain rfl := Option.some.inj hl
      exact ⟨⟨_,pw _,.inl rfl⟩,.inr leqOne⟩
  · repeat' first | apply LamTail.lam_tail_step | exact .lam_tail_nil _
  · exact plugCorrect _ rfl (.app (.bvar 1) (.bvar 0)) 0 (by decide)

theorem plainMember (s : Needs roles G) (h281 : ann 281 = none) :
    PlainMember roles ann (withColumns G block roles) block member := by
  refine ⟨rfl,rfl,rfl,⟨_,_,baseFull (.check_sort _ ⟨rfl,rfl⟩),.inl rfl⟩,.occurs_leaf _ _ rfl,?_⟩
  refine ⟨one,one,[],[],[minor],0,2,formerType,.sort one,[false],rfl,
    ordered,.linst_skip _ _ rfl rfl,formerOpen ann,.inl rfl,.inl rfl,rfl,rfl,rfl,rfl,?_,
    recClosed,recFormed roles (B := withColumns G block roles) s.field⟩
  intro i c z flag hc hz hf
  cases i with
  | zero =>
    obtain rfl := Option.some.inj hc
    obtain rfl := Option.some.inj hz
    obtain rfl := Option.some.inj hf
    exact constructorAdmission roles ann (B := withColumns G block roles) s.field h281
  | succ i => cases hc

theorem familyStep (s : Needs roles G) (h281 : ann 281 = none) :
    FamilyStep roles ann G block (published roles G block) :=
  FamilyStep.plain member (plainMember roles ann s h281) (by decide) (by decide) rfl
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

/-- The exported names of the slots the block reads. -/
def names : Reserved.History := fun
  | 281 => some (.str .anonymous "Array")
  | 284 => some (.str .anonymous "UInt8")
  | _ => none

theorem blockIdentity : Reserved.blockMatches names block = true := by decide

theorem unprotected : ∀ e ∈ block.entries, e.constant.name ∉ Reserved.protectedNames := by
  intro e he
  change e ∈ [fe,ce,re] at he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl | rfl <;> decide

end VLean.TermAdmission.StringWitnessByteFamily
