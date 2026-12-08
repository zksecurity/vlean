/- The exported `UInt32` family at slots 214 (former), 325 (`UInt32.ofBitVec`) and 326 (`UInt32.rec`): a one-field
structure in `Type` whose field is `BitVec 32`. The field type reads the `BitVec` former at slot 280 and the numeral
`32`; the typing of that numeral is a premise at the stages of the family step (`Needs.num`). -/
import Proof.TermAdmission.NatWitnessBitVec

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace VLean.TermAdmission.NatWitnessUInt32
open Core Core.Admission Core.Families Core.Families.Example CoreSoundness
open Core.Recursive (baseFull)
open Core.Families.Example.Natural (N)
open NatAddWitness.PProdBlock (piAt publishedType)
open NatLeFamily (constAt fvarChecked)
open CoreSoundness.IotaWitness (spine)

def name : ConLeche.Name := .str .anonymous "UInt32"
private abbrev one : Level := .succ .zero
private abbrev u : Level := .param 0

/-- The numeral `32 : Nat` as exported. -/
def num32 : Expr := apps (.const 31 [.zero]) [N,.natLit 32,.app (.const 32 []) (.natLit 32)]
def F : Expr := .const 214 []
def C : Expr := .const 325 []
def bv32 : Expr := .app (.const 280 []) num32

def formerType : Expr := .sort one
def ctorType : Expr := .pi bv32 F

def x : Expr := .fvar 2 bv32
def val : Expr := .app C x
def motiveTy : Expr := .pi F (.sort u)
def motive : Expr := .fvar 0 motiveTy
def minorTy : Expr := close true [x] (.app motive val)
def minor : Expr := .fvar 1 minorTy
def major : Expr := .fvar 2 F
def pre : List Expr := [motive,minor]

def recType : Expr := close true [major,minor,motive] (.app motive major)
def rhs : Expr := close false [x,minor,motive] (apps minor [x])
def ctor : Constructor := ⟨⟨325,name.str "ofBitVec",ctorType⟩,1,rhs⟩
def member : Member := ⟨⟨214,name,formerType⟩,0,[ctor],⟨326,name.str "rec",recType⟩,false⟩
def block : Block := ⟨0,0,[member],false,true⟩

def fe : Entry := ⟨member.former,.former 0,0⟩
def ce : Entry := ⟨ctor.toConstant,.ctor 0 0,0⟩
def re : Entry := ⟨member.recursor,.recursor 0,1⟩

/-- The typing of the numeral `32` at one stage of the block. -/
def NumTyped (H : Context) : Prop := Core.Check H.1 H.2 num32 N

variable (roles : Roles) (ann : Nat → Option Nat)

/-- What the family reads: the `BitVec` former and the typing of `32` once the block's own types are published over
the family's formation base. -/
structure Needs (G : Context) : Prop where
  bitvec : G.1.constType 280 0 NatWitnessBitVec.formerType 0
  num : ∀ es, NumTyped (withTypes (withColumns G block roles) block roles es)

variable {G : Context}

theorem typeBv {H : Context} (bv : H.1.constType 280 0 NatWitnessBitVec.formerType 0) (nm : NumTyped H) :
    Core.Check H.1 H.2 bv32 (.sort one) :=
  appCheck (Γ := H) (A := N) (B := .sort one) (constAt bv rfl rfl rfl) nm
    (by simp [Expr.lbr,num32,apps,N]) (by decide) ⟨by simp [Expr.lbr,num32,apps,N],rfl⟩

theorem typeF {H : Context} (t : H.1.constType 214 0 formerType 0) : Core.Check H.1 H.2 F (.sort one) :=
  constAt t rfl rfl rfl

theorem formedCtor {H : Context} (bv : H.1.constType 280 0 NatWitnessBitVec.formerType 0) (nm : NumTyped H)
    (t : H.1.constType 214 0 formerType 0) : ∃ k, HasSort H ctorType k :=
  ⟨_,_,piAt (Γ := H) (d := 0) (A := bv32) (B := F) (typeBv bv nm) (typeF t) (.limax_same _)
    (by decide) (by decide) rfl rfl,.inl rfl⟩

theorem typedValue {H : Context} (ct : H.1.constType 325 0 ctorType 0) : Core.Check H.1 H.2 val F :=
  appCheck (Γ := H) (A := bv32) (B := F) (constAt ct rfl rfl rfl) (fvarChecked 2 bv32 rfl) rfl
    (by decide) ⟨rfl,rfl⟩

theorem formerOpen : Opens ann G false 0 formerType [] [] (.sort one) := .nil _ rfl

theorem recFormed {B : Context} (bv : B.1.constType 280 0 NatWitnessBitVec.formerType 0)
    (pw : ∀ es, NumTyped (withTypes B block roles es)) :
    let R := withTypes B block roles block.entries
    ∃ k, Core.Check R.1 R.2 recType (.sort k) := by
  let R := withTypes B block roles block.entries
  have ff : R.1.constType 214 0 formerType 0 := publishedType roles B _ fe (.head _)
  have fc : R.1.constType 325 0 ctorType 0 := publishedType roles B _ ce (.tail _ (.head _))
  have fN : Core.Check R.1 R.2 F (.sort one) := typeF ff
  have mo : Core.Check R.1 R.2 motive motiveTy := fvarChecked 0 motiveTy rfl
  have tyM := piCheck (Γ := R) (A := F) (B := .sort u) fN (baseFull (.check_sort _ ⟨rfl,rfl⟩))
    (w := .max one (.succ u)) (by familyImaxFact) rfl
  have moVal := appCheck (Γ := R) (B := .sort u) mo (typedValue fc) rfl (by decide) ⟨rfl,rfl⟩
  have moMaj := appCheck (Γ := R) (B := .sort u) mo (fvarChecked 2 F rfl) rfl (by decide) ⟨rfl,rfl⟩
  have m := piAt (Γ := R) (d := 2) (typeBv (.inl bv) (pw block.entries)) moVal (.limax_one_l _ rfl)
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
    Core.Infer R.1 R.2 (.app (apps (.const 326 [u]) pre) val) (.app motive val) ∧
    Core.Infer R.1 R.2 (apps minor [x]) (.app motive val) := by
  let R := withTypes G block roles block.entries
  have r : Core.Infer R.1 R.2 (.const 326 [u]) recType :=
    baseFull (.infer_const _ _ 0 _ _ _ rfl (publishedType roles G _ re (.tail _ (.tail _ (.head _))))
      recLevels ⟨rfl,rfl⟩)
  have m := appInfer (Γ := R) (x := motive) r rfl (by decide) ⟨rfl,rfl⟩
  have i := appInfer (Γ := R) (x := minor) m rfl (by decide) ⟨rfl,rfl⟩
  have left := appInfer (Γ := R) (x := val) i rfl (by decide) ⟨rfl,rfl⟩
  have im : Core.Infer R.1 R.2 minor minorTy := baseFull (.infer_fvar _ _ ⟨rfl,rfl⟩)
  exact ⟨left,appInfer (Γ := R) (x := x) im rfl (by decide) ⟨rfl,rfl⟩⟩

theorem ctorOpen (h280 : ann 280 = none) : Opens ann G true 0 ctorType [x] [bv32] F :=
  .pi (A := bv32) (X := bv32) (B := F) (.inl rfl)
    (fun _ => .keep (spine _ [] [num32]) (fun c us eq => by cases eq; simp [h280]))
    (.inl rfl) (.inl rfl) ⟨by decide,by decide⟩
    (by simp [Core.TermScoped,bv32,num32,apps,N,Expr.lbr,Expr.fvb]) rfl
    (.inst_skip _ _ _ rfl (by decide)) (.nil _ rfl)

theorem ordered : LocalsAfter (pre ++ [major]) 0 :=
  .locals_after_snoc pre _ _ _ (by decide) (by decide)
    (.locals_after_snoc [motive] _ _ _ (by decide) (by decide)
      (.locals_after_snoc [] _ _ _ (by decide) (by decide) (.locals_after_nil _)))

theorem fieldOrder : LocalsAfter [x] (arrayFvb pre) :=
  .locals_after_snoc [] _ _ _ (by decide) (by decide) (.locals_after_nil _)

local macro "closeFields" : tactic => `(tactic|
  simp [closable,agrees,close,Example.bind,apps,val,pre,minor,minorTy,motive,motiveTy,major,x,F,C,bv32,num32,N,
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

theorem constructorAdmission {B : Context} (bv : B.1.constType 280 0 NatWitnessBitVec.formerType 0)
    (pw : ∀ es, NumTyped (withTypes B block roles es)) (h280 : ann 280 = none) :
    PlainConstructor ann (withTypes B block roles block.formers)
      (withTypes B block roles block.entries) block member ctor
      [] pre motive minor one false := by
  let R := withTypes B block roles block.formers
  have decl : R.1.constType 214 0 formerType 0 := publishedType roles B _ fe (.head _)
  refine ⟨formedCtor (.inl bv) (pw _) decl,?_⟩
  refine ⟨ctorType,[x],[],[bv32],1,minorTy,[one],.linst_skip _ _ rfl rfl,
    ctorOpen ann h280,rfl,rfl,fieldOrder,?_,rfl,?_,rfl,rfl,minorClosed,ruleClosed,
    rhs,.app (.bvar 1) (.bvar 0),apps minor [x],.app motive val,
    .app motive val,bodyLevels,?_,?_,(equation roles B).1,(equation roles B).2,.inl rfl⟩
  · intro t hT
    change t ∈ [bv32] at hT
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hT
    rcases hT with rfl
    simp only [bv32,num32,apps,List.foldl,N]
    uOccurs
  · intro i t l ht hl
    match i, ht, hl with
    | 0, ht, hl =>
      obtain rfl := Option.some.inj ht
      obtain rfl := Option.some.inj hl
      exact ⟨⟨_,typeBv (.inl bv) (pw _),.inl rfl⟩,.inr leqOne⟩
  · repeat' first | apply LamTail.lam_tail_step | exact .lam_tail_nil _
  · exact plugCorrect _ rfl (.app (.bvar 1) (.bvar 0)) 0 (by decide)

theorem plainMember (s : Needs roles G) (h280 : ann 280 = none) :
    PlainMember roles ann (withColumns G block roles) block member := by
  refine ⟨rfl,rfl,rfl,⟨_,_,baseFull (.check_sort _ ⟨rfl,rfl⟩),.inl rfl⟩,.occurs_leaf _ _ rfl,?_⟩
  refine ⟨one,one,[],[],[minor],0,2,formerType,.sort one,[false],rfl,
    ordered,.linst_skip _ _ rfl rfl,formerOpen ann,.inl rfl,.inl rfl,rfl,rfl,rfl,rfl,?_,
    recClosed,recFormed roles (B := withColumns G block roles) s.bitvec s.num⟩
  intro i c z flag hc hz hf
  cases i with
  | zero =>
    obtain rfl := Option.some.inj hc
    obtain rfl := Option.some.inj hz
    obtain rfl := Option.some.inj hf
    exact constructorAdmission roles ann (B := withColumns G block roles) s.bitvec s.num h280
  | succ i => cases hc

theorem familyStep (s : Needs roles G) (h280 : ann 280 = none) :
    FamilyStep roles ann G block (published roles G block) :=
  FamilyStep.plain member (plainMember roles ann s h280) (by decide) (by decide) rfl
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
def names : Reserved.History := fun i =>
  if i = 0 then some (.str .anonymous "Nat")
  else if i = 31 then some ((ConLeche.Name.str .anonymous "OfNat").str "ofNat")
  else if i = 32 then some (.str .anonymous "instOfNatNat")
  else if i = 280 then some (.str .anonymous "BitVec") else none

theorem blockIdentity : Reserved.blockMatches names block = true := by decide

theorem unprotected : ∀ e ∈ block.entries, e.constant.name ∉ Reserved.protectedNames := by
  intro e he
  change e ∈ [fe,ce,re] at he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl | rfl <;> decide

end VLean.TermAdmission.NatWitnessUInt32
