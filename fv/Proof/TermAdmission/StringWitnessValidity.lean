/- The exported validity predicate for ByteArray. The data witness
   prevents large elimination, even though its second field is a proof. -/
import Proof.TermAdmission.StringWitnessCharPrefix

set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace VLean.TermAdmission.StringWitnessValidity
open Core Core.Admission Core.Families Core.Families.Example CoreSoundness
open Core.Recursive (baseFull)
open NatAddWitness.PProdBlock (piAt publishedType)
open NatLeFamily (constAt fvarChecked)
open CoreSoundness.IotaWitness (spine)

def name : ConLeche.Name := .str (.str .anonymous "ByteArray") "IsValidUTF8"
private abbrev one : Level := .succ .zero
private abbrev pr : Expr := .sort .zero
def byte : Expr := .const 203 []
def chars : Expr := .app (.const 200 [.zero]) (.const 201 [])
def utfData (a : Expr) := Expr.app (.const 363 []) a
def utfEq (a b : Expr) := NatModuloNamedPattern.eq one byte b (utfData a)
def F : Expr := .const 204 []
def C : Expr := .const 205 []

def n0 : Expr := .fvar 0 byte
def atN : Expr := .app F n0
def formerType : Expr := .pi byte pr
def ctorType : Expr := .pi byte (.pi chars (.pi (utfEq (.bvar 0) (.bvar 1)) (.app F (.bvar 2))))
def a : Expr := .fvar 3 chars
def h : Expr := .fvar 4 (utfEq a n0)
def val : Expr := apps C [n0,a,h]
def motiveTy : Expr := .pi atN pr
def motive : Expr := .fvar 1 motiveTy
def minorTy : Expr := close true [h,a] (.app motive val)
def minor : Expr := .fvar 2 minorTy
def major : Expr := .fvar 3 atN
def pre : List Expr := [n0,motive,minor]

def recType : Expr := close true [major,minor,motive,n0] (.app motive major)
def rhs : Expr := close false [h,a,minor,motive,n0] (apps minor [a,h])
def ctor : Constructor := ⟨⟨205,name.str "intro",ctorType⟩,2,rhs⟩
def member : Member := ⟨⟨204,name,formerType⟩,0,[ctor],⟨206,name.str "rec",recType⟩,false⟩
def block : Block := ⟨0,1,[member],false,false⟩
def fe : Entry := ⟨member.former,.former 0,0⟩
def ce : Entry := ⟨ctor.toConstant,.ctor 0 0,0⟩
def re : Entry := ⟨member.recursor,.recursor 0,0⟩

structure Needs (G : Context) : Prop where
  byteTy : G.1.constType 203 0 (.sort one) 0
  list : G.1.constType 200 1 Example.ListStringSlots.formerType 0
  char : G.1.constType 201 0 (.sort one) 0
  eq : G.1.constType 170 1 QuotientPackage.eqType 0
  utf : G.1.constType 363 0 (.pi chars byte) 0

variable {G : Context}

theorem typeByte (s : Needs G) : Core.Check G.1 G.2 byte (.sort one) := constAt s.byteTy rfl rfl rfl
theorem typeChars (s : Needs G) : Core.Check G.1 G.2 chars (.sort one) := by
  have lu : LInstLS (.param 0) [.zero] .zero := .linstls_param _ _ _ (.lget_last [] _ _ rfl)
  have ls : LInstS Example.ListStringSlots.formerType [.zero] (.pi (.sort one) (.sort one)) :=
    .linsts_pi _ _ _ _ _ rfl (.linsts_sort _ _ _ rfl (.linstls_succ _ _ _ lu))
      (.linsts_sort _ _ _ rfl (.linstls_succ _ _ _ lu))
  exact appCheck (Γ := G) (A := .sort one) (B := .sort one)
    (baseFull (.check_const _ _ 0 _ _ _ rfl s.list ls ⟨rfl,rfl⟩)) (constAt s.char rfl rfl rfl)
    rfl (by decide) ⟨rfl,rfl⟩
theorem typeN0 : Core.Check G.1 G.2 n0 byte := fvarChecked 0 byte rfl
theorem typeA : Core.Check G.1 G.2 a chars := fvarChecked 3 chars rfl
theorem typePred (s : Needs G) : Core.Check G.1 G.2 (utfEq a n0) pr := by
  have r : Core.Check G.1 G.2 (utfData a) byte :=
    appCheck (Γ := G) (A := chars) (B := byte) (constAt s.utf rfl rfl rfl) typeA rfl (by decide) ⟨rfl,rfl⟩
  exact NatModuloNamedPattern.typedEq s.eq one (typeByte s) typeN0 r rfl rfl rfl

theorem formedFormer (s : Needs G) : HasSort G formerType one :=
  ⟨_,piCheck (Γ := G) (A := byte) (B := pr) (typeByte s) (baseFull (.check_sort _ ⟨rfl,rfl⟩))
    (.limax_same _) rfl,.inl rfl⟩

theorem formedCtor (s : Needs G) (t : G.1.constType 204 0 formerType 0) : ∃ k, HasSort G ctorType k := by
  have fN : Core.Check G.1 G.2 atN pr :=
    appCheck (Γ := G) (A := byte) (B := pr) (constAt t rfl rfl rfl) typeN0 rfl (by decide) ⟨rfl,rfl⟩
  have th := piAt (Γ := G) (d := 4) (typePred s) fN (.limax_same _) (by decide) (by decide) rfl rfl
  have ta := piAt (Γ := G) (d := 3) (typeChars s) th (.limax_zero_r _) (by decide) (by decide) rfl rfl
  exact ⟨_,_,piAt (Γ := G) (d := 0) (typeByte s) ta (.limax_zero_r _) (by decide) (by decide) rfl rfl,.inl rfl⟩

theorem typedValue (ct : G.1.constType 205 0 ctorType 0) : Core.Check G.1 G.2 val atN := by
  have f1 := appCheck (Γ := G) (A := byte) (B := .pi chars (.pi (utfEq (.bvar 0) (.bvar 1)) (.app F (.bvar 2))))
    (constAt ct rfl rfl rfl) typeN0 rfl (by decide) ⟨rfl,rfl⟩
  have f2 := appCheck (Γ := G) (A := chars) (B := .pi (utfEq (.bvar 0) n0) atN) f1 typeA rfl (by decide) ⟨rfl,rfl⟩
  exact appCheck (Γ := G) (A := utfEq a n0) (B := atN) f2 (fvarChecked 4 (utfEq a n0) rfl)
    rfl (by decide) ⟨rfl,rfl⟩

variable (roles : Roles) (ann : Nat → Option Nat)

theorem formerOpen (h0 : ann 203 = none) : Opens ann G false 0 formerType [n0] [byte] pr :=
  .pi (A := byte) (X := byte) (B := pr) (.inl rfl)
    (fun _ => .keep (spine _ [] []) (fun c us eq => by cases eq; simp [h0]))
    (.inl rfl) (.inl rfl) ⟨by decide,by decide⟩ ⟨trivial,rfl,by decide,trivial⟩ rfl
    (.inst_skip _ _ _ rfl (by decide)) (.nil _ rfl)

theorem recFormed (s : Needs G) :
    let R := withTypes G block roles block.entries
    ∃ k, Core.Check R.1 R.2 recType (.sort k) := by
  let R := withTypes G block roles block.entries
  have ff : R.1.constType 204 0 formerType 0 := publishedType roles G _ fe (.head _)
  have fc : R.1.constType 205 0 ctorType 0 := publishedType roles G _ ce (.tail _ (.head _))
  have nR : Needs R := ⟨.inl s.byteTy,.inl s.list,.inl s.char,.inl s.eq,.inl s.utf⟩
  have fN : Core.Check R.1 R.2 atN pr :=
    appCheck (Γ := R) (A := byte) (B := pr) (constAt ff rfl rfl rfl) typeN0 rfl (by decide) ⟨rfl,rfl⟩
  have mo : Core.Check R.1 R.2 motive motiveTy := fvarChecked 1 motiveTy rfl
  have tyM := piCheck (Γ := R) (A := atN) (B := pr) fN (baseFull (.check_sort _ ⟨rfl,rfl⟩))
    (.limax_zero_l _) rfl
  have moVal := appCheck (Γ := R) (B := pr) mo (typedValue fc) rfl (by decide) ⟨rfl,rfl⟩
  have moMaj := appCheck (Γ := R) (B := pr) mo (fvarChecked 3 atN rfl) rfl (by decide) ⟨rfl,rfl⟩
  have l := piAt (Γ := R) (d := 4) (typePred nR) moVal (.limax_same _) (by decide) (by decide) rfl rfl
  have m := piAt (Γ := R) (d := 3) (typeChars nR) l (.limax_zero_r _) (by decide) (by decide) rfl rfl
  have tail := piAt (Γ := R) (d := 3) fN moMaj (.limax_same _) (by decide) (by decide) rfl rfl
  have mi := piAt (Γ := R) (d := 2) m tail (.limax_same _) (by decide) (by decide) rfl rfl
  have mt := piAt (Γ := R) (d := 1) tyM mi (.limax_zero_r _) (by decide) (by decide) rfl rfl
  exact ⟨_,piAt (Γ := R) (d := 0) (typeByte nR) mt (.limax_zero_r _) (by decide) (by decide) rfl rfl⟩

theorem bodyLevels : LInstS rhs [] rhs := .linsts_skip _ _ rfl rfl

theorem equation (G : Context) :
    let R := withTypes G block roles block.entries
    Core.Infer R.1 R.2 (.app (apps (.const 206 []) pre) val) (.app motive val) ∧
    Core.Infer R.1 R.2 (apps minor [a,h]) (.app motive val) := by
  let R := withTypes G block roles block.entries
  have r : Core.Infer R.1 R.2 (.const 206 []) recType :=
    baseFull (.infer_const _ _ 0 _ _ _ rfl (publishedType roles G _ re (.tail _ (.tail _ (.head _))))
      (.linsts_skip _ _ rfl rfl) ⟨rfl,rfl⟩)
  have p := appInfer (Γ := R) (x := n0) r rfl (by decide) ⟨rfl,rfl⟩
  have m := appInfer (Γ := R) (x := motive) p rfl (by decide) ⟨rfl,rfl⟩
  have i := appInfer (Γ := R) (x := minor) m rfl (by decide) ⟨rfl,rfl⟩
  have left := appInfer (Γ := R) (x := val) i rfl (by decide) ⟨rfl,rfl⟩
  have im : Core.Infer R.1 R.2 minor minorTy := baseFull (.infer_fvar _ _ ⟨rfl,rfl⟩)
  have a₁ := appInfer (Γ := R) (x := a) im rfl (by decide) ⟨rfl,rfl⟩
  exact ⟨left,appInfer (Γ := R) (x := h) a₁ rfl (by decide) ⟨rfl,rfl⟩⟩

theorem ctorOpen (h0 : ann 203 = none) (h200 : ann 200 = none) (h170 : ann 170 = none) :
    Opens ann G true 1 ctorType [n0,a,h] [byte,chars,utfEq a n0] atN := by
  refine .pi (A := byte) (X := byte) (B := .pi chars (.pi (utfEq (.bvar 0) (.bvar 1)) (.app F (.bvar 2))))
    (.inl rfl) (fun _ => .keep (spine _ [] []) (fun c us eq => by cases eq; simp [h0]))
    (.inl rfl) (.inl rfl) ⟨by decide,by decide⟩ ⟨trivial,rfl,by decide,trivial⟩ rfl
    (plugCorrect [n0] rfl _ 0 (by decide)) ?_
  refine .pi (A := chars) (X := chars) (B := .pi (utfEq (.bvar 0) n0) atN)
    (.inl rfl) (fun _ => .keep (spine _ [.zero] [.const 201 []]) (fun c us eq => by cases eq; simp [h200]))
    (.inl rfl) (.inl rfl) ⟨by decide,by decide⟩ ⟨trivial,rfl,by decide,⟨trivial,trivial⟩⟩ rfl
    (plugCorrect [a] rfl _ 0 (by decide)) ?_
  exact .pi (A := utfEq a n0) (X := utfEq a n0) (B := atN) (.inl rfl)
    (fun _ => .keep (spine _ [one] [byte,n0,utfData a]) (fun c us eq => by cases eq; simp [h170]))
    (.inl rfl) (.inl rfl) ⟨by decide,by decide⟩
    (by simp [Core.TermScoped,utfEq,utfData,NatModuloNamedPattern.eq,apps,a,n0,byte,chars,Expr.lbr,Expr.fvb])
    rfl (.inst_skip _ _ _ rfl (by decide)) (.nil _ rfl)

theorem ordered : LocalsAfter (pre ++ [major]) 0 :=
  .locals_after_snoc pre _ _ _ (by decide) (by decide)
    (.locals_after_snoc [n0,motive] _ _ _ (by decide) (by decide)
      (.locals_after_snoc [n0] _ _ _ (by decide) (by decide)
        (.locals_after_snoc [] _ _ _ (by decide) (by decide) (.locals_after_nil _))))

theorem fieldOrder : LocalsAfter [a,h] (arrayFvb pre) :=
  .locals_after_snoc [a] _ _ _ (by decide) (by decide)
    (.locals_after_snoc [] _ _ _ (by decide) (by decide) (.locals_after_nil _))

local macro "closeFields" : tactic => `(tactic|
  simp [closable,agrees,close,Example.bind,apps,val,pre,minor,minorTy,motive,motiveTy,major,a,h,n0,atN,F,C,utfEq,byte,chars,utfData,NatModuloNamedPattern.eq,
    Expr.fvb,Expr.lbr])

theorem minorClosed : ClosePi Abs (.app motive val) [a,h] minorTy :=
  closePis [h,a] _ (by closeFields)
theorem recClosed : ClosePi Abs (.app motive major) (pre ++ [major]) recType :=
  closePis [major,minor,motive,n0] _ (by closeFields)
theorem ruleClosed : CloseLam Abs (apps minor [a,h]) (pre ++ [a,h]) rhs :=
  closeLams [h,a,minor,motive,n0] _ (by closeFields)

local macro "validOccurs" : tactic => `(tactic|
  repeat' first
  | exact .occurs_leaf _ _ rfl
  | exact .occurs_const _ [] _ false (.ind_member_snoc _ _ [] [] false (.ind_member_nil _))
  | exact .occurs_const _ [.zero] _ false (.ind_member_snoc _ _ [] [] false (.ind_member_nil _))
  | exact .occurs_const _ [one] _ false (.ind_member_snoc _ _ [] [] false (.ind_member_nil _))
  | apply Occurs.occurs_app _ _ _ false false
  | apply Occurs.occurs_pi _ _ _ false false)

theorem constructorAdmission (s : Needs G) (h0 : ann 203 = none) (h200 : ann 200 = none) (h170 : ann 170 = none) :
    PlainConstructor ann (withTypes G block roles block.formers)
      (withTypes G block roles block.entries) block member ctor
      [n0] pre motive minor .zero false := by
  let R := withTypes G block roles block.formers
  have nR : Needs R := ⟨.inl s.byteTy,.inl s.list,.inl s.char,.inl s.eq,.inl s.utf⟩
  have decl : R.1.constType 204 0 formerType 0 := publishedType roles G _ fe (.head _)
  refine ⟨formedCtor nR decl,?_⟩
  refine ⟨ctorType,[a,h],[byte],[chars,utfEq a n0],2,minorTy,[one,.zero],.linst_skip _ _ rfl rfl,
    ctorOpen ann h0 h200 h170,rfl,rfl,fieldOrder,?_,rfl,?_,rfl,rfl,minorClosed,ruleClosed,
    rhs,.app (.app (.bvar 2) (.bvar 1)) (.bvar 0),apps minor [a,h],.app motive val,
    .app motive val,bodyLevels,?_,?_,(equation roles G).1,(equation roles G).2,.inl rfl⟩
  · intro t hT
    change t ∈ [byte,chars,utfEq a n0] at hT
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hT
    rcases hT with rfl | rfl | rfl
    · validOccurs
    · validOccurs
    · simp only [utfEq,utfData,NatModuloNamedPattern.eq,apps,List.foldl]
      validOccurs
  · intro i t l ht hl
    match i, ht, hl with
    | 0, ht, hl =>
      obtain rfl := Option.some.inj ht
      obtain rfl := Option.some.inj hl
      exact ⟨⟨_,typeChars nR,.inl rfl⟩,.inl .lz_zero⟩
    | 1, ht, hl =>
      obtain rfl := Option.some.inj ht
      obtain rfl := Option.some.inj hl
      exact ⟨⟨_,typePred nR,.inl rfl⟩,.inl .lz_zero⟩
  · repeat' first | apply LamTail.lam_tail_step | exact .lam_tail_nil _
  · exact plugCorrect _ rfl (.app (.app (.bvar 2) (.bvar 1)) (.bvar 0)) 0 (by decide)

theorem plainMember (s : Needs G) (h0 : ann 203 = none) (h200 : ann 200 = none) (h170 : ann 170 = none) :
    PlainMember roles ann (withColumns G block roles) block member := by
  have nC : Needs (withColumns G block roles) := ⟨s.byteTy,s.list,s.char,s.eq,s.utf⟩
  refine ⟨rfl,rfl,rfl,⟨_,formedFormer nC⟩,?_,?_⟩
  · validOccurs
  refine ⟨.zero,.zero,[n0],[byte],[minor],1,3,formerType,pr,[false],rfl,
    ordered,.linst_skip _ _ rfl rfl,formerOpen ann h0,.inl rfl,.inl rfl,rfl,rfl,rfl,rfl,?_,
    recClosed,recFormed roles nC⟩
  intro i c z flag hc hz hf
  cases i with
  | zero =>
    obtain rfl := Option.some.inj hc
    obtain rfl := Option.some.inj hz
    obtain rfl := Option.some.inj hf
    exact constructorAdmission roles ann nC h0 h200 h170
  | succ i => cases hc

theorem familyStep (s : Needs G) (h0 : ann 203 = none) (h200 : ann 200 = none) (h170 : ann 170 = none) :
    FamilyStep roles ann G block (published roles G block) :=
  FamilyStep.plain member (plainMember roles ann s h0 h200 h170) (by decide) (by decide) rfl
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



def names : Reserved.History := fun
  | 170 => some ConLeche.eqName
  | 200 => some ConLeche.listName
  | 201 => some ConLeche.charName
  | 203 => some (.str .anonymous "ByteArray")
  | 363 => some (ConLeche.listName.str "utf8Encode")
  | _ => none

theorem blockIdentity : Reserved.blockMatches names block = true := by decide

end VLean.TermAdmission.StringWitnessValidity
