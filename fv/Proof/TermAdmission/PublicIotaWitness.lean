import Proof.TermAdmission.PublicModelWitnesses
import Proof.TermAdmission.ReservedEquality
import Proof.Families.Enumeration
import ConLeche.Semantics.IsModelBasis

/- A closed recursor application of a user enum declared after canonical Eq, read
through every public model.

The history declares reserved Eq at slots 0 to 2 and a two-constructor user
inductive Choice at slots 3 to 6 (former, left, right, rec). Choice is admitted
by the direct certificate of `Proof.Families.Enumeration`, copied here at the
shifted slots in `ShiftedChoice`. In any public model of the translated records,
`Choice.rec.{1} (fun _ => Choice) right left` sends `left` to `right` and `right`
to `left`. The proof reads the stored recursor's ι equation (`iotaEqOf`, computed
by the kernel), instantiates its Pi at the motive and both minors, and turns the
resulting member of `Eq` into an equality by `IsModel.eq_eqv`, whose `DeclaresEq`
premise comes from the translated Eq records. The motive lands in `Sort 1`, so the
values are data and not proofs. `soundnessStandard` supplies a model. -/
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace VLean.Core.Families.Example.ShiftedChoice
open CoreSoundness
open Core.Recursive (baseFull)

def typeSort := Level.succ .zero
def motiveLevel := Level.param 0
def choice := Expr.const 3 []
def left := Expr.const 4 []
def right := Expr.const 5 []
def motiveType := Expr.pi choice (.sort motiveLevel)
def motive := Expr.fvar 0 motiveType
def leftMinor := Expr.fvar 1 (.app motive left)
def rightMinor := Expr.fvar 2 (.app motive right)
def major := Expr.fvar 3 choice
def pre := [motive,leftMinor,rightMinor]

def recTy := Expr.pi motiveType (.pi (.app (.bvar 0) left) (.pi (.app (.bvar 1) right)
  (.pi choice (.app (.bvar 3) (.bvar 0)))))
def rhs (i : Nat) := Expr.lam motiveType (.lam (.app (.bvar 0) left)
  (.lam (.app (.bvar 1) right) (.bvar i)))

def exampleName (bool : Bool) := if bool then ConLeche.boolName else .str .anonymous "Choice"
def exampleLeft (bool : Bool) : Constructor :=
  ⟨⟨4,.str (exampleName bool) (if bool then "false" else "left"),choice⟩,0,rhs 1⟩
def exampleRight (bool : Bool) : Constructor :=
  ⟨⟨5,.str (exampleName bool) (if bool then "true" else "right"),choice⟩,0,rhs 0⟩
def exampleMember (bool : Bool) : Member :=
  ⟨⟨3,exampleName bool,.sort typeSort⟩,0,[exampleLeft bool,exampleRight bool],
    ⟨6,.str (exampleName bool) "rec",recTy⟩,false⟩
def exampleBlock (bool : Bool) : Block := ⟨0,0,[exampleMember bool],false,true⟩

abbrev name := exampleName false
abbrev leftCtor := exampleLeft false
abbrev rightCtor := exampleRight false
abbrev member := exampleMember false
abbrev block := exampleBlock false
def roles : Roles := fun _ _ => none

variable {Γ : Context}

private theorem fromType {k : Nat} {t : Expr} (hit : Γ.1.constType k 0 t 0)
    (fv : t.fvb = 0) (lv : exprLpb t = 0) (cl : t.lbr = 0) :
    Core.Check Γ.1 Γ.2 (.const k []) t :=
  baseFull (.check_const _ _ 0 _ _ _ rfl hit (.linsts_skip _ _ fv lv) ⟨rfl,cl⟩)

private theorem sortRecursor (former : Core.Check Γ.1 Γ.2 choice (.sort typeSort))
    (l : Core.Check Γ.1 Γ.2 left choice) (r : Core.Check Γ.1 Γ.2 right choice) :
    ∃ u, Core.Check Γ.1 Γ.2 recTy (.sort u) := by
  have motiveSort := piCheck (Γ := Γ) (A := choice) (B := .sort motiveLevel) former
    (baseFull (.check_sort motiveLevel ⟨rfl,rfl⟩)) (w := .max typeSort (.succ motiveLevel)) (by familyImaxFact) rfl
  have motiveCheck : Core.Check Γ.1 Γ.2 motive motiveType :=
    baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have applied {x : Expr} (hx : Core.Check Γ.1 Γ.2 x choice) (closed : x.lbr = 0) :
      Core.Check Γ.1 Γ.2 (.app motive x) (.sort motiveLevel) :=
    appCheck (Γ := Γ) (B := .sort motiveLevel) motiveCheck hx closed (by decide)
      ⟨by simp [Expr.lbr,motive,closed],rfl⟩
  have cod : Core.Check Γ.1 Γ.2 (.pi choice (.app motive (.bvar 0))) (.sort motiveLevel) :=
    piCheck (Γ := Γ) (B := .app motive (.bvar 0)) former
      (applied (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) rfl) (.limax_one_l _ rfl) rfl
  -- In this Pi the motive is the only free variable. Its fresh major has
  -- depth one; the depths used by local typechecking need not equal major's.
  have rightPi : Core.Check Γ.1 Γ.2
      (.pi (.app motive right) (.pi choice (.app motive (.bvar 0)))) (.sort motiveLevel) :=
    piCheck (Γ := Γ) (B := .pi choice (.app motive (.bvar 0))) (applied r rfl) cod (.limax_same _) rfl
  have leftPi : Core.Check Γ.1 Γ.2
      (.pi (.app motive left) (.pi (.app motive right) (.pi choice (.app motive (.bvar 0)))))
      (.sort motiveLevel) :=
    piCheck (Γ := Γ) (B := .pi (.app motive right) (.pi choice (.app motive (.bvar 0))))
      (applied l rfl) rightPi (.limax_same _) rfl
  exact ⟨_, piCheck (Γ := Γ) (A := motiveType)
    (B := .pi (.app (.bvar 0) left) (.pi (.app (.bvar 1) right)
      (.pi choice (.app (.bvar 3) (.bvar 0)))))
    motiveSort leftPi (w := .imax (.max typeSort (.succ motiveLevel)) motiveLevel) (by familyImaxFact) rfl⟩

private theorem staged (isBool : Bool) (classify : Roles) (Γ : Context) {es : List Entry} (e : Entry) (h : e ∈ es) :
    (withTypes Γ (exampleBlock isBool) classify es).1.constType e.constant.index e.universes e.constant.type 0 :=
  Or.inr ⟨e,h,rfl,rfl,rfl⟩

private def formerEntry (isBool : Bool) : Entry := ⟨(exampleMember isBool).former,.former 0,0⟩
private def leftEntry (isBool : Bool) : Entry := ⟨(exampleLeft isBool).toConstant,.ctor 0 0,0⟩
private def rightEntry (isBool : Bool) : Entry := ⟨(exampleRight isBool).toConstant,.ctor 0 1,0⟩
private def recEntry (isBool : Bool) : Entry := ⟨(exampleMember isBool).recursor,.recursor 0,1⟩

private theorem recursorFormed (isBool : Bool) (classify : Roles) (Γ : Context) :
    let ΓC := withTypes Γ (exampleBlock isBool) classify (exampleBlock isBool).entries
    ∃ u, Core.Check ΓC.1 ΓC.2 recTy (.sort u) := by
  apply sortRecursor
  · exact fromType (staged isBool classify Γ (formerEntry isBool) (.head _)) rfl rfl rfl
  · exact fromType (staged isBool classify Γ (leftEntry isBool) (.tail _ (.head _))) rfl rfl rfl
  · exact fromType (staged isBool classify Γ (rightEntry isBool) (.tail _ (.tail _ (.head _)))) rfl rfl rfl

private theorem closedRecursor :
    ClosePi Abs (.app motive major) (pre ++ [major]) recTy :=
  closePis [major,rightMinor,leftMinor,motive] _ (by
    simp [closable,agrees,close,bind,major,leftMinor,rightMinor,motive,motiveType,choice,left,right,Expr.lbr,Expr.fvb])

private theorem ordered : LocalsAfter (pre ++ [major]) 0 :=
  .locals_after_snoc pre _ _ _ (by decide) (by decide)
    (.locals_after_snoc [motive,leftMinor] _ _ _ (by decide) (by decide)
      (.locals_after_snoc [motive] _ _ _ (by decide) (by decide)
        (.locals_after_snoc [] _ _ _ (by decide) (by decide) (.locals_after_nil _))))

private theorem leftRule : CloseLam Abs leftMinor pre (rhs 1) :=
  closeLams [rightMinor,leftMinor,motive] _ (by
    simp [closable,agrees,close,bind,leftMinor,rightMinor,motive,motiveType,choice,left,right,Expr.lbr,Expr.fvb])
private theorem rightRule : CloseLam Abs rightMinor pre (rhs 0) :=
  closeLams [rightMinor,leftMinor,motive] _ (by
    simp [closable,agrees,close,bind,leftMinor,rightMinor,motive,motiveType,choice,left,right,Expr.lbr,Expr.fvb])

private theorem levelId : LInstLS motiveLevel [motiveLevel] motiveLevel :=
  .linstls_param 0 _ _ (.lget_last [] _ _ rfl)

private theorem motiveLevels : LInstS motiveType [motiveLevel] motiveType :=
  .linsts_pi _ _ _ _ _ rfl (.linsts_skip _ _ rfl rfl) (.linsts_sort _ _ _ rfl levelId)

private theorem recLevels : LInstS recTy [motiveLevel] recTy :=
  .linsts_pi _ _ _ _ _ rfl motiveLevels (.linsts_skip _ _ rfl rfl)

private theorem ruleLevels (i : Nat) : LInstS (rhs i) [motiveLevel] (rhs i) :=
  .linsts_lam _ _ _ _ _ rfl motiveLevels (.linsts_skip _ _ rfl rfl)

private theorem recApplied (isBool : Bool) (classify : Roles) (Γ : Context) :
    let ΓR := withTypes Γ (exampleBlock isBool) classify (exampleBlock isBool).entries
    Core.Infer ΓR.1 ΓR.2 (apps (.const 6 [motiveLevel]) pre) (.pi choice (.app motive (.bvar 0))) := by
  let ΓR := withTypes Γ (exampleBlock isBool) classify (exampleBlock isBool).entries
  have head : Core.Infer ΓR.1 ΓR.2 (.const 6 [motiveLevel]) recTy :=
    baseFull (.infer_const _ _ 0 _ _ _ rfl
      (staged isBool classify Γ (recEntry isBool) (.tail _ (.tail _ (.tail _ (.head _))))) recLevels ⟨rfl,rfl⟩)
  have f := appInfer (Γ := ΓR) (x := motive) (A := motiveType)
    (B := .pi (.app (.bvar 0) left) (.pi (.app (.bvar 1) right) (.pi choice (.app (.bvar 3) (.bvar 0)))))
    head rfl (by decide) ⟨rfl,rfl⟩
  have g := appInfer (Γ := ΓR) (x := leftMinor) (A := .app motive left)
    (B := .pi (.app motive right) (.pi choice (.app motive (.bvar 0)))) f rfl (by decide) ⟨rfl,rfl⟩
  exact appInfer (Γ := ΓR) (x := rightMinor) (A := .app motive right)
    (B := .pi choice (.app motive (.bvar 0))) g rfl (by decide) ⟨rfl,rfl⟩

private theorem ruleTail (i : Nat) : LamTail (rhs i) 3 (.bvar i) :=
  .lam_tail_step _ _ _ _ (.lam_tail_step _ _ _ _ (.lam_tail_step _ _ _ _ (.lam_tail_nil _)))

private theorem minorRule (isBool : Bool) (classify : Roles) (annotations : Nat → Option Nat) (Γ : Context)
    (c : Constructor) (d i : Nat) (t : Expr)
    (typeEq : c.type = choice) (noFields : c.numFields = 0)
    (binderType : t = .app motive (.const c.index []))
    (ruleEq : c.rhs = rhs i) (closes : CloseLam Abs (.fvar d t) pre (rhs i))
    (selects : pre.reverse[i]? = some (.fvar d t)) :
    PlainConstructor annotations (withTypes Γ (exampleBlock isBool) classify (exampleBlock isBool).formers)
      (withTypes Γ (exampleBlock isBool) classify (exampleBlock isBool).entries) (exampleBlock isBool) (exampleMember isBool) c [] pre motive (.fvar d t) typeSort true := by
  let branchTy := Expr.app motive (.const c.index [])
  subst t
  constructor
  · rw [typeEq]
    exact ⟨_,_, fromType (staged isBool classify Γ (formerEntry isBool) (.head _)) rfl rfl rfl, Or.inl rfl⟩
  · refine ⟨choice,[],[],[],d,_,[],?_,.nil _ rfl,rfl,noFields.symm,.locals_after_nil _,?_,rfl,?_,
      rfl,rfl,.close_pi_nil _ rfl,?_,rhs i,.bvar i,.fvar d branchTy,branchTy,branchTy,?_,ruleTail i,?_,?_,?_,Or.inl rfl⟩
    · rw [typeEq]
      exact .linst_skip _ _ rfl rfl
    · simp
    · simp
    · exact ruleEq.symm ▸ closes
    · exact ruleEq.symm ▸ ruleLevels i
    · exact .inst_var i _ _ 0 rfl (Nat.zero_le _) (by
        have := (List.getElem?_eq_some_iff.mp selects).1
        simpa using this) (by simpa using atIndex selects)
    · exact appInfer (Γ := withTypes Γ (exampleBlock isBool) classify (exampleBlock isBool).entries) (A := choice) (B := .app motive (.bvar 0))
        (recApplied isBool classify Γ) rfl (by decide) ⟨rfl,rfl⟩
    · exact baseFull (.infer_fvar _ _ ⟨rfl,rfl⟩)

theorem exampleAdmission (isBool : Bool) (classify : Roles) (annotations : Nat → Option Nat) (base : Context) :
    let b := exampleBlock isBool
    ∃ m : Member, PlainMember classify annotations (withColumns base b classify) b m ∧
      (b.entries.map (·.constant.index)).Nodup ∧ (b.entries.map (·.constant.name)).Nodup ∧
      m.recursor.name = .str m.former.name "rec" ∧
      (∀ e ∈ b.entries, Closed e.universes e.constant.type) ∧
      ∀ c ∈ m.ctors, Closed (b.numUniverses + b.large.toNat) c.rhs := by
  let Γ := withColumns base (exampleBlock isBool) classify
  refine ⟨exampleMember isBool,?_,?_,?_,?_,?_,?_⟩
  · refine ⟨rfl,rfl,rfl,?_,.occurs_leaf _ _ rfl,?_⟩
    · exact ⟨_,_,baseFull (.check_sort _ ⟨rfl,rfl⟩),Or.inl rfl⟩
    · refine ⟨typeSort,typeSort,[],[],[leftMinor,rightMinor],0,3,.sort typeSort,.sort typeSort,
        [true,true],rfl,ordered,.linst_skip _ _ rfl rfl,.nil _ rfl,Or.inl rfl,Or.inl rfl,
        rfl,rfl,rfl,rfl,?_,closedRecursor,recursorFormed isBool classify Γ⟩
      intro i c x flag hc hx hf
      cases i with
      | zero =>
        obtain rfl := Option.some.inj hc
        obtain rfl := Option.some.inj hx
        obtain rfl := Option.some.inj hf
        exact minorRule isBool classify annotations Γ (exampleLeft isBool) 1 1 _ rfl rfl rfl rfl leftRule rfl
      | succ i =>
        cases i with
        | zero =>
          obtain rfl := Option.some.inj hc
          obtain rfl := Option.some.inj hx
          obtain rfl := Option.some.inj hf
          exact minorRule isBool classify annotations Γ (exampleRight isBool) 2 0 _ rfl rfl rfl rfl rightRule rfl
        | succ i => cases hc
  · cases isBool <;> decide
  · cases isBool <;> decide
  · rfl
  · intro e he
    change e ∈ [(formerEntry isBool),(leftEntry isBool),(rightEntry isBool),(recEntry isBool)] at he
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> exact ⟨rfl,rfl,by cases isBool <;> decide⟩
  · intro c hc
    change c ∈ [(exampleLeft isBool),(exampleRight isBool)] at hc
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hc
    rcases hc with rfl | rfl <;> exact ⟨rfl,rfl,by cases isBool <;> decide⟩

/-- The same two-constructor declaration exercises the distinct direct
certificate, including its per-equation openings. -/
theorem exampleDirectCertificate (isBool : Bool) (classify : Roles) (annotations : Nat → Option Nat) (base : Context) :
    DirectMember classify annotations (withColumns base (exampleBlock isBool) classify)
      (exampleBlock isBool) (exampleMember isBool) := by
  let Γ := withColumns base (exampleBlock isBool) classify
  refine ⟨rfl,rfl,rfl,rfl,by cases isBool <;> decide,?_⟩
  let leftType := Expr.app (.bvar 0) left
  let rightType := Expr.app (.bvar 1) right
  refine ⟨typeSort,[leftType,rightType],rfl,Or.inl ⟨.lp_succ _,rfl,rfl⟩,⟨rfl,rfl,recursorFormed isBool classify Γ⟩,?_⟩
  have one (c : Constructor) (j d k : Nat) (t : Expr) (minor : Expr)
      (ty : c.type = choice) (noFields : c.numFields = 0)
      (binderType : t = .app motive (.const c.index []))
      (ruleEq : c.rhs = rhs k) (closes : CloseLam Abs (.fvar d t) pre (rhs k))
      (selects : pre.reverse[k]? = some (.fvar d t))
      (minorEq : minor = directMinor (.const c.index []) j none)
      (lambdaShape : LamPrefix (exampleMember isBool).recursor.type c.rhs 3 (directMinorBody 2 j none)) :
      DirectConstructor annotations Γ (withTypes Γ (exampleBlock isBool) classify (exampleBlock isBool).entries)
        (exampleBlock isBool) (exampleMember isBool) typeSort j c minor := by
    refine ⟨⟨none,.nullary noFields ty,minorEq,lambdaShape⟩,pre,[],.fvar d t,⟨rfl,noFields.symm,?_,?_,?_⟩⟩
    · exact .locals_after_snoc [motive,leftMinor] _ _ _ (by decide) (by decide)
        (.locals_after_snoc [motive] _ _ _ (by decide) (by decide)
          (.locals_after_snoc [] _ _ _ (by decide) (by decide) (.locals_after_nil _)))
    · exact ruleEq.symm ▸ closes
    · obtain ⟨_,fields,_,_,_,_,_,_,_,_,count,_,_,_,_,_,_,_,_,check⟩ :=
        (minorRule isBool classify annotations Γ c d k t ty noFields binderType ruleEq closes selects).shape
      have empty := List.length_eq_zero_iff.mp (count.trans noFields)
      exact ⟨by simpa only [empty,List.append_nil,List.nil_append] using check⟩
  intro j c minor hc hm
  cases j with
  | zero =>
    obtain rfl := Option.some.inj hc
    obtain rfl := Option.some.inj hm
    exact one (exampleLeft isBool) 0 1 1 _ leftType rfl rfl rfl rfl leftRule rfl rfl
      (.lam_prefix_step _ _ _ _ _ (.lam_prefix_step _ _ _ _ _
        (.lam_prefix_step _ _ _ _ _ (.lam_prefix_nil _ _))))
  | succ j =>
    cases j with
    | zero =>
      obtain rfl := Option.some.inj hc
      obtain rfl := Option.some.inj hm
      exact one (exampleRight isBool) 1 2 0 _ rightType rfl rfl rfl rfl rightRule rfl rfl
        (.lam_prefix_step _ _ _ _ _ (.lam_prefix_step _ _ _ _ _
          (.lam_prefix_step _ _ _ _ _ (.lam_prefix_nil _ _))))
    | succ j => simp [exampleMember] at hc

theorem exampleDirectAdmission (isBool : Bool) (classify : Roles) (annotations : Nat → Option Nat) (Γ : Context) :
    FamilyStep classify annotations Γ (exampleBlock isBool) (published classify Γ (exampleBlock isBool)) :=
  .direct (exampleMember isBool) (exampleDirectCertificate isBool classify annotations Γ)
    (by cases isBool <;> decide) (by cases isBool <;> decide) rfl (by
      intro e he
      change e ∈ [formerEntry isBool,leftEntry isBool,rightEntry isBool,recEntry isBool] at he
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
      rcases he with rfl | rfl | rfl | rfl <;> exact ⟨rfl,rfl,by cases isBool <;> decide⟩)


end VLean.Core.Families.Example.ShiftedChoice

namespace VLean.TermAdmission.PublicIotaWitness
open Core Core.Admission Core.Families CoreSoundness
open Core.Families.Example

abbrev eqBlock := Core.Families.Example.Equality.block
abbrev choiceBlock := ShiftedChoice.exampleBlock false
abbrev choiceMember := ShiftedChoice.exampleMember false
abbrev afterEq := published (Reserved.roles (canonical [])) empty eqBlock
abbrev afterChoice := published (Reserved.roles (canonical [.family eqBlock])) afterEq choiceBlock

/-- Only slots 0, 1 and 2 carry types after Eq. -/
theorem freshAfterEq (i : Nat) (high : 2 < i) : Fresh afterEq i := by
  rintro n t q (old | ⟨e,he,eq,_,_⟩)
  · exact old.elim
  · change e ∈ [_,_,_] at he
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
    rcases he with rfl | rfl | rfl <;> (subst eq; exact absurd high (by decide))

theorem unprotected : ∀ e ∈ choiceBlock.entries, e.constant.name ∉ Reserved.protectedNames := by
  intro e mem
  change e ∈ [_,_,_,_] at mem
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl <;> decide

theorem reaches : Admits [.family choiceBlock,.family eqBlock] afterChoice :=
  .family ReservedEquality.reaches (by
      intro e he
      change e ∈ [_,_,_,_] at he
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
      rcases he with rfl | rfl | rfl | rfl <;> exact freshAfterEq _ (by decide))
    (by unfold NewNames; decide) (fun e he pin => (unprotected e he pin).elim)
    (ShiftedChoice.exampleDirectAdmission false _ _ _)

end VLean.TermAdmission.PublicIotaWitness

namespace VLean.TermAdmission.PublicIotaWitness
open Core Core.Admission Core.Families CoreSoundness

def history : List Declaration := [.family choiceBlock,.family eqBlock]

/-- The public records of the history: Eq, Eq.refl, Eq.rec, Choice, Choice.left,
Choice.right, Choice.rec, in this order. -/
abbrev records : List ConLeche.ConstantInfo := ConLeche.constantsOf (translate history)

theorem records_length : records.length = 7 := rfl

private def p0 : ConLeche.Name := .num .anonymous 0
private def p1 : ConLeche.Name := .num .anonymous 1

theorem declaresEq : ConLeche.DeclaresEq (· ∈ records) := by
  refine ⟨⟨p0,records[0]'(by rw [records_length]; decide),List.getElem_mem _,rfl⟩,
    ⟨p0,records[1]'(by rw [records_length]; decide),List.getElem_mem _,rfl⟩,
    ⟨p0,p1,?_,records[2]'(by rw [records_length]; decide),List.getElem_mem _,rfl⟩⟩
  decide


/-! ### The records of Choice -/

def choiceN : ConLeche.Name := .str .anonymous "Choice"
def leftN : ConLeche.Name := choiceN.str "left"
def rightN : ConLeche.Name := choiceN.str "right"
def recN : ConLeche.Name := choiceN.str "rec"

abbrev CE := ConLeche.Expr
abbrev CL := ConLeche.Level

def ch : CE := .const choiceN []
def lf : CE := .const leftN []
def rt : CE := .const rightN []
def lvl : CL := .param p0
def motiveType : CE := .forallE ch (.sort lvl)
def recType : CE :=
  .forallE motiveType (.forallE (.app (.bvar 0) lf) (.forallE (.app (.bvar 1) rt)
    (.forallE ch (.app (.bvar 3) (.bvar 0)))))

theorem hasFormer : ConLeche.HasConstant (· ∈ records) choiceN [] (.sort (.succ .zero)) :=
  ⟨records[3]'(by rw [records_length]; decide),List.getElem_mem _,rfl⟩
theorem hasLeft : ConLeche.HasConstant (· ∈ records) leftN [] ch :=
  ⟨records[4]'(by rw [records_length]; decide),List.getElem_mem _,rfl⟩
theorem hasRight : ConLeche.HasConstant (· ∈ records) rightN [] ch :=
  ⟨records[5]'(by rw [records_length]; decide),List.getElem_mem _,rfl⟩
theorem hasRec : ConLeche.HasConstant (· ∈ records) recN [p0] recType :=
  ⟨records[6]'(by rw [records_length]; decide),List.getElem_mem _,rfl⟩

/-- The two stored rules of `Choice.rec`: the first minor premise on `left`, the
second on `right`. -/
def rhsLeft : CE := .lam motiveType (.lam (.app (.bvar 0) lf) (.lam (.app (.bvar 1) rt) (.bvar 1)))
def rhsRight : CE := .lam motiveType (.lam (.app (.bvar 0) lf) (.lam (.app (.bvar 1) rt) (.bvar 0)))

def choiceRec : ConLeche.ConstantInfo :=
  .recInfo ⟨recN,[p0],recType⟩ 3 3 false
    [⟨leftN,0,.plain,rhsLeft⟩,⟨rightN,0,.plain,rhsRight⟩]

theorem choiceRec_mem : choiceRec ∈ records :=
  List.mem_of_getElem? (i := 6) rfl

/-- The ι equation read off the stored recursor, by computation. -/
def iotaStatement (ctor : CE) (rhs : CE) : CE :=
  .forallE motiveType (.forallE (.app (.bvar 0) lf) (.forallE (.app (.bvar 1) rt)
    (.app (.app (.app (.const ConLeche.eqName [lvl]) (.app (.bvar 2) ctor))
      (.app (.app (.app (.app (.const recN [lvl]) (.bvar 2)) (.bvar 1)) (.bvar 0)) ctor))
      (.app (.app (.app rhs (.bvar 2)) (.bvar 1)) (.bvar 0)))))

theorem iotaLeft : ConLeche.iotaEqOf ⟨recN,[p0],recType⟩ 3 3 0 ⟨leftN,0,.plain,rhsLeft⟩ =
    some (iotaStatement lf rhsLeft) := by decide
theorem iotaRight : ConLeche.iotaEqOf ⟨recN,[p0],recType⟩ 3 3 1 ⟨rightN,0,.plain,rhsRight⟩ =
    some (iotaStatement rt rhsRight) := by decide


open ConLeche.SetTheory ConLeche.SetModel in
/-- The typing clauses of the former and the constructors. -/
theorem choiceFacts (V : Type _) [ConLeche.SetTheory V] {model : ConLeche.Name → List Nat → V}
    (hm : ConLeche.IsModel V model (· ∈ records)) :
    model choiceN [] ∈ˢ (univ 1 : V) ∧ model leftN [] ∈ˢ model choiceN [] ∧
      model rightN [] ∈ˢ model choiceN [] := by
  refine ⟨?_,?_,?_⟩
  · have := hm.mem_of_hasRecord hasFormer [] rfl
    simpa [ConLeche.Expr.eval, ConLeche.Level.eval] using this
  · have := hm.mem_of_hasRecord hasLeft [] rfl
    simpa [ConLeche.Expr.eval, ch] using this
  · have := hm.mem_of_hasRecord hasRight [] rfl
    simpa [ConLeche.Expr.eval, ch] using this

open ConLeche.SetTheory ConLeche.SetModel in
/-- **The recursor at a constant motive.** For any `B` in the universe `u` and minors `b₁ b₂ ∈ B`,
`Choice.rec.{u} (fun _ => B) b₁ b₂` takes the constructor `cn` to its own minor `b`. The proof
reads the stored rule's ι equation and turns its member of `Eq` into an equality. -/
theorem recGen (V : Type _) [ConLeche.SetTheory V] {model : ConLeche.Name → List Nat → V}
    (hm : ConLeche.IsModel V model (· ∈ records)) (u : Nat) (B b₁ b₂ : V)
    (hB : B ∈ˢ (univ u : V)) (h₁ : b₁ ∈ˢ B) (h₂ : b₂ ∈ˢ B)
    (i : Nat) (cn : ConLeche.Name) (rhs : CE) (b : V)
    (shape : (i = 0 ∧ cn = leftN ∧ rhs = rhsLeft ∧ b = b₁) ∨
      (i = 1 ∧ cn = rightN ∧ rhs = rhsRight ∧ b = b₂))
    (hc : model cn [] ∈ˢ model choiceN []) :
    let motive : V := lamV (model choiceN []) fun _ => B
    app (app (app (app (model recN [u]) motive) b₁) b₂) (model cn []) = b := by
  intro motive
  obtain ⟨-,L,R⟩ := choiceFacts V hm
  have hmot : motive ∈ˢ piV (model choiceN []) (fun _ => (univ u : V)) :=
    lamV_mem (fun _ _ => hB) (fun _ _ => IsTy_of_mem_univ (univ_mem_univ u))
  have T := hm.mem_of_hasRecord hasRec [u] rfl
  simp only [recType, motiveType, ch, lf, rt, lvl, ConLeche.Expr.eval, ConLeche.Level.eval, ConLeche.Level.assign,
    ConLeche.push, List.map_nil, List.map_cons, p0, ite_true] at T
  have e1 : app motive (model leftN []) = B := app_lamV L
  have e2 : app motive (model rightN []) = B := app_lamV R
  have ec : app motive (model cn []) = B := app_lamV hc
  have T1 := app_mem_piV T hmot
  rw [e1] at T1
  have T2 := app_mem_piV T1 h₁
  rw [e2] at T2
  have T3 := app_mem_piV T2 h₂
  have T4 := app_mem_piV T3 hc
  rw [ec] at T4
  have b₁' : b₁ ∈ˢ app motive (model leftN []) := by rw [e1]; exact h₁
  have b₂' : b₂ ∈ˢ app motive (model rightN []) := by rw [e2]; exact h₂
  have lv : ConLeche.Level.assign choiceRec.toConstantVal.levelParams [u] (ConLeche.Name.anonymous.num 0) = u := by
    simp [choiceRec,ConLeche.ConstantInfo.toConstantVal,ConLeche.Level.assign,p0]
  have hb : b ∈ˢ B := by rcases shape with ⟨-,-,-,rfl⟩ | ⟨-,-,-,rfl⟩ <;> assumption
  have rule : ([⟨leftN,0,.plain,rhsLeft⟩,⟨rightN,0,.plain,rhsRight⟩] : List ConLeche.RecRule)[i]? =
      some ⟨cn,0,.plain,rhs⟩ := by
    rcases shape with ⟨rfl,rfl,rfl,-⟩ | ⟨rfl,rfl,rfl,-⟩ <;> rfl
  have iota : ConLeche.iotaEqOf ⟨recN,[p0],recType⟩ 3 3 i ⟨cn,0,.plain,rhs⟩ =
      some (iotaStatement (.const cn []) rhs) := by
    rcases shape with ⟨rfl,rfl,rfl,-⟩ | ⟨rfl,rfl,rfl,-⟩ <;> first | exact iotaLeft | exact iotaRight
  obtain ⟨x,hx⟩ := (hm choiceRec choiceRec_mem [u] rfl).2 i _ rule _ iota
  rcases shape with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ <;>
  · simp only [iotaStatement, motiveType, ch, lf, rt, lvl, rhsLeft, rhsRight, ConLeche.Expr.eval,
      ConLeche.Level.eval, ConLeche.Level.assign, ConLeche.push, List.map_nil, List.map_cons, p0,
      ite_true] at hx
    rw [lv] at hx
    have h1 := app_mem_piV hx hmot
    have h2 := app_mem_piV h1 b₁'
    have h3 := app_mem_piV h2 b₂'
    simp only [e1, e2, app_lamV hmot, app_lamV h₁, app_lamV h₂] at h3
    rw [hm.eq_eqv declaresEq hB T4 hb] at h3
    exact eq_of_mem_eqv h3

open ConLeche.SetTheory ConLeche.SetModel in
/-- The constructors are distinct in every public model. -/
theorem constructors_ne (V : Type _) [ConLeche.SetTheory V] {model : ConLeche.Name → List Nat → V}
    (hm : ConLeche.IsModel V model (· ∈ records)) : model leftN [] ≠ model rightN [] := by
  intro same
  obtain ⟨-,L,R⟩ := choiceFacts V hm
  have B : (univ 0 : V) ∈ˢ univ 1 := univ_mem_univ 0
  have z : (empty : V) ∈ˢ univ 0 := empty_mem_univ 0
  have o : (unitSet : V) ∈ˢ univ 0 := unitSet_mem_univ 0
  have l := recGen V hm 1 (univ 0) empty unitSet B z o 0 leftN rhsLeft empty (.inl ⟨rfl,rfl,rfl,rfl⟩) L
  have r := recGen V hm 1 (univ 0) empty unitSet B z o 1 rightN rhsRight unitSet (.inr ⟨rfl,rfl,rfl,rfl⟩) R
  rw [same] at l
  exact not_mem_empty _ ((l.symm.trans r) ▸ pt_mem_unitSet)

theorem covered : ∀ d ∈ history, Covered d := by
  intro d mem
  change d ∈ [Declaration.family choiceBlock,.family eqBlock] at mem
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
  rcases mem with rfl | rfl
  · exact .inl unprotected
  · exact .inr (.inl ⟨rfl,Core.Families.Example.Equality.member,.head _,.inl rfl⟩)

theorem standard : StandardAxiomsOnly history := by
  intro later p prior eq
  have mem : Declaration.point p ∈ history := eq ▸ List.mem_append_right _ (List.mem_cons_self ..)
  change Declaration.point p ∈ [Declaration.family choiceBlock,.family eqBlock] at mem
  simp at mem

open ConLeche.SetTheory ConLeche.SetModel in
/-- A closed recursor application on the constructor of a user enum declared after canonical
Eq. The motive `fun _ => Choice` is into `Sort 1`, so the values are data, not proofs. -/
theorem publicIotaWitness (V : Type _) [ConLeche.SetTheory V] :
    let name : ConLeche.Name := .str .anonymous "Choice"
    let ch : ConLeche.Expr := .const name []
    let lf : ConLeche.Expr := .const (name.str "left") []
    let rt : ConLeche.Expr := .const (name.str "right") []
    let recExpr : ConLeche.Expr := .const (name.str "rec") [.succ .zero]
    let call (major : ConLeche.Expr) : ConLeche.Expr := .app (.app (.app (.app recExpr (.lam ch ch)) rt) lf) major
    ∃ (Γ : Families.Context) (h : Admitted Γ) (eqB choiceB : Families.Block),
      h.declarations = [.family choiceB,.family eqB] ∧
      (∀ d ∈ h.declarations, Covered d) ∧ StandardAxiomsOnly h.declarations ∧
      let C (c : ConLeche.ConstantInfo) := c ∈ ConLeche.constantsOf (translate h.declarations)
      ConLeche.DeclaresEq C ∧
      (∃ caps, C (.indInfo ⟨name,[],.sort (.succ .zero)⟩ caps)) ∧
      C (.ctorInfo ⟨name.str "left",[],ch⟩ 0 0 name) ∧
      C (.ctorInfo ⟨name.str "right",[],ch⟩ 0 0 name) ∧
      (∃ type k rules, rules.length = 2 ∧ C (.recInfo ⟨name.str "rec",[.num .anonymous 0],type⟩ 3 3 k rules)) ∧
      (∃ model, ConLeche.IsModel V model C) ∧
      ∀ model, ConLeche.IsModel V model C →
        ∀ φ, ConLeche.Expr.eval model φ ConLeche.σ₀ ConLeche.ρ₀ lf ≠
              ConLeche.Expr.eval model φ ConLeche.σ₀ ConLeche.ρ₀ rt ∧
            ConLeche.Expr.eval model φ ConLeche.σ₀ ConLeche.ρ₀ (call lf) =
              ConLeche.Expr.eval model φ ConLeche.σ₀ ConLeche.ρ₀ rt ∧
            ConLeche.Expr.eval model φ ConLeche.σ₀ ConLeche.ρ₀ (call rt) =
              ConLeche.Expr.eval model φ ConLeche.σ₀ ConLeche.ρ₀ lf := by
  intro name ch lf rt recExpr call
  refine ⟨afterChoice,⟨history,reaches⟩,eqBlock,choiceBlock,rfl,covered,standard,
    declaresEq,?_,?_,?_,?_,coveredSoundnessStandard V _ ⟨history,reaches⟩ covered standard,?_⟩
  · exact ⟨_,List.mem_of_getElem? (i := 3) rfl⟩
  · exact List.mem_of_getElem? (i := 4) rfl
  · exact List.mem_of_getElem? (i := 5) rfl
  · exact ⟨_,_,_,rfl,List.mem_of_getElem? (i := 6) rfl⟩
  · intro model hm φ
    obtain ⟨F,L,R⟩ := choiceFacts V hm
    have ne := constructors_ne V hm
    have left := recGen V hm 1 (model choiceN []) (model rightN []) (model leftN []) F R L 0 leftN rhsLeft
      (model rightN []) (.inl ⟨rfl,rfl,rfl,rfl⟩) L
    have right := recGen V hm 1 (model choiceN []) (model rightN []) (model leftN []) F R L 1 rightN rhsRight
      (model leftN []) (.inr ⟨rfl,rfl,rfl,rfl⟩) R
    refine ⟨by simpa [ch,lf,rt,ConLeche.Expr.eval,leftN,rightN,choiceN] using ne,?_,?_⟩
    · simpa [call,ch,lf,rt,recExpr,name,ConLeche.Expr.eval,ConLeche.Level.eval,recN,leftN,rightN,choiceN] using left
    · simpa [call,ch,lf,rt,recExpr,name,ConLeche.Expr.eval,ConLeche.Level.eval,recN,leftN,rightN,choiceN] using right

end VLean.TermAdmission.PublicIotaWitness

namespace VLean.TermAdmission.PublicIotaWitness
open Core Core.Admission Core.Families CoreSoundness
open Core.Families.Example

/-- Both rules of the stored recursor are read by con-leche. -/
theorem choiceRules_read (i : Nat) (rl : ConLeche.RecRule)
    (hit : [(⟨leftN,0,.plain,rhsLeft⟩ : ConLeche.RecRule),⟨rightN,0,.plain,rhsRight⟩][i]? = some rl) :
    ∃ e, ConLeche.iotaEqOf ⟨recN,[.num .anonymous 0],recType⟩ 3 3 i rl = some e := by
  rcases i with _ | _ | i
  · cases (Option.some.inj hit); exact ⟨_,iotaLeft⟩
  · cases (Option.some.inj hit); exact ⟨_,iotaRight⟩
  · simp at hit

open ConLeche.SetTheory ConLeche.SetModel in
/-- `publicIotaWitness` as the trusted recursor witness states it: no coverage conjunct, and both
stored rules read by `iotaEqOf`. -/
theorem recursorReadWitness (V : Type _) [ConLeche.SetTheory V] :
    let name : ConLeche.Name := .str .anonymous "Choice"
    let ch : ConLeche.Expr := .const name []
    let lf : ConLeche.Expr := .const (name.str "left") []
    let rt : ConLeche.Expr := .const (name.str "right") []
    let recExpr : ConLeche.Expr := .const (name.str "rec") [.succ .zero]
    let call (major : ConLeche.Expr) : ConLeche.Expr := .app (.app (.app (.app recExpr (.lam ch ch)) rt) lf) major
    ∃ (Γ : Families.Context) (h : Admitted Γ) (eqB choiceB : Families.Block),
      h.declarations = [.family choiceB,.family eqB] ∧
      let C (c : ConLeche.ConstantInfo) := c ∈ ConLeche.constantsOf (translate h.declarations)
      ConLeche.DeclaresEq C ∧
      (∃ caps, C (.indInfo ⟨name,[],.sort (.succ .zero)⟩ caps)) ∧
      C (.ctorInfo ⟨name.str "left",[],ch⟩ 0 0 name) ∧
      C (.ctorInfo ⟨name.str "right",[],ch⟩ 0 0 name) ∧
      (∃ type k rules, rules.length = 2 ∧
        C (.recInfo ⟨name.str "rec",[.num .anonymous 0],type⟩ 3 3 k rules) ∧
        ∀ i rl, rules[i]? = some rl →
          ∃ e, ConLeche.iotaEqOf ⟨name.str "rec",[.num .anonymous 0],type⟩ 3 3 i rl = some e) ∧
      (∃ model, ConLeche.IsModel V model C) ∧
      ∀ model, ConLeche.IsModel V model C →
        ∀ φ, ConLeche.Expr.eval model φ ConLeche.σ₀ ConLeche.ρ₀ lf ≠
              ConLeche.Expr.eval model φ ConLeche.σ₀ ConLeche.ρ₀ rt ∧
            ConLeche.Expr.eval model φ ConLeche.σ₀ ConLeche.ρ₀ (call lf) =
              ConLeche.Expr.eval model φ ConLeche.σ₀ ConLeche.ρ₀ rt ∧
            ConLeche.Expr.eval model φ ConLeche.σ₀ ConLeche.ρ₀ (call rt) =
              ConLeche.Expr.eval model φ ConLeche.σ₀ ConLeche.ρ₀ lf := by
  intro name ch lf rt recExpr call
  refine ⟨afterChoice,⟨history,reaches⟩,eqBlock,choiceBlock,rfl,declaresEq,?_,?_,?_,?_,
    coveredSoundnessStandard V _ ⟨history,reaches⟩ covered standard,?_⟩
  · exact ⟨_,List.mem_of_getElem? (i := 3) rfl⟩
  · exact List.mem_of_getElem? (i := 4) rfl
  · exact List.mem_of_getElem? (i := 5) rfl
  · exact ⟨_,_,_,rfl,List.mem_of_getElem? (i := 6) rfl,choiceRules_read⟩
  · intro model hm φ
    obtain ⟨F,L,R⟩ := choiceFacts V hm
    have ne := constructors_ne V hm
    have left := recGen V hm 1 (model choiceN []) (model rightN []) (model leftN []) F R L 0 leftN rhsLeft
      (model rightN []) (.inl ⟨rfl,rfl,rfl,rfl⟩) L
    have right := recGen V hm 1 (model choiceN []) (model rightN []) (model leftN []) F R L 1 rightN rhsRight
      (model leftN []) (.inr ⟨rfl,rfl,rfl,rfl⟩) R
    refine ⟨by simpa [ch,lf,rt,ConLeche.Expr.eval,leftN,rightN,choiceN] using ne,?_,?_⟩
    · simpa [call,ch,lf,rt,recExpr,name,ConLeche.Expr.eval,ConLeche.Level.eval,recN,leftN,rightN,choiceN] using left
    · simpa [call,ch,lf,rt,recExpr,name,ConLeche.Expr.eval,ConLeche.Level.eval,recN,leftN,rightN,choiceN] using right

end VLean.TermAdmission.PublicIotaWitness
