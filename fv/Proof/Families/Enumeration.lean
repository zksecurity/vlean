import Spec.TermAdmission.Admitted
import Spec.Rules.Families.Direct
import Proof.Families.ExampleTyping
import Proof.Families.ExampleLevels
import Proof.Families.Plain

set_option autoImplicit false
namespace VLean.Core.Families.Example.Enumeration
open CoreSoundness
open Core.Recursive (baseFull)

def typeSort := Level.succ .zero
def motiveLevel := Level.param 0
def choice := Expr.const 0 []
def left := Expr.const 1 []
def right := Expr.const 2 []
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
  ⟨⟨1,.str (exampleName bool) (if bool then "false" else "left"),choice⟩,0,rhs 1⟩
def exampleRight (bool : Bool) : Constructor :=
  ⟨⟨2,.str (exampleName bool) (if bool then "true" else "right"),choice⟩,0,rhs 0⟩
def exampleMember (bool : Bool) : Member :=
  ⟨⟨0,exampleName bool,.sort typeSort⟩,0,[exampleLeft bool,exampleRight bool],
    ⟨3,.str (exampleName bool) "rec",recTy⟩,false⟩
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
    Core.Infer ΓR.1 ΓR.2 (apps (.const 3 [motiveLevel]) pre) (.pi choice (.app motive (.bvar 0))) := by
  let ΓR := withTypes Γ (exampleBlock isBool) classify (exampleBlock isBool).entries
  have head : Core.Infer ΓR.1 ΓR.2 (.const 3 [motiveLevel]) recTy :=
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

local notation "witnessRoles" => Admission.Reserved.roles (Admission.canonical [])

theorem admission (annotations : Nat → Option Nat) (base : Context) :
    ∃ m : Member, PlainMember witnessRoles annotations (withColumns base block witnessRoles) block m ∧
      (block.entries.map (·.constant.index)).Nodup ∧ (block.entries.map (·.constant.name)).Nodup ∧
      m.recursor.name = .str m.former.name "rec" ∧
      (∀ e ∈ block.entries, Closed e.universes e.constant.type) ∧
      ∀ c ∈ m.ctors, Closed (block.numUniverses + block.large.toNat) c.rhs :=
  exampleAdmission false witnessRoles annotations base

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

theorem directCertificate (annotations : Nat → Option Nat) (base : Context) :
    DirectMember witnessRoles annotations (withColumns base block witnessRoles) block member :=
  exampleDirectCertificate false witnessRoles annotations base

theorem exampleDirectAdmission (isBool : Bool) (classify : Roles) (annotations : Nat → Option Nat) (Γ : Context) :
    FamilyStep classify annotations Γ (exampleBlock isBool) (published classify Γ (exampleBlock isBool)) :=
  .direct (exampleMember isBool) (exampleDirectCertificate isBool classify annotations Γ)
    (by cases isBool <;> decide) (by cases isBool <;> decide) rfl (by
      intro e he
      change e ∈ [formerEntry isBool,leftEntry isBool,rightEntry isBool,recEntry isBool] at he
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
      rcases he with rfl | rfl | rfl | rfl <;> exact ⟨rfl,rfl,by cases isBool <;> decide⟩)

theorem directAdmission (annotations : Nat → Option Nat) (Γ : Context) :
    FamilyStep witnessRoles annotations Γ block (published witnessRoles Γ block) :=
  exampleDirectAdmission false witnessRoles annotations Γ

end VLean.Core.Families.Example.Enumeration
