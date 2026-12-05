import Spec.Rules.Admitted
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

def name := ConLeche.Name.str .anonymous "Choice"
def leftCtor : Constructor := ⟨⟨1,.str name "left",choice⟩,0,rhs 1⟩
def rightCtor : Constructor := ⟨⟨2,.str name "right",choice⟩,0,rhs 0⟩
def member : Member :=
  ⟨⟨0,name,.sort typeSort⟩,0,[leftCtor,rightCtor],⟨3,.str name "rec",recTy⟩,false⟩
def block : Block := ⟨0,0,[member],false,true⟩
def roles : Roles := fun _ _ => none

local notation "witnessRoles" => Admission.Reserved.roles (Admission.canonical [])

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

private theorem staged (Γ : Context) {es : List Entry} (e : Entry) (h : e ∈ es) :
    (withTypes Γ block witnessRoles es).1.constType e.constant.index e.universes e.constant.type 0 :=
  Or.inr ⟨e,h,rfl,rfl,rfl⟩

private def formerEntry : Entry := ⟨member.former,.former 0,0⟩
private def leftEntry : Entry := ⟨leftCtor.toConstant,.ctor 0 0,0⟩
private def rightEntry : Entry := ⟨rightCtor.toConstant,.ctor 0 1,0⟩
private def recEntry : Entry := ⟨member.recursor,.recursor 0,1⟩

private theorem recursorFormed (Γ : Context) :
    let ΓC := withTypes Γ block witnessRoles block.entries
    ∃ u, Core.Check ΓC.1 ΓC.2 recTy (.sort u) := by
  apply sortRecursor
  · exact fromType (staged Γ formerEntry (.head _)) rfl rfl rfl
  · exact fromType (staged Γ leftEntry (.tail _ (.head _))) rfl rfl rfl
  · exact fromType (staged Γ rightEntry (.tail _ (.tail _ (.head _)))) rfl rfl rfl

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

private theorem recApplied (Γ : Context) :
    let ΓR := withTypes Γ block witnessRoles block.entries
    Core.Infer ΓR.1 ΓR.2 (apps (.const 3 [motiveLevel]) pre) (.pi choice (.app motive (.bvar 0))) := by
  let ΓR := withTypes Γ block witnessRoles block.entries
  have head : Core.Infer ΓR.1 ΓR.2 (.const 3 [motiveLevel]) recTy :=
    baseFull (.infer_const _ _ 0 _ _ _ rfl
      (staged Γ recEntry (.tail _ (.tail _ (.tail _ (.head _))))) recLevels ⟨rfl,rfl⟩)
  have f := appInfer (Γ := ΓR) (x := motive) (A := motiveType)
    (B := .pi (.app (.bvar 0) left) (.pi (.app (.bvar 1) right) (.pi choice (.app (.bvar 3) (.bvar 0)))))
    head rfl (by decide) ⟨rfl,rfl⟩
  have g := appInfer (Γ := ΓR) (x := leftMinor) (A := .app motive left)
    (B := .pi (.app motive right) (.pi choice (.app motive (.bvar 0)))) f rfl (by decide) ⟨rfl,rfl⟩
  exact appInfer (Γ := ΓR) (x := rightMinor) (A := .app motive right)
    (B := .pi choice (.app motive (.bvar 0))) g rfl (by decide) ⟨rfl,rfl⟩

private theorem ruleTail (i : Nat) : LamTail (rhs i) 3 (.bvar i) :=
  .lam_tail_step _ _ _ _ (.lam_tail_step _ _ _ _ (.lam_tail_step _ _ _ _ (.lam_tail_nil _)))

private theorem minorRule (annotations : Nat → Option Nat) (Γ : Context)
    (c : Constructor) (d i : Nat) (t : Expr)
    (typeEq : c.type = choice) (noFields : c.numFields = 0)
    (binderType : t = .app motive (.const c.index []))
    (ruleEq : c.rhs = rhs i) (closes : CloseLam Abs (.fvar d t) pre (rhs i))
    (selects : pre.reverse[i]? = some (.fvar d t)) :
    PlainConstructor annotations (withTypes Γ block witnessRoles block.formers)
      (withTypes Γ block witnessRoles block.entries) block member c [] pre motive (.fvar d t) typeSort true := by
  let branchTy := Expr.app motive (.const c.index [])
  subst t
  constructor
  · rw [typeEq]
    exact ⟨_,_, fromType (staged Γ formerEntry (.head _)) rfl rfl rfl, Or.inl rfl⟩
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
    · exact appInfer (Γ := withTypes Γ block witnessRoles block.entries) (A := choice) (B := .app motive (.bvar 0))
        (recApplied Γ) rfl (by decide) ⟨rfl,rfl⟩
    · exact baseFull (.infer_fvar _ _ ⟨rfl,rfl⟩)

theorem admission (annotations : Nat → Option Nat) (base : Context) :
    ∃ m : Member, PlainMember witnessRoles annotations (withColumns base block witnessRoles) block m ∧
      (block.entries.map (·.constant.index)).Nodup ∧ (block.entries.map (·.constant.name)).Nodup ∧
      m.recursor.name = .str m.former.name "rec" ∧
      (∀ e ∈ block.entries, Closed e.universes e.constant.type) ∧
      ∀ c ∈ m.ctors, Closed (block.numUniverses + block.large.toNat) c.rhs := by
  let Γ := withColumns base block witnessRoles
  refine ⟨member,?_,?_,?_,?_,?_,?_⟩
  · refine ⟨rfl,rfl,rfl,?_,.occurs_leaf _ _ rfl,?_⟩
    · exact ⟨_,_,baseFull (.check_sort _ ⟨rfl,rfl⟩),Or.inl rfl⟩
    · refine ⟨typeSort,typeSort,[],[],[leftMinor,rightMinor],0,3,.sort typeSort,.sort typeSort,
        [true,true],rfl,ordered,.linst_skip _ _ rfl rfl,.nil _ rfl,Or.inl rfl,Or.inl rfl,
        rfl,rfl,rfl,rfl,?_,closedRecursor,recursorFormed Γ⟩
      intro i c x flag hc hx hf
      cases i with
      | zero =>
        obtain rfl := Option.some.inj hc
        obtain rfl := Option.some.inj hx
        obtain rfl := Option.some.inj hf
        exact minorRule annotations Γ leftCtor 1 1 _ rfl rfl rfl rfl leftRule rfl
      | succ i =>
        cases i with
        | zero =>
          obtain rfl := Option.some.inj hc
          obtain rfl := Option.some.inj hx
          obtain rfl := Option.some.inj hf
          exact minorRule annotations Γ rightCtor 2 0 _ rfl rfl rfl rfl rightRule rfl
        | succ i => cases hc
  · decide
  · decide
  · rfl
  · intro e he
    change e ∈ [formerEntry,leftEntry,rightEntry,recEntry] at he
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> exact ⟨rfl,rfl,by decide⟩
  · intro c hc
    change c ∈ [leftCtor,rightCtor] at hc
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hc
    rcases hc with rfl | rfl <;> exact ⟨rfl,rfl,by decide⟩

/-- The same two-constructor declaration exercises the distinct direct
certificate, including its per-equation openings. -/
theorem directCertificate (annotations : Nat → Option Nat) (base : Context) :
    DirectMember witnessRoles annotations (withColumns base block witnessRoles) block member := by
  let Γ := withColumns base block witnessRoles
  refine ⟨rfl,rfl,rfl,rfl,by decide,?_⟩
  let leftType := Expr.app (.bvar 0) left
  let rightType := Expr.app (.bvar 1) right
  refine ⟨typeSort,[leftType,rightType],rfl,Or.inl ⟨.lp_succ _,rfl,rfl⟩,⟨rfl,rfl,recursorFormed Γ⟩,?_⟩
  have one (c : Constructor) (j d k : Nat) (t : Expr) (minor : Expr)
      (ty : c.type = choice) (noFields : c.numFields = 0)
      (binderType : t = .app motive (.const c.index []))
      (ruleEq : c.rhs = rhs k) (closes : CloseLam Abs (.fvar d t) pre (rhs k))
      (selects : pre.reverse[k]? = some (.fvar d t))
      (minorEq : minor = directMinor (.const c.index []) j none)
      (lambdaShape : LamPrefix member.recursor.type c.rhs 3 (directMinorBody 2 j none)) :
      DirectConstructor annotations Γ (withTypes Γ block witnessRoles block.entries) block member typeSort j c minor := by
    refine ⟨⟨none,.nullary noFields ty,minorEq,lambdaShape⟩,pre,[],.fvar d t,⟨rfl,noFields.symm,?_,?_,?_⟩⟩
    · exact .locals_after_snoc [motive,leftMinor] _ _ _ (by decide) (by decide)
        (.locals_after_snoc [motive] _ _ _ (by decide) (by decide)
          (.locals_after_snoc [] _ _ _ (by decide) (by decide) (.locals_after_nil _)))
    · exact ruleEq.symm ▸ closes
    · obtain ⟨_,fields,_,_,_,_,_,_,_,_,count,_,_,_,_,_,_,_,_,check⟩ :=
        (minorRule annotations Γ c d k t ty noFields binderType ruleEq closes selects).shape
      have empty := List.length_eq_zero_iff.mp (count.trans noFields)
      exact ⟨by simpa only [empty,List.append_nil,List.nil_append] using check⟩
  intro j c minor hc hm
  cases j with
  | zero =>
    obtain rfl := Option.some.inj hc
    obtain rfl := Option.some.inj hm
    exact one leftCtor 0 1 1 _ leftType rfl rfl rfl rfl leftRule rfl rfl
      (.lam_prefix_step _ _ _ _ _ (.lam_prefix_step _ _ _ _ _
        (.lam_prefix_step _ _ _ _ _ (.lam_prefix_nil _ _))))
  | succ j =>
    cases j with
    | zero =>
      obtain rfl := Option.some.inj hc
      obtain rfl := Option.some.inj hm
      exact one rightCtor 1 2 0 _ rightType rfl rfl rfl rfl rightRule rfl rfl
        (.lam_prefix_step _ _ _ _ _ (.lam_prefix_step _ _ _ _ _
          (.lam_prefix_step _ _ _ _ _ (.lam_prefix_nil _ _))))
    | succ j => simp [member] at hc

theorem directAdmission (annotations : Nat → Option Nat) (Γ : Context) :
    FamilyStep witnessRoles annotations Γ block (published witnessRoles Γ block) :=
  .direct member (directCertificate annotations Γ) (by decide) (by decide) rfl (by
    intro e he
    change e ∈ [formerEntry,leftEntry,rightEntry,recEntry] at he
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> exact ⟨rfl,rfl,by decide⟩)

end VLean.Core.Families.Example.Enumeration
