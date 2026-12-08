import Proof.Families.ExampleTyping
import Proof.Families.ExampleLevels
import Spec.Rules.Families.RecursiveDirect
import Spec.TermAdmission.Reserved
import ConLeche.Kernel.Basis.Nat
import ConLeche.Semantics.BasisRules

set_option autoImplicit false
namespace VLean.Core.Families.Example.Natural
open CoreSoundness
open Core.Recursive (baseFull)

def U := Level.param 0
def L := Level.succ .zero
def N := Expr.const 0 []
def Z := Expr.const 1 []
def S := Expr.const 2 []
def R := Expr.const 3 [U]
def motType := Expr.pi N (.sort U)
def mot := Expr.fvar 0 motType
def zType := Expr.app (.bvar 0) Z
def sType := directRecursiveMinor N S 1
def recEnd := Expr.pi N (.app (.bvar 3) (.bvar 0))
def recType := Expr.pi motType (.pi zType (.pi sType recEnd))
def zeroBody := Expr.bvar 1
def succTail := Expr.app (.app (.bvar 1) (.bvar 0)) (apps R [.bvar 3,.bvar 2,.bvar 1,.bvar 0])
def succBody := directRecursiveBody N R 2 1
def wrap (body : Expr) := Expr.lam motType (.lam zType (.lam sType body))

-- The same block under any root spelling. Canonical Nat uses ConLeche.natName.
section Spelling
variable (root : ConLeche.Name)

def zeroCtorAt : Constructor := ⟨⟨1,root.str "zero",N⟩,0,wrap zeroBody⟩
def succCtorAt : Constructor := ⟨⟨2,root.str "succ",.pi N N⟩,1,wrap succBody⟩
def memberAt : Member := ⟨⟨0,root,.sort L⟩,0,[zeroCtorAt root,succCtorAt root],
  ⟨3,root.str "rec",recType⟩,false⟩
def blockAt : Block := ⟨0,0,[memberAt root],true,true⟩

def formEntryAt : Entry := ⟨(memberAt root).former,.former 0,0⟩
def zeroEntryAt : Entry := ⟨(zeroCtorAt root).toConstant,.ctor 0 0,0⟩
def succEntryAt : Entry := ⟨(succCtorAt root).toConstant,.ctor 0 1,0⟩
def recEntryAt : Entry := ⟨(memberAt root).recursor,.recursor 0,1⟩

def namesAt : Names :=
  ⟨fun i => [root,root.str "zero",root.str "succ",root.str "rec"].getD i .anonymous,
    fun _ => .anonymous⟩

theorem typeBoundsAt : ∀ e ∈ (blockAt root).entries, Closed e.universes e.constant.type := by
  intro e mem
  change e ∈ [formEntryAt root,zeroEntryAt root,succEntryAt root,recEntryAt root] at mem
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl <;> exact ⟨rfl,rfl,Nat.le_of_ble_eq_true rfl⟩

theorem namesMatchAt : ∀ e ∈ (blockAt root).entries,
    (namesAt root).constant e.constant.index = e.constant.name := by
  intro e mem
  change e ∈ [formEntryAt root,zeroEntryAt root,succEntryAt root,recEntryAt root] at mem
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl <;> rfl

end Spelling

abbrev zeroCtor : Constructor := zeroCtorAt ConLeche.natName
abbrev succCtor : Constructor := succCtorAt ConLeche.natName
abbrev member : Member := memberAt ConLeche.natName
abbrev block : Block := blockAt ConLeche.natName
abbrev formEntry : Entry := formEntryAt ConLeche.natName
abbrev zeroEntry : Entry := zeroEntryAt ConLeche.natName
abbrev succEntry : Entry := succEntryAt ConLeche.natName
abbrev recEntry : Entry := recEntryAt ConLeche.natName
abbrev names : Names := namesAt ConLeche.natName

theorem typeBounds : ∀ e ∈ block.entries, Closed e.universes e.constant.type :=
  typeBoundsAt ConLeche.natName

theorem namesMatch : ∀ e ∈ block.entries, names.constant e.constant.index = e.constant.name :=
  namesMatchAt ConLeche.natName

theorem canonicalTypes :
    term (declarationNames names []) id member.former.type = ConLeche.natA.toConstantVal.type ∧
    term (declarationNames names []) id zeroCtor.type = ConLeche.natZeroA.toConstantVal.type ∧
    term (declarationNames names []) id succCtor.type = ConLeche.natSuccA.toConstantVal.type ∧
    term (declarationNames names [ConLeche.uN]) id member.recursor.type = ConLeche.natRecA.toConstantVal.type ∧
    term (declarationNames names [ConLeche.uN]) id zeroCtor.rhs = ConLeche.Semantics.natRecZeroRule.rhs ∧
    term (declarationNames names [ConLeche.uN]) id succCtor.rhs = ConLeche.Semantics.natRecSuccRule.rhs :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

section Proofs
variable (root : ConLeche.Name)

private abbrev Staged (Γ : Context) (roles : Roles) := withTypes Γ (blockAt root) roles (blockAt root).entries

variable {Γ : Context} {roles : Roles}

private theorem stored (e : Entry) (mem : e ∈ (blockAt root).entries) :
    (Staged root Γ roles).1.constType e.constant.index e.universes e.constant.type 0 :=
  Or.inr ⟨e,mem,rfl,rfl,rfl⟩

private theorem fromType {k : Nat} {t : Expr} (hit : Γ.1.constType k 0 t 0)
    (fv : t.fvb = 0) (lv : exprLpb t = 0) (cl : t.lbr = 0) :
    Core.Check Γ.1 Γ.2 (.const k []) t :=
  baseFull (.check_const _ _ 0 _ _ _ rfl hit (.linsts_skip _ _ fv lv) ⟨rfl,cl⟩)

private theorem sortRecursor (former : Core.Check Γ.1 Γ.2 N (.sort L))
    (z : Core.Check Γ.1 Γ.2 Z N) (s : Core.Check Γ.1 Γ.2 S (.pi N N)) :
    ∃ u, Core.Check Γ.1 Γ.2 recType (.sort u) := by
  have motiveSort := piCheck (Γ := Γ) (A := N) (B := .sort U) former
    (baseFull (.check_sort U ⟨rfl,rfl⟩)) (w := .max L (.succ U)) (by familyImaxFact) rfl
  have motiveCheck : Core.Check Γ.1 Γ.2 mot motType :=
    baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have applied {x : Expr} (hx : Core.Check Γ.1 Γ.2 x N) (closed : x.lbr = 0) :
      Core.Check Γ.1 Γ.2 (.app mot x) (.sort U) :=
    appCheck (Γ := Γ) (B := .sort U) motiveCheck hx closed (by decide)
      ⟨by simp [Expr.lbr,mot,closed],rfl⟩
  have asSucc {x : Expr} (hx : Core.Check Γ.1 Γ.2 x N) (closed : x.lbr = 0) :
      Core.Check Γ.1 Γ.2 (.app S x) N :=
    appCheck (Γ := Γ) (B := N) s hx closed (by decide) ⟨by simp [Expr.lbr,S,closed],rfl⟩
  let a := Expr.fvar 1 N
  have ha : Core.Check Γ.1 Γ.2 a N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have succTail : Core.Check Γ.1 Γ.2 (.pi (.app mot a) (.app mot (.app S a))) (.sort U) :=
    piCheck (Γ := Γ) (B := .app mot (.app S a)) (applied ha rfl)
      (applied (asSucc ha rfl) rfl) (.limax_same _) rfl
  have succType : Core.Check Γ.1 Γ.2 (.pi N (.pi (.app mot (.bvar 0))
        (.app mot (.app S (.bvar 1))))) (.sort U) :=
    piCheck (Γ := Γ) (A := N) (B := .pi (.app mot (.bvar 0)) (.app mot (.app S (.bvar 1))))
      former succTail (.limax_one_l _ rfl) rfl
  have cod : Core.Check Γ.1 Γ.2 (.pi N (.app mot (.bvar 0))) (.sort U) :=
    piCheck (Γ := Γ) (B := .app mot (.bvar 0)) former (applied ha rfl) (.limax_one_l _ rfl) rfl
  have succPi : Core.Check Γ.1 Γ.2 (.pi
      (.pi N (.pi (.app mot (.bvar 0)) (.app mot (.app S (.bvar 1)))))
      (.pi N (.app mot (.bvar 0)))) (.sort U) :=
    piCheck (Γ := Γ) (B := .pi N (.app mot (.bvar 0))) succType cod (.limax_same _) rfl
  have zeroPi : Core.Check Γ.1 Γ.2 (.pi (.app mot Z) (.pi
      (.pi N (.pi (.app mot (.bvar 0)) (.app mot (.app S (.bvar 1)))))
      (.pi N (.app mot (.bvar 0))))) (.sort U) :=
    piCheck (Γ := Γ) (B := .pi
      (.pi N (.pi (.app mot (.bvar 0)) (.app mot (.app S (.bvar 1)))))
      (.pi N (.app mot (.bvar 0)))) (applied z rfl) succPi (.limax_same _) rfl
  exact ⟨_,piCheck (Γ := Γ) (A := motType) (B := .pi zType (.pi sType recEnd)) motiveSort zeroPi
    (w := .imax (.max L (.succ U)) U) (by familyImaxFact) rfl⟩

theorem formed :
    ∃ u, Core.Check (Staged root Γ roles).1 (Staged root Γ roles).2 recType (.sort u) := by
  apply sortRecursor
  · exact fromType (stored root (formEntryAt root) (.head _)) rfl rfl rfl
  · exact fromType (stored root (zeroEntryAt root) (.tail _ (.head _))) rfl rfl rfl
  · exact fromType (stored root (succEntryAt root) (.tail _ (.tail _ (.head _)))) rfl rfl rfl

def minorZ := Expr.fvar 1 (.app mot Z)
def localSucc := Expr.pi N (.pi (.app mot (.bvar 0)) (.app mot (.app S (.bvar 1))))
def minorS := Expr.fvar 2 localSucc
def pre := [mot,minorZ,minorS]
def fld := Expr.fvar 3 N

theorem levelId : LInstLS U [U] U := .linstls_param 0 _ _ (.lget_last [] _ _ rfl)

private theorem motiveLevels : LInstS motType [U] motType :=
  .linsts_pi _ _ _ _ _ rfl (.linsts_skip _ _ rfl rfl) (.linsts_sort _ _ _ rfl levelId)

private theorem headLevels : LInstS R [U] R :=
  .linsts_const _ _ _ _ rfl (.linstas_snoc [] [] _ _ _ (.linstas_nil _) levelId)

private theorem recLevels : LInstS recType [U] recType :=
  .linsts_pi _ _ _ _ _ rfl motiveLevels (.linsts_skip _ _ rfl rfl)

private theorem appLevels (as : List Expr) (bound : ∀ a ∈ as, a.fvb = 0 ∧ exprLpb a = 0)
    {f : Expr} (closed : f.fvb = 0) (head : LInstS f [U] f) : LInstS (apps f as) [U] (apps f as) := by
  induction as generalizing f with
  | nil => exact head
  | cons a as ih =>
    obtain ⟨fv,lv⟩ := bound a List.mem_cons_self
    have scope : (Expr.app f a).fvb = 0 := by simp [Expr.fvb,closed,fv]
    exact ih (fun q mem => bound q (List.mem_cons_of_mem _ mem))
      scope (.linsts_app _ _ _ _ _ scope head (.linsts_skip _ _ fv lv))

private theorem zeroLevels : LInstS (wrap zeroBody) [U] (wrap zeroBody) :=
  .linsts_lam _ _ _ _ _ rfl motiveLevels (.linsts_skip _ _ rfl rfl)

private theorem succLevels : LInstS (wrap succBody) [U] (wrap succBody) := by
  have ca := appLevels [.bvar 3,.bvar 2,.bvar 1,.bvar 0] (by
    simp [Expr.fvb,exprLpb]) rfl headLevels
  exact .linsts_lam _ _ _ _ _ rfl motiveLevels
    (.linsts_lam _ _ _ _ _ rfl (.linsts_skip _ _ rfl rfl)
      (.linsts_lam _ _ _ _ _ rfl (.linsts_skip _ _ rfl rfl)
        (.linsts_lam _ _ _ _ _ rfl (.linsts_skip _ _ rfl rfl)
          (.linsts_app _ _ _ _ _ rfl (.linsts_skip _ _ rfl rfl) ca))))

private theorem recApplied :
    Core.Infer (Staged root Γ roles).1 (Staged root Γ roles).2 (apps R pre) (.pi N (.app mot (.bvar 0))) := by
  let G := Staged root Γ roles
  have head : Core.Infer G.1 G.2 R recType :=
    baseFull (.infer_const _ _ 0 _ _ _ rfl
      (stored root (recEntryAt root) (.tail _ (.tail _ (.tail _ (.head _))))) recLevels ⟨rfl,rfl⟩)
  have f := appInfer (Γ := G) (x := mot) (A := motType)
    (B := .pi zType (.pi sType recEnd)) head rfl (by decide) ⟨rfl,rfl⟩
  have g := appInfer (Γ := G) (x := minorZ) (A := .app mot Z)
    (B := .pi localSucc (.pi N (.app mot (.bvar 0)))) f rfl (by decide) ⟨rfl,rfl⟩
  exact appInfer (Γ := G) (x := minorS) (A := localSucc) (B := .pi N (.app mot (.bvar 0)))
    g rfl (by decide) ⟨rfl,rfl⟩

private theorem orderedPre : LocalsAfter pre 0 :=
  .locals_after_snoc [mot,minorZ] _ _ _ (by decide) (by decide)
    (.locals_after_snoc [mot] _ _ _ (by decide) (by decide)
      (.locals_after_snoc [] _ _ _ (by decide) (by decide) (.locals_after_nil _)))

private theorem orderedField : LocalsAfter (pre ++ [fld]) 0 :=
  .locals_after_snoc pre _ _ _ (by decide) (by decide) orderedPre

private theorem zeroClosed : CloseLam Abs minorZ pre (wrap zeroBody) :=
  closeLams [minorS,minorZ,mot] _ (by
    simp [closable,agrees,close,bind,minorS,minorZ,mot,motType,localSucc,N,Z,S,Expr.lbr,Expr.fvb])

def lhsField := Expr.app S fld
def call := Expr.app (apps R pre) fld
def opened := Expr.app (.app minorS fld) call

private theorem succClosed : CloseLam Abs opened (pre ++ [fld]) (wrap succBody) :=
  closeLams [fld,minorS,minorZ,mot] _ (by
    simp [closable,agrees,close,bind,opened,call,pre,apps,fld,minorS,minorZ,mot,motType,
      localSucc,N,Z,S,R,Expr.lbr,Expr.fvb])

private theorem zeroEquation : DirectEquation (Staged root Γ roles) (blockAt root) (memberAt root) (zeroCtorAt root) pre [] minorZ := by
  refine ⟨rfl,rfl,orderedPre,zeroClosed,?_⟩
  refine ⟨⟨wrap zeroBody,zeroBody,minorZ,.app mot Z,.app mot Z,zeroLevels,?_,?_,?_,?_,Or.inl rfl⟩⟩
  · exact .lam_tail_step _ _ _ _ (.lam_tail_step _ _ _ _ (.lam_tail_step _ _ _ _ (.lam_tail_nil _)))
  · exact plugCorrect _ rfl _ 0 (by decide)
  · exact appInfer (Γ := Staged root Γ roles) (x := Z) (A := N) (B := .app mot (.bvar 0))
      (recApplied root) rfl (by decide) ⟨rfl,rfl⟩
  · exact baseFull (.infer_fvar _ _ ⟨rfl,rfl⟩)

private theorem succEquation : DirectEquation (Staged root Γ roles) (blockAt root) (memberAt root) (succCtorAt root) pre [fld] opened := by
  refine ⟨rfl,rfl,orderedField,succClosed,?_⟩
  refine ⟨⟨wrap succBody,succTail,opened,.app mot lhsField,.app mot lhsField,succLevels,?_,?_,?_,?_,Or.inl rfl⟩⟩
  · exact .lam_tail_step _ _ _ _ (.lam_tail_step _ _ _ _ (.lam_tail_step _ _ _ _
      (.lam_tail_step _ _ _ _ (.lam_tail_nil _))))
  · exact plugCorrect _ rfl _ 0 (by decide)
  · exact appInfer (Γ := Staged root Γ roles) (x := lhsField) (A := N) (B := .app mot (.bvar 0))
      (recApplied root) rfl (by decide) ⟨rfl,rfl⟩
  · let G := Staged root Γ roles
    have head : Core.Infer G.1 G.2 minorS localSucc := baseFull (.infer_fvar _ _ ⟨rfl,rfl⟩)
    have first := appInfer (Γ := G) (x := fld) (A := N)
      (B := .pi (.app mot (.bvar 0)) (.app mot (.app S (.bvar 1)))) head rfl (by decide) ⟨rfl,rfl⟩
    exact appInfer (Γ := G) (x := call) (A := .app mot fld) (B := .app mot lhsField)
      first rfl (by decide) ⟨rfl,rfl⟩

theorem certificateAt (ann : Nat → Option Nat) (Γ : Context) (roles : Roles) :
    DirectRecursiveMember roles ann (withColumns Γ (blockAt root) roles) (blockAt root) (memberAt root) := by
  let before := withColumns Γ (blockAt root) roles
  refine ⟨rfl,rfl,rfl,Nat.le_of_ble_eq_true rfl,rfl,rfl,?_⟩
  refine ⟨L,[zType,sType],[false,true],rfl,Or.inl ⟨.lp_succ _,rfl⟩,⟨rfl,rfl,formed root⟩,rfl,rfl,?_⟩
  intro j c minor flag atC atM atF
  cases j with
  | zero =>
    obtain rfl := Option.some.inj atC
    obtain rfl := Option.some.inj atM
    obtain rfl := Option.some.inj atF
    exact .ordinary ⟨⟨none,.nullary rfl rfl,rfl,
      .lam_prefix_step _ _ _ _ _ (.lam_prefix_step _ _ _ _ _
        (.lam_prefix_step _ _ _ _ _ (.lam_prefix_nil _ _)))⟩,pre,[],minorZ,zeroEquation root⟩
  | succ j =>
    cases j with
    | zero =>
      obtain rfl := Option.some.inj atC
      obtain rfl := Option.some.inj atM
      obtain rfl := Option.some.inj atF
      exact .recursive rfl rfl rfl (.lam_prefix_step _ _ _ _ _ (.lam_prefix_step _ _ _ _ _
        (.lam_prefix_step _ _ _ _ _ (.lam_prefix_nil _ _)))) ⟨pre,[fld],opened,succEquation root⟩
    | succ j => simp [memberAt] at atC

end Proofs

theorem certificate (ann : Nat → Option Nat) (Γ : Context) (roles : Roles) :
    DirectRecursiveMember roles ann (withColumns Γ block roles) block member :=
  certificateAt ConLeche.natName ann Γ roles

end VLean.Core.Families.Example.Natural
