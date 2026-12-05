import Proof.Families.NaturalExample
import Spec.TermAdmission.Semantics

/-! A direct recursive block whose first constructor `load : Prop → C` has an
independent field and whose second constructor `next : C → C` is recursive.
The recursive constructor, its minor and its rule are those of the Nat
example, so this file reuses them and only builds the field constructor. -/

set_option autoImplicit false
namespace VLean.Core.Families.Example.Mixed
open CoreSoundness
open Core.Recursive (baseFull)
open Core.Families.Example.Natural
  (U L N S R motType mot sType recEnd succBody levelId)

def root : ConLeche.Name := .str .anonymous "Mixed"

def prop := Expr.sort .zero
def Ld := Expr.const 1 []
def loadType := Expr.pi prop N
def lType := directMinor Ld 0 (some prop)
def recType := Expr.pi motType (.pi lType (.pi sType recEnd))
def loadBody := directMinorBody 2 0 (some prop)

def wrapL (body : Expr) := Expr.lam motType (.lam lType (.lam sType body))
def loadCtor : Constructor := ⟨⟨1,root.str "load",loadType⟩,1,wrapL loadBody⟩
def nextCtor : Constructor := ⟨⟨2,root.str "next",.pi N N⟩,1,wrapL succBody⟩
def member : Member := ⟨⟨0,root,.sort L⟩,0,[loadCtor,nextCtor],⟨3,root.str "rec",recType⟩,false⟩
def block : Block := ⟨0,0,[member],true,true⟩

def formEntry : Entry := ⟨member.former,.former 0,0⟩
def loadEntry : Entry := ⟨loadCtor.toConstant,.ctor 0 0,0⟩
def nextEntry : Entry := ⟨nextCtor.toConstant,.ctor 0 1,0⟩
def recEntry : Entry := ⟨member.recursor,.recursor 0,1⟩

theorem entries : block.entries = [formEntry,loadEntry,nextEntry,recEntry] := rfl

theorem typeBounds : ∀ e ∈ block.entries, Closed e.universes e.constant.type := by
  intro e mem
  rw [entries] at mem
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl <;> exact ⟨rfl,rfl,Nat.le_of_ble_eq_true rfl⟩

private abbrev Staged (Γ : Context) (roles : Roles) := withTypes Γ block roles block.entries

variable {Γ : Context} {roles : Roles}

private theorem stored (e : Entry) (mem : e ∈ block.entries) :
    (Staged Γ roles).1.constType e.constant.index e.universes e.constant.type 0 :=
  Or.inr ⟨e,mem,rfl,rfl,rfl⟩

private theorem fromType {k : Nat} {t : Expr} (hit : Γ.1.constType k 0 t 0)
    (fv : t.fvb = 0) (lv : exprLpb t = 0) (cl : t.lbr = 0) :
    Core.Check Γ.1 Γ.2 (.const k []) t :=
  baseFull (.check_const _ _ 0 _ _ _ rfl hit (.linsts_skip _ _ fv lv) ⟨rfl,cl⟩)

private theorem propSort : Core.Check Γ.1 Γ.2 prop (.sort L) :=
  baseFull (.check_sort _ ⟨rfl,rfl⟩)

private theorem sortRecursor (former : Core.Check Γ.1 Γ.2 N (.sort L))
    (ld : Core.Check Γ.1 Γ.2 Ld (.pi prop N)) (s : Core.Check Γ.1 Γ.2 S (.pi N N)) :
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
  have asLoad {x : Expr} (hx : Core.Check Γ.1 Γ.2 x prop) (closed : x.lbr = 0) :
      Core.Check Γ.1 Γ.2 (.app Ld x) N :=
    appCheck (Γ := Γ) (B := N) ld hx closed (by decide) ⟨by simp [Expr.lbr,Ld,closed],rfl⟩
  let a := Expr.fvar 1 N
  have ha : Core.Check Γ.1 Γ.2 a N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  let p := Expr.fvar 1 prop
  have hp : Core.Check Γ.1 Γ.2 p prop := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have loadPi : Core.Check Γ.1 Γ.2 (.pi prop (.app mot (.app Ld (.bvar 0)))) (.sort U) :=
    piCheck (Γ := Γ) (A := prop) (B := .app mot (.app Ld (.bvar 0))) propSort
      (applied (asLoad hp rfl) rfl) (.limax_one_l _ rfl) rfl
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
  have loadOuter : Core.Check Γ.1 Γ.2 (.pi (.pi prop (.app mot (.app Ld (.bvar 0)))) (.pi
      (.pi N (.pi (.app mot (.bvar 0)) (.app mot (.app S (.bvar 1)))))
      (.pi N (.app mot (.bvar 0))))) (.sort U) :=
    piCheck (Γ := Γ) (B := .pi
      (.pi N (.pi (.app mot (.bvar 0)) (.app mot (.app S (.bvar 1)))))
      (.pi N (.app mot (.bvar 0)))) loadPi succPi (.limax_same _) rfl
  exact ⟨_,piCheck (Γ := Γ) (A := motType) (B := .pi lType (.pi sType recEnd)) motiveSort loadOuter
    (w := .imax (.max L (.succ U)) U) (by familyImaxFact) rfl⟩

theorem formed :
    ∃ u, Core.Check (Staged Γ roles).1 (Staged Γ roles).2 recType (.sort u) := by
  apply sortRecursor
  · exact fromType (stored formEntry (.head _)) rfl rfl rfl
  · exact fromType (stored loadEntry (.tail _ (.head _))) rfl rfl rfl
  · exact fromType (stored nextEntry (.tail _ (.tail _ (.head _)))) rfl rfl rfl

def localLoad := Expr.pi prop (.app mot (.app Ld (.bvar 0)))
def minorL := Expr.fvar 1 localLoad
def localSucc := Expr.pi N (.pi (.app mot (.bvar 0)) (.app mot (.app S (.bvar 1))))
def minorS := Expr.fvar 2 localSucc
def pre := [mot,minorL,minorS]
def fld := Expr.fvar 3 N
def pfld := Expr.fvar 3 prop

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

private theorem loadLevels : LInstS loadCtor.rhs [U] loadCtor.rhs :=
  .linsts_lam _ _ _ _ _ rfl motiveLevels (.linsts_skip _ _ rfl rfl)

private theorem succLevels : LInstS (wrapL succBody) [U] (wrapL succBody) := by
  have ca := appLevels [.bvar 3,.bvar 2,.bvar 1,.bvar 0] (by
    simp [Expr.fvb,exprLpb]) rfl headLevels
  exact .linsts_lam _ _ _ _ _ rfl motiveLevels
    (.linsts_lam _ _ _ _ _ rfl (.linsts_skip _ _ rfl rfl)
      (.linsts_lam _ _ _ _ _ rfl (.linsts_skip _ _ rfl rfl)
        (.linsts_lam _ _ _ _ _ rfl (.linsts_skip _ _ rfl rfl)
          (.linsts_app _ _ _ _ _ rfl (.linsts_skip _ _ rfl rfl) ca))))

private theorem recApplied :
    Core.Infer (Staged Γ roles).1 (Staged Γ roles).2 (apps R pre) (.pi N (.app mot (.bvar 0))) := by
  let G := Staged Γ roles
  have head : Core.Infer G.1 G.2 R recType :=
    baseFull (.infer_const _ _ 0 _ _ _ rfl
      (stored recEntry (.tail _ (.tail _ (.tail _ (.head _))))) recLevels ⟨rfl,rfl⟩)
  have f := appInfer (Γ := G) (x := mot) (A := motType)
    (B := .pi lType (.pi sType recEnd)) head rfl (by decide) ⟨rfl,rfl⟩
  have g := appInfer (Γ := G) (x := minorL) (A := localLoad)
    (B := .pi localSucc (.pi N (.app mot (.bvar 0)))) f rfl (by decide) ⟨rfl,rfl⟩
  exact appInfer (Γ := G) (x := minorS) (A := localSucc) (B := .pi N (.app mot (.bvar 0)))
    g rfl (by decide) ⟨rfl,rfl⟩

private theorem orderedPre : LocalsAfter pre 0 :=
  .locals_after_snoc [mot,minorL] _ _ _ (by decide) (by decide)
    (.locals_after_snoc [mot] _ _ _ (by decide) (by decide)
      (.locals_after_snoc [] _ _ _ (by decide) (by decide) (.locals_after_nil _)))

private theorem orderedField : LocalsAfter (pre ++ [fld]) 0 :=
  .locals_after_snoc pre _ _ _ (by decide) (by decide) orderedPre

private theorem orderedProp : LocalsAfter (pre ++ [pfld]) 0 :=
  .locals_after_snoc pre _ _ _ (by decide) (by decide) orderedPre

def loadOpened := Expr.app minorL pfld

private theorem loadClosed : CloseLam Abs loadOpened (pre ++ [pfld]) loadCtor.rhs :=
  closeLams [pfld,minorS,minorL,mot] _ (by
    simp [closable,agrees,close,bind,loadOpened,pfld,minorS,minorL,mot,motType,localLoad,
      localSucc,prop,N,Ld,S,Expr.lbr,Expr.fvb])

def lhsField := Expr.app S fld
def call := Expr.app (apps R pre) fld
def opened := Expr.app (.app minorS fld) call

private theorem succClosed : CloseLam Abs opened (pre ++ [fld]) (wrapL succBody) :=
  closeLams [fld,minorS,minorL,mot] _ (by
    simp [closable,agrees,close,bind,opened,call,pre,apps,fld,minorS,minorL,mot,motType,
      localLoad,localSucc,prop,N,Ld,S,R,Expr.lbr,Expr.fvb])

private theorem loadEquation :
    DirectEquation (Staged Γ roles) block member loadCtor pre [pfld] loadOpened := by
  refine ⟨rfl,rfl,orderedProp,loadClosed,?_⟩
  refine ⟨⟨loadCtor.rhs,.app (.bvar 2) (.bvar 0),loadOpened,.app mot (.app Ld pfld),
    .app mot (.app Ld pfld),loadLevels,?_,?_,?_,?_,Or.inl rfl⟩⟩
  · exact .lam_tail_step _ _ _ _ (.lam_tail_step _ _ _ _ (.lam_tail_step _ _ _ _
      (.lam_tail_step _ _ _ _ (.lam_tail_nil _))))
  · exact plugCorrect _ rfl _ 0 (by decide)
  · exact appInfer (Γ := Staged Γ roles) (x := .app Ld pfld) (A := N) (B := .app mot (.bvar 0))
      recApplied rfl (by decide) ⟨rfl,rfl⟩
  · have head : Core.Infer (Staged Γ roles).1 (Staged Γ roles).2 minorL localLoad :=
      baseFull (.infer_fvar _ _ ⟨rfl,rfl⟩)
    exact appInfer (Γ := Staged Γ roles) (x := pfld) (A := prop) (B := .app mot (.app Ld (.bvar 0)))
      head rfl (by decide) ⟨rfl,rfl⟩

private theorem succEquation :
    DirectEquation (Staged Γ roles) block member nextCtor pre [fld] opened := by
  refine ⟨rfl,rfl,orderedField,succClosed,?_⟩
  refine ⟨⟨wrapL succBody,Natural.succTail,opened,.app mot lhsField,.app mot lhsField,succLevels,
    ?_,?_,?_,?_,Or.inl rfl⟩⟩
  · exact .lam_tail_step _ _ _ _ (.lam_tail_step _ _ _ _ (.lam_tail_step _ _ _ _
      (.lam_tail_step _ _ _ _ (.lam_tail_nil _))))
  · exact plugCorrect _ rfl _ 0 (by decide)
  · exact appInfer (Γ := Staged Γ roles) (x := lhsField) (A := N) (B := .app mot (.bvar 0))
      recApplied rfl (by decide) ⟨rfl,rfl⟩
  · let G := Staged Γ roles
    have head : Core.Infer G.1 G.2 minorS localSucc := baseFull (.infer_fvar _ _ ⟨rfl,rfl⟩)
    have first := appInfer (Γ := G) (x := fld) (A := N)
      (B := .pi (.app mot (.bvar 0)) (.app mot (.app S (.bvar 1)))) head rfl (by decide) ⟨rfl,rfl⟩
    exact appInfer (Γ := G) (x := call) (A := .app mot fld) (B := .app mot lhsField)
      first rfl (by decide) ⟨rfl,rfl⟩

private theorem oneNorm : LNorm L L :=
  .lnorm_atom _ _ _ (.loffset_succ _ _ _ (.loffset_base _ (fun _ h => nomatch h))) (.inl rfl)

private theorem loadField (ann : Nat → Option Nat) (Γ : Context) :
    DirectField ann Γ block member loadCtor L (some prop) :=
  .field prop prop rfl rfl ⟨rfl,rfl,Nat.le_refl _⟩ (.occurs_leaf _ _ rfl)
    ⟨L,⟨_,propSort,.inl rfl⟩,.geq_eq _ _ _ oneNorm oneNorm⟩
    (.keep (.spine_head _ (fun _ _ h => nomatch h)) (fun _ _ h => nomatch h))
    (.lp_succ _) (.linst_skip _ _ rfl rfl)

theorem certificate (ann : Nat → Option Nat) (Γ : Context) (roles : Roles) :
    DirectRecursiveMember roles ann (withColumns Γ block roles) block member := by
  refine ⟨rfl,rfl,rfl,Nat.le_of_ble_eq_true rfl,rfl,rfl,?_⟩
  refine ⟨L,[lType,sType],[false,true],rfl,Or.inl ⟨.lp_succ _,rfl⟩,⟨rfl,rfl,formed⟩,rfl,rfl,?_⟩
  intro j c minor flag atC atM atF
  cases j with
  | zero =>
    obtain rfl := Option.some.inj atC
    obtain rfl := Option.some.inj atM
    obtain rfl := Option.some.inj atF
    exact .ordinary ⟨⟨some prop,loadField ann _,rfl,
      .lam_prefix_step _ _ _ _ _ (.lam_prefix_step _ _ _ _ _
        (.lam_prefix_step _ _ _ _ _ (.lam_prefix_nil _ _)))⟩,pre,[pfld],loadOpened,loadEquation⟩
  | succ j =>
    cases j with
    | zero =>
      obtain rfl := Option.some.inj atC
      obtain rfl := Option.some.inj atM
      obtain rfl := Option.some.inj atF
      exact .recursive rfl rfl rfl (.lam_prefix_step _ _ _ _ _ (.lam_prefix_step _ _ _ _ _
        (.lam_prefix_step _ _ _ _ _ (.lam_prefix_nil _ _)))) ⟨pre,[fld],opened,succEquation⟩
    | succ j => simp [member] at atC

end VLean.Core.Families.Example.Mixed

namespace VLean.TermAdmission.MixedDirectRecursive
open Core Core.Admission Core.Families
open Core.Families.Example.Mixed (block member loadCtor nextCtor entries certificate typeBounds)

abbrev roles := Reserved.roles (canonical [])
abbrev annotations := Reserved.annotations (canonical [])
abbrev before := published roles empty block

theorem unprotected : ∀ e ∈ block.entries, e.constant.name ∉ Reserved.protectedNames := by
  intro e mem
  rw [entries] at mem
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl <;> decide

theorem familyStep : FamilyStep roles annotations empty block before :=
  .directRecursive member (certificate annotations empty roles) (by decide) (by decide) rfl typeBounds

theorem reaches : Admits [.family block] before :=
  .family .empty (fun _ _ _ _ _ h => h.elim) (by simp [NewNames])
    (fun e mem pin => (unprotected e mem pin).elim) familyStep

/-- Direct recursive admission accepts an independent field and a recursive
field in different constructors of the same block. -/
theorem mixedDirectRecursiveWitness (V : Type _) [ConLeche.SetTheory V] :
    let familyType : Expr := .const 0 []
    ∃ (Γ : Families.Context) (h : Admitted Γ) (b : Families.Block) (m : Families.Member)
      (load next : Families.Constructor),
      h.declarations = [.family b] ∧ b.members = [m] ∧ b.recursive = true ∧
      m.former.index = 0 ∧ m.former.type = .sort (.succ .zero) ∧
      m.ctors = [load,next] ∧ load.numFields = 1 ∧ next.numFields = 1 ∧
      load.type = .pi (.sort .zero) familyType ∧ next.type = .pi familyType familyType ∧
      (∀ d ∈ h.declarations, Covered d) ∧
      Sequential V h.declarations.reverse [] (fun _ _ => ConLeche.SetTheory.empty) := by
  refine ⟨before,⟨_,reaches⟩,block,member,loadCtor,nextCtor,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    ?_,trivial⟩
  intro d mem
  obtain rfl := List.mem_singleton.mp mem
  exact .inl unprotected

end VLean.TermAdmission.MixedDirectRecursive
