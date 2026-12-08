import Proof.Families.NestedAliasCompare
import Proof.Families.NestedLiteralStream
import ConLeche.Kernel.Inductives.GenRec

/-!
Positive syntax certificates for class selection. Requiring all keys of
one source family to match avoids assuming that an unsuccessful pure
conversion test terminates. The certificate uses literal parameter pairs
(reflexive, or a transparent nullary alias) and positive level equivalence.
It is a proof-side candidate, not an admission premise.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedLiteralMatching
open ConLeche VLean.FamilySoundness.NestedAliasCompare

def KeyMatchLiteral (env : Env) (p : BlockShape) (formerTys : List Expr)
    (M : TargetMajor) (us : List Level) (ds : List Expr) : Prop :=
  Level.isEquivList M.lvls us = some true ∧
    PairsLit env (targetAbs p.memberNames (p.lps.map .param)
      (targetHoles formerTys M.pfvs.length)) M.pfvs M.ds ds

theorem KeyMatchLiteral.run {env : Env} {p : BlockShape} {formerTys : List Expr}
    {M : TargetMajor} {us : List Level} {ds : List Expr}
    (h : KeyMatchLiteral env p formerTys M us ds) :
    targetClassMatch (pureOps .verified) env p formerTys M.pfvs M.lvls M.ds us ds = .ok true := by
  have params := targetParamsDefEq_of_literal (d := M.pfvs.length + formerTys.length) h.2
  simp [targetClassMatch,h.1,params]

def selectedRows (M : TargetMajor) (table : List NestCtorNf) : List NestCtorNf :=
  table.filter fun e => M.ctors.any (·.1.name == e.ctor)

def selectedClasses (table : List NestCtorNf) (Ms : List TargetMajor) : List TargetMajor :=
  Ms.map fun M => { M with nfs := selectedRows M table }

def MatchesTable (env : Env) (p : BlockShape) (formerTys : List Expr)
    (Ms : List TargetMajor) (table : List NestCtorNf) : Prop :=
  ∀ M ∈ Ms, ∀ e ∈ table, M.ctors.any (·.1.name == e.ctor) = true →
    KeyMatchLiteral env p formerTys M e.lvls e.ds

theorem targetMajorNfs_of_literal {env : Env} {p : BlockShape} {formerTys : List Expr}
    (M : TargetMajor) : ∀ table : List NestCtorNf,
      (∀ e ∈ table, M.ctors.any (·.1.name == e.ctor) = true →
        KeyMatchLiteral env p formerTys M e.lvls e.ds) →
      targetMajorNfs (pureOps .verified) env p formerTys M.pfvs M.lvls M.ds M.ctors table =
        .ok (selectedRows M table)
  | [], _ => rfl
  | e :: table, h => by
    have tail := targetMajorNfs_of_literal M table (fun e he => h e (List.mem_cons_of_mem _ he))
    by_cases has : M.ctors.any (·.1.name == e.ctor) = true
    · have key := (h e (List.mem_cons_self ..) has).run
      simp [targetMajorNfs,tail,has,key,selectedRows,bind,Except.bind,pure,Except.pure]
    · have no : M.ctors.any (·.1.name == e.ctor) = false := Bool.eq_false_iff.mpr has
      simp [targetMajorNfs,tail,no,selectedRows,bind,Except.bind,pure,Except.pure]

theorem classesNfs_of_literal {env : Env} {p : BlockShape} {formerTys : List Expr}
    (table : List NestCtorNf) : ∀ Ms : List TargetMajor,
      MatchesTable env p formerTys Ms table →
      classesNfs (pureOps .verified) env p formerTys table Ms = .ok (selectedClasses table Ms)
  | [], _ => rfl
  | M :: Ms, h => by
    have head := targetMajorNfs_of_literal M table (h M (List.mem_cons_self ..))
    have tail := classesNfs_of_literal table Ms (fun N hN => h N (List.mem_cons_of_mem _ hN))
    simp [classesNfs,head,tail,selectedClasses,bind,Except.bind,pure,Except.pure]

theorem selectedRows_mem {M : TargetMajor} {table : List NestCtorNf} {e : NestCtorNf} :
    e ∈ selectedRows M table ↔ e ∈ table ∧ M.ctors.any (·.1.name == e.ctor) = true := by
  exact List.mem_filter

theorem ctorRows_nonempty {M : TargetMajor} {table : List NestCtorNf}
    {ctor : ConstantVal × Nat} (present : ctor ∈ M.ctors)
    (own : ∃ e ∈ table, e.ctor = ctor.1.name) :
    ((selectedRows M table).filter (·.ctor == ctor.1.name)) ≠ [] := by
  obtain ⟨e,he,hctor⟩ := own
  have member : e ∈ (selectedRows M table).filter (·.ctor == ctor.1.name) := by
    apply List.mem_filter.mpr
    refine ⟨selectedRows_mem.mpr ⟨he,?_⟩,by simp [hctor]⟩
    exact List.any_eq_true.mpr ⟨ctor,present,by simp [hctor]⟩
  intro empty
  rw [empty] at member
  contradiction

end VLean.FamilySoundness.NestedLiteralMatching
