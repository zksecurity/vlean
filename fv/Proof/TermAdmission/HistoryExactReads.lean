/- Extract exact type and definition-value reads from an already admitted
   history. Replay can use membership in the declaration list instead of
   repeatedly unfolding each accumulated context column. -/
import Proof.TermAdmission.Ownership

set_option autoImplicit false
namespace VLean.TermAdmission.HistoryExactReads
open Core Core.Admission Core.Families

def typesOf : Declaration → List (Nat × Nat × Expr)
  | .point p => [(p.index,p.universes,p.type)]
  | .family b => b.entries.map fun e => (e.constant.index,e.universes,e.constant.type)
  | .quotient _ => []
  | .nested _ => []

def valuesOf : Declaration → List (Nat × Expr)
  | .point p => (p.value.published?).toList.map (fun v => (p.index,v))
  | _ => []

theorem typeRead {xs : List Declaration} {G : Context} (h : Admits xs G)
    {i n : Nat} {t : Expr} (mem : (i,n,t) ∈ xs.flatMap typesOf) : G.1.constType i n t 0 := by
  induction h with
  | empty => cases mem
  | @point prior before after p earlier new step ih =>
    cases step
    simp only [List.flatMap_cons,typesOf,List.singleton_append,List.mem_cons,Prod.mk.injEq] at mem
    exact mem.elim (fun e => .inr ⟨e.1,e.2.1,e.2.2⟩) (fun prev => .inl (ih prev))
  | @quotient prior before after d earlier new step ih =>
    simp only [List.flatMap_cons,typesOf,List.nil_append] at mem
    cases step
    rcases d with ⟨j,k,e,f,mk⟩
    cases k <;> exact .inl (ih mem)
  | @family prior before after b earlier fresh new auth step ih =>
    rw [familyResult step]
    simp only [List.flatMap_cons,typesOf,List.mem_append,List.mem_map,Prod.mk.injEq] at mem
    rcases mem with ⟨e,inEntries,hi,hu,ht⟩ | prev
    · exact .inr ⟨e,inEntries,hi,hu,ht⟩
    · exact .inl (ih prev)
  | @nested prior before after p src w earlier new unprotected step ih =>
    simp only [List.flatMap_cons,typesOf,List.nil_append] at mem
    rw [step.publication]
    unfold Nested.PublicBlock.published Nested.PublicBlock.auxTypes Families.published withTypes
    exact .inl (.inl (ih mem))

theorem valueRead {xs : List Declaration} {G : Context} (h : Admits xs G)
    {i : Nat} {v : Expr} (mem : (i,v) ∈ xs.flatMap valuesOf) : G.1.constValue i v 0 := by
  induction h with
  | empty => cases mem
  | @point prior before after p earlier new step ih =>
    cases step
    simp only [List.flatMap_cons,valuesOf,List.mem_append,List.mem_map,Prod.mk.injEq] at mem
    rcases mem with ⟨value,atPoint,idx,eq⟩ | prev
    · exact .inr ⟨idx.symm,Option.mem_toList.mp (eq ▸ atPoint)⟩
    · exact .inl (ih prev)
  | @quotient prior before after d earlier new step ih =>
    simp only [List.flatMap_cons,valuesOf,List.nil_append] at mem
    cases step
    rcases d with ⟨j,k,e,f,mk⟩
    cases k <;> exact .inl (ih mem)
  | @family prior before after b earlier fresh new auth step ih =>
    rw [familyResult step]
    simp only [List.flatMap_cons,valuesOf,List.nil_append] at mem
    exact ih mem
  | @nested prior before after p src w earlier new unprotected step ih =>
    simp only [List.flatMap_cons,valuesOf,List.nil_append] at mem
    rw [step.publication]
    exact ih mem

private theorem lookupMem {α : Type} {entries : List (Nat × α)} {i : Nat} {data : α}
    (hit : entries.lookup i = some data) : (i,data) ∈ entries := by
  obtain ⟨left,right,eq,_⟩ := List.lookup_eq_some_iff.mp hit
  rw [eq]
  exact List.mem_append_right _ (.head _)

theorem typeAt {xs : List Declaration} {G : Context} (h : Admits xs G)
    {i n : Nat} {t : Expr} (hit : (xs.flatMap typesOf).lookup i = some (n,t)) :
    G.1.constType i n t 0 :=
  typeRead h (lookupMem hit)

theorem valueAt {xs : List Declaration} {G : Context} (h : Admits xs G)
    {i : Nat} {v : Expr} (hit : (xs.flatMap valuesOf).lookup i = some v) :
    G.1.constValue i v 0 :=
  valueRead h (lookupMem hit)

end VLean.TermAdmission.HistoryExactReads
