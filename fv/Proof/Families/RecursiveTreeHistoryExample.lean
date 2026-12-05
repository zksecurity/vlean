import Proof.Families.TreeAfterExample
import Proof.Families.Enumeration
import Spec.TermAdmission.Admitted

/-! A nonvacuity witness for a recursive family admitted after an actual history.
The function field `node : (Choice → T) → Choice → T` reads its index type from the
two-constructor enumeration `Choice`, admitted first by the plain family rule. The roles
and annotations are the ones the history hands to the next family step. -/

set_option autoImplicit false
namespace VLean.Core.Families.Example.FunctionTreeAfter
open CoreSoundness Core.Admission

abbrev priorBlock := Example.Enumeration.block
abbrev priorHistory : List Declaration := [.family priorBlock]
def priorContext : Context := published (Reserved.roles (canonical [])) empty priorBlock

/-- The enumeration is reached through actual admission. -/
theorem priorAdmitted : Admits priorHistory priorContext := by
  obtain ⟨m,cert,ix,names,recName,types,bodies⟩ :=
    Example.Enumeration.admission (Reserved.annotations (canonical [])) empty
  have step : FamilyStep (Reserved.roles (canonical [])) (Reserved.annotations (canonical []))
      empty priorBlock priorContext :=
    FamilyStep.plain m cert ix names recName types bodies
  refine Admits.family .empty (fun _ _ _ _ _ h => h.elim) (by simp [NewNames]) ?_ step
  intro e he
  change e ∈ [_,_,_,_] at he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl | rfl | rfl <;>
    exact fun pin => (of_decide_eq_false (by decide) pin).elim

/-- The roles and annotations the history supplies to the tree's family step. -/
abbrev treeRoles : Roles := Reserved.roles (canonical priorHistory)
abbrev treeAnnotations : Nat → Option Nat := Reserved.annotations (canonical priorHistory)

theorem priorUnmatched : Reserved.blockMatches (canonical []) priorBlock = false := by decide

/-- `Choice` is not a reserved block, so the prefix names nothing canonically. -/
theorem canonicalNone (i : Nat) : canonical priorHistory i = none := by
  unfold priorHistory canonical
  dsimp only
  split
  · simp [priorUnmatched]
  · rfl

/-- No prefix constant is a binder wrapper, so annotations are pointwise none. -/
theorem annotationsNone : treeAnnotations = fun _ => none := by
  funext i
  simp [treeAnnotations,Reserved.annotations,canonicalNone]

theorem treeUnmatched : Reserved.blockMatches (canonical priorHistory) block = false := by decide

/-- The actual roles: the tree block is not reserved, so every position has none. -/
theorem rolesNone (pos : Position) : treeRoles block pos = none := by
  cases pos <;> simp [treeRoles,Reserved.roles,treeUnmatched] <;> split <;> rfl

theorem priorTag : priorContext.1.constType 0 0 (.sort one) 0 :=
  .inr ⟨⟨Example.Enumeration.member.former,.former 0,0⟩,.head _,rfl,rfl,rfl⟩

/-- The recursive certificate at the actual history's roles and annotations. -/
theorem recursiveCertificate :
    RecursiveMember treeRoles treeAnnotations (withColumns priorContext block treeRoles) block member := by
  rw [annotationsNone]
  exact certificate priorTag

private def formerEntry : Entry := ⟨member.former,.former 0,0⟩
private def ctorEntry : Entry := ⟨ctor.toConstant,.ctor 0 0,0⟩
private def recEntry : Entry := ⟨member.recursor,.recursor 0,1⟩

private theorem entriesEq : block.entries = [formerEntry,ctorEntry,recEntry] := rfl

theorem freshEntries : ∀ e ∈ block.entries, Fresh priorContext e.constant.index := by
  intro e he
  rw [entriesEq] at he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl | rfl
  all_goals
    intro n t q h
    rcases h with no | ⟨old,mem,eq,_,_⟩
    · exact no
    · change old ∈ [_,_,_,_] at mem
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl <;> contradiction

theorem newNames : NewNames priorHistory (.family block) := by
  simp only [NewNames,priorHistory,List.mem_singleton,forall_eq]
  intro c hc old hold
  simp only [Declaration.constants,List.mem_map] at hc hold
  obtain ⟨e,he,rfl⟩ := hc
  obtain ⟨o,ho,rfl⟩ := hold
  rw [entriesEq] at he
  change o ∈ [_,_,_,_] at ho
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he ho
  rcases he with rfl | rfl | rfl <;> rcases ho with rfl | rfl | rfl | rfl <;> decide

theorem authentic : ∀ e ∈ block.entries, e.constant.name ∈ Reserved.protectedNames →
    Reserved.blockMatches (canonical priorHistory) block = true := by
  intro e he
  rw [entriesEq] at he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl | rfl <;>
    exact fun pin => (of_decide_eq_false (by decide) pin).elim

theorem indexNames : (block.entries.map (·.constant.index)).Nodup := by decide
theorem declNames : (block.entries.map (·.constant.name)).Nodup := by decide
theorem recName : member.recursor.name = member.former.name.str "rec" := rfl

theorem types : ∀ e ∈ block.entries, Closed e.universes e.constant.type := by
  intro e he
  rw [entriesEq] at he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl | rfl <;> exact ⟨by decide,by decide,by decide⟩

theorem bodies : ∀ c ∈ member.ctors, Closed (block.numUniverses+block.large.toNat) c.rhs := by
  intro c hc
  obtain rfl := List.mem_singleton.mp hc
  exact ⟨by decide,by decide,by decide⟩

/-- The walked telescope of `node`: the recursive function field, then its tag. -/
abbrev walked : List Expr := [closeArguments [arg] [tag] tree,tag]

/-- Separation holds for the tree, and its first clause is exercised on the actual pair:
field 0 is recursive and precedes the walked domain of field 1. -/
theorem separationCovers :
    RecursiveSeparation [field,after] walked [field] [] ∧
    [field,after][0]? = some (.fvar 2 fieldType) ∧ Expr.fvar 2 fieldType ∈ [field] ∧
    (0 : Nat) < 1 ∧ walked[1]? = some tag ∧ usesLocal 2 tag = false := by
  refine ⟨⟨?_,by simp⟩,rfl,List.mem_singleton_self _,by decide,rfl,rfl⟩
  intro i j depth A D hi hr before hj
  have ilt : i < 2 := (List.getElem?_eq_some_iff.mp hi).1
  have jlt : j < 2 := (List.getElem?_eq_some_iff.mp hj).1
  obtain rfl : i = 0 := by omega
  obtain rfl : j = 1 := by omega
  obtain rfl := Option.some.inj hj
  rfl

/-- The same clause rejects a second domain that reads the recursive field. -/
theorem separationRejectsDependent :
    ¬ RecursiveSeparation [field,after] [closeArguments [arg] [tag] tree,.app field arg] [field] [] :=
  fun sep => absurd (sep.1 0 1 2 fieldType _ rfl (List.mem_singleton_self _) (by decide) rfl) (by decide)

/-- The prior history together with every component the tree's family step at
that history takes: the certificate at the actual roles and annotations, and the
freshness, naming, authenticity and closedness side conditions. -/
theorem history :
    Admits priorHistory priorContext ∧
    RecursiveMember treeRoles treeAnnotations (withColumns priorContext block treeRoles) block member ∧
    (∀ e ∈ block.entries, Fresh priorContext e.constant.index) ∧
    NewNames priorHistory (.family block) ∧
    (∀ e ∈ block.entries, e.constant.name ∈ Reserved.protectedNames →
      Reserved.blockMatches (canonical priorHistory) block = true) ∧
    (block.entries.map (·.constant.index)).Nodup ∧
    (block.entries.map (·.constant.name)).Nodup ∧
    member.recursor.name = member.former.name.str "rec" ∧
    (∀ e ∈ block.entries, Closed e.universes e.constant.type) ∧
    (∀ c ∈ member.ctors, Closed (block.numUniverses+block.large.toNat) c.rhs) ∧
    (∀ e ∈ block.entries, treeRoles block e.position = none) :=
  ⟨priorAdmitted,recursiveCertificate,freshEntries,newNames,authentic,indexNames,declNames,recName,
    types,bodies,fun e _ => rolesNone e.position⟩

end VLean.Core.Families.Example.FunctionTreeAfter
