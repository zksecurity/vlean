import Proof.TermAdmission.NamedTemplate

set_option autoImplicit false
namespace VLean.TermAdmission
open Core Core.Admission Core.Families CoreSoundness
open ConLeche (Name)

/-- A syntax template for a singleton family using its former and at most
one other declaration. The export determines each concrete template. -/
structure SingletonTemplate where
  name : Name
  ctor : Name
  arity : Nat
  params : Nat
  dependency : Option Name
  formerType : Nat → Expr
  constructorType : Nat → Nat → Expr

def SingletonTemplate.reference (s : SingletonTemplate) : Reserved.History :=
  fun i => if i = 0 then some s.name else if i = 1 then s.dependency else none

def SingletonTemplate.identity (s : SingletonTemplate) : Reserved.FamilyIdentity :=
  ⟨familyFormals s.arity,s.params,
    (s.name,Reserved.namedTerm s.reference (familyFormals s.arity) (s.formerType 1)),
    [(s.ctor,Reserved.namedTerm s.reference (familyFormals s.arity) (s.constructorType 1 0))]⟩

def SingletonTemplate.lookup (s : SingletonTemplate) (f dep : Nat) (k : Name) : Option Nat :=
  if k = s.name then some f else if s.dependency = some k then some dep else none

private theorem namedOccurrence {h : Reserved.History} (ps : List Name)
    {k : Name} (ne : k ≠ .anonymous) {e : Expr}
    (seen : (Reserved.namedTerm h ps e).mentionsAnyConst [k] = true) :
    ∃ i, h i = some k := by
  let n : Names := ⟨fun i => (h i).getD .anonymous,fun i => ps[i]?.getD .anonymous⟩
  have found (i : Nat) (eq : (h i).getD .anonymous = k) : ∃ i, h i = some k := by
    cases hit : h i with
    | none => exact (ne (by simpa only [hit,Option.getD_none] using eq.symm)).elim
    | some j => rw [hit] at eq; exact ⟨i,hit.trans (congrArg some eq)⟩
  change (term n id e).mentionsAnyConst [k] = true at seen
  induction e with
  | bvar | sort | natLit | strLit => contradiction
  | const i us =>
    apply found i
    simpa [term,ConLeche.Expr.mentionsAnyConst,n,eq_comm] using seen
  | fvar _ _ ih => exact ih seen
  | app _ _ ih jh | lam _ _ ih jh | pi _ _ ih jh =>
    simp only [term,ConLeche.Expr.mentionsAnyConst,Bool.or_eq_true] at seen
    exact seen.elim ih jh
  | letE _ _ _ i j l =>
    simp only [term,ConLeche.Expr.mentionsAnyConst,Bool.or_eq_true] at seen
    exact seen.elim (fun h => h.elim i j) l
  | proj i _ _ ih =>
    simp only [term,ConLeche.Expr.mentionsAnyConst,Bool.or_eq_true] at seen
    exact seen.elim (fun eq => found i (by simpa [n,eq_comm] using eq)) ih

structure SingletonRaw (s : SingletonTemplate) (prior : List Declaration)
    (b : Block) (m : Member) (c : Constructor) (atDep : Nat) : Prop where
  ctors : m.ctors = [c]
  arity : b.numUniverses = s.arity
  params : b.numParams = s.params
  ctorName : c.name = s.ctor
  dependency : ∀ k, s.dependency = some k → canonical prior atDep = some k
  formerType : m.former.type = s.formerType atDep
  ctorType : c.type = s.constructorType atDep m.former.index

/-- Recover raw pinned types at the source's actual indices. A dependency
must occur in the template's former and already have its canonical name. -/
theorem SingletonTemplate.raw {s : SingletonTemplate} {prior : List Declaration} {Γ : Context}
    {b : Block} {m : Member} (history : Admits prior Γ) (one : b.members = [m])
    (key : m.former.name = s.name) (new : NewNames prior (.family b))
    (matched : Reserved.blockMatches (canonical prior) b = true)
    (record : (Reserved.familyRecord s.name).orElse (fun _ => Reserved.generatedFamilies.lookup s.name) =
      some s.identity)
    (notAnon : s.name ≠ .anonymous)
    (depDistinct : ∀ k, s.dependency = some k → k ≠ s.name ∧ k ≠ .anonymous)
    (depSeen : ∀ k, s.dependency = some k → s.identity.former.2.mentionsAnyConst [k] = true)
    (readFormer : ∀ f dep, NamedTemplate.read (s.lookup f dep) s.identity.former.2 = some (s.formerType dep))
    (readCtor : ∀ f dep, NamedTemplate.read (s.lookup f dep) (s.identity.constructors.head!).2 =
      some (s.constructorType dep f)) :
    ∃ c dep, SingletonRaw s prior b m c dep := by
  let h : Reserved.History := fun i => if i = m.former.index then some s.name else canonical prior i
  simp only [Reserved.blockMatches,one,key,record,Reserved.matchesType,SingletonTemplate.identity,Id.run_pure,List.length_cons,
    List.length_nil,Nat.zero_add,Bool.and_eq_true,beq_iff_eq] at matched
  have len : m.ctors.length = 1 := matched.1.2.symm
  obtain ⟨c,cs⟩ := List.length_eq_one_iff.mp len
  have u : b.numUniverses = s.arity := by simpa [familyFormals] using matched.1.1.2.1.2
  have np : b.numParams = s.params := matched.1.1.1.symm
  have ft : Reserved.namedTerm h (familyFormals s.arity) m.former.type = s.identity.former.2 :=
    matched.1.1.2.2
  have ct := matched.2
  rw [cs] at ct
  simp [beq_iff_eq] at ct
  have off (i : Nat) (hit : canonical prior i = some s.name) : False := by
    obtain ⟨d,hd,hk⟩ := List.mem_flatMap.mp (canonicalEntry hit)
    exact new _ (List.mem_map_of_mem (formerEntry one)) _ hd _ hk key
  have depExists : ∃ dep, ∀ k, s.dependency = some k → canonical prior dep = some k := by
    cases dep : s.dependency with
    | none => exact ⟨0,fun _ h => nomatch h⟩
    | some k =>
      obtain ⟨i,hit⟩ := namedOccurrence (familyFormals s.arity) (depDistinct _ dep).2
        (show (Reserved.namedTerm h (familyFormals s.arity) m.former.type).mentionsAnyConst [k] = true by
          rw [ft]; exact depSeen _ dep)
      have away : i ≠ m.former.index := by
        intro eq
        simp only [h,eq,ite_true,Option.some.injEq] at hit
        exact (depDistinct _ dep).1 hit.symm
      refine ⟨i,?_⟩
      intro k' eq
      obtain rfl := Option.some.inj eq.symm
      simpa only [h,ite_eq_right away] using hit
  obtain ⟨dep,dept⟩ := depExists
  have inv (i j : Nat) (read : s.lookup m.former.index dep ((h i).getD .anonymous) = some j) : i = j := by
    unfold SingletonTemplate.lookup at read
    split at read
    · rename_i same
      obtain rfl := Option.some.inj read
      by_cases self : i = m.former.index
      · exact self
      have readKey : (canonical prior i).getD .anonymous = s.name := by simpa [h,self] using same
      cases hit : canonical prior i with
      | none => exact (notAnon (by simpa only [hit,Option.getD_none] using readKey.symm)).elim
      | some k => rw [hit] at readKey; exact (off i (hit.trans (congrArg some readKey))).elim
    · split at read
      · rename_i readDep
        obtain rfl := Option.some.inj read
        let k := (h i).getD .anonymous
        have depKey := dept _ readDep
        have away : i ≠ m.former.index := by
          intro eq
          apply (depDistinct k readDep).1
          simp [k,h,eq]
        have iKey : canonical prior i = some k := by
          cases hit : canonical prior i with
          | none =>
            have kn : k = .anonymous := by simp [k,h,away,hit]
            exact ((depDistinct k readDep).2 kn).elim
          | some j =>
            change some j = _
            simp [k,h,away,hit]
        have retain : k ∈ Reserved.protectedNames ++ [k] := List.mem_append_right _ (.head _)
        exact historyNamesInjective history [k]
          ((historyNamesPinned prior [k] iKey retain).trans (historyNamesPinned prior [k] depKey retain).symm)
      · contradiction
  refine ⟨c,dep,cs,u,np,ct.1.1,dept,NamedTemplate.readBack h _ _ inv (ft ▸ readFormer _ _),?_⟩
  have ctorEq : Reserved.namedTerm h (familyFormals s.arity) c.type = s.identity.constructors.head!.2 := ct.2
  exact NamedTemplate.readBack h _ _ inv (ctorEq ▸ readCtor _ _)

end VLean.TermAdmission
