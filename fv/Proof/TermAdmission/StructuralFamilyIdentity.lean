import Proof.TermAdmission.StructuralFamilyShape
import Proof.TermAdmission.NamedTemplate

set_option autoImplicit false
namespace VLean.TermAdmission.StructuralShape
open Core Core.Admission Core.Families CoreSoundness
open ConLeche (natName)

inductive StructurePin where
  | punit | pprod | classNat
  deriving DecidableEq

def StructurePin.name : StructurePin → ConLeche.Name
  | .punit => .str .anonymous "PUnit"
  | .pprod => .str .anonymous "PProd"
  | .classNat => .str .anonymous "OfNat"

def StructurePin.ctor (pin : StructurePin) : ConLeche.Name :=
  pin.name.str (if pin = .punit then "unit" else "mk")

def StructurePin.arity : StructurePin → Nat
  | .pprod => 2
  | _ => 1

def StructurePin.params : StructurePin → Nat
  | .punit => 0
  | _ => 2

def StructurePin.formerType (pin : StructurePin) (nt : Nat) : Expr :=
  match pin with
  | .punit => .sort (.param 0)
  | .pprod => pprodFormer
  | .classNat => ofNatFormer nt

def StructurePin.ctorType (pin : StructurePin) (nt f : Nat) : Expr :=
  match pin with
  | .punit => .const f [.param 0]
  | .pprod => pprodCtor f
  | .classNat => ofNatCtor nt f

private def StructurePin.reference (pin : StructurePin) : Reserved.History :=
  fun i => if i = 0 then some pin.name else if i = 1 then some natName else none

private def StructurePin.lookup (pin : StructurePin) (f nt : Nat) (k : ConLeche.Name) : Option Nat :=
  if k = pin.name then some f else if pin = .classNat ∧ k = natName then some nt else none

theorem StructurePin.familyRecord (pin : StructurePin) :
    (Reserved.familyRecord pin.name).orElse (fun _ => Reserved.generatedFamilies.lookup pin.name) =
      some ⟨familyFormals pin.arity,pin.params,
        (pin.name,Reserved.namedTerm pin.reference (familyFormals pin.arity) (pin.formerType 1)),
        [(pin.ctor,Reserved.namedTerm pin.reference (familyFormals pin.arity) (pin.ctorType 1 0))]⟩ := by
  cases pin <;> rfl

private theorem ofNatIndex {h : Reserved.History} {t : Expr}
    (eq : Reserved.namedTerm h (familyFormals 1) t =
      Reserved.namedTerm StructurePin.classNat.reference (familyFormals 1) (ofNatFormer 1)) :
    ∃ i, h i = some natName := by
  have piView (e : Expr) {a b : ConLeche.Expr}
      (hit : Reserved.namedTerm h (familyFormals 1) e = .forallE a b) :
      ∃ d r, Reserved.namedTerm h (familyFormals 1) d = a ∧
        Reserved.namedTerm h (familyFormals 1) r = b := by
    cases e <;> try contradiction
    case pi d r =>
      have ⟨l,r'⟩ := ConLeche.Expr.forallE.inj hit
      exact ⟨d,r,l,r'⟩
  have asPi : Reserved.namedTerm h (familyFormals 1) t =
      .forallE (.sort (.succ (.param (.num .anonymous 0))))
        (.forallE (.const natName []) (.sort (.succ (.param (.num .anonymous 0))))) := eq
  obtain ⟨_,inner,_,tail⟩ := piView t asPi
  obtain ⟨dom,_,domKey,_⟩ := piView inner tail
  cases dom <;> try contradiction
  case const i ls =>
    have same : (h i).getD .anonymous = natName := (ConLeche.Expr.const.inj domKey).1
    cases hit : h i with
    | none => rw [hit] at same; contradiction
    | some k =>
      rw [hit] at same
      exact ⟨i,hit.trans (congrArg some same)⟩

/-- Raw types of the three preinstalled structures, read at the history's
indices. For `OfNat`, the index of the referenced pinned Nat is recorded. -/
structure StructureIdentity (pin : StructurePin) (prior : List Declaration)
    (b : Block) (m : Member) (c : Constructor) (nt : Nat) : Prop where
  ctors : m.ctors = [c]
  arity : b.numUniverses = pin.arity
  params : b.numParams = pin.params
  ctorName : c.name = pin.ctor
  natKey : pin = .classNat → canonical prior nt = some natName
  formerType : m.former.type = pin.formerType nt
  ctorType : c.type = pin.ctorType nt m.former.index

theorem structureIdentity {pin : StructurePin} {prior : List Declaration} {Γ : Context} {b : Block} {m : Member}
    (history : Admits prior Γ)
    (one : b.members = [m]) (key : m.former.name = pin.name) (new : NewNames prior (.family b))
    (matched : Reserved.blockMatches (canonical prior) b = true) :
    ∃ c nt, StructureIdentity pin prior b m c nt := by
  let h : Reserved.History := fun i => if i = m.former.index then some pin.name else canonical prior i
  simp only [Reserved.blockMatches,one,key,pin.familyRecord,Reserved.matchesType,Id.run_pure,List.length_cons,
    List.length_nil, Nat.zero_add, Bool.and_eq_true,beq_iff_eq] at matched
  have nctor : m.ctors.length = 1 := matched.1.2.symm
  obtain ⟨c,cs⟩ := List.length_eq_one_iff.mp nctor
  have u : b.numUniverses = pin.arity := by simpa [familyFormals] using matched.1.1.2.1.2
  have p : b.numParams = pin.params := matched.1.1.1.symm
  have ft : Reserved.namedTerm h (familyFormals pin.arity) m.former.type =
      Reserved.namedTerm pin.reference (familyFormals pin.arity) (pin.formerType 1) := matched.1.1.2.2
  have ct := matched.2
  rw [cs] at ct
  simp [beq_iff_eq] at ct
  have oldOff (i : Nat) (hit : canonical prior i = some pin.name) : False := by
    obtain ⟨d,hd,hk⟩ := List.mem_flatMap.mp (canonicalEntry hit)
    exact new _ (List.mem_map_of_mem (formerEntry one)) _ hd _ hk key
  have ntExists : ∃ nt, pin = .classNat → canonical prior nt = some natName := by
    by_cases isOf : pin = .classNat
    · subst pin
      obtain ⟨i,found⟩ := ofNatIndex ft
      by_cases self : i = m.former.index
      · simp [h,self, StructurePin.name, natName] at found
      · exact ⟨i,fun _ => by simpa [h,self] using found⟩
    · exact ⟨0,fun eq => (isOf eq).elim⟩
  obtain ⟨nt,ntKey⟩ := ntExists
  have left (i j : Nat) (eq : pin.lookup m.former.index nt ((h i).getD .anonymous) = some j) : i = j := by
    unfold StructurePin.lookup at eq
    split at eq
    · rename_i same
      have jEq := Option.some.inj eq
      subst j
      by_cases hi : i = m.former.index
      · exact hi
      · have : (canonical prior i).getD .anonymous = pin.name := by simpa [h,hi] using same
        cases ir : canonical prior i with
        | none => rw [ir] at this; cases pin <;> contradiction
        | some k =>
          rw [ir] at this
          exact (oldOff i (ir.trans (congrArg some this))).elim
    · split at eq
      · rename_i yes
        obtain ⟨isOf,natEq⟩ := yes
        obtain rfl := Option.some.inj eq
        have hn := ntKey isOf
        have off : i ≠ m.former.index := by
          intro e
          subst pin
          simp [h,e,StructurePin.name,natName] at natEq
        have inPrior : canonical prior i = some natName := by
          simp only [h,ite_eq_right off] at natEq
          cases hi : canonical prior i with
          | none => rw [hi] at natEq; contradiction
          | some k =>
            rw [hi] at natEq
            exact congrArg some natEq
        have keep : natName ∈ Reserved.protectedNames ++ [] := by decide
        exact historyNamesInjective history []
          ((historyNamesPinned prior [] inPrior keep).trans (historyNamesPinned prior [] hn keep).symm)
      · contradiction
  have cf : NamedTemplate.read (pin.lookup m.former.index nt)
      (Reserved.namedTerm pin.reference (familyFormals pin.arity) (pin.formerType 1)) =
      some (pin.formerType nt) := by cases pin <;> rfl
  have cc : NamedTemplate.read (pin.lookup m.former.index nt)
      (Reserved.namedTerm pin.reference (familyFormals pin.arity) (pin.ctorType 1 0)) =
      some (pin.ctorType nt m.former.index) := by cases pin <;> rfl
  refine ⟨c,nt,cs,u,p,ct.1.1,ntKey,NamedTemplate.readBack h _ _ left (ft ▸ cf),?_⟩
  exact NamedTemplate.readBack h _ _ left ((show Reserved.namedTerm h (familyFormals pin.arity) c.type = _ from ct.2) ▸ cc)

end VLean.TermAdmission.StructuralShape
