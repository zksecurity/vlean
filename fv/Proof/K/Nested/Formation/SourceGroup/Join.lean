import Proof.K.Nested.Formation.SourceGroup.Groups

/-! When can lookups at one structural root be answered by one group?

The request relation below records the interface, position and member
address. It places no restriction on the key used to collect the requests.
Each request has a member opening and an in-range position. At a typed slot
the history supplies a group with that opening. The theorem characterizes
the extra agreement needed to answer the whole collection with one group.

This is a fact about the source table. Realizing a collection of requests
by an accepted circuit evaluation is a separate obligation. -/

set_option autoImplicit false
namespace VLean.K.Nested.Formation.SourceGroup
open Swirl J0 Expressions Core.Families.Nested

variable {log : Log} {slot : Digest → Nat} {root x y a b : Digest}
  {i : F} {g : SourceGroup}

/-- At one position, the slots agree exactly when the interfaces agree. -/
theorem MemberAddress.slot_iff (good : ¬Bad log) (functional : Functional log)
    (injective : Function.Injective slot)
    (left : MemberAddress log root x i a) (right : MemberAddress log root y i b) :
    slot a = slot b ↔ x = y := by
  constructor
  · intro same
    cases injective same
    exact (left.eq good right).2.1
  · rintro rfl
    exact congrArg slot (left.unique functional right)

namespace Join

def AtSlot (g : SourceGroup) (i : F) (s : Nat) : Prop :=
  ∃ m, g.members[i.val]? = some m ∧ m.former.index = s

/-- A known group can answer a member lookup precisely at its own interface. -/
theorem member_iff (good : ¬Bad log) (functional : Functional log)
    (injective : Function.Injective slot) (known : Rooted log slot g root x)
    (member : MemberAddress log root y i a) (inside : i.val < g.members.length) :
    AtSlot g i (slot a) ↔ x = y := by
  obtain ⟨j,addr,pos,who,index⟩ := known.members (List.getElem?_eq_getElem inside)
  cases Fin.ext pos
  rw [← who.slot_iff good functional injective member, ← index]
  exact ⟨fun ⟨_,h,s⟩ => (Option.some.inj ((List.getElem?_eq_getElem inside).symm.trans h)) ▸ s,
    fun eq => ⟨_,List.getElem?_eq_getElem inside,eq⟩⟩

abbrev Requests := Digest → F → Digest → Prop

/-- Repeated positions agree. Once a slot is typed, its group must also
answer all the other positions, including any untyped ones. -/
def Compatible (R : Requests) (slot : Digest → Nat) (typed : Nat → Prop) : Prop :=
  ∀ {x y i j a b}, R x i a → R y j b → (i = j ∨ typed (slot a)) → x = y

/-- A response with the required dimensions and each requested slot. A
typed slot requires a group from the history. -/
def Answers (R : Requests) (slot : Digest → Nat) (typed : Nat → Prop)
    (group : SourceGroup → Prop) (u np count : F) (g : SourceGroup) : Prop :=
  g.numUniverses = u.val ∧ g.numParams = np.val ∧ g.members.length = count.val ∧
  ∀ {x i a}, R x i a → AtSlot g i (slot a) ∧ (typed (slot a) → group g)

variable {R : Requests} {typed : Nat → Prop} {group : SourceGroup → Prop}
  {u np count : F} {specs : List Digest}

private theorem from_answer (good : ¬Bad log) (injective : Function.Injective slot)
    {s : Digest} (known : Rooted log slot g s y)
    (member : MemberAddress log root x i a) (h : AtSlot g i (slot a)) : x = y := by
  obtain ⟨_,position,same⟩ := h
  obtain ⟨_,addr,_,who,index⟩ := known.members position
  cases injective (index.symm.trans same)
  exact (member.eq good who).2.1

private theorem untyped_group (functional : Functional log)
    (valid : ∀ {x i a}, R x i a → MemberAddress log root x i a ∧ i.val < count.val)
    (agree : Compatible R slot typed) (noneTyped : ∀ {x i a}, R x i a → ¬typed (slot a)) :
    ∃ g, Answers R slot typed group u np count g := by
  classical
  let atPos (k : Nat) (a : Digest) := ∃ x i, R x i a ∧ i.val = k
  let member (k : Fin count.val) : SourceMember :=
    if h : ∃ a, atPos k.val a then ⟨⟨slot h.choose,.anonymous,.bvar 0⟩,0,[]⟩ else filler
  refine ⟨⟨np.val,u.val,List.ofFn member,false⟩,rfl,rfl,List.length_ofFn,?_⟩
  intro x i a read
  obtain ⟨address,lt⟩ := valid read
  refine ⟨⟨member ⟨i.val,lt⟩,?_,?_⟩,fun h => (noneTyped read h).elim⟩
  · simp; exact lt
  · have exists_ : ∃ z, atPos i.val z := ⟨a,x,i,read,rfl⟩
    simp only [member,dite_eq_left exists_]
    obtain ⟨y,j,other,pos⟩ := exists_.choose_spec
    cases Fin.ext pos
    cases agree other read (.inl rfl)
    exact congrArg slot ((valid other).1.unique functional address)

/-- Exact criterion for one group to answer the reads at a structural root. -/
theorem answers_iff (good : ¬Bad log) (functional : Functional log)
    (injective : Function.Injective slot) (families : Families log slot group)
    (opened : Opens log u np count specs root) (size : specs.length = count.val)
    (valid : ∀ {x i a}, R x i a → MemberAddress log root x i a ∧ i.val < count.val)
    (prior : ∀ {x i a}, R x i a → typed (slot a) → ∃ g, group g ∧ Rooted log slot g root x) :
    (∃ g, Answers R slot typed group u np count g) ↔ Compatible R slot typed := by
  constructor
  · rintro ⟨g,_,_,_,answer⟩ x y i j a b left right (rfl | ty)
    · obtain ⟨_,p,li⟩ := (answer left).1
      obtain ⟨_,q,ri⟩ := (answer right).1
      cases Option.some.inj (p.symm.trans q)
      exact ((valid left).1.slot_iff good functional injective (valid right).1).mp
        (li.symm.trans ri)
    · obtain ⟨_,_,known⟩ := families ((answer left).2 ty)
      exact (from_answer good injective known (valid left).1 (answer left).1).trans
        (from_answer good injective known (valid right).1 (answer right).1).symm
  intro agree
  by_cases someTyped : ∃ x i a, R x i a ∧ typed (slot a)
  · obtain ⟨x,i,a,left,ty⟩ := someTyped
    obtain ⟨g,mem,known⟩ := prior left ty
    obtain ⟨arity,params,len⟩ := known.dims good opened.chain
    have length := len.trans size
    refine ⟨g,arity,params,length,?_⟩
    intro y j b right
    obtain ⟨who,lt⟩ := valid right
    exact ⟨(member_iff good functional injective known who (length.symm ▸ lt)).mpr
      (agree left right (.inr ty)),fun _ => mem⟩
  exact untyped_group functional valid agree fun read ty => someTyped ⟨_,_,_,read,ty⟩

/-- A common bound root supplies the criterion, for every typing predicate. -/
theorem compatible_of_bound (good : ¬Bad log) {bound : Digest}
    (boundAt : ∀ {x i a}, R x i a → Hash log 58 [root,x] bound) : Compatible R slot typed :=
  fun l r _ => (bound_eq good (boundAt l) (boundAt r)).2

end Join
end VLean.K.Nested.Formation.SourceGroup

#print axioms VLean.K.Nested.Formation.SourceGroup.MemberAddress.slot_iff
#print axioms VLean.K.Nested.Formation.SourceGroup.Join.member_iff
#print axioms VLean.K.Nested.Formation.SourceGroup.Join.answers_iff
#print axioms VLean.K.Nested.Formation.SourceGroup.Join.compatible_of_bound
