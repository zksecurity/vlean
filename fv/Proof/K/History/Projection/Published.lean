import Proof.K.History.Closure
import Proof.TermAdmission.HistoryNames

/-! The facts published by one declaration, read from the declaration alone.
An admission step adds exactly these facts to the preceding context. Reserved
roles need no reference to the history: an admitted member with a protected
name has matched its pinned block, so the name determines the role. -/

set_option autoImplicit false
namespace VLean.K.History.Projection
open VLean.Core VLean.Core.Families VLean.Core.Admission VLean.TermAdmission
open VLean.Core.Families.Nested (PublicBlock RecursorRecord RuleRecord)

/-- The slots introduced by a declaration. -/
def Owns (d : Declaration) (i : Nat) : Prop := ∃ n, (i,n) ∈ d.constants

/-- The role of a member whose block matches its pin. The match itself is
checked by the admission step (`Reserved.roles`). -/
def nameRole (n : ConLeche.Name) : Option ReservedRole :=
  if Reserved.protectedNames.contains n then
    some { natAddress := n == ConLeche.natName,
           natCtorAddress := if n == ConLeche.natZeroName then some false else
             if n == ConLeche.natSuccName then some true else none,
           natOpClass := if n == ConLeche.natSuccName then 15 else 0,
           boolCtorAddress := if n == ConLeche.boolTrueName then some true else
             if n == ConLeche.boolFalseName then some false else none,
           stringAddress := [StringPin.stringType, .listNil, .listCons, .charType].find?
             fun p => n == stringName p }
  else none

def constantAt (b : Block) : Position → Option Constant
  | .former i => b.members[i]?.map (·.former)
  | .ctor i j => (b.members[i]?).bind fun m => m.ctors[j]?.map (·.toConstant)
  | .recursor i => b.members[i]?.map (·.recursor)

def nameRoles : Roles := fun b pos => (constantAt b pos).bind fun c => nameRole c.name

/-- The context published by a declaration on its own. -/
def own : Declaration → Context
  | .point d => publishPoint empty d
  | .quotient d => publishQuotient empty d
  | .family b => published nameRoles empty b
  | .nested p => p.published empty nameRoles

/-- The observations which have a value at every slot. -/
structure Total where
  kind : SlotKind
  natOpClass : Nat
  eliminator : Bool
  eagerReduce : Bool
  natAddress : Bool
  natCtorAddress : Option Bool
  boolCtorAddress : Option Bool
  stringAddress : Option StringPin
  quotAddress : Option QuotPin
  slotType : Expr
  slotPrivate : Bool
  universeCount : Nat
  isInd : Bool

def total (Γ : Context) (i : Nat) : Total where
  kind := Γ.1.kind i
  natOpClass := Γ.1.natOpClass i
  eliminator := Γ.1.eliminator i
  eagerReduce := Γ.1.eagerReduce i
  natAddress := Γ.1.natAddress i
  natCtorAddress := Γ.1.natCtorAddress i
  boolCtorAddress := Γ.1.boolCtorAddress i
  stringAddress := Γ.1.stringAddress i
  quotAddress := Γ.1.quotAddress i
  slotType := Γ.1.slotType i
  slotPrivate := Γ.1.slotPrivate i
  universeCount := Γ.2.universeCount i
  isInd := Γ.2.isInd i

/-- The context `after` has the facts of `before` and those of `d`. The first
field needs an unused slot because a point sets only some of the observations. -/
structure Adds (before : Context) (d : Declaration) (after : Context) : Prop where
  inside : ∀ i, Owns d i → total before i = total empty i → total after i = total (own d) i
  outside : ∀ i, ¬Owns d i → total after i = total before i
  exprPrivate : ∀ e, after.2.exprPrivate e = before.2.exprPrivate e
  constType : ∀ c n t q, after.1.constType c n t q ↔
    before.1.constType c n t q ∨ (own d).1.constType c n t q
  constValue : ∀ c v q, after.1.constValue c v q ↔
    before.1.constValue c v q ∨ (own d).1.constValue c v q
  recData : ∀ c np ni q, after.1.recData c np ni q ↔
    before.1.recData c np ni q ∨ (own d).1.recData c np ni q
  ctorOf : ∀ k c j, after.2.ctorOf k c j ↔ before.2.ctorOf k c j ∨ (own d).2.ctorOf k c j
  indData : ∀ c np ni nc rf, after.2.indData c np ni nc rf ↔
    before.2.indData c np ni nc rf ∨ (own d).2.indData c np ni nc rf
  ctorData : ∀ k np nf q, after.2.ctorData k np nf q ↔
    before.2.ctorData k np nf q ∨ (own d).2.ctorData k np nf q
  recK : ∀ r n q, after.2.recK r n q ↔ before.2.recK r n q ∨ (own d).2.recK r n q
  recItem : ∀ r j nf k body, after.2.recItem r j nf k body ↔
    before.2.recItem r j nf k body ∨ (own d).2.recItem r j nf k body

/-- The facts of a declaration concern only its own slots. -/
structure Scoped (d : Declaration) : Prop where
  typed : ∀ i, HasType (own d) i ↔ Owns d i
  constValue : ∀ c v q, (own d).1.constValue c v q → Owns d c
  recData : ∀ c np ni q, (own d).1.recData c np ni q → Owns d c
  ctorOf : ∀ k c j, (own d).2.ctorOf k c j → Owns d k ∧ Owns d c
  indData : ∀ c np ni nc rf, (own d).2.indData c np ni nc rf → Owns d c
  ctorData : ∀ k np nf q, (own d).2.ctorData k np nf q → Owns d k
  recK : ∀ r n q, (own d).2.recK r n q → Owns d r
  recItem : ∀ r j nf k body, (own d).2.recItem r j nf k body → Owns d r

/-! ### Reserved roles -/

theorem entryPosition {b : Block} {e : Entry} (mem : e ∈ b.entries) :
    constantAt b e.position = some e.constant := by
  rcases List.mem_append.mp mem with old | new
  · rcases List.mem_append.mp old with former | ctor
    · obtain ⟨⟨m,i⟩,hit,rfl⟩ := List.mem_map.mp former
      simp [constantAt,List.mk_mem_zipIdx_iff_getElem?.mp hit]
    · obtain ⟨⟨m,i⟩,hit,row⟩ := List.mem_flatMap.mp ctor
      obtain ⟨⟨c,j⟩,hj,rfl⟩ := List.mem_map.mp row
      simp [constantAt,List.mk_mem_zipIdx_iff_getElem?.mp hit,List.mk_mem_zipIdx_iff_getElem?.mp hj]
  · obtain ⟨⟨m,i⟩,hit,rfl⟩ := List.mem_map.mp new
    simp [constantAt,List.mk_mem_zipIdx_iff_getElem?.mp hit]

/-- The history affects the role only through the match of the whole block. -/
theorem roles_eq (h : Reserved.History) (b : Block) (pos : Position) :
    Reserved.roles h b pos = if Reserved.blockMatches h b then nameRoles b pos else none := by
  cases pos <;> cases matched : Reserved.blockMatches h b <;>
    simp only [Reserved.roles,nameRoles,constantAt,nameRole,matched] <;>
    (try cases b.members[_]? <;> simp) <;> grind

theorem roles_agree {h : Reserved.History} {b : Block}
    (authentic : ∀ e ∈ b.entries, e.constant.name ∈ Reserved.protectedNames →
      Reserved.blockMatches h b = true) {e : Entry} (mem : e ∈ b.entries) :
    Reserved.roles h b e.position = nameRoles b e.position := by
  rw [roles_eq]
  split
  · rfl
  · next unmatched =>
    have free : e.constant.name ∉ Reserved.protectedNames := fun bad => unmatched (authentic e mem bad)
    simp [nameRoles,entryPosition mem,nameRole,free]

end VLean.K.History.Projection
