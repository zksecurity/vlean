import Proof.K.History.Projection.Published

/-! Each admission step adds the facts of its declaration, and every one of
those facts concerns a slot of the declaration. -/

set_option autoImplicit false
namespace VLean.K.History.Projection
open VLean.Core VLean.Core.Families VLean.Core.Admission VLean.TermAdmission
open VLean.Core.Families.Nested (PublicBlock RecursorRecord RuleRecord)
open Closure (formerEntry recursorEntry ctorEntry)

variable {before : Context}

/-! ### One published slot -/

theorem owns_point {d : Point} {i : Nat} : Owns (.point d) i ↔ i = d.index := by
  simp [Owns,Declaration.constants]

theorem owns_quotient {d : QuotientEntry} {i : Nat} : Owns (.quotient d) i ↔ i = d.index := by
  simp [Owns,Declaration.constants]

theorem adds_point (d : Point) : Adds before (.point d) (publishPoint before d) := by
  constructor
  case inside =>
    intro i own fresh
    obtain rfl := owns_point.mp own
    simp only [total,Total.mk.injEq] at fresh
    simp [total,Projection.own,publishPoint,publish,fresh]
  case outside =>
    intro i away
    have ne : i ≠ d.index := fun eq => away (owns_point.mpr eq)
    simp [total,publishPoint,publish,ne]
  all_goals intros; simp [own,publishPoint,publish,empty,RecursorRows.emptyDeclarations]

theorem adds_quotient (d : QuotientEntry) : Adds before (.quotient d) (publishQuotient before d) := by
  rcases d with ⟨index,part,eq,quot,mk⟩
  constructor
  case inside =>
    intro i own fresh
    obtain rfl := owns_quotient.mp own
    simp only [total,Total.mk.injEq] at fresh
    cases part <;> simp [total,Projection.own,publishQuotient,publish,fresh]
  case outside =>
    intro i away
    have ne : i ≠ index := fun eq => away (owns_quotient.mpr eq)
    cases part <;> simp [total,publishQuotient,publish,ne]
  all_goals
    intros
    cases part <;> simp [own,publishQuotient,publish,empty,RecursorRows.emptyDeclarations]

theorem scoped_point (d : Point) : Scoped (.point d) := by
  constructor <;> intros <;>
    simp_all [owns_point,HasType,own,publishPoint,publish,empty,RecursorRows.emptyDeclarations]

theorem scoped_quotient (d : QuotientEntry) : Scoped (.quotient d) := by
  rcases d with ⟨index,part,eq,quot,mk⟩
  constructor <;> intros <;> cases part <;>
    simp_all [owns_quotient,HasType,own,publishQuotient,publish,empty,RecursorRows.emptyDeclarations]

/-! ### An ordinary family -/

theorem owns_family {b : Block} {i : Nat} :
    Owns (.family b) i ↔ ∃ e ∈ b.entries, e.constant.index = i := by
  simp only [Owns,Declaration.constants,List.mem_map,Prod.mk.injEq]
  grind

theorem entry_found {b : Block} {i : Nat} (own : ∃ e ∈ b.entries, e.constant.index = i) :
    ∃ e ∈ b.entries, b.entries.find? (fun e => e.constant.index == i) = some e := by
  obtain ⟨e,mem,eq⟩ := own
  cases found : b.entries.find? (fun e => e.constant.index == i) with
  | none => exact (List.find?_eq_none.mp found e mem (beq_iff_eq.mpr eq)).elim
  | some e => exact ⟨e,List.mem_of_find?_eq_some found,rfl⟩

theorem entry_missing {b : Block} {i : Nat} (away : ¬∃ e ∈ b.entries, e.constant.index = i) :
    b.entries.find? (fun e => e.constant.index == i) = none :=
  List.find?_eq_none.mpr fun e mem hit => away ⟨e,mem,beq_iff_eq.mp hit⟩

theorem total_published {roles : Roles} {b : Block} {i : Nat}
    (agree : ∀ e ∈ b.entries, roles b e.position = nameRoles b e.position)
    (own : ∃ e ∈ b.entries, e.constant.index = i) :
    total (published roles before b) i = total (published nameRoles empty b) i := by
  obtain ⟨e,mem,found⟩ := entry_found own
  simp [total,published,withTypes,found,agree e mem]

theorem total_unpublished {roles : Roles} {b : Block} {i : Nat}
    (away : ¬∃ e ∈ b.entries, e.constant.index = i) :
    total (published roles before b) i = total before i := by
  simp [total,published,withTypes,entry_missing away]

theorem adds_family {roles : Roles} {b : Block}
    (agree : ∀ e ∈ b.entries, roles b e.position = nameRoles b e.position) :
    Adds before (.family b) (published roles before b) := by
  constructor
  case inside => exact fun i own _ => total_published agree (owns_family.mp own)
  case outside => exact fun i away => total_unpublished fun own => away (owns_family.mpr own)
  all_goals intros; simp [own,published,withTypes,empty,RecursorRows.emptyDeclarations]

theorem scoped_family (b : Block) : Scoped (.family b) := by
  have former {m : Member} (mem : m ∈ b.members) : Owns (.family b) m.former.index := by
    obtain ⟨e,he,eq⟩ := formerEntry mem
    exact owns_family.mpr ⟨e,he,by rw [eq]⟩
  have recursor {m : Member} (mem : m ∈ b.members) : Owns (.family b) m.recursor.index := by
    obtain ⟨e,he,eq⟩ := recursorEntry mem
    exact owns_family.mpr ⟨e,he,by rw [eq]⟩
  have ctor {m : Member} {c : Constructor} (mem : m ∈ b.members) (hc : c ∈ m.ctors) :
      Owns (.family b) c.index := by
    obtain ⟨e,he,eq⟩ := ctorEntry mem hc
    exact owns_family.mpr ⟨e,he,by rw [eq]⟩
  constructor
  · intro i
    rw [owns_family]
    constructor
    · rintro ⟨_,_,_,bad | ⟨e,mem,eq,_⟩⟩
      · exact bad.elim
      · exact ⟨e,mem,eq⟩
    · rintro ⟨e,mem,eq⟩
      exact ⟨_,_,0,.inr ⟨e,mem,eq,rfl,rfl⟩⟩
  · exact fun _ _ _ bad => bad.elim
  · rintro _ _ _ _ (bad | ⟨m,mem,rfl,_⟩)
    · exact bad.elim
    · exact recursor mem
  · rintro _ _ _ (bad | ⟨m,mem,c,hc,rfl,rfl⟩)
    · exact bad.elim
    · exact ⟨ctor mem (List.mem_of_getElem? hc),former mem⟩
  · rintro _ _ _ _ _ (bad | ⟨m,mem,rfl,_⟩)
    · exact bad.elim
    · exact former mem
  · rintro _ _ _ _ (bad | ⟨m,mem,c,hc,rfl,_⟩)
    · exact bad.elim
    · exact ctor mem hc
  · rintro _ _ _ (bad | ⟨m,mem,rfl,_⟩)
    · exact bad.elim
    · exact recursor mem
  · rintro _ _ _ _ _ (bad | ⟨m,mem,c,_,rfl,_⟩)
    · exact bad.elim
    · exact recursor mem

/-! ### A nested block -/

theorem owns_nested {p : PublicBlock} {i : Nat} : Owns (.nested p) i ↔ ∃ c ∈ p.constants, c.index = i := by
  simp only [Owns,Declaration.constants,List.mem_map,Prod.mk.injEq]
  grind

theorem owns_nested_split {p : PublicBlock} {i : Nat} : Owns (.nested p) i ↔
    Owns (.family p.original) i ∨ ∃ r ∈ p.auxiliary, r.constant.index = i := by
  simp only [owns_nested,owns_family,PublicBlock.constants,List.mem_append,List.mem_map]
  grind

theorem adds_nested {roles : Roles} {p : PublicBlock}
    (agree : ∀ e ∈ p.original.entries, roles p.original e.position = nameRoles p.original e.position) :
    Adds before (.nested p) (p.published before roles) := by
  constructor
  case inside =>
    intro i own _
    cases found : p.auxiliary.find? (fun r => r.constant.index == i) with
    | some r => simp [total,Projection.own,PublicBlock.published,PublicBlock.auxTypes,found]
    | none =>
      have inOriginal : Owns (.family p.original) i := by
        rcases owns_nested_split.mp own with h | ⟨r,mem,eq⟩
        · exact h
        · exact (List.find?_eq_none.mp found r mem (beq_iff_eq.mpr eq)).elim
      have same := total_published (before := before) agree (owns_family.mp inOriginal)
      simpa [total,Projection.own,PublicBlock.published,PublicBlock.auxTypes,found] using same
  case outside =>
    intro i away
    have free := (not_or.mp fun h => away (owns_nested_split.mpr h))
    have missing : p.auxiliary.find? (fun r => r.constant.index == i) = none :=
      List.find?_eq_none.mpr fun r mem hit => free.2 ⟨r,mem,beq_iff_eq.mp hit⟩
    have same := total_unpublished (before := before) (roles := roles) fun own => free.1 (owns_family.mpr own)
    simpa [total,PublicBlock.published,PublicBlock.auxTypes,missing] using same
  all_goals
    intros
    simp [own,PublicBlock.published,PublicBlock.auxTypes,published,withTypes,empty,
      RecursorRows.emptyDeclarations,or_assoc]

theorem scoped_nested (p : PublicBlock) : Scoped (.nested p) := by
  have original := scoped_family p.original
  have lift {i : Nat} (h : Owns (.family p.original) i) : Owns (.nested p) i :=
    owns_nested_split.mpr (.inl h)
  have recursor {r : RecursorRecord} (mem : r ∈ p.recursors) : Owns (.nested p) r.constant.index := by
    rcases List.mem_append.mp mem with old | aux
    · obtain ⟨m,hm,rfl⟩ := List.mem_map.mp old
      obtain ⟨e,he,eq⟩ := recursorEntry hm
      exact lift (owns_family.mpr ⟨e,he,by rw [eq]⟩)
    · exact owns_nested_split.mpr (.inr ⟨r,aux,rfl⟩)
  constructor
  · intro i
    rw [owns_nested]
    refine nestedType.trans (or_iff_right ?_)
    rintro ⟨_,_,_,bad⟩
    exact bad.elim
  · exact fun _ _ _ bad => bad.elim
  · rintro _ _ _ _ (bad | ⟨r,mem,rfl,_⟩)
    · exact bad.elim
    · exact recursor mem
  · exact fun k c j h => (original.ctorOf k c j h).imp lift lift
  · exact fun c np ni nc rf h => lift (original.indData c np ni nc rf h)
  · exact fun k np nf q h => lift (original.ctorData k np nf q h)
  · exact fun r n q h => lift (original.recK r n q h)
  · rintro _ _ _ _ _ (bad | ⟨r,mem,_,_,rfl,_⟩)
    · exact bad.elim
    · exact recursor mem

theorem own_scoped (d : Declaration) : Scoped d := by
  cases d with
  | point d => exact scoped_point d
  | quotient d => exact scoped_quotient d
  | family b => exact scoped_family b
  | nested p => exact scoped_nested p

end VLean.K.History.Projection
