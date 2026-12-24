import Spec.Rules.Families
import Proof.K.Family.Empty.History

/-! The declared names of a direct block. The member premises of the empty and
direct rules read no name, except that the roles of a block can depend on its
names. So a block can take all its names from its slot indices, without a
premise on the name digests of its constructors. -/

set_option autoImplicit false
namespace VLean.K.History.Direct
open Core Core.Families

/-- Name a constant by its slot. -/
def nameConstant (f : Nat → ConLeche.Name) (x : Constant) : Constant := ⟨x.index, f x.index, x.type⟩

def nameConstructor (f : Nat → ConLeche.Name) (x : Constructor) : Constructor :=
  { toConstant := nameConstant f x.toConstant, numFields := x.numFields, rhs := x.rhs }

def nameMember (f : Nat → ConLeche.Name) (m : Member) : Member where
  former := nameConstant f m.former
  numIndices := m.numIndices
  ctors := m.ctors.map (nameConstructor f)
  recursor := nameConstant f m.recursor
  isK := m.isK

/-- The same block with the names that `f` gives to its slots. -/
def nameBlock (f : Nat → ConLeche.Name) (b : Block) : Block where
  numUniverses := b.numUniverses
  numParams := b.numParams
  members := b.members.map (nameMember f)
  recursive := b.recursive
  large := b.large

def nameEntry (f : Nat → ConLeche.Name) (e : Core.Families.Entry) : Core.Families.Entry :=
  ⟨nameConstant f e.constant, e.position, e.universes⟩

/-- The roles of the named block at the positions of the original one. -/
def namedRoles (f : Nat → ConLeche.Name) (roles : Roles) : Roles := fun b => roles (nameBlock f b)

variable {f : Nat → ConLeche.Name} {b : Block} {m : Member} {roles : Roles} {Γ : Context}
  {ann : Nat → Option Nat}

theorem entries_named : (nameBlock f b).entries = b.entries.map (nameEntry f) := by
  simp only [Block.entries, Block.formers, Block.constructors, Block.recursors, nameBlock,
    List.zipIdx_map, List.map_append, List.map_map, List.flatMap_map, List.map_flatMap]
  congr 1
  congr 1
  refine congrArg (List.flatMap · _) (funext fun x => ?_)
  simp only [Prod.map, nameMember, List.zipIdx_map, List.map_map]
  rfl

/-- The block's entries have the names of the assignment. -/
theorem label_named : ∀ e ∈ (nameBlock f b).entries, f e.constant.index = e.constant.name := by
  rw [entries_named]
  intro e mem
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
  rfl

/-- A block whose names come from the assignment is its own named block. -/
theorem named_of_label (label : ∀ e ∈ b.entries, f e.constant.index = e.constant.name) :
    nameBlock f b = b := by
  have constant {x : Constant} (h : f x.index = x.name) : nameConstant f x = x := by
    rw [nameConstant, h]
  have members : ∀ m ∈ b.members, nameMember f m = m := by
    intro m mem
    obtain ⟨i, at_⟩ := List.mem_iff_getElem?.mp mem
    have place : (m, i) ∈ b.members.zipIdx := List.mem_zipIdx_iff_getElem?.mpr at_
    have former := label ⟨m.former, .former i, b.numUniverses⟩ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_map.mpr ⟨_, place, rfl⟩)))
    have recursor := label ⟨m.recursor, .recursor i, b.numUniverses + b.large.toNat⟩
      (List.mem_append_right _ (List.mem_map.mpr ⟨_, place, rfl⟩))
    have ctors : m.ctors.map (nameConstructor f) = m.ctors := by
      conv => rhs; rw [← List.map_id m.ctors]
      refine List.map_congr_left fun x inside => ?_
      obtain ⟨j, found⟩ := List.mem_iff_getElem?.mp inside
      have inner : (x, j) ∈ m.ctors.zipIdx := List.mem_zipIdx_iff_getElem?.mpr found
      have named := label ⟨x.toConstant, .ctor i j, b.numUniverses⟩ (List.mem_append_left _
        (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, place, List.mem_map.mpr
          ⟨_, inner, rfl⟩⟩)))
      rw [nameConstructor, constant named]
      rfl
    rw [nameMember, constant former, constant recursor, ctors]
  have all : b.members.map (nameMember f) = b.members := by
    conv => rhs; rw [← List.map_id b.members]
    exact List.map_congr_left members
  rw [nameBlock, all]

/-! ### The contexts -/

/-- The staged context does not depend on the names, apart from the roles. -/
theorem withTypes_named (picked : List Core.Families.Entry) :
    withTypes Γ (nameBlock f b) roles (picked.map (nameEntry f)) = withTypes Γ b (namedRoles f roles) picked := by
  simp only [withTypes, entries_named, List.find?_map, Option.map_map, List.mem_map,
    exists_exists_and_eq_and]
  rfl

theorem staged_named :
    withTypes Γ (nameBlock f b) roles (nameBlock f b).entries =
      withTypes Γ b (namedRoles f roles) b.entries := by
  rw [entries_named, withTypes_named]

theorem columns_named : withColumns Γ (nameBlock f b) roles = withColumns Γ b (namedRoles f roles) := by
  have fixed := withTypes_named (f := f) (b := b) (roles := roles) (Γ := Γ) []
  simp only [List.map_nil] at fixed
  simp only [withColumns, fixed]

/-! ### The member rules -/

private theorem get_named {xs : List Constructor} {j : Nat} {c : Constructor}
    (at_ : (xs.map (nameConstructor f))[j]? = some c) : ∃ x, xs[j]? = some x ∧ nameConstructor f x = c := by
  simpa only [List.getElem?_map, Option.map_eq_some_iff] using at_

private theorem count_named : (nameMember f m).ctors.length = m.ctors.length := List.length_map ..

theorem empty_named (h : EmptyMember (namedRoles f roles) Γ b m) :
    EmptyMember roles Γ (nameBlock f b) (nameMember f m) where
  single := by rw [nameBlock, h.single]; rfl
  noParams := h.noParams
  noIndices := h.noIndices
  noConstructors := by rw [nameMember, h.noConstructors]; rfl
  nonrecursive := h.nonrecursive
  large := h.large
  noK := h.noK
  formerSort := h.formerSort
  shape := by
    have shape := h.shape
    rw [directResult, ← count_named (f := f)] at shape
    exact shape
  formed := by
    rw [staged_named]
    exact h.formed

private theorem shape_named {ΓR : Context} {minors : List VLean.Expr}
    (h : DirectRecursorShape ΓR b m minors) :
    DirectRecursorShape ΓR (nameBlock f b) (nameMember f m) minors where
  minorCount := h.minorCount.trans count_named.symm
  typeShape := by
    have shape := h.typeShape
    rw [directResult, ← count_named (f := f)] at shape
    exact shape
  formed := h.formed

private theorem equation_named {ΓR : Context} {c : Constructor}
    (h : ∃ prefixVars fields openedRhs, DirectEquation ΓR b m c prefixVars fields openedRhs) :
    ∃ prefixVars fields openedRhs,
      DirectEquation ΓR (nameBlock f b) (nameMember f m) (nameConstructor f c) prefixVars fields openedRhs := by
  obtain ⟨front, fields, body, eq⟩ := h
  exact ⟨front, fields, body, eq.prefixCount.trans (congrArg (· + 1) count_named.symm), eq.fieldCount,
    eq.localOrder, eq.bodyShape, eq.check⟩

private theorem constructor_named {before ΓR : Context} {l : Level} {j : Nat} {c : Constructor}
    {minor : VLean.Expr} (h : DirectConstructor ann before ΓR b m l j c minor) :
    DirectConstructor ann before ΓR (nameBlock f b) (nameMember f m) l j (nameConstructor f c) minor := by
  obtain ⟨⟨field, read, shape, body⟩, equation⟩ := h
  refine ⟨⟨field, ?_, shape, ?_⟩, equation_named equation⟩
  · cases read with
    | nullary count type => exact .nullary count type
    | field domain shifted count type closed independent formed bare positive shift =>
      exact .field domain shifted count type closed independent formed bare positive shift
  · rw [count_named]
    exact body

theorem direct_named (h : DirectMember (namedRoles f roles) ann Γ b m) :
    DirectMember roles ann Γ (nameBlock f b) (nameMember f m) := by
  obtain ⟨l, minors, sort, elim, shape, rows⟩ := h.shape
  refine ⟨by rw [nameBlock, h.single]; rfl, h.noParams, h.noIndices, h.nonrecursive,
    count_named.symm ▸ h.nonempty, l, minors, sort, ?_, ?_, ?_⟩
  · unfold DirectElimination at elim ⊢
    rw [count_named]
    exact elim
  · rw [staged_named]
    exact shape_named shape
  · intro j c minor atCtor atMinor
    obtain ⟨x, found, rfl⟩ := get_named atCtor
    rw [staged_named]
    exact constructor_named (rows j x minor found atMinor)

theorem recursive_named (h : DirectRecursiveMember (namedRoles f roles) ann Γ b m) :
    DirectRecursiveMember roles ann Γ (nameBlock f b) (nameMember f m) := by
  obtain ⟨l, minors, flags, sort, elim, shape, length, any, rows⟩ := h.shape
  refine ⟨by rw [nameBlock, h.single]; rfl, h.noParams, h.noIndices, count_named.symm ▸ h.nonempty,
    h.recursive, h.noK, l, minors, flags, sort, ?_, ?_, length.trans count_named.symm, any, ?_⟩
  · rw [count_named]
    exact elim
  · rw [staged_named]
    exact shape_named shape
  · intro j c minor flag atCtor atMinor atFlag
    obtain ⟨x, found, rfl⟩ := get_named atCtor
    rw [staged_named]
    cases rows j x minor flag found atMinor atFlag with
    | ordinary step => exact .ordinary (constructor_named step)
    | recursive count type minorShape body equation =>
      refine .recursive count type minorShape ?_ (equation_named equation)
      rw [count_named]
      exact body

end VLean.K.History.Direct
