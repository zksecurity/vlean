import Proof.J0.AddressHeader
import Proof.EndToEnd.Readback.Permissions.Names.Setup
import Proof.EndToEnd.Readback.Permissions.Names.Point
import Proof.EndToEnd.Readback.Reserved.Catalog.Distinct

/-! Names for the addresses of the standard axioms and their prerequisites.
Only an address opened by a logged permission schedule has such a name. The
equality and quotient names are absent, since the reserved table has them. -/
set_option autoImplicit false
namespace VLean.EndToEnd.Permissions
open Swirl Encoder
open J0.Encoding (unpack)
open ConLeche (Name)
open Recursors (Link AtRole suffix Number)
open K.Slot.Reserved (addressPin)
open private stem suffix_prefix from Proof.EndToEnd.Readback.Recursors.Assignment

/-- Permissions whose own address has no reserved name. -/
def axioms : List (Permission × Name) := [
  (.propext, ConLeche.propextName), (.choice, ConLeche.choiceName)]

/-- Scheduled prerequisites without a reserved name. Recursors are named
through their formers. -/
def prerequisites : List (Permission × Name) := [
  (.propext, ConLeche.iffName), (.propext, ConLeche.iffIntroName),
  (.choice, ConLeche.nonemptyName), (.choice, ConLeche.nonemptyIntroName)]

def names : List Name := (axioms ++ prerequisites).map Prod.snd

/-- The address `d` belongs to an opened permission and has the name `n`. -/
def Wants (log : J0.Log) (d : J0.Digest) (n : Name) : Prop :=
  (∃ p e, (p, n) ∈ axioms ∧ PermissionOpening log p e ∧ d = unpack e) ∨
    ∃ p, (p, n) ∈ prerequisites ∧ Dependency log p n d

/-- The names scheduled by a permission, except for the recursors. -/
def scheduled (p : Permission) : List Name :=
  (permissionRecord p).name :: ((table p).map Prod.fst).filter fun n =>
    !(families.map fun f => f.2.1.str "rec").contains n

set_option maxRecDepth 4000 in
/-- The list of names is exact. It has each scheduled name that the
reserved table omits, and no others. -/
theorem names_exact (n : Name) : n ∈ names ↔
    (∃ p, n ∈ scheduled p) ∧ n ∉ ReservedNames.names.map Prod.snd ∧
      n ∉ ReservedNames.children.map (fun e => e.2.2) := by
  have cover : ∀ p : Permission, ∀ n ∈ scheduled p, n ∈ names ∨
      n ∈ ReservedNames.names.map Prod.snd := by
    intro p
    cases p <;> decide +kernel
  have inside : ∀ n ∈ names, (n ∈ scheduled .propext ∨ n ∈ scheduled .choice) ∧
      n ∉ ReservedNames.names.map Prod.snd ∧
      n ∉ ReservedNames.children.map (fun e => e.2.2) := by decide +kernel
  constructor
  · intro mem
    obtain ⟨listed, apart⟩ := inside n mem
    exact ⟨listed.elim (⟨_, ·⟩) (⟨_, ·⟩), apart⟩
  · rintro ⟨⟨p, mem⟩, apart, _⟩
    exact (cover p n mem).resolve_right apart

/-- The scheduled names with reserved entries are those of `nodes` and
Quot.sound. Their addresses coincide by `Dependency.node` and `sound_node`. -/
theorem scheduled_cases (p : Permission) : ∀ n ∈ scheduled p,
    n ∈ names ∨ n ∈ nodes.map Prod.fst ∨ (p = .quotSound ∧ n = ConLeche.quotSoundName) := by
  cases p <;> decide +kernel

private theorem names_stem : ∀ n ∈ names, stem n = true := by decide

private theorem names_nodup : names.Nodup := by decide

variable {arena : Nat → Vector F 8} {params : Array F} {log : J0.Log} {p : Permission}
  {d d' : J0.Digest} {e : Digest} {n n' : Name}

theorem Wants.listed (w : Wants log d n) : n ∈ names := by
  rcases w with ⟨p, _, mem, _⟩ | ⟨p, mem, _⟩
  · exact List.mem_map.mpr ⟨(p, n), List.mem_append_left _ mem, rfl⟩
  · exact List.mem_map.mpr ⟨(p, n), List.mem_append_right _ mem, rfl⟩

theorem Wants.stem_of (w : Wants log d n) : stem n = true := names_stem _ w.listed

theorem Wants.ne_num (w : Wants log d n) (q : Name) (k : Nat) : n ≠ .num q k := by
  rintro rfl
  cases w.stem_of

theorem Wants.ne_suffix (w : Wants log d n) (q : Name) (k : Number) : n ≠ .str q (suffix k) := by
  rintro rfl
  have h := w.stem_of
  rw [stem, suffix_prefix k] at h
  cases h

private theorem axiom_record_name : ∀ e ∈ axioms, (permissionRecord e.1).name = e.2 := by decide

/-- The address of each wanted declaration reads as its name. -/
theorem Wants.named (good : ¬J0.Bad log) (w : Wants log d n) : addressName log d = n := by
  rcases w with ⟨p, e, mem, opened, rfl⟩ | ⟨p, _, dep⟩
  · exact (opening_name good opened).trans (axiom_record_name _ mem)
  · exact dep.named good

private theorem prerequisites_families : ∀ e ∈ prerequisites, ∃ f ∈ families,
    f.1 = e.1 ∧ (e.2 = f.2.1 ∨ e.2 = f.2.2) := by decide

/-- A wanted address never opens as a recursor. -/
theorem Wants.plain (good : ¬J0.Bad log) (functional : J0.Functional log) (w : Wants log d n) :
    ((K.Expressions.blocks log d).headD []).take 6 ≠ address![54, 2] := by
  rcases w with ⟨p, e, _, opened, rfl⟩ | ⟨p, mem, dep⟩
  · obtain ⟨_, run⟩ := opening_iff.mp opened
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, absorb⟩ := run.parts
    rw [K.Expressions.blocks_of_absorb good absorb]
    intro eq
    exact (by decide : (48 : F) ≠ 54) (List.cons.inj eq).1
  · obtain ⟨⟨_, t, c⟩, family, rfl, which⟩ := prerequisites_families _ mem
    obtain ⟨_, opened⟩ := dep.opening
    obtain ⟨_, _, _, type, ctor, _, shape⟩ := family_of_opening opened family
    have heads := shape.plain good
    rcases which with (eq : n = t) | (eq : n = c) <;> subst eq
    · rw [dep.unique functional type, heads.1]
      decide
    · rw [dep.unique functional ctor, heads.2]
      decide

/-- No wanted address is a recursor address of any parent. -/
theorem Wants.not_child (good : ¬J0.Bad log) (functional : J0.Functional log)
    (w : Wants log d n) (parent : J0.Digest) (k : Number) : ¬Link log parent d k := by
  rintro ⟨_, _, _, _, _, _, _, child⟩
  apply w.plain good functional
  rw [K.Expressions.blocks_of_absorb good child]
  rfl

private theorem same_permission : ∀ e ∈ axioms ++ prerequisites, ∀ f ∈ axioms ++ prerequisites,
    e.2 = f.2 → e = f := by decide

private theorem axioms_apart : ∀ e ∈ axioms, e ∉ prerequisites := by decide

/-- A log has at most one address for each wanted name. -/
theorem Wants.unique (functional : J0.Functional log) (w : Wants log d n)
    (w' : Wants log d' n) : d = d' := by
  rcases w with ⟨p, e, mem, opened, rfl⟩ | ⟨p, mem, dep⟩ <;>
    rcases w' with ⟨q, f, mem', opened', rfl⟩ | ⟨q, mem', dep'⟩
  · cases same_permission _ (List.mem_append_left _ mem) _ (List.mem_append_left _ mem') rfl
    rw [opening_unique functional opened opened']
  · cases same_permission _ (List.mem_append_left _ mem) _ (List.mem_append_right _ mem') rfl
    exact (axioms_apart _ mem mem').elim
  · cases same_permission _ (List.mem_append_right _ mem) _ (List.mem_append_left _ mem') rfl
    exact (axioms_apart _ mem' mem).elim
  · cases same_permission _ (List.mem_append_right _ mem) _ (List.mem_append_right _ mem') rfl
    exact dep.unique functional dep'

/-- One address has one wanted name. -/
theorem Wants.name_unique (good : ¬J0.Bad log) (w : Wants log d n) (w' : Wants log d n') :
    n = n' := (w.named good).symm.trans (w'.named good)

/-- No name here is assigned by the reserved table, at any address. -/
theorem Wants.apart (w : Wants log d n) (reserved : ReservedNames.Wants arena log d' n) :
    False := by
  obtain ⟨_, simple, child⟩ := (names_exact n).mp w.listed
  rcases reserved with ⟨_, mem, _⟩ | ⟨_, _, mem, _⟩
  · exact simple (List.mem_map.mpr ⟨_, mem, rfl⟩)
  · exact child (List.mem_map.mpr ⟨_, mem, rfl⟩)

/-- The addresses are disjoint from those of the reserved table as well. -/
theorem Wants.ne_reserved (good : ¬J0.Bad log) (reads : ReservedNames.Readable arena log)
    (w : Wants log d n) (reserved : ReservedNames.Wants arena log d' n') : d ≠ d' := by
  rintro rfl
  cases (w.named good).symm.trans (reads _ _ reserved).1
  exact w.apart reserved

/-- The form of `ReservedNames.Readable` for the permission names. -/
theorem readable (good : ¬J0.Bad log) (functional : J0.Functional log) :
    ∀ d n, Wants log d n → addressName log d = n ∧
      ((K.Expressions.blocks log d).headD []).take 6 ≠ address![54, 2] :=
  fun _ _ w => ⟨w.named good, w.plain good functional⟩

/-- An opening of propext supplies its own address and the two families of
its type, with their constructors under the bound roots of the formers. -/
theorem propext_wanted (replay : K.ExportCore.SetupReplay arena params log)
    (functional : J0.Functional log) (opened : PermissionOpening log .propext e) :
    Wants log (unpack e) ConLeche.propextName ∧
    (∃ recursor, Family log (addressPin params 11) (arena 5253).toList recursor) ∧
    ∃ type ctor recursor, Wants log type ConLeche.iffName ∧
      Wants log ctor ConLeche.iffIntroName ∧
      Dependency log .propext (ConLeche.iffName.str "rec") recursor ∧
      Family log type ctor recursor := by
  refine ⟨.inl ⟨_, e, by simp [axioms], opened, rfl⟩, ?_, ?_⟩
  · obtain ⟨r, _, _, _, family⟩ := equality_family replay functional opened (.inl rfl)
    exact ⟨r, family⟩
  · obtain ⟨t, c, r, type, ctor, recursor, family⟩ := family_of_opening
      (t := ConLeche.iffName) (c := ConLeche.iffIntroName) opened (by simp [families])
    exact ⟨t, c, r, .inr ⟨_, by simp [prerequisites], type⟩,
      .inr ⟨_, by simp [prerequisites], ctor⟩, recursor, family⟩

theorem choice_wanted (opened : PermissionOpening log .choice e) :
    Wants log (unpack e) ConLeche.choiceName ∧
    ∃ type ctor recursor, Wants log type ConLeche.nonemptyName ∧
      Wants log ctor ConLeche.nonemptyIntroName ∧
      Dependency log .choice (ConLeche.nonemptyName.str "rec") recursor ∧
      Family log type ctor recursor := by
  refine ⟨.inl ⟨_, e, by simp [axioms], opened, rfl⟩, ?_⟩
  obtain ⟨t, c, r, type, ctor, recursor, family⟩ := family_of_opening
    (t := ConLeche.nonemptyName) (c := ConLeche.nonemptyIntroName) opened (by simp [families])
  exact ⟨t, c, r, .inr ⟨_, by simp [prerequisites], type⟩,
    .inr ⟨_, by simp [prerequisites], ctor⟩, recursor, family⟩

/-- An opening of Quot.sound has only reserved addresses, apart from the
recursor of equality. -/
theorem sound_reserved (replay : K.ExportCore.SetupReplay arena params log)
    (functional : J0.Functional log) (opened : PermissionOpening log .quotSound e) :
    unpack e = addressPin params 31 ∧
    (∃ recursor, Family log (addressPin params 11) (arena 5253).toList recursor) ∧
    Dependency log .quotSound ConLeche.quotName (addressPin params 27) ∧
    Dependency log .quotSound ConLeche.quotMkName (addressPin params 28) := by
  obtain ⟨r, _, _, _, family⟩ := equality_family replay functional opened (.inr rfl)
  exact ⟨sound_pinned replay functional opened, ⟨r, family⟩,
    quotient_dependencies replay functional opened⟩

/-- The two wanted members of a family are a pair under one bound root. -/
theorem Wants.paired (functional : J0.Functional log) {t c : Name}
    (mem : (p, t, c) ∈ families) (type : Wants log d t) (ctor : Wants log d' c) :
    ∃ recursor, Dependency log p (t.str "rec") recursor ∧ Family log d d' recursor := by
  have apart : ∀ f ∈ families, ∀ e ∈ axioms, e.2 ≠ f.2.1 ∧ e.2 ≠ f.2.2 := by decide
  have same : ∀ f ∈ families, ∀ e ∈ prerequisites, e.2 = f.2.1 ∨ e.2 = f.2.2 → e.1 = f.1 := by
    decide
  rcases type with ⟨_, _, ax, _⟩ | ⟨q, listed, type⟩
  · exact ((apart _ mem _ ax).1 rfl).elim
  rcases ctor with ⟨_, _, ax, _⟩ | ⟨q', listed', ctor⟩
  · exact ((apart _ mem _ ax).2 rfl).elim
  cases same _ mem _ listed (.inl rfl)
  cases same _ mem _ listed' (.inr rfl)
  exact type.paired functional mem ctor

end VLean.EndToEnd.Permissions
