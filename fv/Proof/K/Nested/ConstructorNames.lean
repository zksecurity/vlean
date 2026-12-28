import Proof.K.Nested.View.Block

/-! Constructor names in a target major. The original block's entry positions
and a source view's complete constructor records both determine the ordinal
of a constructor from its index. Filtering a source family's constructors
through con-leche's telescope test preserves this property. -/

set_option autoImplicit false
namespace VLean.K.Nested

open Core.Families Core.Families.Nested Core.Families.Nested.PublicCheck
open FamilySoundness.NestedSourceEnv (ctor_entry find_name find_mem)

variable {before : Context} {groups : List SourceGroup} {p : PublicBlock}
  {w : RelaxedWitness} {src : Sources before groups}

private theorem indices_nodup {α : Type} {xs : List α} {idx : α → Nat}
    (unique : ∀ (i j : Nat) x y, xs[i]? = some x → xs[j]? = some y → idx x = idx y → i = j) :
    (xs.map (fun x => indexNames.constant (idx x))).Nodup := by
  apply List.nodup_iff_getElem?_ne_getElem?.mpr
  intro i j lt inside same
  rw [List.length_map] at inside
  rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem inside,
    List.getElem?_eq_getElem (lt.trans inside)] at same
  exact lt.ne (unique i j _ _ (List.getElem?_eq_getElem (lt.trans inside))
    (List.getElem?_eq_getElem inside) (ConLeche.Name.num.inj (Option.some.inj same)).2)

private theorem source_ctor_names {g : SourceGroup} {m : SourceMember}
    (present : SourceEntry.former g m ∈ src.entries) :
    (m.ctors.map (fun c => indexNames.constant c.index)).Nodup := by
  apply indices_nodup (idx := Constant.index)
  intro i j x y hx hy eq
  obtain ⟨_, a⟩ := src.complete _ present g m rfl _ _ hx
  obtain ⟨_, b⟩ := src.complete _ present g m rfl _ _ hy
  exact (SourceEntry.ctor.inj (List.inj_on_of_nodup_map src.distinct a b eq)).2.2.2.1

private theorem stored_ctor_names {I : ConLeche.Name} {cv : ConLeche.ConstantVal}
    {caps : ConLeche.IndCaps}
    (stored : (ConLeche.mkFEnv src.environment).find? I = some (.indInfo cv caps)) :
    caps.ctors.Nodup := by
  rw [ConLeche.mkFEnv_find?] at stored
  obtain ⟨e, mem, eq⟩ := List.mem_map.mp (find_mem stored)
  cases e <;> simp only [SourceEntry.record, reduceCtorEq, ConLeche.ConstantInfo.indInfo.injEq] at eq
  case former g m =>
    rw [← eq.2]
    exact source_ctor_names mem

private theorem selected_name {env : ConLeche.Env} {I n : ConLeche.Name}
    {x : ConLeche.ConstantVal × Nat × Nat}
    (hit : ((ConLeche.mkFEnv env).find? n).bind (ConLeche.nestCtorEntry I) = some x) :
    x.1.name = n := by
  rw [ConLeche.mkFEnv_find?] at hit
  obtain ⟨ci, found, keep⟩ := Option.bind_eq_some_iff.mp hit
  have name := find_name found
  cases ci <;> simp only [ConLeche.nestCtorEntry, reduceCtorEq] at keep
  split at keep <;> try contradiction
  split at keep <;> try contradiction
  split at keep <;> try contradiction
  have keep := Option.some.inj keep
  rw [← keep]
  exact name

private theorem outside_ctor_names {I : ConLeche.Name} {cv : ConLeche.ConstantVal}
    {caps : ConLeche.IndCaps} {np : Nat} {cs : List (ConLeche.ConstantVal × Nat)}
    (stored : (ConLeche.mkFEnv src.environment).find? I = some (.indInfo cv caps))
    (read : ConLeche.targetCtorsOf (ConLeche.mkFEnv src.environment) I = some (np, cs)) :
    (cs.map (·.1.name)).Nodup := by
  let f := fun n => ((ConLeche.mkFEnv src.environment).find? n).bind (ConLeche.nestCtorEntry I)
  have names : ((caps.ctors.filterMap f).map (fun c => c.1.name)).Nodup := by
    rw [List.map_filterMap]
    apply (stored_ctor_names stored).filterMap
    intro n n' k a b
    obtain ⟨x, hit, eq⟩ := Option.map_eq_some_iff.mp a
    obtain ⟨y, hit', eq'⟩ := Option.map_eq_some_iff.mp b
    exact (selected_name hit).symm.trans ((eq.trans eq'.symm).trans (selected_name hit'))
  simp only [ConLeche.targetCtorsOf, ConLeche.nestContainer, stored] at read
  cases h : caps.ctors.filterMap f with
  | nil =>
    simp only [f] at h
    simp only [h, Option.some.injEq, Prod.mk.injEq] at read
    rw [← read.2]
    exact List.nodup_nil
  | cons x xs =>
    rw [h] at names
    simp only [f] at h
    simp only [h, Option.some.injEq, Prod.mk.injEq] at read
    rw [← read.2, List.map_map]
    exact names

/-- A class has distinct constructor names even if no recursor targets it. -/
theorem major_ctor_names {s : ConLeche.Level} {params : List ConLeche.Expr}
    {key : ConLeche.ClassKey} {M : ConLeche.TargetMajor}
    (entries : (p.original.entries.map (·.constant.index)).Nodup)
    (major : MajorLiteral (ConLeche.mkFEnv src.environment) (shape p s) params key M) :
    (M.ctors.map (·.1.name)).Nodup := by
  cases major with
  | member _ _ _ t m _ atMember =>
    simp only [shape, List.getElem?_map] at atMember
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp atMember
    simp only [List.map_map, Function.comp_def, encodeConstant]
    apply indices_nodup (idx := fun c : Constructor => c.index)
    intro i j x y hx hy eq
    have same := List.inj_on_of_nodup_map entries (ctor_entry ha hx) (ctor_entry ha hy) eq
    exact (Position.ctor.inj (Core.Families.Entry.mk.inj same).2.1).2
  | outside _ _ _ _ _ _ _ _ _ _ _ constructors _ _ _ stored =>
    exact outside_ctor_names stored constructors

/-- The literal class data used here is available before checking the
recursors, the walks, and the selection of individual rows. -/
def ClassLiterals (src : Sources before groups) (p : PublicBlock) (w : RelaxedWitness) : Prop :=
  ∀ (i : Nat) M, w.classes[i]? = some M → ∃ key,
    MajorLiteral (ConLeche.mkFEnv src.environment) (shape p w.sort) w.params key M

theorem ClassLiterals.of_tables {roles : Roles}
    (count : w.read.classes.length = w.classes.length)
    (classes : ∀ (i : Nat) key M, w.read.classes[i]? = some key → w.classes[i]? = some M →
      MajorLiteral (ConLeche.mkFEnv src.environment) (shape p w.sort) w.params
        (ConLeche.classKeyCanon w.params key) M ∧
      PinsAt before.1 (formerBundle roles src p) (ConLeche.mkFEnv src.environment)
        (shape p w.sort).nP M) :
    ClassLiterals src p w := by
  intro i M hit
  have inside := (List.getElem?_eq_some_iff.mp hit).1
  rw [← count] at inside
  exact ⟨_, (classes i _ _ (List.getElem?_eq_getElem inside) hit).1⟩

theorem ClassLiterals.distinct (classes : ClassLiterals src p w)
    (distinct : (p.constants.map (·.index)).Nodup) {i : Nat} {M : ConLeche.TargetMajor}
    (atClass : w.classes[i]? = some M) : (M.ctors.map (·.1.name)).Nodup := by
  obtain ⟨_, major⟩ := classes _ _ atClass
  simp only [PublicBlock.constants, List.map_append, List.map_map, Function.comp_def] at distinct
  exact major_ctor_names (List.nodup_append.mp distinct).1 major

end VLean.K.Nested
