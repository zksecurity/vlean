import Proof.K.Nested.RootWalk.Premises
import Proof.K.Nested.Typing.Scope

/-! The block data `Block` at which the walk rules of a relaxed certificate
run, and the lookup of its constructors by name. -/

set_option autoImplicit false
namespace VLean.K.Nested.RootWalk
open Core.Families Core.Families.Nested
open Core.Families.Nested.PublicCheck
open Infer (Bundle)

variable {before : Context} {groups : List SourceGroup} {roles : Roles}
  {src : Sources before groups} {p : PublicBlock} {w : RelaxedWitness}

/-- The constructor of a name: one of the source list or one of the block. -/
def constructorTable (src : Sources before groups) (p : PublicBlock) (s : ConLeche.Level)
    (n : ConLeche.Name) : Option (ConLeche.ConstantVal × Nat) :=
  match src.environment.find? n with
  | some (.ctorInfo cv _ nf _) => some (cv, nf)
  | _ => ((shape p s).members.flatMap (·.ctors)).find? (·.1.name == n)

/-- The data of a public block with its witness. -/
def certificateBlock (roles : Roles) (src : Sources before groups) (p : PublicBlock)
    (w : RelaxedWitness) : Block where
  shape := shape p w.sort
  params := w.params
  find? := src.environment.find?
  holes := w.holes
  classes := w.classes
  rows := RelaxedRows roles src p w
  table := constructorTable src p w.sort

/-- The inference family's record of the former bundle. -/
abbrev walkBundle (roles : Roles) (src : Sources before groups) (p : PublicBlock) : Bundle :=
  Typing.inferenceBundle before.1 p.original.large (formerBundle roles src p)

theorem certificateBlock_ctx : (certificateBlock roles src p w).ctx = relaxedCtx src p w := rfl

private theorem flatMap_zipIdx {α β : Type} (f : α → List β) (l : List α) (n : Nat) :
    (l.zipIdx n).flatMap (fun x => f x.1) = l.flatMap f := by
  induction l generalizing n with
  | nil => rfl
  | cons x l ih => rw [List.zipIdx_cons, List.flatMap_cons, List.flatMap_cons, ih]

private theorem constructor_names (p : PublicBlock) (s : ConLeche.Level) :
    ((shape p s).members.flatMap (·.ctors)).map (·.1.name) =
      (p.original.constructors.map (·.constant.index)).map indexNames.constant := by
  have right : p.original.constructors.map (·.constant.index) =
      p.original.members.flatMap (fun m => m.ctors.map (·.index)) := by
    rw [Core.Families.Block.constructors, List.map_flatMap]
    refine Eq.trans ?_ (flatMap_zipIdx (fun m => m.ctors.map (·.index)) p.original.members 0)
    refine List.flatMap_congr fun x _ => ?_
    refine Eq.trans ?_ (congrArg (List.map (·.index)) (List.zipIdx_map_fst 0 x.1.ctors))
    simp only [List.map_map]
    rfl
  rw [right]
  simp only [shape, List.flatMap_map, List.map_flatMap, List.map_map]
  rfl

/-- The table finds the block's own constructors, whose names are fresh and
distinct. -/
theorem own_of_scope (scope : Typing.BlockScope before p) : (certificateBlock roles src p w).Own := by
  intro M member x ctor
  change constructorTable src p w.sort x.1.name = some x
  have among : x ∈ (shape p w.sort).members.flatMap (·.ctors) :=
    List.mem_flatMap.mpr ⟨M, member, ctor⟩
  have inside : p.original.constructors.Sublist p.original.entries :=
    (List.sublist_append_right _ _).trans (List.sublist_append_left _ _)
  have listed : (p.original.constructors.map (·.constant.index)).Sublist (p.constants.map (·.index)) := by
    rw [PublicBlock.constants, List.map_append, List.map_map]
    exact (inside.map _).trans (List.sublist_append_left _ _)
  have distinct : (((shape p w.sort).members.flatMap (·.ctors)).map (·.1.name)).Nodup := by
    rw [constructor_names]
    exact (scope.distinct.sublist listed).map fun _ _ h => (ConLeche.Name.num.inj h).2
  have missing : src.environment.find? x.1.name = none := by
    have named := List.mem_map_of_mem (f := fun y : ConLeche.ConstantVal × Nat => y.1.name) among
    rw [constructor_names] at named
    obtain ⟨i, index, name⟩ := List.mem_map.mp named
    obtain ⟨new, fresh, same⟩ := List.mem_map.mp (listed.subset index)
    refine List.find?_eq_none.mpr fun ci source hit => ?_
    obtain ⟨e, entry, rfl⟩ := List.mem_map.mp source
    have value : e.record.name = indexNames.constant e.index := by cases e <;> rfl
    have eq : e.record.name = x.1.name := beq_iff_eq.mp hit
    rw [value, ← name] at eq
    obtain ⟨q, typed⟩ := (src.valid e entry).1
    exact scope.fresh new fresh _ _ q (same ▸ (ConLeche.Name.num.inj eq).2 ▸ typed)
  obtain ⟨j, at'⟩ := List.getElem?_of_mem among
  rw [constructorTable, missing]
  exact FamilySoundness.NestedPublicLookups.find?_nodup_at (fun y => y.1.name) _ distinct at'

end VLean.K.Nested.RootWalk
