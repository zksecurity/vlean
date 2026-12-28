import Proof.K.Nested.Formation.ClassTables.Reads
import Proof.K.Nested.Formation.Classes

/-! The recorded majors of the witness built from the tables.

A class constructor entry holds a slot and a field count, but con-leche's major holds
the whole constant. The witness takes its universe names and its type from a lookup
`decl` by address. `Declares` states what this lookup returns at the constructors of the
block and of the source view, and `constructorDecl` is a lookup with these values. With
the class rows, which compare the entries with the constructors of each major, the
classes of the witness are `ClassRows.majors`. -/

set_option autoImplicit false
noncomputable section
namespace VLean.K.Nested.Formation.ClassTables
open Swirl Expressions Core Core.Families Core.Families.Nested Core.Families.Nested.PublicCheck
open FamilySoundness.NestedSourceEnv (ctor_entry find_name)
open Judgment.Application (Store)
open Judgment.Normal (provider_of_request)
open Header (hdr)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {r : Frame} {H : Header.Tables} {T : HeaderRest.Tables}
  {before : Context} {groups : List SourceGroup} {src : Sources before groups} {p : PublicBlock}
  {decl : Nat → List ConLeche.Name × ConLeche.Expr} {env : ConLeche.Env} {sort : ConLeche.Level}

/-! ## The declaration of a constructor -/

/-- The lookup returns the universe names and the type of each constructor of the block
and of each constructor stored in `env`. -/
structure Declares (decl : Nat → List ConLeche.Name × ConLeche.Expr) (env : ConLeche.Env)
    (p : PublicBlock) : Prop where
  own : ∀ m ∈ p.original.members, ∀ x ∈ m.ctors,
    decl x.index = (formals p.original.numUniverses, encode (formals p.original.numUniverses) x.type)
  stored : ∀ {i cv np nf I}, env.find? (indexNames.constant i) = some (.ctorInfo cv np nf I) →
    decl i = (cv.levelParams, cv.type)

/-- The declaration at an address: the constructor of the block, or the entry of `env`. -/
def constructorDecl (env : ConLeche.Env) (p : PublicBlock) (i : Nat) : List ConLeche.Name × ConLeche.Expr :=
  match (p.original.members.flatMap (·.ctors)).find? (·.index == i) with
  | some x => (formals p.original.numUniverses, encode (formals p.original.numUniverses) x.type)
  | none => ((env.find? (indexNames.constant i)).map fun ci =>
      (ci.toConstantVal.levelParams, ci.toConstantVal.type)).getD ([], .bvar 0)

/-- The addresses of a block are distinct and have no earlier type, so the lookup is
that of the block at its constructors and that of the source view elsewhere. -/
theorem constructorDecl_declares (scope : Typing.BlockScope before p) :
    Declares (constructorDecl src.environment p) src.environment p := by
  have entry {m : Core.Families.Member} {x : Constructor} (mem : m ∈ p.original.members) (among : x ∈ m.ctors) :
      ∃ (i n : Nat), p.original.members[i]? = some m ∧ m.ctors[n]? = some x := by
    obtain ⟨i, at_⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨n, ctorAt⟩ := List.mem_iff_getElem?.mp among
    exact ⟨i, n, at_, ctorAt⟩
  constructor
  · intro m mem x among
    unfold constructorDecl
    split
    · next y found =>
      obtain ⟨m', mem', among'⟩ := List.mem_flatMap.mp (List.mem_of_find?_eq_some found)
      have same : y.index = x.index := by simpa using List.find?_some found
      obtain ⟨i, n, at_, ctorAt⟩ := entry mem among
      obtain ⟨i', n', at', ctorAt'⟩ := entry mem' among'
      have distinct := scope.distinct
      simp only [PublicBlock.constants, List.map_append, List.map_map] at distinct
      have eq := List.inj_on_of_nodup_map (List.nodup_append.mp distinct).1 (ctor_entry at' ctorAt')
        (ctor_entry at_ ctorAt) same
      injection eq with constant _ _
      have type : y.type = x.type := congrArg Constant.type constant
      rw [type]
    · next none =>
      exact absurd (List.find?_eq_none.mp none x (List.mem_flatMap.mpr ⟨m, mem, among⟩)) (by simp)
  · intro i cv np nf I found
    unfold constructorDecl
    split
    · next y own =>
      obtain ⟨m, mem, among⟩ := List.mem_flatMap.mp (List.mem_of_find?_eq_some own)
      have same : y.index = i := by simpa using List.find?_some own
      obtain ⟨t, n, at_, ctorAt⟩ := entry mem among
      have new : y.toConstant ∈ p.constants :=
        List.mem_append_left _ (List.mem_map.mpr ⟨_, ctor_entry at_ ctorAt, rfl⟩)
      obtain ⟨e, listed, record⟩ := List.mem_map.mp (List.mem_of_find?_eq_some found)
      have address : e.index = i := by
        have named := find_name found
        rw [← record] at named
        have own : e.record.name = indexNames.constant e.index := by cases e <;> rfl
        exact (ConLeche.Name.num.inj (own.symm.trans named)).2
      obtain ⟨q, typed⟩ := (src.valid e listed).1
      exact absurd (same.trans address.symm ▸ typed) (scope.fresh _ new _ _ _)
    · rw [found]
      rfl

/-! ## The constructors of a class -/

/-- The declaration of each constructor that con-leche lists for an outside class. -/
private theorem target_decl (declares : Declares decl env p) {I : ConLeche.Name} {np i nf : Nat}
    {ctors : List (ConLeche.ConstantVal × Nat)} {cv : ConLeche.ConstantVal}
    (container : ConLeche.targetCtorsOf (ConLeche.mkFEnv env) I = some (np, ctors))
    (mem : (cv, nf) ∈ ctors) (name : cv.name = indexNames.constant i) :
    decl i = (cv.levelParams, cv.type) := by
  unfold ConLeche.targetCtorsOf ConLeche.nestContainer at container
  simp only [ConLeche.mkFEnv_find?_fun] at container
  split at container
  case h_2 => simp at container
  next caps _ =>
    generalize kept : caps.ctors.filterMap (fun n => (env.find? n).bind (ConLeche.nestCtorEntry I)) =
      cs at container
    have same : ctors = cs.map fun x => (x.1, x.2.2) := by
      cases cs <;> simp at container
      · simpa using container.2.symm
      · rw [← container.2]
        simp
    rw [same] at mem
    obtain ⟨⟨cv', n, nf'⟩, listed, eq⟩ := List.mem_map.mp mem
    simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl, rfl⟩ := eq
    rw [← kept] at listed
    obtain ⟨own, _, read⟩ := List.mem_filterMap.mp listed
    obtain ⟨ci, found, entry⟩ := Option.bind_eq_some_iff.mp read
    have record : ∃ a b J, ci = .ctorInfo cv' a b J := by
      unfold ConLeche.nestCtorEntry at entry
      split at entry <;> simp at entry
      split at entry <;> try simp at entry
      split at entry <;> simp at entry
      exact ⟨_, _, _, by rw [entry.2.1]⟩
    obtain ⟨a, b, J, rfl⟩ := record
    have address : cv'.name = own := find_name found
    rw [← address, name] at found
    exact declares.stored found

/-- The declaration of each constructor of a class. -/
theorem ctors_decl (declares : Declares decl env p) {rows : Classes.ClassRows} {c i nf : Nat}
    {cv : ConLeche.ConstantVal} (mem : (cv, nf) ∈ rows.ctors env (shape p sort) c)
    (name : cv.name = indexNames.constant i) : decl i = (cv.levelParams, cv.type) := by
  unfold Classes.ClassRows.ctors at mem
  split at mem
  · cases container : ConLeche.targetCtorsOf (ConLeche.mkFEnv env) (indexNames.constant (rows.ind c)) with
    | none => simp [container] at mem
    | some x =>
      rw [container] at mem
      exact target_decl declares container mem name
  · next t _ =>
    simp only [shape, List.getElem?_map] at mem
    cases at_ : p.original.members[t]? with
    | none => simp [at_] at mem
    | some m =>
      simp only [at_, Option.map_some, Option.getD_some, List.mem_map, Prod.mk.injEq] at mem
      obtain ⟨x, among, rfl, _⟩ := mem
      have index : x.index = i := (ConLeche.Name.num.inj name).2
      rw [← index]
      exact declares.own m (List.mem_of_getElem? at_) x among

/-! ## The classes of the witness -/

private theorem memberOf_val (code : F) : HeaderRest.memberOf code =
    match code.val with
    | 0 => none
    | t + 1 => some t := by
  unfold HeaderRest.memberOf
  split
  · next zero => rw [zero]
  · next nonzero =>
    cases value : code.val with
    | zero => exact absurd (Fin.ext value) nonzero
    | succ t => rfl

/-- The classes of the witness are the majors of the class entries, if the entries of
every class are the constructors of its major. -/
theorem recorded (reader : d.readLevels = Arrays.readLevels traces) (declares : Declares decl env p)
    (listed : ∀ i < (classRows d traces T).count,
      Classes.CtorsMeaning (classRows d traces T) env (shape p sort) i 0 ∧
        ((classRows d traces T).ctors env (shape p sort) i).length = (classRows d traces T).numCtors i) :
    (T.witness H d traces r p decl).classes = (classRows d traces T).majors p.original.large env
      (shape p sort) (T.witness H d traces r p decl).params := by
  apply List.ext_getElem?
  intro i
  let openers := (T.witness H d traces r p decl).params
  change (T.classes.map (·.major (Typing.levelNames p.original.large) d traces decl openers))[i]? =
    ((List.range T.classes.length).map ((classRows d traces T).major p.original.large env
      (shape p sort) openers))[i]?
  rw [List.getElem?_map, List.getElem?_map]
  rcases Nat.lt_or_ge i T.classes.length with lt | ge
  · have at_ := List.getElem?_eq_getElem lt
    obtain ⟨⟨_, each⟩, size⟩ := listed i lt
    generalize T.classes[i] = x at at_
    have count : (classRows d traces T).numCtors i = x.ctors.length := by simp [classRows, at_]
    have constructors : (x.ctors.map fun y => ((⟨HeaderRest.name d y.slot, (decl (d.slot y.slot)).1,
        (decl (d.slot y.slot)).2⟩ : ConLeche.ConstantVal), y.numFields.val)) =
          (classRows d traces T).ctors env (shape p sort) i := by
      apply List.ext_getElem?
      intro n
      rcases Nat.lt_or_ge n x.ctors.length with inside | outside
      · obtain ⟨cv, hit, name⟩ := each n (Nat.zero_le _) (count ▸ inside)
        have ctorAt := List.getElem?_eq_getElem inside
        have entry : (classRows d traces T).ctor i n =
            (d.slot x.ctors[n].slot, x.ctors[n].numFields.val) := by
          simp [classRows, at_, ctorAt]
        rw [entry] at hit name
        rw [List.getElem?_map, ctorAt, hit, Option.map_some,
          ctors_decl declares (List.mem_of_getElem? hit) name]
        exact congrArg (fun a : ConLeche.Name => some ((⟨a, cv.levelParams, cv.type⟩ : ConLeche.ConstantVal),
          x.ctors[n].numFields.val)) name.symm
      · rw [List.getElem?_eq_none (by simpa using outside),
          List.getElem?_eq_none (by rw [size, count]; exact outside)]
    rw [List.getElem?_range lt, at_, Option.map_some, Option.map_some, HeaderRest.ClsData.major,
      Classes.ClassRows.major, constructors, memberOf_val, HeaderRest.readLv, reader]
    simp only [classRows, at_, Option.map_some, Option.getD_some]
    rfl
  · rw [List.getElem?_eq_none ge, List.getElem?_eq_none (by simpa using ge)]
    rfl

end VLean.K.Nested.Formation.ClassTables
