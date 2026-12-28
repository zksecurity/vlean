import Proof.EndToEnd.Readback.Domain

/-! The context addresses of an encoded claim carry exactly the names of the
constants its context declares. The table is built by prepending, so a record
found after any prefix of the schedule is also the final one. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Encoder
open ConLeche
open private declNames resolveClaim encodeDeclaration from Proof.EndToEnd.Encoder
open private fold_keys from Proof.EndToEnd.Readback.Domain
open private build_bind_iff from Proof.EndToEnd.EncodingSchedule

/-- A context declaration declares exactly the names of its constants. For an
inductive block these are all its records, auxiliary recursors included. -/
theorem Resolved.constant_names {claim : Claim} {order : List Declaration}
    (resolved : Resolved claim order) {d : Declaration} (mem : d ∈ claim.context) :
    d.constants.map (·.name) = declNames d := by
  have single {cv : ConstantVal} {c : ConstantInfo} (names : declNames d = [cv.name])
      (constants : d.constants = [c]) : d.constants.map (·.name) = declNames d := by
    have owned := resolved.declares d mem c (by rw [constants]; exact List.mem_singleton_self c)
    rw [names] at owned
    rw [constants, names, List.map_singleton, List.mem_singleton.mp owned]
  cases d with
  | axiomDecl cv =>
    have notSorry := (resolved.fresh _ mem cv.name (List.mem_singleton_self _)).2.2
    by_cases sound : cv.name = quotSoundName
    · exact single rfl (by rw [Declaration.constants, ite_eq_left sound])
    · exact single rfl (by rw [Declaration.constants, ite_eq_right sound, ite_eq_right notSorry])
  | defnDecl cv value hint =>
    rw [Declaration.constants]
    split <;> rfl
  | thmDecl | opaqueDecl | indDecl => rfl
  | quotDecl => exact single rfl rfl

theorem Resolved.context_names {claim : Claim} {order : List Declaration}
    (resolved : Resolved claim order) :
    claim.context.flatMap (fun d => d.constants.map (·.name)) =
      claim.context.flatMap declNames :=
  List.flatMap_congr fun _ mem => resolved.constant_names mem

variable {claim : Claim} {order : List Declaration} {table : Addresses} {before : Schedule}

/-- The keys of the table built from a resolved claim are the names of all
context constants, each listed once. -/
theorem table_keys (resolved : resolveClaim claim = some order)
    (built : (order.foldlM encodeDeclaration []).run {} = some (table, before)) :
    (table.map Prod.fst).Nodup ∧
      (table.map Prod.fst).Perm
        (claim.context.flatMap fun d => d.constants.map (·.name)) := by
  have resolution := resolveClaim_resolved resolved
  have keys := fold_keys built
  rw [List.map_nil, List.append_nil] at keys
  have perm := keys.trans (resolution.perm.flatMap_right declNames)
  exact ⟨perm.nodup_iff.mpr resolution.names, by rw [resolution.context_names]; exact perm⟩

/-- Lookup in that table succeeds exactly at the names of context constants. -/
theorem table_lookup_iff_constant (resolved : resolveClaim claim = some order)
    (built : (order.foldlM encodeDeclaration []).run {} = some (table, before)) {n : Name} :
    (∃ record, table.lookup n = some record) ↔
      ∃ d ∈ claim.context, n ∈ d.constants.map (·.name) := by
  rw [← List.mem_flatMap, ← (table_keys resolved built).2.mem_iff, ← Option.isSome_iff_exists,
    List.lookup_isSome_iff, List.mem_map]
  exact exists_congr fun _ => and_congr_right fun _ => beq_iff_eq.trans eq_comm

private theorem declaration_extends {addresses table : Addresses} {s f : Schedule}
    {decl : Declaration}
    (built : (encodeDeclaration addresses decl).run s = some (table, f)) :
    addresses <:+ table := by
  cases decl
  case indDecl =>
    rw [encodeDeclaration] at built
    obtain ⟨_, _, _, tail⟩ := build_bind_iff.mp built
    obtain ⟨new, last, _, done⟩ := build_bind_iff.mp tail
    have eq : (new ++ addresses, last) = (table, f) := Option.some.inj done
    obtain ⟨rfl, _⟩ := Prod.mk.inj eq
    exact List.suffix_append _ _
  all_goals
    rw [encodeDeclaration] at built
    obtain ⟨⟨_, _⟩, _, _, done⟩ := build_bind_iff.mp built
    simp only [StateT.run_pure, Option.pure_def] at done
    obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj done)
    exact List.suffix_cons _ _

/-- Encoding further declarations only prepends to the table. -/
theorem fold_extends {order : List Declaration} {addresses table : Addresses} {s f : Schedule}
    (built : (order.foldlM encodeDeclaration addresses).run s = some (table, f)) :
    addresses <:+ table := by
  induction order generalizing s addresses with
  | nil =>
    have eq : (addresses, s) = (table, f) := Option.some.inj built
    exact (Prod.mk.inj eq).1 ▸ List.suffix_rfl
  | cons decl tail ih =>
    rw [List.foldlM_cons] at built
    obtain ⟨_, _, step, rest⟩ := build_bind_iff.mp built
    exact (declaration_extends step).trans (ih rest)

private theorem lookup_of_suffix {early table : Addresses} (extends_ : early <:+ table)
    (nodup : (table.map Prod.fst).Nodup) {n : Name} {record : Address}
    (found : early.lookup n = some record) : table.lookup n = some record := by
  obtain ⟨newer, rfl⟩ := extends_
  have mem : n ∈ early.map Prod.fst := by
    obtain ⟨_, _, eq, _⟩ := List.lookup_eq_some_iff.mp found
    rw [eq]; simp
  rw [List.map_append] at nodup
  have absent : newer.lookup n = none := List.lookup_eq_none_iff.mpr fun entry hit =>
    bne_iff_ne.mpr fun same =>
      (List.nodup_append.mp nodup).2.2 _ (List.mem_map_of_mem hit) n mem same.symm
  rw [List.lookup_append, absent, Option.none_or, found]

/-- The full build passes through the table of each prefix of the schedule,
and every record found there is the record found in the final table. -/
theorem table_prefix {pre post : List Declaration}
    (resolved : resolveClaim claim = some (pre ++ post))
    (built : ((pre ++ post).foldlM encodeDeclaration []).run {} = some (table, before)) :
    ∃ early mid, (pre.foldlM encodeDeclaration []).run {} = some (early, mid) ∧
      (post.foldlM encodeDeclaration early).run mid = some (table, before) ∧
      ∀ {n record}, early.lookup n = some record → table.lookup n = some record := by
  have nodup := (table_keys resolved built).1
  rw [List.foldlM_append] at built
  obtain ⟨early, mid, first, rest⟩ := build_bind_iff.mp built
  exact ⟨early, mid, first, rest, lookup_of_suffix (fold_extends rest) nodup⟩

/-- Lookup after any prefix of the schedule is preserved to the final table. -/
theorem table_lookup_of_prefix {pre post : List Declaration} {early : Addresses} {mid : Schedule}
    (resolved : resolveClaim claim = some (pre ++ post))
    (built : ((pre ++ post).foldlM encodeDeclaration []).run {} = some (table, before))
    (first : (pre.foldlM encodeDeclaration []).run {} = some (early, mid))
    {n : Name} {record : Address} (found : early.lookup n = some record) :
    table.lookup n = some record := by
  obtain ⟨_, _, first', _, keep⟩ := table_prefix resolved built
  obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj (first'.symm.trans first))
  exact keep found

end VLean.EndToEnd.Encoder

namespace VLean.EndToEnd
open Encoder (ClaimExecution)

variable {log : J0.Log} {claim : Claim} {a i : Encoder.Ref} {schedule : Encoder.Schedule}
  {ds : Array Digest} {addr info : Digest}

/-- The names stored at context addresses are exactly the names of the
constants declared by the submitted context. -/
theorem ContextAddress.names_iff (run : ClaimExecution log claim a i schedule ds addr info)
    (good : ¬J0.Bad log) : ∀ n : ConLeche.Name,
    (∃ z, ContextAddress log claim z ∧ Encoder.addressName log z = n) ↔
      (∃ d ∈ claim.context, n ∈ d.constants.map (·.name)) := by
  intro n
  constructor
  · rintro ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, run', resolved, built, found, rfl⟩, rfl⟩
    rw [(run'.table_named good resolved built).lookup found]
    exact (Encoder.table_lookup_iff_constant resolved built).mp ⟨_, found⟩
  · intro declared
    obtain ⟨_, _, _, _, resolved, built, _⟩ := run.resolved
    obtain ⟨_, found⟩ := (Encoder.table_lookup_iff_constant resolved built).mpr declared
    exact ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, run, resolved, built, found, rfl⟩,
      (run.table_named good resolved built).lookup found⟩

/-- Every record of an inductive block in the context has a context address,
auxiliary recursors included. -/
theorem ContextAddress.of_block_record
    (run : ClaimExecution log claim a i schedule ds addr info) (good : ¬J0.Bad log)
    {records : List ConLeche.ConstantInfo} {params : Nat}
    (declared : ConLeche.Declaration.indDecl records params ∈ claim.context)
    {c : ConLeche.ConstantInfo} (mem : c ∈ records) :
    ∃ z, ContextAddress log claim z ∧ Encoder.addressName log z = c.name :=
  (names_iff run good c.name).mpr ⟨_, declared, List.mem_map_of_mem mem⟩

end VLean.EndToEnd
