import Proof.EndToEnd.Context
import Proof.EndToEnd.Readback.History

/-! The declaration table contains every resolved context name exactly once. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Encoder
open ConLeche
open private declNames resolveClaim encodeDeclaration from Proof.EndToEnd.Encoder
open private BlockShape.members from Proof.EndToEnd.Encoder.Declaration
open private build_bind_iff from Proof.EndToEnd.EncodingSchedule

variable {s f : Schedule} {addresses table : Addresses}

private theorem mapM_preserves_view {α β γ : Type} {xs : List α} {ys : List β}
    {make : α → Build β} {view : β → γ} {key : α → γ}
    (each : ∀ {x y start finish}, (make x).run start = some (y, finish) → view y = key x)
    (built : (xs.mapM make).run s = some (ys, f)) :
    ys.map view = xs.map key := by
  induction xs generalizing s ys with
  | nil =>
    have eq : (([] : List β), s) = (ys, f) := Option.some.inj built
    obtain ⟨rfl, _⟩ := Prod.mk.inj eq
    rfl
  | cons x tail ih =>
    rw [List.mapM_cons] at built
    obtain ⟨y, _, step, rest⟩ := build_bind_iff.mp built
    obtain ⟨ys', last, more, done⟩ := build_bind_iff.mp rest
    have eq : (y :: ys', last) = (ys, f) := Option.some.inj done
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    rw [List.map_cons, List.map_cons, each step, ih more]

private theorem block_keys {b : BlockShape}
    (built : (blockAddresses addresses b).run s = some (table, f)) :
    table.map Prod.fst = (BlockShape.members b).map (fun m => m.cv.name) := by
  rw [blockAddresses] at built
  obtain ⟨_, _, _, tail⟩ := build_bind_iff.mp built
  obtain ⟨_, _, _, tail⟩ := build_bind_iff.mp tail
  obtain ⟨_, _, _, tail⟩ := build_bind_iff.mp tail
  obtain ⟨_, _, _, tail⟩ := build_bind_iff.mp tail
  obtain ⟨_, _, _, tail⟩ := build_bind_iff.mp tail
  obtain ⟨_, _, _, tail⟩ := build_bind_iff.mp tail
  obtain ⟨_, _, _, members⟩ := build_bind_iff.mp tail
  refine mapM_preserves_view (built := members) ?_
  intro m pair start finish run
  obtain ⟨_, _, _, done⟩ := build_bind_iff.mp run
  exact congrArg (fun result => result.1.1) (Option.some.inj done).symm

private theorem declaration_keys {decl : Declaration}
    (built : (encodeDeclaration addresses decl).run s = some (table, f)) :
    (table.map Prod.fst).Perm (declNames decl ++ addresses.map Prod.fst) := by
  cases decl
  case indDecl records params =>
    rw [encodeDeclaration] at built
    obtain ⟨b, _, inspect, tail⟩ := build_bind_iff.mp built
    obtain ⟨ok, rfl⟩ := built_option inspect
    obtain ⟨new, last, step, done⟩ := build_bind_iff.mp tail
    have eq : (new ++ addresses, last) = (table, f) := Option.some.inj done
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    rw [List.map_append, block_keys step, declNames]
    have perm := (inspectBlock_members_records_perm ok).map ConstantInfo.name
    rw [List.map_map] at perm
    exact perm.append_right _
  all_goals
    rw [encodeDeclaration] at built
    obtain ⟨⟨a, info⟩, _, step, done⟩ := build_bind_iff.mp built
    simp only [StateT.run_pure, Option.pure_def] at done
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj done)
    exact List.Perm.refl _

private theorem fold_keys {order : List Declaration}
    (built : (order.foldlM encodeDeclaration addresses).run s = some (table, f)) :
    (table.map Prod.fst).Perm (order.flatMap declNames ++ addresses.map Prod.fst) := by
  induction order generalizing s addresses with
  | nil =>
    have eq : (addresses, s) = (table, f) := Option.some.inj built
    obtain ⟨rfl, _⟩ := Prod.mk.inj eq
    exact List.Perm.refl _
  | cons decl tail ih =>
    rw [List.foldlM_cons] at built
    obtain ⟨_, _, step, rest⟩ := build_bind_iff.mp built
    refine (ih rest).trans (((declaration_keys step).append_left _).trans ?_)
    rw [List.flatMap_cons, ← List.append_assoc]
    exact List.perm_append_comm.append_right _

variable {log : J0.Log} {claim : Claim} {a i : Ref} {ds : Array Digest} {address info : Digest}
  {order : List Declaration} {before : Schedule}

/-- The table keys are a permutation of the submitted context names. -/
theorem ClaimExecution.table_names_perm
    (run : ClaimExecution log claim a i f ds address info) (_good : ¬J0.Bad log)
    (resolved : resolveClaim claim = some order)
    (built : (order.foldlM encodeDeclaration []).run {} = some (table, before)) :
    (table.map Prod.fst).Perm (claim.context.flatMap declNames) := by
  obtain ⟨_, _, _, resolution, actual, _, _⟩ := claimProgram_resolved run.program
  obtain rfl := Option.some.inj (actual.symm.trans resolved)
  have keys := fold_keys built
  rw [List.map_nil, List.append_nil] at keys
  exact keys.trans (resolution.perm.flatMap_right declNames)

/-- A successful claim execution produces a table with distinct keys. -/
theorem ClaimExecution.table_names_nodup
    (run : ClaimExecution log claim a i f ds address info) (good : ¬J0.Bad log)
    (resolved : resolveClaim claim = some order)
    (built : (order.foldlM encodeDeclaration []).run {} = some (table, before)) :
    (table.map Prod.fst).Nodup :=
  (run.table_names_perm good resolved built).nodup_iff.mpr (resolveClaim_resolved resolved).names

/-- Lookup succeeds exactly for names declared in the submitted context. -/
theorem ClaimExecution.table_lookup_iff
    (run : ClaimExecution log claim a i f ds address info) (good : ¬J0.Bad log)
    (resolved : resolveClaim claim = some order)
    (built : (order.foldlM encodeDeclaration []).run {} = some (table, before)) {n : Name} :
    (∃ record, table.lookup n = some record) ↔ n ∈ claim.context.flatMap declNames := by
  rw [← Option.isSome_iff_exists, List.lookup_isSome_iff,
    ← (run.table_names_perm good resolved built).mem_iff, List.mem_map]
  constructor
  · rintro ⟨entry, mem, key⟩
    exact ⟨entry, mem, (beq_iff_eq.mp key).symm⟩
  · rintro ⟨entry, mem, key⟩
    exact ⟨entry, mem, beq_iff_eq.mpr key.symm⟩

/-- Every key found by lookup differs from the target name. -/
theorem ClaimExecution.table_lookup_ne_target
    (run : ClaimExecution log claim a i f ds address info) (good : ¬J0.Bad log)
    (resolved : resolveClaim claim = some order)
    (built : (order.foldlM encodeDeclaration []).run {} = some (table, before))
    {n : Name} {record : Address} (found : table.lookup n = some record) :
    n ≠ claim.target.name := by
  have mem := (run.table_lookup_iff good resolved built).mp ⟨record, found⟩
  obtain ⟨decl, declared, owns⟩ := List.mem_flatMap.mp mem
  exact ((resolveClaim_resolved resolved).fresh decl declared n owns).2.1

end VLean.EndToEnd.Encoder

namespace VLean.EndToEnd

theorem ContextAddress.ne_target {log : J0.Log} {claim : Claim} {d : J0.Digest}
    (h : ContextAddress log claim d) (good : ¬J0.Bad log) :
    Encoder.addressName log d ≠ claim.target.name := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, run, resolved, built, found, rfl⟩ := h
  rw [(run.table_named good resolved built).lookup found]
  exact run.table_lookup_ne_target good resolved built found

end VLean.EndToEnd
