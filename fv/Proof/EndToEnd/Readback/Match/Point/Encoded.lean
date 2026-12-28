import Proof.EndToEnd.Readback.Domain

/-! The build of a claim runs the encoder once for each declaration of the
submitted context. Recover that step together with the address table in
force before it. The final table extends every earlier one, and its names
are distinct, so an earlier lookup gives the final record. This applies to
all kinds of declarations. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Encoder
open private build_bind_iff preserves_foldlM preserves_encodeDeclaration preserves_theoremHashes
  empty_wellFormed from Proof.EndToEnd.EncodingSchedule
open private resolveClaim encodeDeclaration from Proof.EndToEnd.Encoder

variable {log : J0.Log} {s f : Schedule} {ds : Array Digest} {addresses table : Addresses}

private theorem step_suffix {decl : ConLeche.Declaration}
    (built : (encodeDeclaration addresses decl).run s = some (table, f)) :
    addresses <:+ table := by
  cases decl
  case indDecl records params =>
    rw [encodeDeclaration] at built
    obtain ⟨_, _, _, tail⟩ := build_bind_iff.mp built
    obtain ⟨new, last, _, done⟩ := build_bind_iff.mp tail
    have eq : (new ++ addresses, last) = (table, f) := Option.some.inj done
    obtain ⟨rfl, _⟩ := Prod.mk.inj eq
    exact List.suffix_append _ _
  all_goals
    rw [encodeDeclaration] at built
    obtain ⟨⟨a, info⟩, _, _, done⟩ := build_bind_iff.mp built
    simp only [StateT.run_pure, Option.pure_def] at done
    obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj done)
    exact List.suffix_cons _ _

private theorem fold_suffix {order : List ConLeche.Declaration}
    (built : (order.foldlM encodeDeclaration addresses).run s = some (table, f)) :
    addresses <:+ table := by
  induction order generalizing s addresses with
  | nil =>
    have eq : (addresses, s) = (table, f) := Option.some.inj built
    obtain ⟨rfl, _⟩ := Prod.mk.inj eq
    exact List.suffix_refl _
  | cons decl tail ih =>
    rw [List.foldlM_cons] at built
    obtain ⟨_, _, step, rest⟩ := build_bind_iff.mp built
    exact (step_suffix step).trans (ih rest)

/-- The encoder step of one declaration of the claim. The schedule after it
is executed in the final log. Records of the table `next` after the step,
including those of the table `prior` before it, are records of the final
table. -/
structure EncodedAt (log : J0.Log) (ds : Array Digest) (table : Addresses)
    (decl : ConLeche.Declaration) (prior next : Addresses) (s f : Schedule) : Prop where
  built : (encodeDeclaration prior decl).run s = some (next, f)
  wellFormed : s.WellFormed
  logged : Logged log ds f
  grows : prior <:+ next
  lookup : ∀ {n r}, (n, r) ∈ next → table.lookup n = some r

theorem EncodedAt.prior_lookup {decl : ConLeche.Declaration} {prior next : Addresses}
    (at_ : EncodedAt log ds table decl prior next s f) {n : ConLeche.Name} {r : Address}
    (found : prior.lookup n = some r) : table.lookup n = some r := by
  obtain ⟨before, after, eq, _⟩ := List.lookup_eq_some_iff.mp found
  exact at_.lookup (at_.grows.subset (eq ▸ List.mem_append_right _ List.mem_cons_self))

theorem ClaimExecution.encoded_at {c : Claim} {a i : Ref} {address info : Digest}
    {order : List ConLeche.Declaration} {before : Schedule} {decl : ConLeche.Declaration}
    (run : ClaimExecution log c a i f ds address info) (good : ¬J0.Bad log)
    (resolved : resolveClaim c = some order)
    (built : (order.foldlM encodeDeclaration []).run {} = some (table, before))
    (mem : decl ∈ c.context) :
    ∃ prior next s t, EncodedAt log ds table decl prior next s t := by
  have distinct := run.table_names_nodup good resolved built
  obtain ⟨_, _, _, resolved', built', target⟩ := claimProgram_resolvedBuild run.program
  obtain rfl := Option.some.inj (resolved'.symm.trans resolved)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (built'.symm.trans built))
  have wf := (preserves_foldlM _ preserves_encodeDeclaration [] empty_wellFormed built).1
  have ext := (preserves_theoremHashes _ _ wf target).2
  have last : Logged log ds f := ⟨run.wellFormed.1, run.logged⟩
  have done := last.restrict wf ext
  obtain ⟨pre, post, split⟩ :=
    List.append_of_mem ((resolveClaim_resolved resolved).mem_iff.mpr mem)
  subst split
  rw [List.foldlM_append] at built
  obtain ⟨prior, s, front, rest⟩ := build_bind_iff.mp built
  rw [List.foldlM_cons] at rest
  obtain ⟨next, t, step, tail⟩ := build_bind_iff.mp rest
  have wfs := (preserves_foldlM _ preserves_encodeDeclaration [] empty_wellFormed front).1
  have wft := (preserves_encodeDeclaration _ _ wfs step).1
  have extends_ := (preserves_foldlM _ preserves_encodeDeclaration _ wft tail).2
  exact ⟨prior, next, s, t, step, wfs, done.restrict wft extends_, step_suffix step,
    fun hit => TermAdmission.lookupOfMem distinct ((fold_suffix tail).subset hit)⟩

end VLean.EndToEnd.Encoder
