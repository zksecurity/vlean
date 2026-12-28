import Proof.EndToEnd.Readback.Block
import Proof.EndToEnd.Readback.Simple
import Proof.EndToEnd.Readback

/-! No naming correspondence is assumed for the consumer's declaration
table. Its own execution determines the name at every address. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Encoder
open CoreSoundness
open private build_bind_iff preserves_foldlM preserves_encodeDeclaration preserves_simpleHashes
  preserves_theoremHashes empty_wellFormed from Proof.EndToEnd.EncodingSchedule
open private resolveClaim encodeDeclaration from Proof.EndToEnd.Encoder

variable {log : J0.Log} {s f : Schedule} {ds : Array Digest} {addresses table : Addresses}

theorem TableNamed.lookup (named : TableNamed log ds table) {n : ConLeche.Name} {a : Address}
    (found : table.lookup n = some a) : addressName log (digestAt ds a.digest) = n := by
  obtain ⟨before, after, eq, _⟩ := List.lookup_eq_some_iff.mp found
  exact named (n, a) (by rw [eq]; exact List.mem_append_right _ List.mem_cons_self)

theorem TableNamed.unique (named : TableNamed log ds table) {n m : ConLeche.Name} {a b : Address}
    (first : table.lookup n = some a) (second : table.lookup m = some b)
    (same : digestAt ds a.digest = digestAt ds b.digest) : n = m := by
  rw [← named.lookup first, ← named.lookup second, same]

private theorem table_step {decl : ConLeche.Declaration}
    (good : ¬J0.Bad log) (wf : s.WellFormed) (named : TableNamed log ds addresses)
    (built : (encodeDeclaration addresses decl).run s = some (table, f))
    (h : Logged log ds f) : TableNamed log ds table := by
  cases decl
  case indDecl records params =>
    rw [encodeDeclaration] at built
    obtain ⟨b, _, inspect, tail⟩ := build_bind_iff.mp built
    obtain ⟨ok, rfl⟩ := built_option inspect
    obtain ⟨new, last, step, done⟩ := build_bind_iff.mp tail
    have eq : (new ++ addresses, last) = (table, f) := Option.some.inj done
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    intro p hp
    exact (List.mem_append.mp hp).elim (block_names ok good wf step h p) (named p)
  all_goals
    rw [encodeDeclaration] at built
    obtain ⟨⟨a, info⟩, last, step, done⟩ := build_bind_iff.mp built
    have singleton := simple_name (ds := ds) good wf step
    simp only [StateT.run_pure, Option.pure_def] at done
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj done)
    intro p hp
    rcases List.mem_cons.mp hp with rfl | earlier
    · exact (List.singleton_inj.mp (singleton h)).symm
    · exact named p earlier

private theorem table_fold {order : List ConLeche.Declaration}
    (good : ¬J0.Bad log) (wf : s.WellFormed) (named : TableNamed log ds addresses)
    (built : (order.foldlM encodeDeclaration addresses).run s = some (table, f))
    (h : Logged log ds f) : TableNamed log ds table := by
  induction order generalizing s addresses with
  | nil =>
    have eq : (addresses, s) = (table, f) := Option.some.inj built
    obtain ⟨rfl, _⟩ := Prod.mk.inj eq
    exact named
  | cons decl tail ih =>
    rw [List.foldlM_cons] at built
    obtain ⟨next, mid, step, rest⟩ := build_bind_iff.mp built
    have well := (preserves_encodeDeclaration _ _ wf step).1
    have ext := (preserves_foldlM tail preserves_encodeDeclaration _ well rest).2
    exact ih well (table_step good wf named step (h.restrict well ext)) rest

theorem ClaimExecution.table_named {c : Claim} {a i : Ref} {address info : Digest}
    {order : List ConLeche.Declaration} {before : Schedule}
    (run : ClaimExecution log c a i f ds address info) (good : ¬J0.Bad log)
    (resolved : resolveClaim c = some order)
    (built : (order.foldlM encodeDeclaration []).run {} = some (table, before)) :
    TableNamed log ds table := by
  obtain ⟨_, _, _, resolved', built', target⟩ := claimProgram_resolvedBuild run.program
  obtain rfl := Option.some.inj (resolved'.symm.trans resolved)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (built'.symm.trans built))
  have wf := (preserves_foldlM _ preserves_encodeDeclaration [] empty_wellFormed built).1
  have ext := (preserves_theoremHashes _ _ wf target).2
  have last : Logged log ds f := ⟨run.wellFormed.1, run.logged⟩
  exact table_fold good empty_wellFormed (by intro p hp; contradiction) built (last.restrict wf ext)

/-- An address can be used as a global declaration index. This index
does not depend on the batch in which the declaration was opened. -/
def addressSlot (d : J0.Digest) : Nat := Encodable.encode d

theorem addressSlot_injective : Function.Injective addressSlot := Encodable.encode_injective

noncomputable def logNames (log : J0.Log) : Names where
  constant i := addressName log ((Encodable.decode (α := J0.Digest) i).getD [])
  levelParam _ := .anonymous

theorem logNames_address (d : J0.Digest) :
    (logNames log).constant (addressSlot d) = addressName log d := by
  simp [logNames, addressSlot, Encodable.encodek]

theorem contextNames_of_log (c : Claim) (good : ¬J0.Bad log) :
    ContextNames log c addressSlot (logNames log) := by
  intro _ _ _ _ _ _ _ _ _ run resolved built n a found
  rw [logNames_address]
  exact (run.table_named good resolved built).lookup found

end VLean.EndToEnd.Encoder
