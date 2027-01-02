import Proof.J0.AddressHeader
import Proof.EndToEnd.Readback.Domain
import Proof.K.Slot.CtorPositions

/-! The consumer hashes a quotient constant from its position and a package
node. The package absorbs only the address of equality. All quotient
constants of a claim therefore share one package digest. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Encoder
open Swirl
open private build_bind_iff preserves_foldlM preserves_encodeDeclaration preserves_theoremHashes
  empty_wellFormed from Proof.EndToEnd.EncodingSchedule
open private declNames resolveClaim encodeDeclaration checkDeclaration from Proof.EndToEnd.Encoder
open private forM_eq_some from Proof.EndToEnd.Context

/-- The address of a quotient constant opens to its position and a package. -/
def QuotientOpens (log : J0.Log) (kind : ConLeche.QuotKind) (package address : J0.Digest) : Prop :=
  J0.Absorb log J0.zero [address![56, ofNat kind.slot, 0, 0], package] address

variable {log : J0.Log} {s f : Schedule} {ds : Array Digest} {addresses table : Addresses}

/-- The package of a quotient constant is computed from the table's entry
for equality. The table contains the resulting address. -/
def TableQuotient (log : J0.Log) (ds : Array Digest) (table : Addresses)
    (kind : ConLeche.QuotKind) (cv : ConLeche.ConstantVal) : Prop :=
  cv = (ConLeche.quotPin kind).toConstantVal ∧ kind ≠ .sound ∧ ∃ record eq package,
    (cv.name, record) ∈ table ∧ (ConLeche.eqName, eq) ∈ table ∧
    J0.Hash log 55 [digestAt ds eq.digest] package ∧
    QuotientOpens log kind package (digestAt ds record.digest)

private theorem TableQuotient.mono {kind : ConLeche.QuotKind} {cv : ConLeche.ConstantVal}
    (h : TableQuotient log ds addresses kind cv) (inc : addresses ⊆ table) :
    TableQuotient log ds table kind cv := by
  obtain ⟨pin, ne, record, eq, package, mem, eqMem, rest⟩ := h
  exact ⟨pin, ne, record, eq, package, inc mem, inc eqMem, rest⟩

private theorem mem_of_lookup {n : ConLeche.Name} {a : Address}
    (found : addresses.lookup n = some a) : (n, a) ∈ addresses := by
  obtain ⟨before, after, eq, _⟩ := List.lookup_eq_some_iff.mp found
  rw [eq]
  exact List.mem_append_right _ List.mem_cons_self

private theorem quotient_step {kind : ConLeche.QuotKind} {cv : ConLeche.ConstantVal}
    (built : (encodeDeclaration addresses (.quotDecl kind cv)).run s = some (table, f))
    (h : Logged log ds f) : TableQuotient log ds table kind cv := by
  rw [encodeDeclaration] at built
  obtain ⟨⟨a, info⟩, last, step, done⟩ := build_bind_iff.mp built
  simp only [StateT.run_pure, Option.pure_def] at done
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj done)
  rw [simpleHashes] at step
  obtain ⟨_, _, checked, afterCheck⟩ := build_bind_iff.mp step
  have pinned := Bool.and_eq_true_iff.mp (built_require checked).1
  obtain ⟨eq, _, lookup, afterLookup⟩ := build_bind_iff.mp afterCheck
  have hit := (built_option lookup).1
  obtain ⟨_, _, _, afterType⟩ := build_bind_iff.mp afterLookup
  obtain ⟨package, _, packageRun, tail⟩ := build_bind_iff.mp afterType
  obtain ⟨addr, _, addrRun, tail⟩ := build_bind_iff.mp tail
  obtain ⟨info', last, infoRun, finish⟩ := build_bind_iff.mp tail
  obtain ⟨same, rfl⟩ := Prod.mk.inj (Option.some.inj finish)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
  obtain ⟨prior, _⟩ := h.object infoRun
  obtain ⟨earlier, _, opened⟩ := logged_address addrRun prior
  obtain ⟨_, packaged⟩ := logged_hash packageRun earlier
  exact ⟨of_decide_eq_true pinned.2, by simpa using pinned.1, _, eq, digestAt ds package,
    List.mem_cons_self, List.mem_cons_of_mem _ (mem_of_lookup hit), packaged, opened⟩

private theorem table_grows {decl : ConLeche.Declaration}
    (built : (encodeDeclaration addresses decl).run s = some (table, f)) : addresses ⊆ table := by
  cases decl
  case indDecl records params =>
    rw [encodeDeclaration] at built
    obtain ⟨_, _, _, tail⟩ := build_bind_iff.mp built
    obtain ⟨_, _, _, done⟩ := build_bind_iff.mp tail
    obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj done)
    exact List.subset_append_right _ _
  all_goals
    rw [encodeDeclaration] at built
    obtain ⟨_, _, _, done⟩ := build_bind_iff.mp built
    obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj done)
    exact List.subset_cons_self _ _

private theorem quotient_fold {order : List ConLeche.Declaration} {kind : ConLeche.QuotKind}
    {cv : ConLeche.ConstantVal} (wf : s.WellFormed)
    (built : (order.foldlM encodeDeclaration addresses).run s = some (table, f))
    (h : Logged log ds f) :
    addresses ⊆ table ∧
      (ConLeche.Declaration.quotDecl kind cv ∈ order → TableQuotient log ds table kind cv) := by
  induction order generalizing s addresses with
  | nil =>
    obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj built)
    exact ⟨List.Subset.refl _, fun mem => by contradiction⟩
  | cons decl tail ih =>
    rw [List.foldlM_cons] at built
    obtain ⟨next, mid, step, rest⟩ := build_bind_iff.mp built
    have well := (preserves_encodeDeclaration _ _ wf step).1
    have ext := (preserves_foldlM tail preserves_encodeDeclaration _ well rest).2
    obtain ⟨inc, later⟩ := ih well rest
    refine ⟨List.Subset.trans (table_grows step) inc, fun mem => ?_⟩
    rcases List.mem_cons.mp mem with rfl | old
    · exact (quotient_step step (h.restrict well ext)).mono inc
    · exact later old

/-- A resolved context declaration that declares a quotient constant other
than the soundness axiom is the quotient record of that constant. -/
theorem quotient_owner {claim : Claim} {order : List ConLeche.Declaration}
    {d : ConLeche.Declaration} {kind : ConLeche.QuotKind} (notSound : kind ≠ .sound)
    (resolved : resolveClaim claim = some order) (mem : d ∈ claim.context)
    (owns : (ConLeche.quotPin kind).name ∈ declNames d) :
    d = .quotDecl kind (ConLeche.quotPin kind).toConstantVal := by
  have inOrder := (resolveClaim_resolved resolved).mem_iff.mpr mem
  unfold resolveClaim at resolved
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp resolved
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨done, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, checked, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain rfl := Option.some.inj h
  have ok := forM_eq_some _ _ checked d (List.mem_reverse.mp inOrder)
  unfold checkDeclaration at ok
  obtain ⟨_, basis, ok⟩ := Option.bind_eq_some_iff.mp ok
  have basis := (Option.guard_eq_some' _).mp basis
  have reserved : ConLeche.reservedBasisNames.contains (ConLeche.quotPin kind).name = true := by
    cases kind <;> decide
  cases d with
  | axiomDecl cv | defnDecl cv | thmDecl cv | opaqueDecl cv =>
    have name := List.mem_singleton.mp owns
    simp only [ConLeche.basisNamesOk, ← name, reserved] at basis
    first
    | contradiction
    | (exfalso; revert basis notSound; cases kind <;> decide)
  | quotDecl k cv =>
    obtain ⟨_, pinned, _⟩ := Option.bind_eq_some_iff.mp ok
    have pin := Bool.and_eq_true_iff.mp ((Option.guard_eq_some' _).mp pinned)
    have cvEq := of_decide_eq_true pin.2
    have name : (ConLeche.quotPin kind).name = (ConLeche.quotPin k).name :=
      (List.mem_singleton.mp owns).trans (congrArg ConLeche.ConstantVal.name cvEq)
    have same : kind = k := by revert name; cases kind <;> cases k <;> decide
    subst same
    rw [cvEq]
  | indDecl block np =>
    exfalso
    simp only [ConLeche.basisNamesOk] at basis
    split at basis
    · rename_i basisKind hit
      obtain ⟨found, listed⟩ := (List.find?_some hit), List.mem_of_find?_eq_some hit
      change _ ∈ block.map ConLeche.ConstantInfo.name at owns
      rw [← beq_iff_eq.mp found] at owns
      revert owns listed
      cases basisKind <;> cases kind <;> decide
    · obtain ⟨c, inside, name⟩ := List.mem_map.mp owns
      have := List.all_eq_true.mp basis c inside
      rw [name, reserved] at this
      contradiction

variable {claim : Claim} {a i : Ref} {address info : Digest}
  {order : List ConLeche.Declaration} {before : Schedule}

/-- One package digest serves each quotient record of the claim. -/
theorem ClaimExecution.quotient_package
    (run : ClaimExecution log claim a i f ds address info) (good : ¬J0.Bad log)
    (functional : J0.Functional log) (resolved : resolveClaim claim = some order)
    (built : (order.foldlM encodeDeclaration []).run {} = some (table, before)) :
    ∃ package, ∀ {kind cv}, ConLeche.Declaration.quotDecl kind cv ∈ claim.context →
      cv = (ConLeche.quotPin kind).toConstantVal ∧ kind ≠ .sound ∧
      ∃ record, table.lookup cv.name = some record ∧
        QuotientOpens log kind package (digestAt ds record.digest) := by
  obtain ⟨_, _, last, resolved', built', target⟩ := claimProgram_resolvedBuild run.program
  obtain rfl := Option.some.inj (resolved'.symm.trans resolved)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (built'.symm.trans built))
  have wf := (preserves_foldlM _ preserves_encodeDeclaration [] empty_wellFormed built).1
  have ext := (preserves_theoremHashes _ _ wf target).2
  have logged : Logged log ds last :=
    Logged.restrict ⟨run.wellFormed.1, run.logged⟩ wf ext
  have keys := run.table_names_nodup good resolved built
  have each {kind cv} (mem : ConLeche.Declaration.quotDecl kind cv ∈ claim.context) :=
    (quotient_fold empty_wellFormed built logged).2
      ((resolveClaim_resolved resolved).mem_iff.mpr mem)
  by_cases some : ∃ kind cv, ConLeche.Declaration.quotDecl kind cv ∈ claim.context
  · obtain ⟨_, _, first⟩ := some
    obtain ⟨_, _, _, eq, package, _, eqMem, packaged, _⟩ := each first
    refine ⟨package, fun {kind cv} mem => ?_⟩
    obtain ⟨pin, ne, record, eq', package', entry, eqMem', packaged', opened⟩ := each mem
    have same : eq = eq' := Option.some.inj
      ((TermAdmission.lookupOfMem keys eqMem).symm.trans (TermAdmission.lookupOfMem keys eqMem'))
    subst same
    obtain rfl := K.Slot.CtorPositions.absorb_functional functional packaged packaged'
    exact ⟨pin, ne, record, TermAdmission.lookupOfMem keys entry, opened⟩
  · exact ⟨[], fun mem => (some ⟨_, _, mem⟩).elim⟩

end VLean.EndToEnd.Encoder
