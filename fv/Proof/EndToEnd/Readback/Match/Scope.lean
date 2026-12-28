import Proof.EndToEnd.Readback.Match.Scope.Address
import Proof.EndToEnd.Readback.Match.Info

/-! An inductive block of the submitted context, read with the published names.

The consumer's encoder step gives the rows of the block. Inside an interface, a
member appears by its coordinates and any other constant by its address. With
the slots of `relativeSlot` for the bound digest of the block, both read as
addresses of the context. So the names that the published history gives to
these addresses are correct on the whole table of the interfaces, and each
interface opens to the record of its member.

- `ScopedBlock` has the reading of the block and these facts for its rows.
- `block_scope` gives it for the block that owns an address of the context.

Nothing here says that the history has the members at their slots. -/

set_option autoImplicit false
namespace VLean.EndToEnd
open Swirl J0 Core.Admission Core.Families TermAdmission CoreSoundness
open Encoder (Addresses AddressNames BlockReading BlockShape InfoReading MemberRow addressName
  digestAt)
open K.History (Assignment)
open Match (relativeSlot relativeSlot_local)
open private filled_table filled_type fillNames from Proof.EndToEnd.Readback.History

variable {log : J0.Log} {claim : Claim} {slot : J0.Digest → Nat} {kept : List Declaration}
  {Γ : Context} {names : ConLeche.Name → ConLeche.Name} {z : J0.Digest}

/-- The names of the consumer at all slots. A published slot has the renamed
label of the history. Any other slot has the name behind its address. -/
noncomputable abbrev scopeNames (log : J0.Log) (slot : J0.Digest → Nat)
    (kept : List Declaration) (names : ConLeche.Name → ConLeche.Name) : Names :=
  fillNames log slot kept (consumerNames kept names)

/-- These names are correct on the address table of the claim. -/
theorem scopeNames_context (good : ¬Bad log) (distinct : Function.Injective slot)
    (history : Admits kept Γ) (shared : SharedNames log claim slot kept names) :
    Encoder.ContextNames log claim slot (scopeNames log slot kept names) :=
  filled_table good distinct shared fun entry => congrArg names (inputNameAt history entry)

/-- The slot of an address of the context has the name behind the address. -/
theorem scopeNames_address (good : ¬Bad log) (distinct : Function.Injective slot)
    (history : Admits kept Γ) (shared : SharedNames log claim slot kept names)
    (context : ContextAddress log claim z) :
    (scopeNames log slot kept names).constant (slot z) = addressName log z := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, run, resolved, built, found, rfl⟩ := context
  rw [scopeNames_context good distinct history shared run resolved built found]
  exact ((run.table_named good resolved built).lookup found).symm

/-- A term over published slots translates as with the names of the history. -/
theorem scopeNames_term (log : J0.Log) (slot : J0.Digest → Nat)
    (names : ConLeche.Name → ConLeche.Name) (levels : List ConLeche.Name) {e : VLean.Expr}
    (refs : References (fun i => ∃ n, (i, n) ∈ historyEntries kept) e) :
    term (declarationNames (scopeNames log slot kept names) levels) id e =
      term (declarationNames (consumerNames kept names) levels) id e :=
  filled_type log slot refs

/-- A block of the submitted context with its rows. `prior` is the address table
before the block, and `rows.map MemberRow.inner ++ prior` is the table of the
interfaces. -/
structure ScopedBlock (log : J0.Log) (claim : Claim) (slot : J0.Digest → Nat) (names : Names)
    (ds : Array Digest) (prior : Addresses) (b : BlockShape) (table : Addresses)
    (rows : List MemberRow) (specs : List Encoder.Ref)
    (structureRoot interfaceRoot block : Encoder.Ref) : Prop where
  reading : BlockReading log ds prior b table rows specs structureRoot interfaceRoot block
  /-- The public address of each member is an address of the context. -/
  context : ∀ r ∈ rows, ContextAddress log claim (digestAt ds r.address.digest)
  named : ∀ r ∈ rows, addressName log (digestAt ds r.address.digest) = r.member.cv.name
  /-- The entries before the block are addresses of the context. -/
  earlier : ∀ {n a}, prior.lookup n = some a → ContextAddress log claim (digestAt ds a.digest)
  /-- The coordinates of a member mean the slot of its public address. -/
  local_ : ∀ r ∈ rows, relativeSlot log slot (digestAt ds block) (digestAt ds r.relative.digest) =
    slot (digestAt ds r.address.digest)
  /-- The names are correct on the whole table of the interfaces. -/
  agrees : AddressNames ds (rows.map MemberRow.inner ++ prior)
    (relativeSlot log slot (digestAt ds block)) names
  info : ∀ r ∈ rows, InfoReading log ds b (rows.map MemberRow.inner ++ prior)
    (relativeSlot log slot (digestAt ds block)) names r.member (digestAt ds r.info)

/-- The bound digest of the block is the one under the address of each row. -/
theorem ScopedBlock.under {names : Names} {ds : Array Digest} {prior table : Addresses}
    {b : BlockShape} {rows : List MemberRow} {specs : List Encoder.Ref}
    {structureRoot interfaceRoot block : Encoder.Ref}
    (h : ScopedBlock log claim slot names ds prior b table rows specs structureRoot
      interfaceRoot block) {r : MemberRow} (mem : r ∈ rows) :
    K.History.Reuse.UnderRoot log (digestAt ds block) (digestAt ds r.address.digest) :=
  ⟨_, _, _, (h.reading.opened r mem).address⟩

/-- An address of the context that names a constant of an inductive block is the
address of a row of this block. `history` is only used to know that no slot has
two entries in the history. -/
theorem block_scope {records : List ConLeche.ConstantInfo} {params : Nat} (good : ¬Bad log)
    (functional : Functional log) (distinct : Function.Injective slot) (history : Admits kept Γ)
    (shared : SharedNames log claim slot kept names)
    (mem : ConLeche.Declaration.indDecl records params ∈ claim.context)
    (context : ContextAddress log claim z)
    (named : addressName log z ∈
      (ConLeche.Declaration.indDecl records params).constants.map (·.name)) :
    ∃ b ds prior table rows specs structureRoot interfaceRoot block,
      Encoder.inspectBlock records params = some b ∧
      ScopedBlock log claim slot (scopeNames log slot kept names) ds prior b table rows specs
        structureRoot interfaceRoot block ∧
      ∃ r ∈ rows, digestAt ds r.address.digest = z := by
  obtain ⟨_, _, _, ds, _, _, order, final, _, _, record, run, resolved, built, found, rfl⟩ :=
    context
  have entry {n record} (found : final.lookup n = some record) :
      ContextAddress log claim (digestAt ds record.digest) :=
    ⟨_, _, _, _, _, _, _, _, _, _, _, run, resolved, built, found, rfl⟩
  have table_named := run.table_named good resolved built
  have filled : AddressNames ds final slot (scopeNames log slot kept names) :=
    scopeNames_context good distinct history shared run resolved built
  obtain ⟨prior, _, _, _, at_⟩ := run.encoded_at good resolved built mem
  obtain ⟨b, table, rows, specs, structureRoot, interfaceRoot, block, inspected, rfl, reading⟩ :=
    at_.block
  have public_ {r} (row : r ∈ rows) := reading.lookup_final at_ row
  have inside {r} (row : r ∈ rows) :
      relativeSlot log slot (digestAt ds block) (digestAt ds r.relative.digest) =
        slot (digestAt ds r.address.digest) :=
    relativeSlot_local good functional (reading.opened r row).relative
      (reading.opened r row).address
  have agrees : AddressNames ds (rows.map MemberRow.inner ++ prior)
      (relativeSlot log slot (digestAt ds block)) (scopeNames log slot kept names) := by
    intro n a hit
    rw [List.lookup_append, Option.or_eq_some_iff] at hit
    rcases hit with hit | ⟨_, hit⟩
    · obtain ⟨_, _, eq, _⟩ := List.lookup_eq_some_iff.mp hit
      have listed : (n, a) ∈ rows.map MemberRow.inner :=
        eq ▸ List.mem_append_right _ List.mem_cons_self
      obtain ⟨r, row, same⟩ := List.mem_map.mp listed
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
      rw [inside row]
      exact filled (public_ row)
    · have last := at_.prior_lookup hit
      rw [(entry last).relativeSlot good functional]
      exact filled last
  refine ⟨b, ds, prior, table, rows, specs, structureRoot, interfaceRoot, block, inspected,
    ⟨reading, fun _ row => entry (public_ row), fun _ row => table_named.lookup (public_ row),
      fun hit => entry (at_.prior_lookup hit), fun _ row => inside row, agrees,
      fun r row => ?_⟩, ?_⟩
  · obtain ⟨_, _, made⟩ := (reading.opened r row).info
    exact made.reading good agrees
  · rw [table_named.lookup found] at named
    obtain ⟨r, row, rfl⟩ := reading.row_of_name inspected named
    exact ⟨r, row, by rw [Option.some.inj ((public_ row).symm.trans found)]⟩

/-- `block_scope` for an admitted history. -/
theorem admitted_block_scope {ids : Assignment} {records : List ConLeche.ConstantInfo}
    {params : Nat} (good : ¬Bad log) (functional : Functional log)
    (ok : K.History.Admitted ids log kept Γ) (shared : SharedNames log claim ids.slot kept names)
    (mem : ConLeche.Declaration.indDecl records params ∈ claim.context)
    (context : ContextAddress log claim z)
    (named : addressName log z ∈
      (ConLeche.Declaration.indDecl records params).constants.map (·.name)) :
    ∃ b ds prior table rows specs structureRoot interfaceRoot block,
      Encoder.inspectBlock records params = some b ∧
      ScopedBlock log claim ids.slot (scopeNames log ids.slot kept names) ds prior b table rows
        specs structureRoot interfaceRoot block ∧
      ∃ r ∈ rows, digestAt ds r.address.digest = z :=
  block_scope good functional ids.distinct ok.reaches shared mem context named

end VLean.EndToEnd

#print axioms VLean.EndToEnd.scopeNames_context
#print axioms VLean.EndToEnd.scopeNames_address
#print axioms VLean.EndToEnd.scopeNames_term
#print axioms VLean.EndToEnd.ScopedBlock.under
#print axioms VLean.EndToEnd.block_scope
#print axioms VLean.EndToEnd.admitted_block_scope
