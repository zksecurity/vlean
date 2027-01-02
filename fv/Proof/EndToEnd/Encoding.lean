import Proof.EndToEnd.EncodingSchedule
import Proof.EndToEnd.Verification

/-! A core for the structured encoder carries the full forward execution
of its claim, including the final address and interface preimages. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Encoder

open J0.Encoding (logOf unpack)

structure ClaimExecution (log : J0.Log) (claim : Claim) (a i : Ref)
    (schedule : Schedule) (digests : Array Digest) (address info : Digest) : Prop where
  program : claimProgram claim = some ((a, i), schedule)
  wellFormed : schedule.WellFormed
  size : digests.size = schedule.size
  logged : ∀ (pos : Ref) (step : Preimage), schedule.reversed.reverse[pos]? = some step →
    EntryLogged log digests pos step
  addressAt : digests[a]? = some address
  infoAt : digests[i]? = some info

/-- Recover the execution of the specific schedule selected by the resolver.
The final array entries are the digests actually returned by the encoder. -/
theorem encode_logged_of_mem_support {p : Equiv.Perm Block} {claim : Claim}
    {start finish seen : Finset Block} {address info : Digest}
    (h : (some (address, info), finish) ∈ support
      ((simulateQ (forward p) (encode claim)).run start))
    (le : finish ⊆ seen) :
    ∃ (a i : Ref) (schedule : Schedule) (digests : Array Digest),
      ClaimExecution (logOf p seen) claim a i schedule digests address info := by
  unfold encode at h
  split at h
  · rename_i a i schedule program
    obtain ⟨digests, mid, run, returned⟩ := mem_support_forward_bind_iff.mp h
    obtain ⟨values, rfl⟩ := mem_support_forward_pure_iff.mp returned
    have rows : ∃ addr, digests[a]? = some addr ∧
        ∃ inf, digests[i]? = some inf ∧ some (addr, inf) = some (address, info) := by
      exact Option.bind_eq_some_iff.mp values.symm |>.imp fun _ h =>
        ⟨h.1, Option.bind_eq_some_iff.mp h.2⟩
    obtain ⟨addr, addressAt, inf, infoAt, eq⟩ := rows
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj eq)
    have wf := claimProgram_wellFormed program
    obtain ⟨size, logged⟩ := execute_logged run le wf
    exact ⟨a, i, schedule, digests, program, wf, size, logged, addressAt, infoAt⟩
  · cases (mem_support_forward_pure_iff.mp h).1

/-- A reference in any entry of the successful build has its own entry
and logged digest at the referenced index. -/
theorem ClaimExecution.reference_logged {log : J0.Log} {claim : Claim} {a i : Ref}
    {schedule : Schedule} {digests : Array Digest} {address info : Digest}
    (run : ClaimExecution log claim a i schedule digests address info)
    {pos ref : Ref} {step : Preimage}
    (hit : schedule.reversed.reverse[pos]? = some step)
    (used : Payload.ref ref ∈ step.payload) :
    ref < pos ∧ ∃ dependency, schedule.reversed.reverse[ref]? = some dependency ∧
      EntryLogged log digests ref dependency := by
  have earlier := run.wellFormed.2 pos step hit ref used
  have posBound := (List.getElem?_eq_some_iff.mp hit).1
  have refBound := earlier.trans posBound
  have depHit : schedule.reversed.reverse[ref]? = some schedule.reversed.reverse[ref] :=
    List.getElem?_eq_some_iff.mpr ⟨refBound, rfl⟩
  exact ⟨earlier, _, depHit, run.logged ref _ depHit⟩

/-- Recover the two theorem preimages with their shared type digest. Both
payload digests are outputs of the indicated earlier schedule entries. -/
theorem ClaimExecution.theorem_preimages {log : J0.Log} {claim : Claim} {a i : Ref}
    {schedule : Schedule} {digests : Array Digest} {address info : Digest}
    (run : ClaimExecution log claim a i schedule digests address info) :
    ∃ (n t : Ref) (nameStep typeStep : Preimage) (nameDigest typeDigest : Digest),
      n < a ∧ t < a ∧
      schedule.reversed.reverse[n]? = some nameStep ∧
      schedule.reversed.reverse[t]? = some typeStep ∧
      EntryLogged log digests n nameStep ∧ EntryLogged log digests t typeStep ∧
      digests[n]? = some nameDigest ∧ digests[t]? = some typeDigest ∧
      J0.Absorb log J0.zero
        [unpack (theoremAddressHeader claim.target.levelParams.length),
          unpack nameDigest, unpack typeDigest] (unpack address) ∧
      J0.Absorb log J0.zero
        [unpack (theoremHeader 66 claim.target.levelParams.length), unpack typeDigest] (unpack info) := by
  obtain ⟨n, t, nameStep, typeStep, hn, ht, _, _, nameHit, typeHit, addressHit, infoHit⟩ :=
    claimProgram_theoremEntries run.program
  have nameLogged := run.logged n _ nameHit
  have typeLogged := run.logged t _ typeHit
  obtain ⟨_, nameDigest, _, nameAt, _⟩ := run.logged n _ nameHit
  obtain ⟨_, typeDigest, _, typeAt, _⟩ := run.logged t _ typeHit
  obtain ⟨addressBlocks, addressOut, addressPayload, addressAt, addressAbsorb⟩ :=
    run.logged a _ addressHit
  obtain ⟨infoBlocks, infoOut, infoPayload, infoAt, infoAbsorb⟩ := run.logged i _ infoHit
  have addressEq := Option.some.inj (addressAt.symm.trans run.addressAt)
  have infoEq := Option.some.inj (infoAt.symm.trans run.infoAt)
  subst addressOut infoOut
  simp [List.mapM_cons, Payload.resolve, nameAt, typeAt] at addressPayload infoPayload
  subst addressBlocks infoBlocks
  exact ⟨n, t, nameStep, typeStep, nameDigest, typeDigest, hn, ht, nameHit, typeHit,
    nameLogged, typeLogged, nameAt, typeAt, addressAbsorb, infoAbsorb⟩

end VLean.EndToEnd.Encoder

namespace VLean.EndToEnd

open J0.Encoding (logOf unpack)

/-- Recover the encoder execution using the very address and interface in
CORE, together with the submitted bound set and its AXSET digest. -/
theorem EncodedCore.claim_execution {sys : System} {p : Equiv.Perm Block}
    {seen : Finset Block} {claim : Claim} {core : J0.Digest}
    (encoded : EncodedCore sys p seen claim core) (usesEncoder : sys.encode = Encoder.encode) :
    ∃ (a i : Encoder.Ref) (schedule : Encoder.Schedule) (digests : Array Digest)
      (address info ax : Digest) (allowed bound : List Digest),
      Encoder.ClaimExecution (logOf p seen) claim a i schedule digests address info ∧
      bound.length ≤ 3 ∧ (∀ b ∈ bound, b ∈ allowed) ∧
      bound.Pairwise (fun a b => a.toList < b.toList) ∧
      J0.Absorb (logOf p seen) J0.zero
        ((80 :: Swirl.ofNat bound.length :: List.replicate 6 0) :: bound.map unpack) (unpack ax) ∧
      J0.Hash (logOf p seen) 81 [unpack address, unpack info, unpack ax] core ∧
      ∃ (mid finish : Finset Block),
        (allowed, finish) ∈ support
          ((simulateQ (forward p) (claim.allowed.mapM sys.axiomAddress)).run mid) ∧
        finish ⊆ seen := by
  obtain ⟨start, mid, finish, address, info, allowed, bound, ax, enc, perms, le,
    length, mem, order, axset, hash⟩ := encoded
  rw [usesEncoder] at enc
  obtain ⟨a, i, schedule, digests, execution⟩ :=
    Encoder.encode_logged_of_mem_support enc ((simulateQ_forward_subset perms).trans le)
  exact ⟨a, i, schedule, digests, address, info, ax, allowed, bound,
    execution, length, mem, order, axset, hash, mid, finish, perms, le⟩

end VLean.EndToEnd
