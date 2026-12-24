import Proof.EndToEnd.Readback.Term

/-! The type in the submitted claim and the type read at the theorem
row agree by the two executions of the INFO hash in the shared log. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Encoder
open CoreSoundness
open K.Expressions (readDigest)
open K.Judgment (references)
open J0.Encoding (unpack)
open private build_bind_iff from Proof.EndToEnd.EncodingSchedule
open private resolveClaim encodeDeclaration from Proof.EndToEnd.Encoder

/-- Name correspondence is required only on the address table built
from the actual resolved context of this claim. -/
def ContextNames (log : J0.Log) (c : Claim) (slot : J0.Digest → Nat) (names : Names) : Prop :=
  ∀ {a i schedule ds address info order table before},
    ClaimExecution log c a i schedule ds address info →
    resolveClaim c = some order →
    (order.foldlM encodeDeclaration []).run {} = some (table, before) →
    AddressNames ds table slot names

variable {log : J0.Log} {ds : Array Digest} {s f : Schedule}
    {addresses : Addresses} {slot : J0.Digest → Nat} {names : Names}
    {a i : Ref} {c : Claim} {address info : Digest}

theorem theorem_type {cv : ConLeche.ConstantVal}
    (good : ¬J0.Bad log) (named : AddressNames ds addresses slot names)
    (built : (theoremHashes addresses cv).run s = some ((a, i), f))
    (h : Logged log ds f) :
    ∃ header t, J0.Absorb log J0.zero [header, t] (digestAt ds i) ∧
      term (declarationNames names cv.levelParams) id
        (readDigest log (references log slot) t) = cv.type := by
  obtain ⟨_, _, _, afterName⟩ := build_bind_iff.mp built
  obtain ⟨t, _, typeRun, afterType⟩ := build_bind_iff.mp afterName
  obtain ⟨addr, _, addrRun, afterAddr⟩ := build_bind_iff.mp afterType
  obtain ⟨info, last, infoRun, finish⟩ := build_bind_iff.mp afterAddr
  have eq : ((addr, info), last) = ((a, i), f) := Option.some.inj finish
  obtain ⟨same, rfl⟩ := Prod.mk.inj eq
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
  obtain ⟨prior, _, hash⟩ := logged_scalar infoRun h
  obtain ⟨earlier, _⟩ := prior.object addrRun
  obtain ⟨_, _, _, exprRun⟩ := build_bind_iff.mp typeRun
  obtain ⟨_, x, read, val⟩ := read_expr good named exprRun earlier
  exact ⟨_, digestAt ds t, hash, by rw [read.eq, val]⟩

theorem ClaimExecution.type_of_info {header t : J0.Digest}
    (run : ClaimExecution log c a i f ds address info) (good : ¬J0.Bad log)
    (named : ContextNames log c slot names)
    (row : J0.Absorb log J0.zero [header, t] (unpack info)) :
    term (declarationNames names c.target.levelParams) id
      (readDigest log (references log slot) t) = c.target.type := by
  obtain ⟨_, _, _, resolved, built, target⟩ := claimProgram_resolvedBuild run.program
  obtain ⟨hdr, ty, opened, translated⟩ :=
    theorem_type good (named run resolved built) target ⟨run.wellFormed.1, run.logged⟩
  rw [digestAt, run.infoAt, Option.getD_some] at opened
  have eq := J0.Chain.unique good (row.chain .start) (opened.chain .start)
  have et : t = ty := (List.cons.inj eq).1
  exact et.symm ▸ translated

end VLean.EndToEnd.Encoder
