import Proof.EndToEnd.Readback.Name

/-! A declaration gets its name from its address preimage. A block member
selects the matching interface item by role and indices. A quotient
constant uses the slot of the pinned quotient package. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Encoder
open Swirl
open J0.Encoding (unpack)
open K.Expressions (blocks blocks_of_absorb)
open private build_bind_iff preserves_nameHash preserves_termHash preserves_exprHash
  preserves_foldlM preserves_encodeDeclaration preserves_mapM empty_wellFormed
  from Proof.EndToEnd.EncodingSchedule

variable {log : J0.Log} {s f : Schedule} {ds : Array Digest} {a i : Ref}
    {addresses : Addresses} {cv : ConLeche.ConstantVal}

theorem Logged.restrict (h : Logged log ds f) (wf : s.WellFormed) (ext : f.Extends s) :
    Logged log ds s := by
  obtain ⟨suffix, order⟩ := ext
  refine ⟨wf.1, fun j e atPos => h.entries j e ?_⟩
  rw [← order, List.getElem?_append_left (List.getElem?_eq_some_iff.mp atPos).1]
  exact atPos

noncomputable def memberName (log : J0.Log) (fields block : J0.Digest) : ConLeche.Name :=
  let root := (blocks log block)[2]?.getD []
  let matchesItem := fun x => ((blocks log x).headD []).tail == fields
  let item := ((blocks log root).tail.find? matchesItem).getD []
  let info := (blocks log item)[1]?.getD []
  nameAt log ((blocks log info)[1]?.getD [])

/-- The fields of a declaration come after the tag, the scope and the version. An
interface item has them right after its tag, with four zeros at the end. -/
noncomputable def addressName (log : J0.Log) (address : J0.Digest) : ConLeche.Name :=
  let opened := blocks log address
  let header := opened.headD []
  let arg := opened[1]?.getD []
  match (header.headD 0).val with
  | 54 => memberName log (header.drop 5 ++ List.replicate 4 0) arg
  | 56 => (ConLeche.BasisKind.quotK.decls.getD (header[5]?.getD 0).val
      (.axiomInfo default)).toConstantVal.name
  | _ => nameAt log arg

private theorem named_address {name : ConLeche.Name} {tag n t : Nat} {tail : List Ref}
    (good : ¬J0.Bad log) (point : tag ∈ [48, 49, 50, 51])
    (opened : J0.Absorb log J0.zero
      (K.Point.addressHeader (ofNat tag) (ofNat n) :: (t :: tail).map (digestAt ds))
      (digestAt ds a))
    (named : ReadsName log (digestAt ds t) name) :
    addressName log (digestAt ds a) = name := by
  rw [addressName, blocks_of_absorb good opened]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at point
  rcases point with rfl | rfl | rfl | rfl <;> exact named.eq

theorem theorem_name (good : ¬J0.Bad log) (wf : s.WellFormed)
    (built : (theoremHashes addresses cv).run s = some ((a, i), f))
    (h : Logged log ds f) :
    Logged log ds s ∧ addressName log (digestAt ds a) = cv.name := by
  obtain ⟨_, _, nameRun, afterName⟩ := build_bind_iff.mp built
  obtain ⟨_, _, typeRun, afterType⟩ := build_bind_iff.mp afterName
  obtain ⟨addr, _, addrRun, afterAddr⟩ := build_bind_iff.mp afterType
  obtain ⟨info, last, infoRun, finish⟩ := build_bind_iff.mp afterAddr
  have eq : ((addr, info), last) = ((a, i), f) := Option.some.inj finish
  obtain ⟨same, rfl⟩ := Prod.mk.inj eq
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
  obtain ⟨prior, _⟩ := h.object infoRun
  obtain ⟨earlier, _, opened⟩ := logged_address addrRun prior
  have named := (preserves_nameHash _ wf nameRun).1
  have ext := (preserves_termHash _ _ named typeRun).2
  obtain ⟨before, read⟩ := read_name good nameRun (earlier.restrict named ext)
  exact ⟨before, named_address good (by decide : 50 ∈ [48, 49, 50, 51]) opened read⟩

theorem ClaimExecution.target_name {claim : Claim} {address info : Digest}
    (run : ClaimExecution log claim a i f ds address info) (good : ¬J0.Bad log) :
    addressName log (unpack address) = claim.target.name := by
  obtain ⟨order, _, _, _, built, target⟩ := claimProgram_resolvedBuild run.program
  have wf := (preserves_foldlM order preserves_encodeDeclaration [] empty_wellFormed built).1
  have named := (theorem_name good wf target ⟨run.wellFormed.1, run.logged⟩).2
  simpa only [digestAt, run.addressAt, Option.getD_some] using named

end VLean.EndToEnd.Encoder

namespace VLean.EndToEnd
open Swirl
open J0.Encoding (logOf)
open Encoder (nameAt addressName)

/-- The name read at the checked theorem row agrees with the submitted
name, including all its numeric and text components. -/
theorem StatementOpening.theorem_name {key : OracleCircuit} {p : Equiv.Perm Block}
    {seen : Finset Block} {c : Claim} {route : K.ExportCore.Route} {air : Air}
    {params : Array F} {r : Frame} {out events : List Event} {bus : Nat}
    {index : F} {core : J0.Digest}
    (statement : StatementOpening p seen c (route.entry params r))
    (point : K.Point.checkInventory key = true) (member : air ∈ key.circuit.airs)
    (provider : K.ExportCore.ProviderRow route air params r out events bus index core)
    (selected : route.air = 203) (logged : K.UnitCompressLogged (logOf p seen) events)
    (good : ¬J0.Bad (logOf p seen)) :
    addressName (logOf p seen) (route.entry params r).address = c.target.name ∧
    nameAt (logOf p seen) (K.Point.digest r 38) = c.target.name := by
  obtain ⟨_, _, _, _, _, _, _, _, run, addr, _⟩ := statement
  have name : addressName (logOf p seen) (route.entry params r).address = c.target.name := by
    rw [addr, run.target_name good]
  refine ⟨name, ?_⟩
  have opened := (provider.theorem_preimages point member selected logged).1
  rw [addressName, K.Expressions.blocks_of_absorb good opened] at name
  exact name

end VLean.EndToEnd
