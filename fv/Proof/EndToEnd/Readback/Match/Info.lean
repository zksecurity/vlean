import Proof.EndToEnd.Readback.Match.Info.Rules

/-! The interface of a block member, read from its digest.

`InfoRun` says that the encoder made the digest. Here it is opened to the
name, the type and the numbers of the member, and for a recursor to its rules.
The terms are translated with the names that `scope` gives to the addresses in
the block, so a member of the same block appears by its relative address. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Encoder
open Swirl CoreSoundness
open K.Expressions (readDigest)
open K.Judgment (references)
open private BlockShape.numIndices recRuleHash from Proof.EndToEnd.Encoder.Declaration
open private build_bind_iff preserves_nameHash preserves_termHash from
  Proof.EndToEnd.EncodingSchedule

/-- An interface whose first object holds `tag`, the universe arity and
`fields`. The name and the type come next, and then `rules`. -/
structure InfoOpening (log : J0.Log) (slot : J0.Digest → Nat) (names : Names)
    (cv : ConLeche.ConstantVal) (tag : Nat) (fields : List Nat) (rules : List J0.Digest)
    (info : J0.Digest) : Prop where
  nodup : cv.levelParams.Nodup
  arity : (ofNat cv.levelParams.length).val = cv.levelParams.length
  small : ∀ n ∈ fields, (ofNat n).val = n
  opened : ∃ name ty, J0.Absorb log J0.zero
      ((ofNat tag :: ofNat cv.levelParams.length :: fields.map ofNat) :: name :: ty :: rules) info ∧
    ReadsName log name cv.name ∧
    term (declarationNames names cv.levelParams) id (readDigest log (references log slot) ty) =
      cv.type

/-- The interface of each kind of member. No other record has one. -/
def InfoReading (log : J0.Log) (ds : Array Digest) (b : BlockShape) (scope : Addresses)
    (slot : J0.Digest → Nat) (names : Names) (m : Member) (info : J0.Digest) : Prop :=
  match m.record with
  | .indInfo .. => ∃ indices ctors,
      BlockShape.numIndices b m.i = some indices ∧ b.constructors[m.i]? = some ctors ∧
      InfoOpening log slot names m.cv 68 [b.params, indices, ctors.length, b.isRec.toNat, 0, 0]
        [] info
  | .ctorInfo _ params fields _ =>
      InfoOpening log slot names m.cv 69 [params, fields, 0, 0, 0, 0] [] info
  | .recInfo _ major pre k rules => ∃ digests,
      InfoOpening log slot names m.cv 70
        [b.params, major - pre, b.recursors.length, b.minors, k.toNat, rules.length] digests info ∧
      List.Forall₂ (RuleOpening log ds scope slot names m.cv.levelParams) rules digests ∧
      (m.i < b.formers.length → ∀ rule ∈ rules, RuleFields scope rule)
  | _ => False

variable {log : J0.Log} {ds : Array Digest} {b : BlockShape} {scope : Addresses}
    {slot : J0.Digest → Nat} {names : Names} {m : Member} {info : Ref} {start finish : Schedule}

/-- The name and the type of the member, from the runs that hash them. -/
private theorem header_reads {cv : ConLeche.ConstantVal} {s t f : Schedule} {n ty : Ref}
    (good : ¬J0.Bad log) (named : AddressNames ds scope slot names) (wf : s.WellFormed)
    (nameRun : (nameHash cv.name).run s = some (n, t))
    (typeRun : (termHash ⟨scope, []⟩ cv).run t = some (ty, f)) (h : Logged log ds f) :
    cv.levelParams.Nodup ∧ ReadsName log (digestAt ds n) cv.name ∧
      term (declarationNames names cv.levelParams) id
        (readDigest log (references log slot) (digestAt ds ty)) = cv.type := by
  have well := (preserves_nameHash _ wf nameRun).1
  have mid := h.restrict well (preserves_termHash _ _ well typeRun).2
  obtain ⟨_, _, req, body⟩ := build_bind_iff.mp typeRun
  obtain ⟨_, _, read, value⟩ := read_expr good named body h
  exact ⟨of_decide_eq_true (built_require req).1, (read_name good nameRun mid).2,
    by rw [read.eq, value]⟩

/-- The interface digest of a member opens to the data of its record. -/
theorem InfoRun.reading (run : InfoRun log ds b scope m info start finish) (good : ¬J0.Bad log)
    (named : AddressNames ds scope slot names) :
    InfoReading log ds b scope slot names m (digestAt ds info) := by
  obtain ⟨built, wf, _, after⟩ := run
  unfold memberInfo at built
  obtain ⟨n, s, nameRun, afterName⟩ := build_bind_iff.mp built
  obtain ⟨ty, t, typeRun, rest⟩ := build_bind_iff.mp afterName
  have wfs := (preserves_nameHash _ wf nameRun).1
  have wft := (preserves_termHash _ _ wfs typeRun).1
  have reads := fun h => header_reads good named wf nameRun typeRun h
  unfold InfoReading
  cases kind : m.record <;> simp only [kind] at rest ⊢
  case indInfo =>
    obtain ⟨indices, _, count, afterCount⟩ := build_bind_iff.mp rest
    obtain ⟨counted, rfl⟩ := built_option count
    obtain ⟨ctors, _, group, emitted⟩ := build_bind_iff.mp afterCount
    obtain ⟨grouped, rfl⟩ := built_option group
    obtain ⟨before, opened⟩ := after.object emitted
    have small := object_small emitted
    obtain ⟨nodup, name, type⟩ := reads before
    refine ⟨indices, ctors, counted, grouped, nodup, small _ (by simp), ?_, _, _, opened, name, type⟩
    intro k mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | exact small _ (by simp)
  case ctorInfo =>
    obtain ⟨before, opened⟩ := after.object rest
    have small := object_small rest
    obtain ⟨nodup, name, type⟩ := reads before
    refine ⟨nodup, small _ (by simp), ?_, _, _, opened, name, type⟩
    intro k mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | exact small _ (by simp)
  case recInfo cv major pre k rules =>
    obtain ⟨fields, hashes⟩ :
        (m.i < b.formers.length → ∀ rule ∈ rules, RuleFields scope rule) ∧
        (rules.mapM (recRuleHash ⟨scope, []⟩ m.cv.levelParams) >>= fun rhs =>
          object 70 [m.cv.levelParams.length, b.params, major - pre, b.recursors.length, b.minors,
            k.toNat, rules.length] ([n, ty] ++ rhs)).run t = some (info, finish) := by
      split at rest
      · obtain ⟨_, _, loop, tail⟩ := build_bind_iff.mp rest
        obtain ⟨rfl, all⟩ := rules_fields loop
        exact ⟨fun _ => all, tail⟩
      · exact ⟨fun lt => absurd lt ‹_›, rest⟩
    obtain ⟨refs, _, each, emitted⟩ := build_bind_iff.mp hashes
    obtain ⟨last, opened⟩ := after.object emitted
    have small := object_small emitted
    obtain ⟨before, all⟩ := rules_opening good named wft each last
    obtain ⟨nodup, name, type⟩ := reads before
    refine ⟨_, ⟨nodup, small _ (by simp), fun k mem => small _ (List.mem_cons_of_mem _ mem),
      _, _, opened, name, type⟩, all, fields⟩
  all_goals cases rest

/-- The interface of a former. -/
theorem InfoRun.former {cv : ConLeche.ConstantVal} {caps : ConLeche.IndCaps}
    (run : InfoRun log ds b scope m info start finish) (good : ¬J0.Bad log)
    (named : AddressNames ds scope slot names) (kind : m.record = .indInfo cv caps) :
    ∃ indices ctors,
      BlockShape.numIndices b m.i = some indices ∧ b.constructors[m.i]? = some ctors ∧
      InfoOpening log slot names cv 68 [b.params, indices, ctors.length, b.isRec.toNat, 0, 0]
        [] (digestAt ds info) := by
  have read := run.reading good named
  have same : m.cv = cv := by rw [Member.cv, kind]; rfl
  simp only [InfoReading, kind, same] at read
  exact read

/-- The interface of a constructor. -/
theorem InfoRun.constructor {cv : ConLeche.ConstantVal} {params fields : Nat}
    {parent : ConLeche.Name} (run : InfoRun log ds b scope m info start finish)
    (good : ¬J0.Bad log) (named : AddressNames ds scope slot names)
    (kind : m.record = .ctorInfo cv params fields parent) :
    InfoOpening log slot names cv 69 [params, fields, 0, 0, 0, 0] [] (digestAt ds info) := by
  have read := run.reading good named
  have same : m.cv = cv := by rw [Member.cv, kind]; rfl
  simp only [InfoReading, kind, same] at read
  exact read

/-- The interface of a recursor, with one digest for each rule. -/
theorem InfoRun.recursor {cv : ConLeche.ConstantVal} {major pre : Nat} {k : Bool}
    {rules : List ConLeche.RecRule} (run : InfoRun log ds b scope m info start finish)
    (good : ¬J0.Bad log) (named : AddressNames ds scope slot names)
    (kind : m.record = .recInfo cv major pre k rules) :
    ∃ digests,
      InfoOpening log slot names cv 70
        [b.params, major - pre, b.recursors.length, b.minors, k.toNat, rules.length] digests
        (digestAt ds info) ∧
      List.Forall₂ (RuleOpening log ds scope slot names cv.levelParams) rules digests ∧
      (m.i < b.formers.length → ∀ rule ∈ rules, RuleFields scope rule) := by
  have read := run.reading good named
  have same : m.cv = cv := by rw [Member.cv, kind]; rfl
  simp only [InfoReading, kind, same] at read
  exact read

/-- The part that all kinds of members share. -/
theorem InfoRun.opening (run : InfoRun log ds b scope m info start finish) (good : ¬J0.Bad log)
    (named : AddressNames ds scope slot names) :
    ∃ tag fields digests,
      InfoOpening log slot names m.cv tag fields digests (digestAt ds info) := by
  have read := run.reading good named
  unfold InfoReading at read
  split at read
  · obtain ⟨_, _, _, _, opened⟩ := read
    exact ⟨_, _, _, opened⟩
  · exact ⟨_, _, _, read⟩
  · obtain ⟨_, opened, _⟩ := read
    exact ⟨_, _, _, opened⟩
  · exact read.elim

end VLean.EndToEnd.Encoder

#print axioms VLean.EndToEnd.Encoder.rule_opening
#print axioms VLean.EndToEnd.Encoder.InfoRun.reading
#print axioms VLean.EndToEnd.Encoder.InfoRun.former
#print axioms VLean.EndToEnd.Encoder.InfoRun.constructor
#print axioms VLean.EndToEnd.Encoder.InfoRun.recursor
#print axioms VLean.EndToEnd.Encoder.InfoRun.opening
