import Proof.EndToEnd.Readback.Match.Info
import Proof.EndToEnd.Readback.Match.Relative
import Proof.EndToEnd.Readback.Match.Recursor.Inspect
import Proof.EndToEnd.Readback.Match.Recursor.Source
import Proof.EndToEnd.Readback.History
import Proof.EndToEnd.ModelTransfer.Constant

/-! Match a recursor of an admitted history with a consumer recursor.

The consumer interface at the address of the recursor holds the name, the type,
the numbers and the rules of the record. The retained facts state the same data for
the declaration of the history. Both read one interface, so they agree.

The interface holds only the difference of the major position and the prefix, and
no firing mode. The parser of the consumer block gives these, so the theorems take
its successful run on the block of the member.

- `RecursorSource.constantMatch`: the match for any recursor of the history.
- `family_constantMatch`, `nested_constantMatch`: the match for a recursor of an
  ordinary family and of a nested block. The nested case covers the auxiliary
  recursors. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Match
open Core Core.Admission Core.Families TermAdmission TermAdmission.PublicRename CoreSoundness
open Core.Families.Nested (PublicBlock RecursorRecord)
open K.Expressions (readDigest blocks_of_absorb)
open K.Judgment (references)
open K.History (Assignment Batch Admitted Retains Layout)
open K.History.Reuse (Stored UnderRoot)
open K.History.Batch (PackageChecks)
open K.Slot.FamilyIds (Exposes)
open Encoder (Addresses BlockShape InfoReading InfoOpening RuleOpening addressName inspectBlock)
open Support (Declares)
open private filled_type fillNames from Proof.EndToEnd.Readback.History

/-- The names that the interface of a consumer block is read with. A declared slot
has its consumer name and any other slot has the name of its address. -/
noncomputable def readerNames (log : J0.Log) (slot : J0.Digest → Nat) (kept : List Declaration)
    (names : ConLeche.Name → ConLeche.Name) : Names :=
  fillNames log slot kept (consumerNames kept names)

variable {key : Swirl.OracleCircuit} {params : Array Swirl.F} {log : J0.Log} {ids : Assignment}
  {kept : List Declaration} {Γ : Context} {claim : Claim}
  {names : ConLeche.Name → ConLeche.Name} {r : RecursorRecord} {u np pre : Nat} {k : Bool}

theorem readerNames_declared {slot : J0.Digest → Nat} {i : Nat} (h : Declares kept i) :
    (readerNames log slot kept names).constant i = names ((inputNames kept).constant i) := by
  have h' : ∃ n, (i, n) ∈ historyEntries kept := h
  simp [readerNames, fillNames, h', consumerNames]

/-- Renaming a term of the history gives the term that the consumer reads. -/
theorem renamed_term {slot : J0.Digest → Nat} {lps : List ConLeche.Name} (len : lps.length = u)
    {e : VLean.Expr} (refs : References (Declares kept) e) :
    renameExpr names (renameParams (universeNames u) lps)
        (term (declarationNames (inputNames kept) (universeNames u)) id e) =
      term (declarationNames (readerNames log slot kept names) lps) id e :=
  (renameTranslatedTerm (fun _ _ => rfl)
    (renameLevelParamAt (inputNames kept) (consumerNames kept names) u _ len) id refs).trans
    (filled_type log slot refs).symm

/-- The address of a stored slot has this slot. -/
theorem slot_address {b : Batch key params log} {i n : Nat} {e : VLean.Expr}
    (stored : Stored b ids i n e) : ids.slot (ids.address i) = i := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl, _⟩ := stored
  exact congrArg ids.slot (ids.address_slot _)

/-- What the consumer side states about its recursor `m` of the block `b`. The
parser produced the block, the claim uses the address under the name of `m`, and the
interface at the address holds the record of `m`. -/
structure RecursorReading (log : J0.Log) (claim : Claim) (slot : J0.Digest → Nat)
    (kept : List Declaration) (names : ConLeche.Name → ConLeche.Name) (address : J0.Digest)
    (b : BlockShape) (m : Encoder.Member) : Prop where
  inspected : ∃ records params, inspectBlock records params = some b
  member : m ∈ b.recursors
  kind : ∃ cv major pre k rules, m.record = .recInfo cv major pre k rules
  context : ContextAddress log claim address
  label : addressName log address = m.cv.name
  interface : ∃ (bound info : J0.Digest) (ds : Array Digest) (scope : Addresses),
    UnderRoot log bound address ∧ Exposes log address info ∧
      InfoReading log ds b scope (relativeSlot log slot bound) (readerNames log slot kept names)
        m info

theorem RecursorSource.constantMatch (source : RecursorSource key params log ids kept r u np pre k)
    (layout : Layout key) (setup : K.History.Setup params log) (checks : PackageChecks key)
    (shared : SharedNames log claim ids.slot kept names) {b : BlockShape} {m : Encoder.Member}
    (consumer : RecursorReading log claim ids.slot kept names (ids.address r.constant.index) b m) :
    ConstantMatch names (sourceRecursor (inputNames kept) r u pre k) m.record := by
  obtain ⟨⟨_, _, inspected⟩, member, ⟨cv, major, prefix_, isK, rules, kind⟩, context, label,
    bound, info, ds, scope, under, exposed, reading⟩ := consumer
  have shape := Encoder.inspectBlock_recursor inspected member kind
  have same : m.cv = cv := by rw [Encoder.Member.cv, kind]; rfl
  rw [same] at label
  simp only [InfoReading, kind, same] at reading
  obtain ⟨digests, ⟨nodup, small, sizes, name, ty, opened, _, type⟩, each, _⟩ := reading
  obtain ⟨b₁, stored⟩ := source.stored
  obtain ⟨b₂, table⟩ := source.table
  -- the universe count
  have arity : cv.levelParams.length = u := by
    obtain ⟨_, ⟨_, _, exposed', signed⟩, rfl⟩ := source.count
    obtain rfl := exposed.eq setup.good exposed'
    rw [← small]
    exact congrArg Fin.val (signed.eq setup.good ⟨_, _, _, opened⟩).1.symm
  -- the numbers of the header
  obtain ⟨prefixEq, indices, flag⟩ : pre = prefix_ ∧ major - prefix_ = r.numIndices ∧ isK = k := by
    obtain ⟨_, exposed', _, _, _, _, _, header, h1, h2, h3, h4⟩ := source.fields
    obtain rfl := exposed.eq setup.good exposed'
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ :=
      K.Family.RecData.RecHeader.unique setup.good header ⟨_, _, _, _, _, opened⟩
    rw [sizes _ (by simp)] at h1 h2 h3 h4
    rw [sizes _ (by simp), sizes _ (by simp)] at h2
    refine ⟨?_, h3, ?_⟩
    · rw [shape.prefix_]; omega
    · revert h4; cases isK <;> cases k <;> simp
  have typeEq := stored_type b₁ layout setup checks stored under exposed opened
  rw [typeEq] at type
  -- the rules
  have length : rules.length = r.rules.length := by
    obtain ⟨_, exposed', _, _, _, _, opened', size⟩ := table.size
    obtain rfl := exposed.eq setup.good exposed'
    have eq := (blocks_of_absorb setup.good opened').symm.trans (blocks_of_absorb setup.good opened)
    simp only [List.cons.injEq] at eq
    rw [each.length_eq, ← size, eq.2.2.2]
  have rulesEq : r.rules.map (renameRecRule names (renameParams (universeNames u) cv.levelParams) ∘
      sourceRule (inputNames kept) u) = rules := by
    apply List.ext_getElem (by rw [List.length_map, length])
    intro j _ inside
    have hit : digests[j]? = some (digests[j]'(each.length_eq ▸ inside)) :=
      List.getElem?_eq_getElem _
    obtain ⟨ctor, rhs, _, _, fits, opens, ctorName, body⟩ :=
      (List.forall₂_iff_get.mp each).2 j inside (each.length_eq ▸ inside)
    obtain ⟨item, n, ref, value, at_, opens', number, target, reads⟩ :=
      table_rule b₂ layout setup checks table under exposed opened hit
    obtain ⟨rfl, rfl, rfl⟩ := K.RecItem.Opens.unique setup.good opens' opens
    have mem := List.mem_of_getElem? at_
    rw [target, readerNames_declared (source.ctors item mem)] at ctorName
    rw [reads] at body
    rw [List.getElem_map, (List.getElem?_eq_some_iff.mp at_).2]
    have plain := shape.plain _ (List.getElem_mem inside)
    have fields : item.numFields = rules[j].nfields := number.symm.trans fits
    have value := (renamed_term (log := log) (slot := ids.slot) (names := names) arity
      (source.refs.rhs item mem)).trans body
    calc
      _ = (⟨rules[j].ctor, rules[j].nfields, rules[j].fire, rules[j].rhs⟩ : ConLeche.RecRule) := by
        rw [plain, ← fields]
        exact congrArg₂ (fun c e => (⟨c, item.numFields, .plain, e⟩ : ConLeche.RecRule))
          ctorName value
      _ = rules[j] := rfl
  have nameEq : names r.constant.name = cv.name := by
    refine (shared ?_ context).trans label
    rw [slot_address stored]
    exact source.declared
  have majorEq : pre + r.numIndices = major := by
    have := shape.major
    omega
  rw [kind]
  refine ⟨⟨termLevelsDefined _ _ _ (source.typeLevels.trans_eq (universeNames_length _).symm), ?_⟩,
    universeNames_nodup _, nodup, (universeNames_length _).trans arity.symm, ?_⟩
  · intro rule mem
    obtain ⟨item, inside, rfl⟩ := List.mem_map.mp mem
    exact termLevelsDefined _ _ _
      ((source.rhsLevels item inside).trans_eq (universeNames_length _).symm)
  · have typeRead := (renamed_term (names := names) (log := log) (slot := ids.slot) arity
      source.refs.type).trans type
    have value : renameConstantVal names (renameParams (universeNames u) cv.levelParams)
        (inputValue (inputNames kept) r.constant.name u r.constant.type) = cv := by
      change (⟨names r.constant.name, (universeNames u).map (renameParams (universeNames u)
        cv.levelParams), renameExpr names (renameParams (universeNames u) cv.levelParams)
          (term (declarationNames (inputNames kept) (universeNames u)) id r.constant.type)⟩ :
          ConLeche.ConstantVal) = cv
      rw [nameEq, typeRead,
        renameParams_map (universeNames_nodup _) ((universeNames_length _).trans arity.symm)]
    change ConLeche.ConstantInfo.recInfo (renameConstantVal names
        (renameParams (universeNames u) cv.levelParams)
        (inputValue (inputNames kept) r.constant.name u r.constant.type))
        (pre + r.numIndices) pre k ((r.rules.map (sourceRule (inputNames kept) u)).map
          (renameRecRule names (renameParams (universeNames u) cv.levelParams))) =
      .recInfo cv major prefix_ isK rules
    rw [value, List.map_map, rulesEq, majorEq, prefixEq, flag]

/-- The match for a recursor of an ordinary family. -/
theorem family_constantMatch (layout : Layout key) (setup : K.History.Setup params log)
    (checks : PackageChecks key) (retain : Retains key params ids log)
    (ok : Admitted ids log kept Γ) (shared : SharedNames log claim ids.slot kept names)
    {B : Families.Block} (mem : Declaration.family B ∈ kept)
    {r : RecursorRecord} (recursor : r ∈ (PublicBlock.mk B []).recursors)
    {b : BlockShape} {m : Encoder.Member}
    (consumer : RecursorReading log claim ids.slot kept names (ids.address r.constant.index) b m) :
    ∃ src ∈ ConLeche.constantsOf (translate kept), ConstantMatch names src m.record := by
  obtain ⟨_, hm, rfl⟩ := ordinary_recursors recursor
  have source := family_source ok retain mem hm
  exact ⟨_, source.record, source.constantMatch layout setup checks shared consumer⟩

/-- The match for a recursor of a nested block, auxiliary recursors included. -/
theorem nested_constantMatch (layout : Layout key) (setup : K.History.Setup params log)
    (checks : PackageChecks key) (retain : Retains key params ids log)
    (ok : Admitted ids log kept Γ) (shared : SharedNames log claim ids.slot kept names)
    {p : PublicBlock} (mem : Declaration.nested p ∈ kept)
    {r : RecursorRecord} (recursor : r ∈ p.recursors)
    {b : BlockShape} {m : Encoder.Member}
    (consumer : RecursorReading log claim ids.slot kept names (ids.address r.constant.index) b m) :
    ∃ src ∈ ConLeche.constantsOf (translate kept), ConstantMatch names src m.record := by
  have source := nested_source ok retain mem recursor
  exact ⟨_, source.record, source.constantMatch layout setup checks shared consumer⟩

end VLean.EndToEnd.Match

#print axioms VLean.EndToEnd.Match.RecursorSource.constantMatch
#print axioms VLean.EndToEnd.Match.family_constantMatch
#print axioms VLean.EndToEnd.Match.nested_constantMatch
