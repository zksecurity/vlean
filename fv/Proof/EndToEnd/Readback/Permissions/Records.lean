import Proof.J0.AddressHeader
import Proof.EndToEnd.Readback.Permissions.Records.Block
import Spec.TermAdmission.PublicAxioms

/-! The prerequisites of the standard axioms in a history.

An opened permission commits to the interfaces of its families. If the former
of a family has a type in a history, its block in this history has the
signatures, field counts and recursor positions of the pinned records. The
shape of the block follows from the committed addresses. -/
set_option autoImplicit false
namespace VLean.EndToEnd.Permissions
open Swirl J0 K K.Expressions Core.Admission Core.Families CoreSoundness TermAdmission
open Core.Families.Nested (PublicBlock)
open K.History (Assignment Batch Layout Admitted Retains)
open K.History.Reuse
open K.History.Batch (PackageChecks)
open Encoder (PermissionOpening iffBlock nonemptyBlock)
open ConLeche (Name ConstantInfo)

/-- The canonical block of each family, with the recursor rules. -/
def familyBlock (t : Name) : List ConstantInfo :=
  if t = ConLeche.eqName then ConLeche.eqBasis
  else if t = ConLeche.iffName then iffBlock
  else nonemptyBlock

/-- The kinds, the names and the owner in the three records of a family. -/
private structure Shaped (t c : Name) (pins : ConstantInfo × ConstantInfo × ConstantInfo) : Prop where
  former : ∃ cv caps, pins.1 = .indInfo cv caps ∧ cv.name = t
  ctor : ∃ cv np nf, pins.2.1 = .ctorInfo cv np nf t ∧ cv.name = c
  recursor : ∃ cv major pre k rules, pins.2.2 = .recInfo cv major pre k rules ∧ cv.name = t.str "rec"

private theorem shaped {p : Permission} {t c : Name} (mem : (p, t, c) ∈ families) :
    Shaped t c (familyPins t) := by
  simp only [families, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at mem
  rcases mem with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;>
    exact ⟨⟨_, _, rfl, rfl⟩, ⟨_, _, _, rfl, rfl⟩, ⟨_, _, _, _, _, rfl, rfl⟩⟩

/-- The rules of a recursor do not enter its standard record. -/
private theorem record_rules {records : List ConstantInfo} {cv : ConLeche.ConstantVal} {major pre : Nat}
    {k k' : Bool} {rules rules' : List ConLeche.RecRule}
    (h : HasStandardRecord records (.recInfo cv major pre k rules)) :
    HasStandardRecord records (.recInfo cv major pre k' rules') := by
  obtain ⟨ps, size, distinct, x, mem, same, kind⟩ := h
  refine ⟨ps, size, distinct, x, mem, same, ?_⟩
  cases x <;> exact kind

private theorem record_of {records : List ConstantInfo} {pin x : ConstantInfo} (mem : x ∈ records)
    (same : x.toConstantVal =
      pin.toConstantVal.atLps (universeNames pin.toConstantVal.levelParams.length))
    (kind : match (generalizing := false) x, pin.atLps (universeNames pin.toConstantVal.levelParams.length) with
      | .indInfo _ _, .indInfo _ _ => True
      | .ctorInfo _ np nf owner, .ctorInfo _ np' nf' owner' => np = np' ∧ nf = nf' ∧ owner = owner'
      | .recInfo _ major pre _ _, .recInfo _ major' pre' _ _ => major = major' ∧ pre = pre'
      | _, _ => False) : HasStandardRecord records pin :=
  ⟨_, by simp [universeNames], universeNames_nodup _, x, mem, same, kind⟩

variable {key : OracleCircuit} {params : Array F} {log : Log} {ids : Assignment}
  {ds : List Declaration} {Γ : Context} {p : Permission} {d : EndToEnd.Digest} {t c : Name}

/-- The records of the block of a history at a committed root. -/
private theorem Committed.records {bound type ctor recursor : J0.Digest}
    {pins : ConstantInfo × ConstantInfo × ConstantInfo}
    (family : Committed log bound type ctor recursor t c pins) (shape : Shaped t c pins)
    (layout : Layout key) (setup : K.History.Setup params log) (checks : PackageChecks key)
    (reaches : Admits ds Γ)
    (recorded : Point.Recorded log (Judgment.references log ids.slot) ids.name ds)
    (names : ids.name (ids.slot type) = t ∧ ids.name (ids.slot ctor) = c ∧
      ids.name (ids.slot recursor) = t.str "rec")
    {b : Batch key params log} {q : PublicBlock} {e : Declaration} (here : Presents q e) (inside : e ∈ ds)
    (placed : Placed b ids q) {x : Constant} (mem : x ∈ q.constants) (at_ : x.index = ids.slot type) :
    HasStandardRecord (ConLeche.constantsOf (translate ds)) pins.1 ∧
      HasStandardRecord (ConLeche.constantsOf (translate ds)) pins.2.1 ∧
      HasStandardRecord (ConLeche.constantsOf (translate ds)) pins.2.2 := by
  obtain ⟨first, second, third⟩ := pins
  obtain ⟨⟨cv, caps, rfl, name⟩, ⟨cv', np, nf, rfl, name'⟩, ⟨cv'', major, pre, isK, rules, rfl, name''⟩⟩ := shape
  dsimp only at family ⊢
  obtain ⟨m, k, s⟩ := family.single ⟨_, _, rfl⟩ setup.good setup.functional placed mem at_
  have label {y : Constant} {a : J0.Digest} {n : Name} (hy : y ∈ q.constants)
      (index : y.index = ids.slot a) (eq : ids.name (ids.slot a) = n) :
      y.name = n ∧ (inputNames ds).constant (ids.slot a) = n := by
    have entry := entry_of_presents here inside hy
    have same : y.name = n := (recorded.named entry).symm.trans (index ▸ eq)
    exact ⟨same, index ▸ (inputNameAt reaches entry).trans same⟩
  obtain ⟨formerName, formerSlot⟩ := label s.former_mem s.former names.1
  obtain ⟨ctorName, ctorSlot⟩ := label s.ctor_mem s.ctor names.2.1
  obtain ⟨recName, recSlot⟩ := label s.recursor_mem s.recursor names.2.2
  have named : ∀ z ∈ [((0 : F), t), (1, c), (2, t.str "rec")],
      ∃ a, Absorb log J0.zero [address![54, z.1, 0, 0], bound] a ∧
        (inputNames ds).constant (ids.slot a) = z.2 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨⟨_, family.former.own, formerSlot⟩, ⟨_, family.ctor.own, ctorSlot⟩,
      ⟨_, family.recursor.own, recSlot⟩⟩
  have only : m ∈ q.original.members := by simp [s.members]
  obtain ⟨⟨caps', formerRecord⟩, ctorRecord, isK', rules', recRecord⟩ :=
    records_of_presents here inside only
  have storedFormer : Stored b ids (ids.slot type) q.original.numUniverses m.former.type := by
    rw [← s.former]
    exact placed.slots.entries ⟨m.former, .former 0, _⟩ (by
      simp [Block.entries, Block.formers, s.members])
  have storedCtor : Stored b ids (ids.slot ctor) q.original.numUniverses k.type := by
    rw [← s.ctor]
    exact placed.slots.entries ⟨k.toConstant, .ctor 0 0, _⟩ (by
      simp [Block.entries, Block.constructors, s.members, s.ctors])
  have storedRec : Stored b ids (ids.slot recursor)
      (q.original.numUniverses + q.original.large.toNat) m.recursor.type := by
    rw [← s.recursor]
    exact placed.slots.entries ⟨m.recursor, .recursor 0, _⟩ (by
      simp [Block.entries, Block.recursors, s.members])
  obtain ⟨count, sig⟩ := family.former.signature b layout setup checks storedFormer _ named
  obtain ⟨count', sig'⟩ := family.ctor.signature b layout setup checks storedCtor _ named
  obtain ⟨count'', sig''⟩ := family.recursor.signature b layout setup checks storedRec _ named
  refine ⟨?_, ?_, ?_⟩
  · refine record_of formerRecord ?_ trivial
    rw [← count, ← sig]
    exact congrArg (fun n => inputValue _ n _ _) (formerName.trans name.symm)
  · refine record_of (ctorRecord k (by simp [s.ctors])) ?_ ?_
    · rw [← count', ← sig']
      exact congrArg (fun n => inputValue _ n _ _) (ctorName.trans name'.symm)
    · obtain ⟨_, _, _, _, _, exposed, info, ⟨u, a, b', rfl, _, rfl, rfl⟩, _⟩ := family.ctor.reading
      obtain ⟨a', b'', described, eq, eq'⟩ := placed.shape.members.ctor m only k (by simp [s.ctors])
      rw [s.ctor, ids.address_slot] at described
      have mine : K.Family.DataFields.Describes log ctor 85 [a, b'] := ⟨_, exposed, u, _, info⟩
      obtain ⟨_, same⟩ := mine.eq setup.good described
      simp only [K.Family.DataFields.header, List.cons_append, List.nil_append, List.cons.injEq] at same
      obtain ⟨_, _, rfl, rfl, _⟩ := same
      exact ⟨eq.symm, eq'.symm, formerName⟩
  · refine record_of recRecord ?_ ?_
    · rw [← count'', ← sig'']
      exact congrArg (fun n => inputValue _ n _ _) (recName.trans name''.symm)
    · obtain ⟨_, _, _, _, _, exposed, info, ⟨u, a, ni, mo, mi, k', n, rfl, _, eqPre, eqMajor⟩, _⟩ :=
        family.recursor.reading
      obtain ⟨_, _, exposed', _, _, _, _, _, header, _, eq, eq', _⟩ := placed.shape.prefix_
        ⟨m.recursor, m.numIndices, _⟩ (List.mem_append_left _ (List.mem_map.mpr ⟨m, only, rfl⟩))
      dsimp only at exposed' eq eq'
      rw [s.recursor, ids.address_slot] at exposed'
      cases exposed.eq setup.good exposed'
      obtain ⟨rfl, rfl, rfl, rfl, _⟩ :=
        K.Family.RecData.RecHeader.unique setup.good ⟨u, n, _, _, _, info⟩ header
      have samePre : q.recPrefix = pre := eq.symm.trans eqPre
      exact ⟨by rw [samePre, ← eq']; exact eqMajor, samePre⟩

/-- An address of a committed family is grouped, so a type for its former
comes from a placed block. -/
theorem family_standard (layout : Layout key) (setup : K.History.Setup params log)
    (checks : PackageChecks key) (reaches : Admits ds Γ)
    (recorded : Point.Recorded log (Judgment.references log ids.slot) ids.name ds)
    (placed : Placements key params log ids ds) (opened : PermissionOpening log p d)
    (mem : (p, t, c) ∈ families)
    (names : ∀ n a, Dependency log p n a → ids.name (ids.slot a) = n)
    (typed : ∀ a, Dependency log p t a → HasType Γ (ids.slot a)) :
    HasStandardRecord (ConLeche.constantsOf (translate ds)) (familyPins t).1 ∧
      HasStandardRecord (ConLeche.constantsOf (translate ds)) (familyPins t).2.1 ∧
      HasStandardRecord (ConLeche.constantsOf (translate ds)) (familyPins t).2.2 := by
  obtain ⟨bound, type, ctor, recursor, first, second, third, family⟩ :=
    committed_of_opening setup.good opened mem
  have tag : Slot.Kind.tag log (ids.address (ids.slot type)) = 54 := by
    rw [ids.address_slot, Slot.Kind.tag, blocks_of_absorb setup.good family.former.own]
    rfl
  have old : Admitted { ids with keep := fun _ _ => True } log ds Γ := ⟨reaches, recorded, trivial⟩
  obtain ⟨_, _, _, here, inside, block, _, hx, at_⟩ :=
    placed.at_index (old.groupedAt setup.good tag (typed _ first))
  exact family.records (shaped mem) layout setup checks reaches recorded
    ⟨names _ _ first, names _ _ second, names _ _ third⟩ here inside block hx at_

/-- Every record of the canonical block of a permission family is in the
translated history. -/
theorem family_records (layout : Layout key) (setup : K.History.Setup params log)
    (checks : PackageChecks key) (reaches : Admits ds Γ)
    (recorded : Point.Recorded log (Judgment.references log ids.slot) ids.name ds)
    (placed : Placements key params log ids ds) (opened : PermissionOpening log p d)
    (mem : (p, t, c) ∈ families)
    (names : ∀ n a, Dependency log p n a → ids.name (ids.slot a) = n)
    (typed : ∀ a, Dependency log p t a → HasType Γ (ids.slot a)) :
    ∀ pin ∈ familyBlock t, HasStandardRecord (ConLeche.constantsOf (translate ds)) pin := by
  have records := family_standard layout setup checks reaches recorded placed opened mem names typed
  simp only [families, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at mem
  rcases mem with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
  · exact List.forall_mem_cons.mpr ⟨records.1, List.forall_mem_cons.mpr ⟨records.2.1,
      List.forall_mem_singleton.mpr records.2.2⟩⟩
  · exact List.forall_mem_cons.mpr ⟨records.1, List.forall_mem_cons.mpr ⟨records.2.1,
      List.forall_mem_singleton.mpr (record_rules records.2.2)⟩⟩
  · exact List.forall_mem_cons.mpr ⟨records.1, List.forall_mem_cons.mpr ⟨records.2.1,
      List.forall_mem_singleton.mpr (record_rules records.2.2)⟩⟩
  · exact List.forall_mem_cons.mpr ⟨records.1, List.forall_mem_cons.mpr ⟨records.2.1,
      List.forall_mem_singleton.mpr records.2.2⟩⟩

/-- The record conditions of `StandardAxiom` for propositional extensionality. -/
theorem propext_records (layout : Layout key) (setup : K.History.Setup params log)
    (checks : PackageChecks key) (reaches : Admits ds Γ)
    (recorded : Point.Recorded log (Judgment.references log ids.slot) ids.name ds)
    (placed : Placements key params log ids ds) (opened : PermissionOpening log .propext d)
    (names : ∀ n a, Dependency log .propext n a → ids.name (ids.slot a) = n)
    (typed : ∀ n ∈ [ConLeche.eqName, ConLeche.iffName], ∀ a, Dependency log .propext n a →
      HasType Γ (ids.slot a)) :
    let records := ConLeche.constantsOf (translate ds)
    (∀ pin ∈ ConLeche.eqBasis, HasStandardRecord records pin) ∧
      HasStandardRecord records ConLeche.iffA ∧ HasStandardRecord records ConLeche.iffIntroA ∧
      HasStandardRecord records ConLeche.iffRecA :=
  ⟨family_records (t := ConLeche.eqName) (c := ConLeche.eqReflName) layout setup checks reaches recorded placed opened
      (by simp [families]) names (typed _ (by simp)),
    family_standard (t := ConLeche.iffName) (c := ConLeche.iffIntroName) layout setup checks reaches
      recorded placed opened (by simp [families]) names (typed _ (by simp))⟩

/-- The record conditions of `StandardAxiom` for choice. -/
theorem choice_records (layout : Layout key) (setup : K.History.Setup params log)
    (checks : PackageChecks key) (reaches : Admits ds Γ)
    (recorded : Point.Recorded log (Judgment.references log ids.slot) ids.name ds)
    (placed : Placements key params log ids ds) (opened : PermissionOpening log .choice d)
    (names : ∀ n a, Dependency log .choice n a → ids.name (ids.slot a) = n)
    (typed : ∀ a, Dependency log .choice ConLeche.nonemptyName a → HasType Γ (ids.slot a)) :
    let records := ConLeche.constantsOf (translate ds)
    HasStandardRecord records ConLeche.nonemptyA ∧ HasStandardRecord records ConLeche.nonemptyIntroA ∧
      HasStandardRecord records ConLeche.nonemptyRecA :=
  family_standard (t := ConLeche.nonemptyName) (c := ConLeche.nonemptyIntroName) layout setup checks
    reaches recorded placed opened (by simp [families]) names typed

/-- The records of a permission family in an admitted history. -/
theorem admitted_records (layout : Layout key) (setup : K.History.Setup params log)
    (checks : PackageChecks key) (ok : Admitted ids log ds Γ) (retain : Retains key params ids log)
    (opened : PermissionOpening log p d) (mem : (p, t, c) ∈ families)
    (names : ∀ n a, Dependency log p n a → ids.name (ids.slot a) = n)
    (typed : ∀ a, Dependency log p t a → HasType Γ (ids.slot a)) :
    ∀ pin ∈ familyBlock t, HasStandardRecord (ConLeche.constantsOf (translate ds)) pin :=
  family_records layout setup checks ok.reaches ok.recorded (ok.placements retain) opened mem names typed

end VLean.EndToEnd.Permissions
