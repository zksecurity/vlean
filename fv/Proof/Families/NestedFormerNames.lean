import Proof.Families.NestedInertBridge
import Proof.Families.NestedGeneratedRecords
import Proof.TermAdmission.ReservedPointMatches

/-!
# No former of the history has a `Nat` operation's internal name

An inductive former slot of an admitted history gets, in `historyNames`, either the name of an
authenticated reserved family (`Eq`, `Nat`, `Bool`, `List`, `Char`, `String`), a numeral, or the
scoped name of a nested block; none of these is one of the fifteen `Nat` operation names.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace VLean.FamilySoundness.NestedFormerNames
open VLean.Core VLean.Core.Admission VLean.Core.Families VLean.CoreSoundness VLean.TermAdmission
open VLean.FamilySoundness.NestedSourceEnv VLean.FamilySoundness.NestedInertBridge
open VLean.Families.NestedLiteralWhnf

theorem blockMatches_former {h : Reserved.History} {b : Block} (matched : Reserved.blockMatches h b = true)
    {m : Member} (hm : m ∈ b.members) :
    (∃ id, Reserved.familyRecord m.former.name = some id) ∨
      ∃ id, Reserved.generatedFamilies.lookup m.former.name = some id := by
  unfold Reserved.blockMatches at matched
  rcases hb : b.members with _ | ⟨m0, rest⟩
  · rw [hb] at hm; simp at hm
  rcases rest with _ | ⟨m1, rest⟩
  · rw [hb] at hm
    obtain rfl : m = m0 := by simpa using hm
    cases hf : Reserved.familyRecord m.former.name with
    | some id => exact Or.inl ⟨id, rfl⟩
    | none =>
      cases hg : Reserved.generatedFamilies.lookup m.former.name with
      | some id => exact Or.inr ⟨id, rfl⟩
      | none => simp [hb, hf, hg, Id.run] at matched
  · simp [hb, Id.run] at matched

theorem familyRecord_not_natOp {name : ConLeche.Name} {id : Reserved.FamilyIdentity}
    (h : Reserved.familyRecord name = some id) : ¬ NatOpName name := by
  intro nat
  obtain ⟨t, rfl⟩ := natOpName_str nat
  unfold Reserved.familyRecord at h
  simp [ConLeche.eqName, ConLeche.natName, ConLeche.boolName, ConLeche.listName, ConLeche.charName,
    ConLeche.stringName] at h

theorem generatedFamily_not_natOp {name : ConLeche.Name} {id : Reserved.FamilyIdentity}
    (h : Reserved.generatedFamilies.lookup name = some id) : ¬ NatOpName name := by
  intro nat
  rw [VLean.FamilySoundness.NestedGeneratedRecords.generatedFamilies_natOp nat] at h
  cases h

/-- A matched block's former is not named by a `Nat` operation. -/
theorem blockMatches_former_not_natOp {h : Reserved.History} {b : Block}
    (matched : Reserved.blockMatches h b = true) {m : Member} (hm : m ∈ b.members) :
    ¬ NatOpName m.former.name := by
  rcases blockMatches_former matched hm with ⟨id, hid⟩ | ⟨id, hid⟩
  · exact familyRecord_not_natOp hid
  · exact generatedFamily_not_natOp hid

theorem sublist_flatMap' {α β : Type} (f : α → List β) :
    ∀ (l : List α) {x : α}, x ∈ l → (f x).Sublist (l.flatMap f)
  | [], _, h => nomatch h
  | a :: l, x, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact List.sublist_append_left _ _
    · exact (sublist_flatMap' f l h).trans (List.sublist_append_right _ _)

theorem constants_nodup {xs Γ} (h : Admits xs Γ) {d : Declaration} (hd : d ∈ xs) :
    (d.constants.map Prod.fst).Nodup := by
  have idx := indicesDistinct h
  have : (historyEntries xs).map Prod.fst = xs.flatMap fun d => d.constants.map Prod.fst := by
    simp [historyEntries, List.map_flatMap]
  rw [this] at idx
  exact (sublist_flatMap' (fun d : Declaration => d.constants.map Prod.fst) xs hd).nodup idx

/-- The reserved point records name no `Nat` operation. -/
theorem record_natOp {k : ConLeche.Name} (h : NatOpName k) : Reserved.record k = none := by
  unfold NatOpName at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

/-- No generated point record for a `Nat` operation is an axiom or opaque record. -/
theorem generatedPoints_natOp_not_axiom {k : ConLeche.Name} (h : NatOpName k) :
    (match Reserved.generatedPoints.lookup k with
      | some (.axiomRecord _) | some (.opaqueRecord ..) => false
      | _ => true) = true := by
  unfold NatOpName at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

/-- **An authenticated axiom or opaque point is not named after a `Nat` operation.** -/
theorem pointMatches_axiomLike_not_natOp {h : Reserved.History} {p : Point}
    (matched : Reserved.pointMatches h p = true)
    (k : p.value.kind = .axiomSlot ∨ p.value.kind = .opaqueSlot) : ¬ NatOpName p.name := by
  intro nat
  have hr := record_natOp nat
  have hg := generatedPoints_natOp_not_axiom nat
  unfold Reserved.pointMatches at matched
  rw [hr] at matched
  simp only [Reserved.generatedPointMatches] at matched
  cases hv : p.value <;> cases hl : Reserved.generatedPoints.lookup p.name <;>
    simp [hv, hl, PointValue.kind] at matched hg k <;>
    (rename_i r; cases r <;> simp_all)

/-- **No inductive former slot of a history is named after a `Nat` operation.** -/
theorem formerName_not_natOp {xs prior : List Declaration} {Γ₀ Γ : Context} (h : Admits xs Γ₀)
    (suffix : prior <:+ xs) (hp : Admits prior Γ) (base : ConLeche.Env) {i : Nat}
    (ind : Γ.2.isInd i = true) :
    ¬ NatOpName ((historyNames xs (base.consts.map (·.name))).constant i) := by
  obtain ⟨b, o, m, hm, rfl⟩ := isInd_origin hp ind
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hm
  have entry := former_entry hj
  rcases o with fam | ⟨p, nest, rfl⟩
  · have famX : Declaration.family b ∈ xs := suffix.subset fam
    have present : (m.former.index, m.former.name) ∈ (Declaration.family b).constants :=
      List.mem_map_of_mem (f := fun e : Entry => (e.constant.index, e.constant.name)) entry
    obtain ⟨s, t, eq⟩ := List.mem_iff_append.mp famX
    have suf : Declaration.family b :: t <:+ xs := ⟨s, eq.symm⟩
    rcases historyNameCases h suf present (fun p => by intro e; cases e) base with
      ⟨name, hit, -, eqn⟩ | ⟨k, eqn, -⟩
    · rw [eqn]
      have nd := constants_nodup h famX
      have look := lookupOfMem nd present
      simp only [canonical, look] at hit
      simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hit
      obtain ⟨matched, rfl⟩ := hit
      exact blockMatches_former_not_natOp matched (List.mem_of_getElem? hj)
    · rw [eqn]; exact not_natOp_num _ _
  · have present : (m.former.index, m.former.name) ∈ (Declaration.nested p).constants := by
      have e : (⟨m.former, .former j, p.original.numUniverses⟩ : Entry) ∈ p.original.entries := entry
      exact List.mem_map_of_mem (List.mem_append_left _ (List.mem_map_of_mem e))
    rw [historyNamesNested h (suffix.subset nest) present]
    exact not_natOp_scoped _ _

/-- **No axiom or opaque slot of a history is named after a `Nat` operation.** -/
theorem axiomName_not_natOp {xs prior : List Declaration} {Γ₀ Γ : Context} (h : Admits xs Γ₀)
    (suffix : prior <:+ xs) (hp : Admits prior Γ) (base : ConLeche.Env) {i : Nat}
    (k : Γ.1.kind i = .axiomSlot ∨ Γ.1.kind i = .opaqueSlot) :
    ¬ NatOpName ((historyNames xs (base.consts.map (·.name))).constant i) := by
  obtain ⟨p, mem, rfl, kd⟩ := kind_origin hp k
  have famX : Declaration.point p ∈ xs := suffix.subset mem
  have present : (p.index, p.name) ∈ (Declaration.point p).constants := by simp [Declaration.constants]
  obtain ⟨s, t, eq⟩ := List.mem_iff_append.mp famX
  have suf : Declaration.point p :: t <:+ xs := ⟨s, eq.symm⟩
  rcases historyNameCases h suf present (fun q => by intro e; cases e) base with
    ⟨name, hit, -, eqn⟩ | ⟨j, eqn, -⟩
  · rw [eqn]
    have nd := constants_nodup h famX
    have look := lookupOfMem nd present
    simp only [canonical, look] at hit
    simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hit
    obtain ⟨matched, rfl⟩ := hit
    rcases VLean.TermAdmission.ReservedPointMatches.cases_of_matches matched with matched | auto
    · exact pointMatches_axiomLike_not_natOp matched kd
    · rw [VLean.TermAdmission.ReservedPointMatches.auto_name auto]
      intro nat
      obtain ⟨t, e⟩ := natOpName_str nat
      simp [ConLeche.natName, ConLeche.autoParamName, Reserved.autoParamName] at e
  · rw [eqn]; exact not_natOp_num _ _

/-- **Inert raw terms of a history model at the common naming translate to weak-head normal
forms of its environment.** -/
theorem Inert.translate_historyNames {V : Type _} [ConLeche.SetTheory V] {xs prior : List Declaration}
    {Γ₀ Γ : Context} {a : Nat → List Nat → V} {base : ConLeche.Env}
    (full : Admits xs Γ₀) (suffix : prior <:+ xs) (hp : Admits prior Γ)
    (s : HistoryModel V prior Γ (historyNames xs (base.consts.map (·.name))) a base)
    (ready : s.NestedReady) (ps : List ConLeche.Name) {e : Expr}
    (inert : Nested.PublicCheck.Inert Γ e) :
    VLean.Families.NestedLiteralWalk.WalkWhnf s.env
      (term (declarationNames (historyNames xs (base.consts.map (·.name))) ps) id e) :=
  Inert.translate_history s ready hp ps
    (fun _ ind => formerName_not_natOp full suffix hp base ind)
    (fun _ k => axiomName_not_natOp full suffix hp base k) inert

end VLean.FamilySoundness.NestedFormerNames
