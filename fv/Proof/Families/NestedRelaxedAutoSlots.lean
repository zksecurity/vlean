import Proof.Families.NestedRelaxedRoleSlots
import Proof.TermAdmission.ReservedPointMatches

/-!
# The positive `autoParam` role route

`NestedRelaxedRoleSlots.autoParam_not_canonical` is true only at the current dispatcher, where no point
named `autoParam` matches. The planned dispatcher authenticates `autoParam` by the positive reading
`pointMatchesWithAutoParam` over the preceding nested declarations. This module is the route that replaces
it; nothing here is activated and no old file changes.

* `canonicalAuto`: the planned dispatcher (`canonical` with `pointMatchesWithAutoParam (nestedBlocks prior)`
  for a point), a preview defined here only so the route is stated and proved now;
* `AutoFacts xs Γ i`: the slot `i` is a published point of arity one valued `fun α _ => α` over a slot `s` of a
  `Lean.Syntax` with a nullary `missing` constructor in a nested block of `xs`, neither a primitive nor an
  eliminator (`RoleFacts` at `autoBody s`);
* `autoFacts_point`: the facts of a matched `autoParam` point, from `autoParamMatches`;
  `autoFacts_publish`, `autoFacts_published`, `autoFacts_nested`: they survive every later fresh publication;
* `auto_slots`: every `canonicalAuto` slot named `autoParam` has `AutoFacts` at the context of its history
  (the role slots of the other three wrappers are those of `role_slots`);
* `autoIdentity_of_facts`, `autoIdentity_prefix`: the inhabited `IdentityAt` of `autoParam` at the history
  naming, from the facts, the environment agreement, the stored groups of the nested blocks
  (`GroupStored`, the `NestedReady` callback) and the pinned name.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace VLean.FamilySoundness.NestedRelaxedAutoSlots
open VLean.Core VLean.Core.Admission VLean.Core.Families VLean.CoreSoundness
open VLean.Core.Families.Nested (PublicBlock SourceGroup SourceMember)
open VLean.FamilySoundness.NestedRelaxedRoleSlots
open VLean.FamilySoundness.NestedAnnotationReadings (IdentityAt)
open VLean.FamilySoundness.NestedSourcesBridge (GroupStored)
open VLean.TermAdmission (historyNames scoped_slots autoParamMatches_extract)

/-! ## The planned dispatcher -/

def nestedBlocks (xs : List Declaration) : List PublicBlock :=
  xs.filterMap fun d => match d with
    | .nested p => some p
    | _ => none

theorem mem_nestedBlocks {xs : List Declaration} {p : PublicBlock} :
    p ∈ nestedBlocks xs ↔ Declaration.nested p ∈ xs := by
  unfold nestedBlocks
  constructor
  · intro h
    obtain ⟨d, hd, e⟩ := List.mem_filterMap.mp h
    cases d <;> simp at e
    case nested q => rw [← e]; exact hd
  · intro h; exact List.mem_filterMap.mpr ⟨_, h, rfl⟩

/-- **The planned dispatcher**: `canonical`, a point matching by `pointMatchesWithAutoParam` over the
preceding nested declarations. -/
def canonicalAuto : List Declaration → Reserved.History
  | [] => fun _ => none
  | d :: prior =>
    let h := canonicalAuto prior
    let matched := match d with
      | .point p => Reserved.pointMatchesWithAutoParam (nestedBlocks prior) h p
      | .quotient _ => true
      | .family b => Reserved.blockMatches h b
      | .nested _ => false
    fun i => match d.constants.lookup i with
      | some n => if matched then some n else none
      | none => h i

def MatchedAuto (prior : List Declaration) (h : Reserved.History) : Declaration → Bool
  | .point p => Reserved.pointMatchesWithAutoParam (nestedBlocks prior) h p
  | .quotient _ => true
  | .family b => Reserved.blockMatches h b
  | .nested _ => false

theorem canonicalAuto_cons {d : Declaration} {prior : List Declaration} {i : Nat} {k : ConLeche.Name}
    (hit : canonicalAuto (d :: prior) i = some k) :
    (d.constants.lookup i = some k ∧ MatchedAuto prior (canonicalAuto prior) d = true) ∨
      (d.constants.lookup i = none ∧ canonicalAuto prior i = some k) := by
  unfold canonicalAuto at hit
  cases hl : d.constants.lookup i with
  | none => simp only [hl] at hit; exact Or.inr ⟨rfl, hit⟩
  | some n =>
    simp only [hl] at hit
    change (if MatchedAuto prior (canonicalAuto prior) d = true then some n else none) = some k at hit
    by_cases hm : MatchedAuto prior (canonicalAuto prior) d = true
    · simp only [hm, ite_true] at hit
      exact Or.inl ⟨by rw [hit], hm⟩
    · simp only [hm, ite_false] at hit
      cases hit

/-! ## The facts of a matched `autoParam` point -/

def autoBody (s : Nat) : Expr := .lam (.sort (.param 0)) (.lam (.const s []) (.bvar 1))

/-- The witnessed `Lean.Syntax` of a nested block of `xs`, at slot `s`, with its nullary `missing`. -/
def SyntaxWitnessAt (xs : List Declaration) (s : Nat) : Prop :=
  ∃ p, Declaration.nested p ∈ xs ∧ p.original.numUniverses = 0 ∧ p.original.numParams = 0 ∧
    ∃ m ∈ p.original.members, m.former.index = s ∧ m.former.name = Reserved.leanSyntaxName ∧
      ∃ c ∈ m.ctors, c.name = m.former.name.str "missing" ∧ c.numFields = 0 ∧ c.type = .const s []

theorem syntaxWitnessAt_cons {xs : List Declaration} {d : Declaration} {s : Nat}
    (h : SyntaxWitnessAt xs s) : SyntaxWitnessAt (d :: xs) s := by
  obtain ⟨p, hp, rest⟩ := h
  exact ⟨p, List.mem_cons_of_mem _ hp, rest⟩

/-- **The `autoParam` slot's facts** at a context. -/
def AutoFacts (xs : List Declaration) (Γ : Context) (i : Nat) : Prop :=
  ∃ s, RoleFacts Γ i (autoBody s) ∧ SyntaxWitnessAt xs s

/-- **The facts of a matched `autoParam` point**, from `autoParamMatches` over the preceding nested
declarations, at the context its publication gives. -/
theorem autoFacts_point {xs : List Declaration} {Γ : Context} {d : Point}
    (matched : Reserved.autoParamMatches (nestedBlocks xs) d = true) :
    AutoFacts (Declaration.point d :: xs) (publishPoint Γ d) d.index := by
  obtain ⟨hname, huni, s, -, hval, p, hp, hu0, hp0, wit⟩ := autoParamMatches_extract matched
  refine ⟨s, roleFacts_point huni hval ?_, p, List.mem_cons_of_mem _ (mem_nestedBlocks.mp hp),
    hu0, hp0, wit⟩
  rw [hname]; decide

theorem autoFacts_publish {xs : List Declaration} {d : Declaration} {Γ : Context} {i' n : Nat}
    {type : Expr} {value : Option Expr} {kind : SlotKind} {op : Nat} {eager elim : Bool}
    {sp : Option StringPin} {qp : Option QuotPin} {i : Nat}
    (h : AutoFacts xs Γ i) (ne : i ≠ i') :
    AutoFacts (d :: xs) (publish Γ i' n type value kind op eager elim sp qp) i := by
  obtain ⟨s, f, w⟩ := h
  exact ⟨s, roleFacts_publish f ne, syntaxWitnessAt_cons w⟩

theorem autoFacts_published {xs : List Declaration} {d : Declaration} {roles : Roles} {base : Context}
    {b : Block} {i : Nat} (h : AutoFacts xs base i) (away : ∀ e ∈ b.entries, e.constant.index ≠ i) :
    AutoFacts (d :: xs) (published roles base b) i := by
  obtain ⟨s, f, w⟩ := h
  exact ⟨s, roleFacts_published f away, syntaxWitnessAt_cons w⟩

open VLean.Core.Families.Nested VLean.TermAdmission.NestedAgreements in
theorem autoFacts_nested {xs : List Declaration} {d : Declaration} {p : PublicBlock} {B : Context}
    {roles : Roles} {i : Nat} (h : AutoFacts xs B i) (away : ¬NewIdx p i) :
    AutoFacts (d :: xs) (p.published B roles) i := by
  obtain ⟨s, f, w⟩ := h
  exact ⟨s, roleFacts_nested f away, syntaxWitnessAt_cons w⟩

/-! ## Every `autoParam` slot of the planned dispatcher has the facts -/

/-- **The `autoParam` slots of an admitted history.** -/
theorem auto_slots {xs : List Declaration} {Γ : Context} (hist : Admits xs Γ) :
    ∀ i, canonicalAuto xs i = some ConLeche.autoParamName → AutoFacts xs Γ i := by
  induction hist with
  | empty => intro i hit; simp [canonicalAuto] at hit
  | @point prior before after d prev names step ih =>
    intro i hit
    cases step
    rcases canonicalAuto_cons hit with ⟨hl, hm⟩ | ⟨hl, hold⟩
    · simp only [Declaration.constants, List.lookup, Option.some.injEq] at hl
      have hl' : (i == d.index) = true ∧ d.name = ConLeche.autoParamName := by
        by_cases e : (i == d.index) = true
        · simp only [e, ite_true, Option.some.injEq] at hl; exact ⟨e, hl⟩
        · simp [e] at hl
      obtain ⟨hi, hname⟩ := hl'
      have hi' : i = d.index := beq_iff_eq.mp hi
      subst hi'
      have hm' : Reserved.pointMatchesWithAutoParam (nestedBlocks prior) (canonicalAuto prior) d = true := hm
      rcases VLean.TermAdmission.ReservedPointMatches.cases_of_matches hm' with old | auto
      · have := auto_not_matched (h := canonicalAuto prior) (d := d) hname
        rw [this] at old; cases old
      · exact autoFacts_point auto
    · obtain ⟨s, f, w⟩ := ih i hold
      have away : i ≠ d.index := by
        intro e
        have := List.lookup_eq_none_iff.mp hl (d.index, d.name) (by simp [Declaration.constants])
        simp [e] at this
      exact autoFacts_publish ⟨s, f, w⟩ away
  | @quotient prior before after d prev names step ih =>
    intro i hit
    cases step
    rcases canonicalAuto_cons hit with ⟨hl, hm⟩ | ⟨hl, hold⟩
    · exfalso
      simp only [Declaration.constants, List.lookup] at hl
      by_cases e : (i == d.index) = true
      · simp only [e, ite_true, Option.some.injEq] at hl
        rcases d with ⟨di, part, de, df, dc⟩
        cases part <;> simp [QuotientPackage.memberName, ConLeche.autoParamName] at hl
      · simp [e] at hl
    · have away : i ≠ d.index := by
        intro e
        have := List.lookup_eq_none_iff.mp hl (d.index, QuotientPackage.memberName d.part)
          (by simp [Declaration.constants])
        simp [e] at this
      exact autoFacts_publish (ih i hold) away
  | @family prior before after b prev fresh names authentic step ih =>
    intro i hit
    rcases canonicalAuto_cons hit with ⟨hl, hm⟩ | ⟨hl, hold⟩
    · exfalso
      obtain ⟨l, r, eq, -⟩ := List.lookup_eq_some_iff.mp hl
      have mem : (i, ConLeche.autoParamName) ∈ (Declaration.family b).constants := by rw [eq]; simp
      obtain ⟨e, he, hek⟩ := List.mem_map.mp mem
      have := family_entries_not_role hm step e he
      apply this
      have : e.constant.name = ConLeche.autoParamName := congrArg Prod.snd hek
      rw [this]; decide
    · have away : ∀ e ∈ b.entries, e.constant.index ≠ i := by
        intro e he eq
        have := List.lookup_eq_none_iff.mp hl (e.constant.index, e.constant.name)
          (List.mem_map_of_mem (f := fun e : Entry => (e.constant.index, e.constant.name)) he)
        simp [eq] at this
      have after_eq := VLean.TermAdmission.familyResult step
      subst after_eq
      exact autoFacts_published (ih i hold) away
  | @nested prior after p c shadow layout aux prev sources names privateNames authentic step ih =>
    intro i hit
    rcases canonicalAuto_cons hit with ⟨hl, hm⟩ | ⟨hl, hold⟩
    · exfalso
      cases hm
    · have away : ¬ VLean.TermAdmission.NestedAgreements.NewIdx p i := by
        rintro (⟨e, he, eq⟩ | ⟨a, ha, eq⟩)
        · have := List.lookup_eq_none_iff.mp hl (e.constant.index, e.constant.name)
            (by simp only [Declaration.constants, VLean.Core.Families.Nested.PublicBlock.constants,
              List.map_append, List.mem_append, List.mem_map]; exact Or.inl ⟨e.constant, ⟨e, he, rfl⟩, rfl⟩)
          simp [eq] at this
        · have := List.lookup_eq_none_iff.mp hl (a.constant.index, a.constant.name)
            (by simp only [Declaration.constants, VLean.Core.Families.Nested.PublicBlock.constants,
              List.map_append, List.mem_append, List.mem_map]; exact Or.inr ⟨a.constant, ⟨a, ha, rfl⟩, rfl⟩)
          simp [eq] at this
      rw [step.publication]
      exact autoFacts_nested (ih i hold) away

/-! ## The inhabited identity at the history naming -/

/-- **The inhabited identity of `autoParam`** from the slot's facts: the environment agreement at the
slot (its published type, its value `autoBody s`, neither a primitive nor an eliminator), the stored group
of the witnessing nested block, and the history naming of its `missing` constructor. -/
theorem autoIdentity_of_facts {source : Environment} {n : Names} {env : ConLeche.Env} {before : Context}
    {i : Nat} {t : Expr} {q s : Nat} (agree : EnvironmentAgreement source n env)
    (hty : source.constType i 1 t q) (hv : source.constValue i (autoBody s) q)
    (elig : source.natOpClass i = 0 ∧ source.eliminator i = false)
    {p : PublicBlock} (stored : GroupStored n env before (SourceGroup.ofBlock p.original))
    (hu0 : p.original.numUniverses = 0) {m : Member} (hm : m ∈ p.original.members)
    (hi : m.former.index = s) {c : Constructor} (hc : c ∈ m.ctors)
    (hct : c.type = .const s [])
    (named : n.constant c.index = (n.constant m.former.index).str "missing")
    (pinned : n.constant i = ConLeche.autoParamName) :
    IdentityAt env.find? ConLeche.autoParamName 2 := by
  obtain ⟨ci, hit, hlen, -, -⟩ := agree.typeLookup i 1 q t hty
  obtain ⟨cv, hint, hit'⟩ := agree.definitionLookup i 1 q t _ hty hv (Or.inl elig)
  have same := Option.some.inj (hit.symm.trans hit')
  subst same
  obtain ⟨P, hP0⟩ := List.length_eq_one_iff.mp hlen
  have hP : cv.levelParams = [P] := hP0
  let sm : SourceMember := ⟨m.former, m.numIndices, m.ctors.map (·.toConstant)⟩
  have hsm : sm ∈ (SourceGroup.ofBlock p.original).members :=
    List.mem_map.mpr ⟨m, hm, rfl⟩
  have hc' : c.toConstant ∈ sm.ctors := List.mem_map.mpr ⟨c, hc, rfl⟩
  obtain ⟨cvw, nf, hfind, hlps, hwty, -⟩ := stored.ctor sm hsm c.toConstant hc'
  have hfind' : env.find? ((n.constant s).str "missing") = some (.ctorInfo cvw p.original.numParams nf
      (n.constant m.former.index)) := by
    rw [← hi, ← named]; exact hfind
  have hlps' : cvw.levelParams = [] := by
    rw [hlps]
    show VLean.Core.Families.Nested.PublicCheck.formals p.original.numUniverses = []
    rw [hu0]; rfl
  have hwty' : cvw.type = .const (n.constant s) [] := by
    rw [hwty, hlps']
    have : c.toConstant.type = .const s [] := hct
    rw [this]
    simp [term, declarationNames]
  rw [← pinned]
  refine .inhabited cv P (n.constant s) hint ?_ hP (.ctorInfo cvw p.original.numParams nf
    (n.constant m.former.index)) hfind' hwty' hlps'
  rw [hP] at hit'
  simpa [autoBody, term, declarationNames, level] using hit'

/-- **The `autoParam` identity of the preceding history**: the planned dispatcher's `autoParam` slot of the
prefix has the inhabited identity at the history naming, from the admission of the prefix, the environment
agreement, the stored groups of the history's nested blocks (the `NestedReady` callback) and the pinned
name (`annotation_pinned` at the planned dispatcher). -/
theorem autoIdentity_prefix {xs prior : List Declaration} {Γ₀ before : Context}
    (full : Admits xs Γ₀) (suffix : prior <:+ xs) (previous : Admits prior before)
    (aux : List ConLeche.Name) {env : ConLeche.Env}
    (agree : EnvironmentAgreement before.1 (historyNames xs aux) env)
    (stored : ∀ p, Declaration.nested p ∈ xs →
      GroupStored (historyNames xs aux) env before (SourceGroup.ofBlock p.original))
    {i : Nat} (hit : canonicalAuto prior i = some ConLeche.autoParamName)
    (pinned : (historyNames xs aux).constant i = ConLeche.autoParamName) :
    IdentityAt env.find? ConLeche.autoParamName 2 := by
  obtain ⟨s, ⟨t, q, hty, hv, e1, e2⟩, p, hp, hu0, -, m, hm, hi, -, c, hc, hcn, -, hct⟩ :=
    auto_slots previous i hit
  have hpx : Declaration.nested p ∈ xs := suffix.subset hp
  obtain ⟨hf, hk⟩ := scoped_slots full hpx hm hc aux
  have named : (historyNames xs aux).constant c.index =
      ((historyNames xs aux).constant m.former.index).str "missing" := by
    rw [hk, hf, hcn]; rfl
  exact autoIdentity_of_facts agree hty hv ⟨e1, e2⟩ (stored p hpx) hu0 hm hi hc hct named pinned

end VLean.FamilySoundness.NestedRelaxedAutoSlots
