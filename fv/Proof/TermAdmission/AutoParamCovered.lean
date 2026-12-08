import Proof.TermAdmission.AutoParamAdmits
import Proof.TermAdmission.UserListElimination
import Proof.Families.NestedSyntaxRawWitness

/-!
# The concrete admitted history of an ordinary `autoParam Syntax Syntax.missing` family

`[family S, point autoParam, nested Syntax, family UserList]`, from the empty history: the actual `UserList`
family, the toy nested `Lean.Syntax` (former `4`, `missing` `5`, `node` `6`, recursors `7`, `8`) by the raw
certificate, the `autoParam` wrapper at slot `9` authenticated by that `Syntax`, and the ordinary family
`S : Type | mk : autoParam Syntax Syntax.missing → S` at slots `10`, `11`, `12`. Nothing is abstract:

* `Syntax` and `missing` are typed in the context by the nested publication;
* the wrapper is canonical as `autoParam` and the role column reads it at arity two;
* every declaration is covered and the history uses no axiom;
* the saturated binder strips to `Syntax`, the under- and overapplied wrappers keep themselves.
-/

set_option autoImplicit false
namespace VLean.TermAdmission.AutoParamCovered
open Core Core.Admission Core.Families Core.Families.Nested
open VLean.TermAdmission.AutoParamPoint VLean.TermAdmission.AutoParamAdmits
open VLean.FamilySoundness.NestedRose (listName userBefore)
open VLean.FamilySoundness.NestedRelaxedAutoSlots (SyntaxWitnessAt)
open Core.Families.Example.AutoParamFamily (block formerEntry ctorEntry recEntry)

abbrev list : Block := UserListElimination.block
abbrev syn : PublicBlock := VLean.FamilySoundness.NestedSyntax.block

theorem freshIdx {prior : List Declaration} {G : Context} (h : Admits prior G) {i : Nat}
    (unused : i ∉ (historyEntries prior).map Prod.fst) : Fresh G i := by
  intro u t q typed
  obtain ⟨name, mem⟩ := (typeInHistory h i).mp ⟨u, t, q, typed⟩
  exact unused (List.mem_map_of_mem (f := Prod.fst) mem)

theorem newNames {prior : List Declaration} {d : Declaration}
    (unused : ∀ c ∈ d.constants, c.2 ∉ (historyEntries prior).map Prod.snd) : NewNames prior d := by
  intro c hc prev hprev old hold equal
  apply unused c hc
  rw [equal]
  exact List.mem_map_of_mem (f := Prod.snd) (List.mem_flatMap.mpr ⟨prev, hprev, hold⟩)

/-! ## The toy `Syntax` after the `UserList` family -/

abbrev prior₀ : List Declaration := [.family list]
abbrev prior₁ : List Declaration := [.nested syn, .family list]
abbrev Γ₁ : Context := syn.published userBefore (Reserved.roles (canonical prior₀))

theorem synAdmits : Admits prior₁ Γ₁ :=
  .nested UserListElimination.reachesFamily (newNames (by decide)) (by decide)
    VLean.FamilySoundness.NestedSyntax.syn_certificate_extension

theorem syntaxTyped : Γ₁.1.constType 4 0 syntaxType 0 :=
  (VLean.FamilySoundness.NestedPublicLookups.published_constType syn userBefore _ 4 0 syntaxType 0).mpr
    (.inr (.inl ⟨⟨syn.original.members[0].former, .former 0, 0⟩,
      List.mem_append_left _ (List.mem_append_left _ (.head _)), rfl, rfl, rfl⟩))

theorem missingTyped : Γ₁.1.constType 5 0 (.const 4 []) 0 :=
  (VLean.FamilySoundness.NestedPublicLookups.published_constType syn userBefore _ 5 0 (.const 4 []) 0).mpr
    (.inr (.inl ⟨⟨syn.original.members[0].ctors[0].toConstant, .ctor 0 0, 0⟩,
      List.mem_append_left _ (List.mem_append_right _ (.head _)), rfl, rfl, rfl⟩))

theorem syntaxWitness : SyntaxWitnessAt prior₁ 4 := syntaxWitness_toy (List.mem_cons_self)

/-! ## The wrapper and the ordinary family -/

abbrev wrapper : Point := point 9 4
abbrev ordinary : Block := block 10 11 12 9 4 5
abbrev xs : List Declaration := [.family ordinary, .point wrapper, .nested syn, .family list]

theorem pointNames : NewNames prior₁ (.point wrapper) := newNames (by decide)

theorem familyNames : NewNames (.point wrapper :: prior₁) (.family ordinary) := newNames (by decide)

theorem admits : ∃ Γ, Admits xs Γ :=
  ⟨_, admits_autoParam_family (i := 9) (s := 4) (m := 5) (f := 10) (k := 11) (r := 12) synAdmits
    (freshIdx synAdmits (by decide)) pointNames syntaxTyped missingTyped syntaxWitness
    (freshIdx synAdmits (by decide)) (freshIdx synAdmits (by decide)) (freshIdx synAdmits (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    familyNames⟩

theorem ordinary_unprotected : ∀ e ∈ ordinary.entries, e.constant.name ∉ Reserved.protectedNames := by
  decide

theorem covered : ∀ d ∈ xs, Covered d := by
  intro d mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact Or.inl ordinary_unprotected
  · intro _
    simp [point, Reserved.autoParamName, ConLeche.autoParamName]
  · intro c _
    revert c
    decide
  · exact Or.inl UserListElimination.unprotected

theorem standard : StandardAxiomsOnly xs := by
  intro later p prior hs ax
  exfalso
  have mem : Declaration.point p ∈ xs := hs ▸ List.mem_append_right _ (.head _)
  simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, Declaration.point.injEq,
    false_or] at mem
  subst mem
  cases ax

theorem canonical_slot : canonical xs 9 = some ConLeche.autoParamName := by
  have hl : (Declaration.family ordinary).constants.lookup 9 = none := by decide
  have hc := canonical_auto (i := 9) syntaxWitness
  simp only [canonical, hl]
  exact hc

/-- **The closed result.** -/
theorem autoParamOrdinaryFamilyClosed :
    ∃ (Γ : Context) (list b : Block) (syn : PublicBlock) (wrapper : Point),
      let xs : List Declaration := [.family b,.point wrapper,.nested syn,.family list]
      let ann := Reserved.annotations (canonical [.point wrapper,.nested syn,.family list])
      let wrapped : Expr := apps (.const 9 [.succ .zero]) [.const 4 [],.const 5 []]
      let under : Expr := apps (.const 9 [.succ .zero]) [.const 4 []]
      let over : Expr := apps (.const 9 [.succ .zero]) [.const 4 [],.const 5 [],.const 5 []]
      Admits xs Γ ∧ (∀ d ∈ xs, Covered d) ∧ StandardAxiomsOnly xs ∧
      list.members.map (fun m => (m.former.index,m.former.name)) = [(0,listName)] ∧
      Reserved.syntaxWitness 4 syn = true ∧
      syn.original.members.map (fun m => (m.former.index,m.former.type,m.ctors.map (·.type))) =
        [(4,.sort (.succ .zero),[.const 4 [],
          .pi (.app (.const 0 [.zero]) (.const 4 [])) (.const 4 [])])] ∧
      wrapper = ⟨9,ConLeche.autoParamName,1,Reserved.autoParamType 4,
        .definition (Reserved.autoParamBody 4)⟩ ∧
      b.members.map (fun m => (m.former.index,m.former.type,m.ctors.map (·.type))) =
        [(10,.sort (.succ .zero),[.pi wrapped (.const 10 [])])] ∧
      canonical xs 9 = some ConLeche.autoParamName ∧ ann 9 = some 2 ∧
      Strips ann wrapped (.const 4 []) ∧
      (∀ out, Strips ann under out → out = under) ∧
      (∀ out, Strips ann over out → out = over) := by
  obtain ⟨Γ, h⟩ := admits
  have ann9 : Reserved.annotations (canonical [.point wrapper,.nested syn,.family list]) 9 = some 2 :=
    annotation_auto syntaxWitness
  refine ⟨Γ, list, ordinary, syn, wrapper, h, covered, standard, rfl, by decide, rfl, rfl, rfl,
    canonical_slot, ann9, ?_, ?_, ?_⟩
  · exact AutoParamStrips.strips_autoParam [.succ .zero] ann9 (by
      have := annotation_not_zero (canonical [.point wrapper,.nested syn,.family list]) 4
      exact this) (.const 5 [])
  · intro out h
    exact AutoParamStrips.strips_under_only [.succ .zero] ann9 h
  · intro out h
    exact AutoParamStrips.strips_over_only [.succ .zero] ann9 h

/-- The closed result as the trusted nested witness states it. -/
theorem nestedAutoParamHistory :
    ∃ (Γ : Context) (list b : Block) (syn : PublicBlock) (wrapper : Point),
      let xs : List Declaration := [.family b,.point wrapper,.nested syn,.family list]
      let wrapped : Expr := apps (.const 9 [.succ .zero]) [.const 4 [],.const 5 []]
      Admits xs Γ ∧ StandardAxiomsOnly xs ∧
      let parameter : Expr := .sort (.succ (.param 0))
      let listAt (i : Nat) : Expr := .app (.const 0 [.param 0]) (.bvar i)
      list.members.map (fun m => (m.former.index,m.former.name,m.former.type,m.ctors.map (·.type))) =
        [(0,.str .anonymous "UserList",.pi parameter parameter,
          [.pi parameter (listAt 0),.pi parameter (.pi (.bvar 0) (.pi (listAt 1) (listAt 2)))])] ∧
      syn.original.members.map (fun m => (m.former.index,m.former.type,m.ctors.map (·.type))) =
        [(4,.sort (.succ .zero),[.const 4 [],
          .pi (.app (.const 0 [.zero]) (.const 4 [])) (.const 4 [])])] ∧
      syn.auxiliary.length = 1 ∧
      wrapper = ⟨9,ConLeche.autoParamName,1,Reserved.autoParamType 4,
        .definition (Reserved.autoParamBody 4)⟩ ∧
      canonical xs 9 = some ConLeche.autoParamName ∧
      b.members.map (fun m => (m.former.index,m.former.type,m.ctors.map (·.type))) =
        [(10,.sort (.succ .zero),[.pi wrapped (.const 10 [])])] ∧
      Strips (Reserved.annotations (canonical [.point wrapper,.nested syn,.family list]))
        wrapped (.const 4 []) := by
  obtain ⟨Γ, h⟩ := admits
  have ann9 : Reserved.annotations (canonical [.point wrapper,.nested syn,.family list]) 9 = some 2 :=
    annotation_auto syntaxWitness
  refine ⟨Γ, list, ordinary, syn, wrapper, h, standard, rfl, rfl, rfl, rfl, canonical_slot, rfl, ?_⟩
  exact AutoParamStrips.strips_autoParam [.succ .zero] ann9 (by
    have := annotation_not_zero (canonical [.point wrapper,.nested syn,.family list]) 4
    exact this) (.const 5 [])

end VLean.TermAdmission.AutoParamCovered
