import Proof.Families.NestedRelaxedAnnotationRoles
import Proof.Families.NestedGeneratedRecords
import Proof.TermAdmission.NestedInstalledAgreements
import Proof.TermAdmission.ReservedCoverage
import Proof.TermAdmission.PublicSupport

/-!
# The role slots of an admitted history

The annotation roles of the preceding history need, for every authenticated `outParam`, `semiOutParam` and
`optParam` index of the prefix, the source facts of a published identity (`UnarySlot`, `ParameterSlot`). This
module derives them by induction on `Admits`:

* a canonical entry named by a role comes from a matched point (`family_entries_not_role`: a matched
  reserved block's former and constructors are named by `familyRecord`, its recursor `former.rec` by the
  family step; a quotient member has its own name; a nested declaration is never canonical). A matched
  `outParam`, `semiOutParam` or `optParam` point has the identity value of its record
  (`unary_decode`, `param_decode`); no `autoParam` point matches (`auto_not_matched`), so the `autoParam`
  slot is never canonical at the current dispatcher (`autoParam_not_canonical`);
* the facts hold at the published context of the point, and are preserved by every later step, each of which
  publishes only fresh slots (`roleFacts_publish`, `roleFacts_published`, `roleFacts_nested`).
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedRelaxedRoleSlots
open VLean.Core VLean.Core.Admission VLean.Core.Families VLean.CoreSoundness


theorem level_param_eq {names : Names} {l : Level} {u : ConLeche.Name}
    (h : level names l = .param u) (hn : ∀ j, names.levelParam j = u → j = 0) : l = .param 0 := by
  cases l <;> simp [level] at h
  case param j => rw [hn j h]

theorem decode_sort {names : Names} {a : Expr} {u : ConLeche.Name}
    (h : term names id a = .sort (.param u)) (hn : ∀ j, names.levelParam j = u → j = 0) :
    a = .sort (.param 0) := by
  cases a <;> simp [term] at h
  case sort l => rw [level_param_eq h hn]

private abbrev uN : ConLeche.Name := .str .anonymous "u"

theorem rec_out : Reserved.record ConLeche.outParamName = some (ConLeche.Declaration.defnDecl
    ⟨ConLeche.outParamName, [uN], .forallE (.sort (.param uN)) (.sort (.param uN))⟩
    (.lam (.sort (.param uN)) (.bvar 0)) (.regular 1)) := by decide

theorem rec_semi : Reserved.record ConLeche.semiOutParamName = some (ConLeche.Declaration.defnDecl
    ⟨ConLeche.semiOutParamName, [uN], .forallE (.sort (.param uN)) (.sort (.param uN))⟩
    (.lam (.sort (.param uN)) (.bvar 0)) (.regular 1)) := by decide

theorem rec_opt : Reserved.record ConLeche.optParamName = some (ConLeche.Declaration.defnDecl
    ⟨ConLeche.optParamName, [uN], .forallE (.sort (.param uN)) (.forallE (.bvar 0) (.sort (.param uN)))⟩
    (.lam (.sort (.param uN)) (.lam (.bvar 0) (.bvar 1))) (.regular 1)) := by decide

theorem rec_auto : Reserved.record ConLeche.autoParamName = none := by decide

theorem decode_bvar {names : Names} {b : Expr} {j : Nat} (h : term names id b = .bvar j) : b = .bvar j := by
  cases b <;> simp [term] at h
  case bvar i => rw [h]

theorem uN_param (j : Nat) (h : ([uN] : List ConLeche.Name)[j]?.getD ConLeche.Name.anonymous = uN) : j = 0 := by
  cases j with
  | zero => rfl
  | succ j => simp at h

theorem unary_decode {h : Reserved.History} {d : Point} {k : ConLeche.Name}
    (hk : k = ConLeche.outParamName ∨ k = ConLeche.semiOutParamName) (hname : d.name = k)
    (m : Reserved.pointMatches h d = true) :
    d.universes = 1 ∧ d.value = .definition (.lam (.sort (.param 0)) (.bvar 0)) := by
  rcases d with ⟨i, nm, un, ty, val⟩
  simp only at hname; subst hname
  have hrec : Reserved.record nm = some (ConLeche.Declaration.defnDecl
    ⟨nm, [uN], .forallE (.sort (.param uN)) (.sort (.param uN))⟩
    (.lam (.sort (.param uN)) (.bvar 0)) (.regular 1)) := by
    rcases hk with rfl | rfl
    · exact rec_out
    · exact rec_semi
  cases val <;> simp [Reserved.pointMatches, hrec, Reserved.matchesType, Reserved.namedTerm] at m
  case definition v =>
    obtain ⟨⟨h1, -⟩, h2⟩ := m
    refine ⟨h1, ?_⟩
    cases v <;> simp [term] at h2
    case lam a b =>
      obtain ⟨ha, hb⟩ := h2
      rw [decode_sort ha (fun j hj => uN_param j hj), decode_bvar hb]

theorem param_decode {h : Reserved.History} {d : Point}
    (hname : d.name = ConLeche.optParamName) (m : Reserved.pointMatches h d = true) :
    d.universes = 1 ∧
      d.value = .definition (.lam (.sort (.param 0)) (.lam (.bvar 0) (.bvar 1))) := by
  rcases d with ⟨i, nm, un, ty, val⟩
  simp only at hname; subst hname
  cases val <;> simp [Reserved.pointMatches, rec_opt, Reserved.matchesType, Reserved.namedTerm] at m
  case definition v =>
    obtain ⟨⟨h1, -⟩, h2⟩ := m
    refine ⟨h1, ?_⟩
    cases v <;> simp [term] at h2
    case lam a b =>
      obtain ⟨ha, hb⟩ := h2
      rw [decode_sort ha (fun j hj => uN_param j hj)]
      cases b <;> simp [term] at hb
      case lam a2 b2 =>
        obtain ⟨hb1, hb2⟩ := hb
        rw [decode_bvar hb1, decode_bvar hb2]

theorem auto_not_matched {h : Reserved.History} {d : Point} (hname : d.name = ConLeche.autoParamName) :
    Reserved.pointMatches h d = false := by
  rcases d with ⟨i, nm, un, ty, val⟩
  simp only at hname; subst hname
  have hl : Reserved.generatedPoints.lookup ConLeche.autoParamName = none := by
    simpa using VLean.FamilySoundness.NestedGeneratedRecords.generatedPoints_auto
  cases val <;> simp [Reserved.pointMatches, rec_auto, Reserved.generatedPointMatches, hl]



/-- the role slot's source facts at a context -/
def RoleFacts (Γ : Context) (i : Nat) (v : Expr) : Prop :=
  ∃ (t : Expr) (q : Nat), Γ.1.constType i 1 t q ∧ Γ.1.constValue i v q ∧
    Γ.1.natOpClass i = 0 ∧ Γ.1.eliminator i = false

theorem roleFacts_publish {Γ : Context} {i' n : Nat} {type : Expr} {value : Option Expr} {kind : SlotKind}
    {op : Nat} {eager elim : Bool} {sp : Option StringPin} {qp : Option QuotPin} {i : Nat} {v : Expr}
    (h : RoleFacts Γ i v) (ne : i ≠ i') :
    RoleFacts (publish Γ i' n type value kind op eager elim sp qp) i v := by
  obtain ⟨t, q, h1, h2, h3, h4⟩ := h
  refine ⟨t, q, Or.inl h1, Or.inl h2, ?_, ?_⟩
  · simp [publish, ne, h3]
  · simp [publish, ne, h4]

theorem roleFacts_published {roles : Roles} {base : Context} {b : Block} {i : Nat} {v : Expr}
    (h : RoleFacts base i v) (away : ∀ e ∈ b.entries, e.constant.index ≠ i) :
    RoleFacts (published roles base b) i v := by
  obtain ⟨t, q, h1, h2, h3, h4⟩ := h
  have none : b.entries.find? (fun e => e.constant.index == i) = none := by
    rw [List.find?_eq_none]
    intro e he hb
    exact away e he (beq_iff_eq.mp hb)
  refine ⟨t, q, ?_, ?_, ?_, ?_⟩
  · show (published roles base b).1.constType i 1 t q
    simp only [published, withTypes]
    exact Or.inl h1
  · show (published roles base b).1.constValue i v q
    simp only [published, withTypes]
    exact h2
  · simp [published, withTypes, none, h3]
  · simp [published, withTypes, none, h4]

open VLean.Core.Families.Nested VLean.TermAdmission.NestedAgreements in
theorem roleFacts_nested {p : PublicBlock} {B : Context} {roles : Roles} {i : Nat} {v : Expr}
    (h : RoleFacts B i v) (away : ¬NewIdx p i) : RoleFacts (p.published B roles) i v := by
  obtain ⟨t, q, h1, h2, h3, h4⟩ := h
  have cols := published_old_columns p B roles away
  refine ⟨t, q, ?_, ?_, ?_, ?_⟩
  · show (p.published B roles).1.constType i 1 t q
    simp only [PublicBlock.published, PublicBlock.auxTypes, published, withTypes]
    exact Or.inl (Or.inl h1)
  · show (p.published B roles).1.constValue i v q
    simp only [PublicBlock.published, PublicBlock.auxTypes, published, withTypes]
    exact h2
  · rw [cols.2.1]; exact h3
  · rw [cols.2.2.1]; exact h4



def roleNames : List ConLeche.Name :=
  [ConLeche.outParamName, ConLeche.semiOutParamName, ConLeche.optParamName, ConLeche.autoParamName]

theorem familyRecord_not_role {name : ConLeche.Name} {id : Reserved.FamilyIdentity}
    (found : Reserved.familyRecord name = some id) :
    id.former.1 ∉ roleNames ∧ ∀ ct ∈ id.constructors, ct.1 ∉ roleNames := by
  unfold Reserved.familyRecord at found
  dsimp only at found
  split at found <;> try (split at found) <;> try (split at found) <;> try (split at found) <;>
    try (split at found) <;> try (split at found)
  all_goals first
    | (obtain rfl := Option.some.inj found.symm
       subst_vars
       exact ⟨by decide, by decide⟩)
    | (simp at found)

theorem generatedFamily_not_role {k : ConLeche.Name} {id : Reserved.FamilyIdentity}
    (h : Reserved.generatedFamilies.lookup k = some id) :
    id.former.1 ∉ roleNames ∧ ∀ ct ∈ id.constructors, ct.1 ∉ roleNames := by
  obtain ⟨l, r, eq, -⟩ := List.lookup_eq_some_iff.mp h
  have mem : (k, id) ∈ Reserved.generatedFamilies := by rw [eq]; simp
  have := List.all_eq_true.mp VLean.FamilySoundness.NestedGeneratedRecords.generatedFamilies_formers
    (k, id) mem
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true] at this
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, f1⟩, f2⟩, f3⟩, f4⟩, cs⟩ := this
  refine ⟨?_, fun ct hct => ?_⟩
  · simp only [roleNames, List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨f1, f2, f3, f4⟩
  · obtain ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩ := cs ct hct
    simp only [roleNames, List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨c1, c2, c3, c4⟩

theorem blockMatches_decode {h : Reserved.History} {b : Block} (matched : Reserved.blockMatches h b = true) :
    ∃ (m : Member) (id : Reserved.FamilyIdentity), b.members = [m] ∧
      (Reserved.familyRecord m.former.name = some id ∨
        Reserved.generatedFamilies.lookup m.former.name = some id) ∧ m.former.name = id.former.1 ∧
      id.constructors.length = m.ctors.length ∧
      ∀ (j : Nat) (c : Constructor) (ct : ConLeche.Name × ConLeche.Expr), m.ctors[j]? = some c →
        id.constructors[j]? = some ct → c.name = ct.1 := by
  cases members : b.members with
  | nil => simp [Reserved.blockMatches, members] at matched
  | cons m ms =>
    cases ms with
    | cons => simp [Reserved.blockMatches, members] at matched
    | nil =>
      cases info : Reserved.familyRecord m.former.name with
      | none =>
        cases gen : Reserved.generatedFamilies.lookup m.former.name with
        | none => simp [Reserved.blockMatches, members, info, gen] at matched
        | some id =>
          simp [Reserved.blockMatches, members, info, gen, Reserved.matchesType] at matched
          refine ⟨m, id, rfl, Or.inr gen, matched.1.1.2.1.1, matched.1.2, ?_⟩
          intro j c ct hc hct
          have mem : (c, ct) ∈ m.ctors.zip id.constructors :=
            List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨hc, hct⟩)
          exact (matched.2 c ct.1 ct.2 mem).1.1
      | some id =>
        simp [Reserved.blockMatches, members, info, Reserved.matchesType] at matched
        refine ⟨m, id, rfl, Or.inl info, matched.1.1.2.1.1, matched.1.2, ?_⟩
        intro j c ct hc hct
        have mem : (c, ct) ∈ m.ctors.zip id.constructors :=
          List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨hc, hct⟩)
        exact (matched.2 c ct.1 ct.2 mem).1.1

theorem recNames_of_step {roles : Roles} {ann : Nat → Option Nat} {before : Context} {b : Block}
    {after : Context} (step : FamilyStep roles ann before b after) :
    ∀ m ∈ b.members, m.recursor.name = .str m.former.name "rec" := by
  cases step with
  | nonrecursive m family _ _ recName _ _ =>
    intro m' hm'; rw [family.single] at hm'; obtain rfl := List.mem_singleton.mp hm'; exact recName
  | recursive m family _ _ recName _ _ =>
    intro m' hm'; rw [family.single] at hm'; obtain rfl := List.mem_singleton.mp hm'; exact recName
  | «mutual» layout family _ _ recNames _ _ => exact recNames
  | empty m family _ _ recName _ =>
    intro m' hm'; rw [family.single] at hm'; obtain rfl := List.mem_singleton.mp hm'; exact recName
  | direct m family _ _ recName _ =>
    intro m' hm'; rw [family.single] at hm'; obtain rfl := List.mem_singleton.mp hm'; exact recName
  | directRecursive m family _ _ recName _ =>
    intro m' hm'; rw [family.single] at hm'; obtain rfl := List.mem_singleton.mp hm'; exact recName

theorem family_entries_not_role {h : Reserved.History} {b : Block} {roles : Roles}
    {ann : Nat → Option Nat} {before after : Context}
    (matched : Reserved.blockMatches h b = true) (step : FamilyStep roles ann before b after) :
    ∀ e ∈ b.entries, e.constant.name ∉ roleNames := by
  obtain ⟨m, id, hmem, info, hform, hlen, hctor⟩ := blockMatches_decode matched
  have hrec := recNames_of_step step m (by rw [hmem]; exact List.mem_singleton_self m)
  obtain ⟨hf, hcs⟩ : id.former.1 ∉ roleNames ∧ ∀ ct ∈ id.constructors, ct.1 ∉ roleNames := by
    rcases info with info | info
    · exact familyRecord_not_role info
    · exact generatedFamily_not_role info
  intro e he
  simp only [Block.entries, Block.formers, Block.constructors, Block.recursors, hmem, List.mem_append,
    List.mem_map, List.mem_flatMap] at he
  rcases he with (⟨⟨m', i⟩, hm', rfl⟩ | ⟨⟨m', i⟩, hm', ⟨⟨c, k⟩, hc, rfl⟩⟩) | ⟨⟨m', i⟩, hm', rfl⟩
  · have hm0 : m' = m := by
      have := List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp hm'); simpa using this
    subst hm0
    show m'.former.name ∉ roleNames
    rw [hform]; exact hf
  · have hm0 : m' = m := by
      have := List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp hm'); simpa using this
    subst hm0
    show c.toConstant.name ∉ roleNames
    have hcm : c ∈ m'.ctors := List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp hc)
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hcm
    have hj' : j < id.constructors.length := by
      have := (List.getElem?_eq_some_iff.mp hj).1; omega
    have hct : id.constructors[j]? = some id.constructors[j] := List.getElem?_eq_getElem hj'
    have := hctor j c _ hj hct
    show c.name ∉ roleNames
    rw [this]; exact hcs _ (List.getElem_mem hj')
  · have hm0 : m' = m := by
      have := List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp hm'); simpa using this
    subst hm0
    show m'.recursor.name ∉ roleNames
    rw [hrec]
    simp [roleNames, ConLeche.outParamName, ConLeche.semiOutParamName, ConLeche.optParamName,
      ConLeche.autoParamName]


/-! ## A published role point -/

theorem role_not_primitive {k : ConLeche.Name} (hk : k ∈ roleNames) : binaryNames.idxOf? k = none := by
  simp only [roleNames, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl <;> decide

theorem roleFacts_point {Γ : Context} {d : Point} {v : Expr} (hu : d.universes = 1)
    (hv : d.value = .definition v) (hname : d.name ∈ roleNames) :
    RoleFacts (publishPoint Γ d) d.index v := by
  have prim := role_not_primitive hname
  refine ⟨d.type, 0, Or.inr ⟨rfl, hu.symm, rfl⟩, Or.inr ⟨rfl, by simp [hv, PointValue.published?]⟩, ?_, ?_⟩
  · simp [publishPoint, publish, prim]
  · simp [publishPoint, publish]

/-! ## The canonical entries -/

/-- The declaration's match, as `canonical` reads it. -/
def Matched (h : Reserved.History) : Declaration → Bool
  | .point p => Reserved.pointMatches h p
  | .quotient _ => true
  | .family b => Reserved.blockMatches h b
  | .nested _ => false

theorem canonical_cons {d : Declaration} {prior : List Declaration} {i : Nat} {k : ConLeche.Name}
    (hit : canonical (d :: prior) i = some k) :
    (d.constants.lookup i = some k ∧ Matched (canonical prior) d = true) ∨
      (d.constants.lookup i = none ∧ canonical prior i = some k) := by
  unfold canonical at hit
  cases hl : d.constants.lookup i with
  | none => simp only [hl] at hit; exact Or.inr ⟨rfl, hit⟩
  | some n =>
    simp only [hl] at hit
    change (if Matched (canonical prior) d = true then some n else none) = some k at hit
    by_cases hm : Matched (canonical prior) d = true
    · simp only [hm, if_true] at hit
      exact Or.inl ⟨by rw [hit], hm⟩
    · simp only [hm, if_false] at hit
      cases hit


def unaryBody : Expr := .lam (.sort (.param 0)) (.bvar 0)
def paramBody : Expr := .lam (.sort (.param 0)) (.lam (.bvar 0) (.bvar 1))

/-- **The role slots of an admitted history.** Every authenticated `outParam`, `semiOutParam` or `optParam`
index is a published identity at the history's context; no `autoParam` index is authenticated. -/
theorem role_slots {xs : List Declaration} {Γ : Context} (hist : Admits xs Γ) :
    ∀ i k, canonical xs i = some k → k ∈ roleNames → k ≠ ConLeche.autoParamName ∧
      ((k = ConLeche.outParamName ∨ k = ConLeche.semiOutParamName) → RoleFacts Γ i unaryBody) ∧
      (k = ConLeche.optParamName → RoleFacts Γ i paramBody) := by
  induction hist with
  | empty => intro i k hit; simp [canonical] at hit
  | @point prior before after d prev names step ih =>
    intro i k hit hk
    cases step
    rcases canonical_cons hit with ⟨hl, hm⟩ | ⟨hl, hold⟩
    · simp only [Declaration.constants, List.lookup, Option.some.injEq] at hl
      have hl' : (i == d.index) = true ∧ d.name = k := by
        by_cases e : (i == d.index) = true
        · simp only [e, if_true, Option.some.injEq] at hl; exact ⟨e, hl⟩
        · simp [e] at hl
      obtain ⟨hi, hname⟩ := hl'
      have hi' : i = d.index := beq_iff_eq.mp hi
      subst hi'
      have hm' : Reserved.pointMatches (canonical prior) d = true := hm
      have hne : k ≠ ConLeche.autoParamName := by
        intro e
        have := auto_not_matched (h := canonical prior) (d := d) (hname.trans e)
        rw [this] at hm'; cases hm'
      refine ⟨hne, fun hu => ?_, fun ho => ?_⟩
      · obtain ⟨hun, hval⟩ := unary_decode hu hname hm'
        exact roleFacts_point hun hval (hname ▸ hk)
      · subst ho
        obtain ⟨hun, hval⟩ := param_decode hname hm'
        exact roleFacts_point hun hval (hname ▸ hk)
    · obtain ⟨hne, hu, ho⟩ := ih i k hold hk
      have away : i ≠ d.index := by
        intro e
        have := List.lookup_eq_none_iff.mp hl (d.index, d.name) (by simp [Declaration.constants])
        simp [e] at this
      exact ⟨hne, fun h => roleFacts_publish (hu h) away, fun h => roleFacts_publish (ho h) away⟩
  | @quotient prior before after d prev names step ih =>
    intro i k hit hk
    cases step
    rcases canonical_cons hit with ⟨hl, hm⟩ | ⟨hl, hold⟩
    · exfalso
      simp only [Declaration.constants, List.lookup] at hl
      by_cases e : (i == d.index) = true
      · simp only [e, if_true, Option.some.injEq] at hl
        subst hl
        rcases d with ⟨di, part, de, df, dc⟩
        cases part <;> simp [QuotientPackage.memberName, roleNames, ConLeche.outParamName,
          ConLeche.semiOutParamName, ConLeche.optParamName, ConLeche.autoParamName] at hk
      · simp [e] at hl
    · obtain ⟨hne, hu, ho⟩ := ih i k hold hk
      have away : i ≠ d.index := by
        intro e
        have := List.lookup_eq_none_iff.mp hl (d.index, QuotientPackage.memberName d.part)
          (by simp [Declaration.constants])
        simp [e] at this
      exact ⟨hne, fun h => roleFacts_publish (hu h) away, fun h => roleFacts_publish (ho h) away⟩
  | @family prior before after b prev fresh names authentic step ih =>
    intro i k hit hk
    rcases canonical_cons hit with ⟨hl, hm⟩ | ⟨hl, hold⟩
    · exfalso
      obtain ⟨l, r, eq, -⟩ := List.lookup_eq_some_iff.mp hl
      have mem : (i, k) ∈ (Declaration.family b).constants := by rw [eq]; simp
      obtain ⟨e, he, hek⟩ := List.mem_map.mp mem
      have := family_entries_not_role hm step e he
      apply this
      have : e.constant.name = k := congrArg Prod.snd hek
      rw [this]; exact hk
    · obtain ⟨hne, hu, ho⟩ := ih i k hold hk
      have away : ∀ e ∈ b.entries, e.constant.index ≠ i := by
        intro e he eq
        have := List.lookup_eq_none_iff.mp hl (e.constant.index, e.constant.name)
          (List.mem_map_of_mem (f := fun e : Entry => (e.constant.index, e.constant.name)) he)
        simp [eq] at this
      have after_eq := VLean.TermAdmission.familyResult step
      subst after_eq
      exact ⟨hne, fun h => roleFacts_published (hu h) away, fun h => roleFacts_published (ho h) away⟩
  | @nested prior after p c shadow layout aux prev sources names privateNames authentic step ih =>
    intro i k hit hk
    rcases canonical_cons hit with ⟨hl, hm⟩ | ⟨hl, hold⟩
    · exfalso
      cases hm
    · obtain ⟨hne, hu, ho⟩ := ih i k hold hk
      have away : ¬ VLean.TermAdmission.NestedAgreements.NewIdx p i := by
        rintro (⟨e, he, eq⟩ | ⟨a, ha, eq⟩)
        · have := List.lookup_eq_none_iff.mp hl (e.constant.index, e.constant.name)
            (by simp only [Declaration.constants, VLean.Core.Families.Nested.PublicBlock.constants, List.map_append, List.mem_append,
              List.mem_map]; exact Or.inl ⟨e.constant, ⟨e, he, rfl⟩, rfl⟩)
          simp [eq] at this
        · have := List.lookup_eq_none_iff.mp hl (a.constant.index, a.constant.name)
            (by simp only [Declaration.constants, VLean.Core.Families.Nested.PublicBlock.constants, List.map_append, List.mem_append,
              List.mem_map]; exact Or.inr ⟨a.constant, ⟨a, ha, rfl⟩, rfl⟩)
          simp [eq] at this
      rw [step.publication]
      exact ⟨hne, fun h => roleFacts_nested (hu h) away, fun h => roleFacts_nested (ho h) away⟩


open VLean.FamilySoundness.NestedRelaxedAnnotationRoles (UnarySlot ParameterSlot annotationRoles_of_slots)
open VLean.FamilySoundness.NestedPublicIota (AnnotationRoles)
open VLean.Core.Families.Nested.PublicCheck (indexNames)
open VLean.TermAdmission (historyNames)

theorem roleNames_of_unary {k : ConLeche.Name} (hk : k = ConLeche.outParamName ∨ k = ConLeche.semiOutParamName) :
    k ∈ roleNames := by
  rcases hk with rfl | rfl <;> decide

theorem unarySlot_of_admits {xs : List Declaration} {Γ : Context} (hist : Admits xs Γ) {i : Nat}
    {k : ConLeche.Name} (hit : canonical xs i = some k)
    (hk : k = ConLeche.outParamName ∨ k = ConLeche.semiOutParamName) : UnarySlot Γ i :=
  (role_slots hist i k hit (roleNames_of_unary hk)).2.1 hk

theorem parameterSlot_of_admits {xs : List Declaration} {Γ : Context} (hist : Admits xs Γ) {i : Nat}
    (hit : canonical xs i = some ConLeche.optParamName) : ParameterSlot Γ i :=
  (role_slots hist i _ hit (by decide)).2.2 rfl

/-- **No `autoParam` index is canonical** at the current dispatcher: a matched point is one of the four
reserved wrappers, and `autoParam`'s declaration has no record. -/
theorem autoParam_not_canonical {xs : List Declaration} {Γ : Context} (hist : Admits xs Γ) {i : Nat} :
    canonical xs i ≠ some ConLeche.autoParamName :=
  fun hit => (role_slots hist i _ hit (by decide)).1 rfl

/-- **The annotation roles of the preceding history**, from the admission of the prefix alone: the role
slots are the published identities of the matched points (`role_slots`), the names are pinned, and the
`autoParam` role is vacant. -/
theorem annotationRoles_prefix {xs prior : List Declaration} {Γ₀ before : Context}
    (full : Admits xs Γ₀) (suffix : prior <:+ xs) (previous : Admits prior before)
    (aux : List ConLeche.Name) {env : ConLeche.Env}
    (agree : EnvironmentAgreement before.1 (historyNames xs aux) env)
    {r : ConLeche.Name → ConLeche.Name}
    (hr : ∀ i, r (indexNames.constant i) = (historyNames xs aux).constant i) :
    AnnotationRoles (Reserved.annotations (canonical prior)) r env.find? :=
  annotationRoles_of_slots full suffix aux agree hr
    (fun _ _ hk hrole => unarySlot_of_admits previous hk hrole)
    (fun _ hk => parameterSlot_of_admits previous hk)
    (fun _ hk => absurd hk (autoParam_not_canonical previous))

end VLean.FamilySoundness.NestedRelaxedRoleSlots
