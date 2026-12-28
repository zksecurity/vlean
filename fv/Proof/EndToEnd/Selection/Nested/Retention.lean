import Proof.EndToEnd.Selection.Nested.Replay

/-! Which names must survive selection for nested literals?

A full admitted history already supplies the types and arities for each
literal it checks. For projection it suffices to retain the Nat former for
natural literals and two definitions for strings. The type of String.ofList
names List and String. The original List constructors belong to the same
declaration as List, so retaining the former retains both. Char.ofNat supplies
Nat, and hence both of its constructors.

This argument concerns selection from an admitted history. It makes no
assumption about the axiom sets printed on the literal rows. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Selection.Nested
open Core Core.Families Core.Admission TermAdmission
open K.History (Admitted Assignment)
open FamilySoundness.NestedRelaxedRoleSlots (blockMatches_decode recNames_of_step)
open ConLeche (Name listName stringOfListName listNilName listConsName charOfNatName natName)
open private const_of_term from Proof.EndToEnd.Selection.Literal.Names
open private Stored stored from Proof.EndToEnd.Selection.Literal.History

variable {ds kept : List Declaration} {Γ Δ : Context} {i : Nat} {n : Name}
  {ids : Assignment} {log : J0.Log}

def Present (ds : List Declaration) (n : Name) : Prop :=
  ∃ i, (i, n) ∈ historyEntries ds

private theorem ofList_record : ∃ cv rhs,
    Reserved.generatedPoints.lookup stringOfListName = some (.definitionRecord cv rhs) ∧
      cv.type = .forallE (.app (.const listName [.zero]) (.const ConLeche.charName []))
        (.const ConLeche.stringName []) :=
  ⟨_, _, rfl, rfl⟩

private theorem ofList_type {h : Reserved.History} {d : Point}
    (name : d.name = stringOfListName) (matched : Reserved.pointMatches h d = true) :
    (∃ c, h c = some listName) ∧ ∃ c, h c = some ConLeche.stringName := by
  obtain ⟨cv, rhs, found, type⟩ := ofList_record
  have absent : Reserved.record stringOfListName = none := by decide
  have same : Reserved.namedTerm h cv.levelParams d.type = cv.type := by
    cases value : d.value <;>
      simp [Reserved.pointMatches, Reserved.generatedPointMatches, name, absent, found, value,
        Reserved.matchesType] at matched
    exact matched.1.2
  rw [type] at same
  cases shape : d.type <;> simp only [shape, Reserved.namedTerm, CoreSoundness.term,
    ConLeche.Expr.forallE.injEq, reduceCtorEq] at same
  rename_i a _
  cases a <;> simp only [CoreSoundness.term, ConLeche.Expr.app.injEq, reduceCtorEq, false_and] at same
  exact ⟨const_of_term (by decide) same.1.1, const_of_term (by decide) same.2⟩

private theorem Present.later {d : Declaration} (h : Present ds n) : Present (d :: ds) n :=
  h.imp fun _ => List.mem_append_right _

theorem ofList_dependencies (ok : Admits ds Γ)
    (present : (i, stringOfListName) ∈ historyEntries ds) :
    Present ds listName ∧ Present ds ConLeche.stringName := by
  have prot : stringOfListName ∈ Reserved.protectedNames := by decide
  induction ok with
  | empty => contradiction
  | @point prior before after d _ _ step ih =>
    rcases List.mem_append.mp present with now | old
    · have name : d.name = stringOfListName := (congrArg Prod.snd (List.mem_singleton.mp now)).symm
      cases step with
      | admit _ auth =>
        obtain ⟨⟨j,l⟩,⟨k,s⟩⟩ := ofList_type name (ReservedPointMatches.old_of_non_auto
          (by rw [name]; decide) (auth (name ▸ prot)))
        exact ⟨.later ⟨j, canonicalEntry l⟩, .later ⟨k, canonicalEntry s⟩⟩
    · exact (ih old).imp Present.later Present.later
  | @quotient prior before after d _ _ _ ih =>
    rcases List.mem_append.mp present with now | old
    · have ne (p : QuotientPackage.Part) : stringOfListName ≠ QuotientPackage.memberName p := by
        cases p <;> decide
      exact (ne d.part (congrArg Prod.snd (List.mem_singleton.mp now))).elim
    · exact (ih old).imp Present.later Present.later
  | @family prior before after b _ _ _ auth step ih =>
    rcases List.mem_append.mp present with now | old
    · obtain ⟨e, mem, eq⟩ := List.mem_map.mp now
      have name : e.constant.name = stringOfListName := congrArg Prod.snd eq
      exact (K.History.PublishedPins.family_name_exclusion step (auth e mem (name ▸ prot)) mem
        (name ▸ by decide)).elim
    · exact (ih old).imp Present.later Present.later
  | @nested prior before after q src w _ _ unprotected _ ih =>
    rcases List.mem_append.mp present with now | old
    · obtain ⟨c, mem, eq⟩ := List.mem_map.mp now
      have name : c.name = stringOfListName := congrArg Prod.snd eq
      exact (unprotected c mem (name ▸ prot)).elim
    · exact (ih old).imp Present.later Present.later

private def ListCtor (name : Name) : Prop := name = listNilName ∨ name = listConsName

private def ownsListCtors (id : Reserved.FamilyIdentity) : Bool :=
  id.former.1 == listName ||
    (!([listNilName, listConsName]).contains id.former.1 &&
      id.constructors.all (fun c => !([listNilName, listConsName]).contains c.1))

private theorem list_record {name : Name} {id : Reserved.FamilyIdentity}
    (found : Reserved.familyRecord name = some id ∨ Reserved.generatedFamilies.lookup name = some id) :
    ownsListCtors id = true := by
  rcases found with found | found
  · unfold Reserved.familyRecord at found
    dsimp only at found
    repeat' first | split at found | contradiction
    all_goals obtain rfl := Option.some.inj found.symm; subst_vars; decide
  · have check : Reserved.generatedFamilies.all (fun r => ownsListCtors r.2) = true := by decide
    obtain ⟨l,r,eq,_⟩ := List.lookup_eq_some_iff.mp found
    exact List.all_eq_true.mp check _ (eq ▸ List.mem_append_right l (.head r))

private theorem list_former {B : Families.Block} {roles : Roles} {ann : Nat → Option Nat}
    {before after : Context} {h : Reserved.History} (step : FamilyStep roles ann before B after)
    (matched : Reserved.blockMatches h B = true) {e : Entry} (member : e ∈ B.entries)
    (named : ListCtor e.constant.name) :
    ∃ j, (j, listName) ∈ (Declaration.family B).constants := by
  obtain ⟨m, id, only, found, former, size, ctor⟩ := blockMatches_decode matched
  have checked := list_record found
  simp only [ownsListCtors, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, Bool.not_eq_true',
    List.contains_eq_mem, decide_eq_false_iff_not, List.all_eq_true] at checked
  obtain ⟨m', mem, entry⟩ := K.History.Closure.entryMember member
  obtain rfl : m' = m := by simpa [only] using mem
  have hit : e.constant.name ∈ [listNilName, listConsName] := by simpa [ListCtor] using named
  rcases checked with same | ⟨absent,other⟩
  · obtain ⟨f,hf,eq⟩ := K.History.Closure.formerEntry mem
    exact ⟨_, List.mem_map.mpr ⟨f,hf,Prod.ext rfl
      ((congrArg Constant.name eq).trans (former.trans same))⟩⟩
  rcases entry with equal | recursor | ⟨c,hc,eq⟩
  · rw [equal, former] at hit
    exact (absent hit).elim
  · rw [recursor, recNames_of_step step m' mem] at hit
    simp [listNilName,listConsName] at hit
  · obtain ⟨k,get⟩ := List.mem_iff_getElem?.mp hc
    have lt : k < id.constructors.length := by rw [size]; exact (List.getElem?_eq_some_iff.mp get).1
    rw [eq] at hit
    change c.name ∈ _ at hit
    rw [ctor k c _ get (List.getElem?_eq_getElem lt)] at hit
    exact (other _ (List.getElem_mem lt) hit).elim

private theorem list_owner (ok : Admits ds Γ) (ctor : ListCtor n)
    (present : (i, n) ∈ historyEntries ds) :
    ∃ d ∈ ds, (i, n) ∈ d.constants ∧ ∃ j, (j, listName) ∈ d.constants := by
  have prot : n ∈ Reserved.protectedNames := by rcases ctor with rfl | rfl <;> decide
  induction ok with
  | empty => contradiction
  | @point prior before after d _ _ step ih =>
    rcases List.mem_append.mp present with now | old
    · have name : d.name = n := (congrArg Prod.snd (List.mem_singleton.mp now)).symm
      cases step with
      | admit _ auth =>
        apply False.elim
        apply K.History.PublishedPins.point_name_exclusion auth
        rw [name]
        rcases ctor with rfl | rfl <;> decide
    · obtain ⟨_,h,t⟩ := ih old
      exact ⟨_,.tail _ h,t⟩
  | @quotient prior before after d _ _ _ ih =>
    rcases List.mem_append.mp present with now | old
    · have ne (p : QuotientPackage.Part) : n ≠ QuotientPackage.memberName p := by
        rcases ctor with rfl | rfl <;> cases p <;> decide
      exact (ne d.part (congrArg Prod.snd (List.mem_singleton.mp now))).elim
    · obtain ⟨_,h,t⟩ := ih old
      exact ⟨_,.tail _ h,t⟩
  | @family prior before after b _ _ _ auth step ih =>
    rcases List.mem_append.mp present with now | old
    · refine ⟨_,.head _,now,?_⟩
      obtain ⟨e, mem, eq⟩ := List.mem_map.mp now
      have name : e.constant.name = n := congrArg Prod.snd eq
      exact list_former step (auth e mem (name ▸ prot)) mem (name ▸ ctor)
    · obtain ⟨_,h,t⟩ := ih old
      exact ⟨_,.tail _ h,t⟩
  | @nested prior before after q src w _ _ unprotected _ ih =>
    rcases List.mem_append.mp present with now | old
    · obtain ⟨c, mem, eq⟩ := List.mem_map.mp now
      have name : c.name = n := congrArg Prod.snd eq
      exact (unprotected c mem (name ▸ prot)).elim
    · obtain ⟨_,h,t⟩ := ih old
      exact ⟨_,.tail _ h,t⟩

private theorem typed_of_name (full : Admitted ids log ds Γ) (small : Admitted ids log kept Δ)
    (entry : (i, n) ∈ historyEntries ds) (name : Present kept n) : HasType Δ i := by
  obtain ⟨j, hit⟩ := name
  obtain rfl := same_slot full small entry hit
  exact (typeInHistory small.reaches _).mpr ⟨_, hit⟩

private theorem list_typed (full : Admitted ids log ds Γ) (small : Admitted ids log kept Δ)
    (inc : K.Projection ds kept) (list : Present kept listName)
    (ctor : ListCtor n) (entry : (i, n) ∈ historyEntries ds) : HasType Δ i := by
  obtain ⟨d,mem,here,j,former⟩ := list_owner full.reaches ctor entry
  have ty := typed_of_name full small (List.mem_flatMap.mpr ⟨d,mem,former⟩) list
  obtain ⟨other,there,replay⟩ := inc.retained full.reaches small.reaches ty mem ⟨_,former⟩
  rw [replay.constants] at here
  exact (typeInHistory small.reaches _).mpr ⟨_,List.mem_flatMap.mpr ⟨other,there,here⟩⟩

/-- Among projections of a history that pays for natural literals, retaining
the former is necessary and sufficient. -/
theorem nat_paid_iff_present (full : Admitted ids log ds Γ) (small : Admitted ids log kept Δ)
    (inc : K.Projection ds kept) (paid : Literal.NatPaid Γ.1) :
    Literal.NatPaid Δ.1 ↔ Present kept natName := by
  constructor
  · rintro ⟨i,_,_,pin,_⟩
    exact ⟨i,(pins_in_history small.reaches).1 pin⟩
  intro present
  obtain ⟨i,t,q,pin,read⟩ := paid
  have ty := typed_of_name full small ((pins_in_history full.reaches).1 pin) present
  have ag := inc.agreement full.reaches small.reaches
  exact ⟨i,t,q,(ag.natAddress i ty).trans pin,ag.constType _ _ _ _ ty read⟩

/-- Among projections of a history that pays for string literals, retaining
the two definitions is necessary and sufficient. -/
theorem string_paid_iff_present (full : Admitted ids log ds Γ) (small : Admitted ids log kept Δ)
    (inc : K.Projection ds kept) (paid : Literal.StringPaid Γ.1) :
    Literal.StringPaid Δ.1 ↔ Present kept stringOfListName ∧ Present kept charOfNatName := by
  constructor
  · rintro ⟨_,_,⟨a,_,pa,_⟩,_,_,⟨b,_,pb,_⟩⟩
    exact ⟨⟨a,(pins_in_history small.reaches).2 _ pa⟩,⟨b,(pins_in_history small.reaches).2 _ pb⟩⟩
  rintro ⟨ofList,ofNat⟩
  obtain ⟨list,str⟩ := ofList_dependencies small.reaches ofList.choose_spec
  obtain ⟨j,nat⟩ := (nat_char_of_charOfNat small.reaches ofNat.choose_spec).1
  obtain ⟨⟨i,t,q,pin,read⟩,slots,ol,nil,cons,onat⟩ := paid
  have common := FamilyTransfer.shared full.reaches full.reaches (fun _ mem => mem) inc small.reaches
  have ag := inc.agreement full.reaches small.reaches
  have ty := typed_of_name full small ((pins_in_history full.reaches).2 _ pin) str
  have slot {p : StringPin} {a : Nat} (h : StringSlot Γ.1 p a)
      (here : ∀ c, (c, Core.stringName p) ∈ historyEntries ds → HasType Δ c) :
      StringSlot Δ.1 p a := by
    obtain ⟨c,r,hpin,hread⟩ := h
    exact ⟨c,r,ag.stringConstant ⟨hpin,here c ((pins_in_history full.reaches).2 _ hpin),hread⟩⟩
  exact ⟨⟨i,t,q,(ag.stringAddress i ty).trans pin,ag.constType _ _ _ _ ty read⟩,
    nat_slots_move full small common nat slots,
    slot ol (fun _ h => typed_of_name full small h ofList),
    slot nil (fun _ h => list_typed full small inc list (.inl rfl) h),
    slot cons (fun _ h => list_typed full small inc list (.inr rfl) h),
    slot onat (fun _ h => typed_of_name full small h ofNat)⟩

/-- The selected history contains everything needed by nested literals if
both string conversion definitions remain. This also covers any natural
literals in the same block. -/
theorem replay_of_conversions {key : Swirl.OracleCircuit} {params : Array Swirl.F}
    {p : Core.Families.Nested.PublicBlock}
    (env : SelectionSetup key params log ids) (full : Admitted ids log ds Γ)
    (selected : Selection ds kept Δ) (mem : Declaration.nested p ∈ ds)
    (fresh : ∀ c ∈ p.constants, Fresh Δ c.index) (terms : BlockTerms (HasType Δ) p)
    (ofList : Present kept stringOfListName) (ofNat : Present kept charOfNatName) :
    ∃ Θ, Selection ds (.nested p :: kept) Θ := by
  have small := selected.projection.admitted full env.rules.retain selected.admitted
  have nat := (nat_char_of_charOfNat small.reaches ofNat.choose_spec).1
  have move (e : VLean.Expr) (safe : Literal.Safe Γ.1 e) : Literal.Safe Δ.1 e := by
    induction e <;> simp only [Literal.Safe] at *
    case natLit => exact (nat_paid_iff_present full small selected.projection safe).mpr nat
    case strLit =>
      exact (string_paid_iff_present full small selected.projection safe).mpr ⟨ofList,ofNat⟩
    all_goals tauto
  have source := stored full.reaches (.nested p) mem
  exact replay_of_safe env full selected mem fresh terms
    (fun c hc => move _ (source.1 c hc)) (fun r hr k hk => move _ (source.2 r hr k hk))

end VLean.EndToEnd.Selection.Nested

#print axioms VLean.EndToEnd.Selection.Nested.ofList_dependencies
#print axioms VLean.EndToEnd.Selection.Nested.nat_paid_iff_present
#print axioms VLean.EndToEnd.Selection.Nested.string_paid_iff_present
#print axioms VLean.EndToEnd.Selection.Nested.replay_of_conversions
