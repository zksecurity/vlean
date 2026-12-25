import Proof.EndToEnd.Selection.Nested.Compare

/-! Consumed annotations over two role columns. The right side of a consumed
annotation is a binder domain of a stored constructor type, at the levels and
parameters of the rule. A plain rule uses variables as parameters, so these
domains mention only constants of that type. Columns with the same roles at
those constants give the same readings. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Selection.Nested
open Core Core.Families Core.Families.Nested.PublicCheck

variable {Q Q' : ConLeche.Name → Prop} {e b : ConLeche.Expr} {xs : List ConLeche.Expr}
  {ann ann' : Nat → Option Nat}

theorem Fits.mono (sub : ∀ c, Q c → Q' c) (h : Fits Q e) : Fits Q' e := by
  induction e
  case const => exact sub _ h
  case lit l => cases l <;> exact sub _ h
  all_goals simp only [Fits] at *
  all_goals grind

theorem Fits.lift {n k : Nat} (h : Fits Q e) : Fits Q (e.liftLooseBVars n k) := by
  induction e generalizing k <;> simp only [ConLeche.Expr.liftLooseBVars]
  case bvar => split <;> trivial
  case app hf ha => exact ⟨hf h.1, ha h.2⟩
  case lam ha hb => exact ⟨ha h.1, hb h.2⟩
  case forallE ha hb => exact ⟨ha h.1, hb h.2⟩
  case letE ht hx hb => exact ⟨ht h.1, hx h.2.1, hb h.2.2⟩
  case proj ih => exact ih h
  all_goals exact h

theorem Fits.instLift {k : Nat} (h : Fits Q e) (all : ∀ x ∈ xs, Fits Q x) :
    Fits Q (e.instantiateLift xs k) := by
  induction e generalizing k <;> simp only [ConLeche.Expr.instantiateLift]
  case bvar =>
    split
    · trivial
    · split
      · exact (all _ (List.getElem_mem _)).lift
      · trivial
  case app hf ha => exact ⟨hf h.1, ha h.2⟩
  case lam ha hb => exact ⟨ha h.1, hb h.2⟩
  case forallE ha hb => exact ⟨ha h.1, hb h.2⟩
  case letE ht hx hb => exact ⟨ht h.1, hx h.2.1, hb h.2.2⟩
  case proj ih => exact ih h
  all_goals exact h

/-- The binder domains and the body of a telescope that fits. -/
theorem Fits.strip {n : Nat} (h : Fits Q e) (run : e.stripPis n = some (xs, b)) :
    (∀ x ∈ xs, Fits Q x) ∧ Fits Q b := by
  induction n generalizing e xs with
  | zero =>
    cases run
    exact ⟨nofun, h⟩
  | succ n ih =>
    cases e with
    | forallE t r =>
      obtain ⟨⟨ys, c⟩, tail, eq⟩ := Option.map_eq_some_iff.mp run
      cases eq
      obtain ⟨all, body⟩ := ih h.2 tail
      exact ⟨List.forall_mem_cons.mpr ⟨h.1, all⟩, body⟩
    | _ => cases run

/-- The field domains that a plain rule reads through its constructor. -/
theorem Fits.plainFields {cvj : ConLeche.ConstantVal} {np major pre : Nat} {rl : ConLeche.RecRule}
    {parts : ConLeche.IotaParts} (h : Fits Q cvj.type) (plain : rl.fire = .plain)
    (run : ConLeche.iotaPartsAt cvj np major pre rl = some parts) :
    ∀ x ∈ parts.fieldDoms, Fits Q x := by
  unfold ConLeche.iotaPartsAt at run
  obtain ⟨⟨_, body⟩, outer, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨doms, concl⟩, inner, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨_, _, run⟩ := Option.bind_eq_some_iff.mp run
  cases run
  have opened : Fits Q body := (h.levels.strip outer).2
  refine ((opened.instLift fun x mem => ?_).strip inner).1
  simp only [ConLeche.RecRule.iotaParams, plain, List.mem_reverse, List.mem_map] at mem
  obtain ⟨_, _, rfl⟩ := mem
  trivial

/-! ## The readings -/

/-- The second column has every role of the first one at the names in `Q`. -/
abbrev RolesMove (Q : ConLeche.Name → Prop) (ann ann' : Nat → Option Nat) : Prop :=
  ∀ i n, Q (indexNames.constant i) → ann i = some n → ann' i = some n

theorem annotation_move (roles : RolesMove Q ann ann') {s c : ConLeche.Expr}
    (h : AnnotationEqAt ann s c) (fits : Fits Q c) : AnnotationEqAt ann' s c := by
  induction h with
  | levels c same => exact .levels s c same
  | unary a slot u role _ ih => exact .unary s a slot u (roles _ _ fits.1 role) (ih fits.2)
  | binary a x slot u role _ ih =>
    exact .binary s a x slot u (roles _ _ fits.1.1 role) (ih fits.1.2)

theorem annotationList_move (roles : RolesMove Q ann ann') {ss cs : List ConLeche.Expr}
    (h : AnnotationListAt ann ss cs) (fits : ∀ c ∈ cs, Fits Q c) : AnnotationListAt ann' ss cs :=
  ⟨h.1, fun i s c left right =>
    annotation_move roles (h.2 i s c left right) (fits c (List.mem_of_getElem? right))⟩

/-- **The relation of the two readings of a rule**, at a constructor type that
mentions only names in `Q`. -/
theorem iotaRelation_move (roles : RolesMove Q ann ann') {cvj cv : ConLeche.ConstantVal}
    {np major pre : Nat} {rl : ConLeche.RecRule} {minor ctor : ConLeche.IotaParts}
    (fits : Fits Q cvj.type) (read : ConLeche.iotaPartsAt cvj np major pre rl = some ctor)
    (h : IotaRelationAt ann cvj np cv rl minor ctor) :
    IotaRelationAt ann' cvj np cv rl minor ctor := by
  obtain ⟨idx, us, params, fields⟩ := h
  refine ⟨idx, us, params, fields.imp_right ?_⟩
  rintro ⟨plain, ⟨rd, pd, r, p, left, right, listed⟩, doms⟩
  exact ⟨plain, ⟨rd, pd, r, p, left, right,
      annotationList_move roles listed (fits.levels.strip right).1⟩,
    annotationList_move roles doms (fits.plainFields plain read)⟩

end VLean.EndToEnd.Selection.Nested

#print axioms VLean.EndToEnd.Selection.Nested.iotaRelation_move
