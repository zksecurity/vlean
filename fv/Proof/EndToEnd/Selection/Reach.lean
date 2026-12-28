import Proof.EndToEnd.Selection.Rename
import Proof.EndToEnd.Selection.Reach.Occurs

/-! The declarations that the claim reaches are located in the selected history.

The proof is by contradiction, for one written name at a time. Suppose that the
declaration of a name has no typed address in the selected context. Then the
agreement of the shared names does not constrain any value equal to this name.
So the renaming can avoid the name. A match under this renaming gives a record
that does not write the name.

This argument does not apply to the names that a declaration needs but does not
write. These are the names behind literals, and the equality and constructor of
the quotient package. They stay as a premise. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Selection
open Swirl Core.Admission TermAdmission TermAdmission.PublicRename
open Core.Families (Context)
open J0.Encoding (logOf)
open Encoder (addressName DependsOn Refers pointTag)
open K.History
open private declNames resolveClaim from Proof.EndToEnd.Encoder

variable {key : OracleCircuit} {params : Array F} {log : J0.Log} {ids : Assignment}
  {p : Equiv.Perm Block} {seen : Finset Block} {ds kept : List Declaration} {Γ Δ : Context}
  {bound : List J0.Digest} {c : Claim} {e : K.Entry} {names : ConLeche.Name → ConLeche.Name}
  {d d' : ConLeche.Declaration} {n : ConLeche.Name}

/-- The renaming with its values at `n` moved to the anonymous name. -/
def avoid (n : ConLeche.Name) (names : ConLeche.Name → ConLeche.Name) :
    ConLeche.Name → ConLeche.Name :=
  open Classical in fun m => if names m = n then .anonymous else names m

theorem avoid_of_ne {m : ConLeche.Name} (h : names m ≠ n) : avoid n names m = names m := by
  classical exact ite_eq_right h

theorem avoid_ne (named : n ≠ .anonymous) (m : ConLeche.Name) : avoid n names m ≠ n := by
  classical
  unfold avoid
  split
  · exact named.symm
  · assumption

/-- If the declaration of `n` is not located, no shared slot has the name `n`. -/
theorem shared_avoid (small : Admitted ids log kept Δ)
    (shared : SharedNames log c ids.slot kept names)
    (owns : n ∈ d'.constants.map (·.name)) (off : ¬ Located ids log c Δ d') :
    SharedNames log c ids.slot kept (avoid n names) := by
  intro z m mem context
  have same := shared mem context
  refine (avoid_of_ne ?_).trans same
  intro eq
  exact off ⟨z, context, same.symm.trans eq ▸ owns, (typeInHistory small.reaches _).mpr ⟨m, mem⟩⟩

/-- An edge out of an ordinary declaration comes from its type or from a
committed body. -/
private theorem point_edge {tag : F} (kind : pointTag d = some tag) (dep : DependsOn d n) :
    ∃ x, (x = (Encoder.pointHeader d).type ∨ x ∈ Encoder.pointBodies d) ∧ Refers x n ∧
      (Literal n x → Implicit n d) := by
  cases dep with
  | axiomType h | thmType h => exact ⟨_, .inl rfl, h, id⟩
  | defnType h | opaqueType h => exact ⟨_, .inl rfl, h, .inl⟩
  | defnValue h | opaqueValue h => exact ⟨_, .inr (List.mem_singleton_self _), h, .inr⟩
  | quotType | quotEq | quotMk | block => cases kind

/-- **One dependency edge.** Let `d` be a located declaration of the context, and
let `d'` declare a name on which `d` depends. Then `d'` is located, if the edge
is not implicit or if the premise covers it. -/
theorem located_of_dependsOn (env : SelectionSetup key params log ids)
    (small : Admitted ids log kept Δ) (eq : names ConLeche.eqName = ConLeche.eqName)
    (shared : SharedNames log c ids.slot kept names)
    (mem : d ∈ c.context) (loc : Located ids log c Δ d) (mem' : d' ∈ c.context)
    (dep : DependsOn d n) (owns : n ∈ d'.constants.map (·.name))
    (implicit : Implicit n d → Located ids log c Δ d') : Located ids log c Δ d' := by
  by_contra off
  have written : ¬ Implicit n d := fun h => off (implicit h)
  obtain ⟨z, context, label, used⟩ := loc
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, run, resolved, built, _⟩ := id context
  have res := Encoder.resolveClaim_resolved resolved
  have named : n ≠ .anonymous := by
    obtain ⟨k, has, rfl⟩ := List.mem_map.mp owns
    exact (res.fresh d' mem' _ (res.declares d' mem' k has)).1
  have shared' : SharedNames log c ids.slot kept (avoid n names) :=
    shared_avoid small shared owns off
  have image := avoid_ne (names := names) named
  have point {tag : F} (kind : pointTag d = some tag) : False := by
    obtain ⟨q, source⟩ := point_source env.setup.good small shared' mem kind context label used
    obtain ⟨x, place, refers, literal⟩ := point_edge kind dep
    refine written (literal ((writes_or_literal refers).resolve_left ?_))
    rcases place with rfl | body
    · rw [← source.agrees.type]
      exact not_writes_term (fun _ => image _) _
    · rw [← source.bodies] at body
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp body
      exact not_writes_term (fun _ => image _) _
  cases d with
  | axiomDecl | defnDecl | thmDecl | opaqueDecl => exact point rfl
  | indDecl cs np =>
    have matched := family_dependency env.layout env.setup env.rules.packages env.rules.retain
      small shared' mem context label used
    cases dep with
    | block has refers outside =>
      obtain ⟨src, _, same⟩ := matched _ has
      exact written ⟨outside, _, has, infoLiteral_of_match same image refers⟩
  | quotDecl kind cv =>
    have notEq : n ≠ ConLeche.eqName := fun h => written (.inl h)
    have fixed : avoid n names ConLeche.eqName = ConLeche.eqName :=
      (avoid_of_ne (by rw [eq]; exact notEq.symm)).trans eq
    obtain ⟨src, _, same⟩ := quotient_dependency env.setup small env.rules.named shared' fixed
      mem context label used _ (List.mem_singleton_self _)
    cases dep with
    | quotEq => exact notEq rfl
    | quotMk => exact written (.inr (.inl ⟨rfl, rfl⟩))
    | quotType refers =>
      refine written (.inr (.inr ((writes_or_literal refers).resolve_left ?_)))
      obtain ⟨_, each⟩ := run.quotient_package env.setup.good env.setup.functional resolved built
      obtain ⟨pin, _⟩ := each mem
      have off := not_writes_type same image
      rw [ConLeche.quotAt] at off
      intro h
      apply off
      rw [pin] at h ⊢
      cases kind <;> exact writes_instantiate.mpr h

/-- **An edge out of the target type.** -/
theorem located_of_target (env : SelectionSetup key params (logOf p seen) ids)
    (small : Admitted ids (logOf p seen) kept Δ) (used : HasType Δ (ids.slot e.address))
    (statement : StatementOpening p seen c e)
    (label : names (ids.name (ids.slot e.address)) = c.target.name)
    (shared : SharedNames (logOf p seen) c ids.slot kept names) (mem : d' ∈ c.context)
    (refers : Refers c.target.type n) (owns : n ∈ d'.constants.map (·.name))
    (implicit : Literal n c.target.type → Located ids (logOf p seen) c Δ d') :
    Located ids (logOf p seen) c Δ d' := by
  by_contra off
  obtain ⟨_, _, _, _, _, _, _, _, run, _⟩ := id statement
  obtain ⟨_, _, _, res, _⟩ := run.resolved
  obtain ⟨k, has, own⟩ := List.mem_map.mp owns
  obtain ⟨named, notTarget, _⟩ := res.fresh d' mem n (own ▸ res.declares d' mem k has)
  obtain ⟨src, _, same⟩ := statement.published_target env.setup.good ids.distinct small.recorded
    small.reaches (by obtain ⟨_, _, _, typed⟩ := used; exact fun fresh => fresh _ _ _ typed)
    ((avoid_of_ne (label ▸ notTarget.symm)).trans label)
    (shared_avoid small shared owns off)
  exact off (implicit ((writes_or_literal refers).resolve_left
    (not_writes_type same (avoid_ne named))))

/-- The target type, or a located declaration that the claim reaches, depends
on the name without writing it. -/
def ImplicitlyUsed (ids : Assignment) (log : J0.Log) (c : Claim) (Δ : Context)
    (n : ConLeche.Name) : Prop :=
  Literal n c.target.type ∨
    ∃ d, Encoder.Reachable c d ∧ Located ids log c Δ d ∧ Implicit n d

theorem ImplicitlyUsed.listed (h : ImplicitlyUsed ids log c Δ n) : n ∈ implicitNames := by
  rcases h with h | ⟨_, _, _, h⟩
  exacts [h.listed, h.listed]

/-- In a resolved context, a declaration contributes a record for each name that
it declares. -/
private theorem constant_of_declared {order : List ConLeche.Declaration}
    (resolved : resolveClaim c = some order)
    (quotient : ∀ {kind cv}, ConLeche.Declaration.quotDecl kind cv ∈ c.context →
      cv = (ConLeche.quotPin kind).toConstantVal)
    (mem : d ∈ c.context) (owns : n ∈ declNames d) : n ∈ d.constants.map (·.name) := by
  cases d with
  | axiomDecl cv =>
    obtain ⟨_, _, permitted⟩ := Encoder.Resolved.permitted resolved mem
    rw [Encoder.permitted_constants permitted]
    exact owns
  | defnDecl cv v hint =>
    rw [ConLeche.Declaration.constants]
    split <;> exact owns
  | thmDecl | opaqueDecl | indDecl => exact owns
  | quotDecl kind cv =>
    rw [List.mem_singleton.mp owns, quotient mem]
    exact List.mem_singleton.mpr (ConLeche.Verify.atLps_name _ _).symm

/-- **Every reachable declaration is located, if the implicit edges are.** The
premise is used only at a name on which the target or a located declaration
depends implicitly. -/
theorem located_of_implicit (selected : Selection ds kept Δ)
    (env : SelectionSetup key params (logOf p seen) ids) (checks : Checks key)
    (full : Admitted ids (logOf p seen) ds Γ)
    (archive : Archive key params (logOf p seen) ids bound ds kept Δ)
    (used : HasType Δ (ids.slot e.address)) (statement : StatementOpening p seen c e)
    (implicit : ∀ d ∈ c.context, ∀ n ∈ d.constants.map (·.name),
      ImplicitlyUsed ids (logOf p seen) c Δ n → Located ids (logOf p seen) c Δ d) :
    ∀ d, Encoder.Reachable c d → Located ids (logOf p seen) c Δ d := by
  have small := selected.projection.admitted full env.rules.retain selected.admitted
  obtain ⟨ρ, eq, _, target, shared⟩ := archive.renaming selected env checks full statement
  obtain ⟨_, _, _, _, _, _, _, _, run, _⟩ := id statement
  obtain ⟨_, _, _, _, resolved, built, _⟩ := run.resolved
  obtain ⟨_, each⟩ := run.quotient_package env.setup.good env.setup.functional resolved built
  have declared {d n} (mem : d ∈ c.context) (owns : n ∈ declNames d) :=
    constant_of_declared resolved (fun inside => (each inside).1) mem owns
  intro d reach
  induction reach with
  | root mem dep owns =>
    have owns := declared mem owns
    exact located_of_target env small used statement target shared mem
      ((Encoder.mem_exprDeps.mp dep).resolve_left List.not_mem_nil) owns
      fun h => implicit _ mem _ owns (.inl h)
  | step source mem dep owns loc =>
    have owns := declared mem owns
    exact located_of_dependsOn env small eq shared source.mem loc mem
      (Encoder.mem_declDeps.mp dep) owns
      fun h => implicit _ mem _ owns (.inr ⟨_, source, loc, h⟩)

/-- **Every reachable declaration is located, if the pins are.** The arguments
are those of `Archive.matching`, with the premise `located` only at the names
that a declaration can use implicitly. -/
theorem located_of_pins (selected : Selection ds kept Δ)
    (env : SelectionSetup key params (logOf p seen) ids) (checks : Checks key)
    (full : Admitted ids (logOf p seen) ds Γ)
    (archive : Archive key params (logOf p seen) ids bound ds kept Δ)
    (_free : ∀ i, ids.name i ≠ ConLeche.sorryAxName) (used : HasType Δ (ids.slot e.address))
    (statement : StatementOpening p seen c e)
    (pins : ∀ d ∈ c.context, ∀ n ∈ d.constants.map (·.name),
      n ∈ [ConLeche.eqName, ConLeche.quotMkName, ConLeche.natName, ConLeche.stringName,
        ConLeche.stringOfListName, ConLeche.listNilName, ConLeche.listConsName, ConLeche.charName,
        ConLeche.charOfNatName] → Located ids (logOf p seen) c Δ d) :
    ∀ d, Encoder.Reachable c d → Located ids (logOf p seen) c Δ d :=
  located_of_implicit selected env checks full archive used statement
    fun d mem n owns h => pins d mem n owns h.listed

end VLean.EndToEnd.Selection

#print axioms VLean.EndToEnd.Selection.located_of_dependsOn
#print axioms VLean.EndToEnd.Selection.located_of_target
#print axioms VLean.EndToEnd.Selection.located_of_implicit
#print axioms VLean.EndToEnd.Selection.located_of_pins
