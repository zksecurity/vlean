import Proof.EndToEnd.Selection.Nested.View
import Proof.EndToEnd.Selection.Nested.Auxiliary
import Proof.EndToEnd.Selection.Nested.Infer
import Proof.EndToEnd.Selection.Nested.Literals
import Proof.EndToEnd.Selection.Nested.Iota.Annotations
import Proof.K.Family.Annotations.Pinned

/-! The iota readings of a nested block over the selected context. The
constructor of a rule is a constant of the block or a constructor of a
retained family, so both installed views give the same record. The stored type
mentions only constants of the block and slots typed in the selected context.
The history of the prefix gives no role to a constant of the block. At a slot
typed in both histories the roles are those of the committed addresses. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Selection.Nested
open Swirl Core Core.Admission TermAdmission
open Core.Families (Context)
open Core.Families.Nested (PublicBlock)
open Core.Families.Nested.PublicCheck (RelaxedWitness RelaxedCertificate RulePartsAt indexNames encode shape)
open CoreSoundness.Locality (Kept)
open K.History (Assignment Admitted)
open K.History.Projection (typed_iff)
open K.Family.Annotations (annotations_untyped)
open K.Family.DirectBatch (pinned_agrees)

variable {key : OracleCircuit} {params : Array F} {log : J0.Log} {ids : Assignment}
  {prior kept : List Declaration} {Γ Δ after : Context} {p : PublicBlock}
  {src : Core.Families.Nested.PublicCheck.Sources Γ (sourceGroups prior)}
  {dst : Core.Families.Nested.PublicCheck.Sources Δ (sourceGroups kept)}
  {w : RelaxedWitness}

/-- If a name is the name of a slot, then the slot is in scope. Literal names
are free, since an annotation reads only slots. -/
def ScopeName (Δ : Context) (p : PublicBlock) (c : ConLeche.Name) : Prop :=
  ∀ i, c = indexNames.constant i → Scope (HasType Δ) p i

theorem scope_available {c : ConLeche.Name} (h : AvailableName Δ p c) : ScopeName Δ p c := by
  rintro i rfl
  exact name_slot.mp h

theorem scope_encode {e : VLean.Expr} {ps : List ConLeche.Name}
    (h : Kept (Scope (HasType Δ) p) e) : Fits (ScopeName Δ p) (encode ps e) := by
  unfold encode
  induction e <;> simp_all [CoreSoundness.term, CoreSoundness.declarationNames, Kept, Fits, ScopeName,
    indexNames, ConLeche.natName, ConLeche.stringName]

/-! ## The constructor of a rule -/

/-- A constructor of a source group is typed. -/
private theorem source_ctor (small : Admits kept Δ) {g : Core.Families.Nested.SourceGroup}
    {m : Core.Families.Nested.SourceMember} {k : Core.Families.Constant} (group : g ∈ sourceGroups kept)
    (member : m ∈ g.members) (ctor : k ∈ m.ctors) : HasType Δ k.index := by
  obtain ⟨d, retained, eq⟩ := List.mem_filterMap.mp group
  refine (typed_iff small _).mpr ⟨d, retained, ?_⟩
  cases d with
  | point | quotient => cases eq
  | family b =>
    cases eq
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp member
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ctor
    obtain ⟨e, he, same⟩ := K.History.Closure.ctorEntry hx hc
    exact K.History.Projection.owns_family.mpr ⟨e, he, congrArg (·.index) same⟩
  | nested q =>
    cases eq
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp member
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ctor
    obtain ⟨e, he, same⟩ := K.History.Closure.ctorEntry hx hc
    exact K.History.Projection.owns_nested.mpr
      ⟨_, List.mem_append_left _ (List.mem_map_of_mem he), congrArg (·.index) same⟩

private theorem own_ctor {m : Core.Families.Member} {k : Core.Families.Constructor}
    (member : m ∈ p.original.members) (ctor : k ∈ m.ctors) : k.toConstant ∈ p.constants := by
  obtain ⟨e, he, same⟩ := K.History.Closure.ctorEntry member ctor
  exact List.mem_append_left _ (List.mem_map.mpr ⟨e, he, same⟩)

/-- The same constants pushed on both views keep the agreement. -/
private theorem push_find (view : ViewMoves (AvailableName Δ p) src.environment dst.environment)
    (L : List ConLeche.ConstantInfo) (T : List ConLeche.ProjTable) {c : ConLeche.Name}
    (available : AvailableName Δ p c) :
    (dst.environment.pushDelta L T).find? c = (src.environment.pushDelta L T).find? c := by
  have same := view.find c available
  simp only [ConLeche.Env.find?] at same
  simp only [ConLeche.Env.find?, ConLeche.Env.pushDelta, List.find?_append, same]

/-- A constructor that the block pushes has the type of a constant of the block. -/
private theorem pushed_ctor {s : ConLeche.Level} {cvj : ConLeche.ConstantVal} {np nf : Nat}
    {parent : ConLeche.Name}
    (mem : .ctorInfo cvj np nf parent ∈ ConLeche.blockConstants (shape p s)) :
    ∃ k ∈ p.constants, ∃ ps, cvj.type = encode ps k.type := by
  rcases List.mem_append.mp mem with mem | recursor
  · rcases List.mem_append.mp mem with former | ctor
    · obtain ⟨_, _, eq⟩ := List.mem_map.mp former
      cases eq
    · obtain ⟨group, listed, inner⟩ := List.mem_flatMap.mp ctor
      obtain ⟨ms, shaped, rfl⟩ := List.mem_map.mp listed
      obtain ⟨m, member, rfl⟩ := List.mem_map.mp shaped
      obtain ⟨c, hc, eq⟩ := List.mem_map.mp inner
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hc
      cases eq
      exact ⟨_, own_ctor member hk, _, rfl⟩
  · exfalso
    generalize (shape p s).recs = rs at recursor
    induction rs with
    | nil => cases recursor
    | cons r rs ih =>
      rcases List.mem_cons.mp recursor with eq | rest
      · cases eq
      · exact ih rest

/-- The type of a constructor found at an available name. -/
private theorem found_fits (view : ViewMoves (AvailableName Δ p) src.environment dst.environment)
    (terms : BlockTerms (HasType Δ) p) {s : ConLeche.Level} {T : List ConLeche.ProjTable}
    {c : ConLeche.Name} {cvj : ConLeche.ConstantVal} {np nf : Nat} {parent : ConLeche.Name}
    (available : AvailableName Δ p c)
    (found : (src.environment.pushDelta (ConLeche.blockConstants (shape p s)) T).find? c =
      some (.ctorInfo cvj np nf parent)) : Fits (ScopeName Δ p) cvj.type := by
  simp only [ConLeche.Env.find?, ConLeche.Env.pushDelta, List.find?_append] at found
  rcases Option.or_eq_some_iff.mp found with own | ⟨_, old⟩
  · obtain ⟨k, inside, ps, eq⟩ := pushed_ctor (List.mem_reverse.mp (List.mem_of_find?_eq_some own))
    rw [eq]
    exact scope_encode (terms.types k inside)
  · exact (view.type c _ available old).mono fun _ => scope_available

/-! ## The roles -/

/-- A role of the prefix at a slot in scope is a role of the selected history. -/
theorem roles_move (env : SelectionSetup key params log ids) (old : Admitted ids log prior Γ)
    (small : Admitted ids log kept Δ) (fresh : ∀ c ∈ p.constants, Fresh Γ c.index) :
    RolesMove (ScopeName Δ p) (Reserved.annotations (canonical prior))
      (Reserved.annotations (canonical kept)) := by
  intro i n scope role
  have typed : HasType Γ i := by
    by_contra untyped
    rw [annotations_untyped old.reaches untyped] at role
    cases role
  rcases scope i rfl with here | ⟨c, own, rfl⟩
  · rw [← pinned_agrees env.rules.named small here, pinned_agrees env.rules.named old typed]
    exact role
  · obtain ⟨u, t, q, type⟩ := typed
    exact (fresh c own u t q type).elim

/-- **The iota readings of the block over the selected context.** This is the
field `iota` of the certificate. -/
theorem iota_move (env : SelectionSetup key params log ids) (old : Admitted ids log prior Γ)
    (small : Admitted ids log kept Δ)
    (cert : RelaxedCertificate (Reserved.roles (canonical prior)) (Reserved.annotations (canonical prior))
      (sourceGroups prior) Γ p src w after)
    (view : ViewMoves (AvailableName Δ p) src.environment dst.environment)
    (terms : BlockTerms (HasType Δ) p)
    (aux : ∀ a ∈ p.auxiliary, ∃ g ∈ sourceGroups kept, ∃ m ∈ g.members, ∃ dom body us args,
      PiTail a.constant.type (p.recPrefix + a.numIndices) (.pi dom body) ∧
      Spine dom (.const m.former.index us) args ∧
      m.former.index ∉ p.original.members.map (·.former.index) ∧
      a.rules.map (·.ctor) = m.ctors.map (·.index) ∧
      ∀ (j : Nat) row k, a.rules[j]? = some row → m.ctors[j]? = some k →
        ∃ q, Δ.2.ctorData k.index g.numParams row.numFields q) :
    ∀ rc ∈ (shape p w.sort).recs, ∀ (i : Nat) rl, rc.rules[i]? = some rl →
      RulePartsAt (Reserved.annotations (canonical kept))
        ((dst.environment.pushDelta (ConLeche.blockConstants (shape p w.sort)) w.tables).find?)
        rc.cvR rc.mI rc.rP i { rl with fire := ConLeche.recFire (shape p w.sort) rc } := by
  intro rc hrc i rl hrl
  obtain ⟨cvj, np, nf, parent, minor, ctor, left, found, right, related⟩ :=
    (cert.iota rc hrc i rl hrl).parts
  have available : AvailableName Δ p rl.ctor := by
    obtain ⟨⟨r, n⟩, listed, rfl⟩ := List.mem_map.mp hrc
    obtain ⟨row, inside, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? hrl)
    refine name_slot.mpr ?_
    rcases List.mem_append.mp (List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp listed)) with
      own | auxiliary
    · obtain ⟨m, member, rfl⟩ := List.mem_map.mp own
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp inside
      exact .inr ⟨_, own_ctor member hk, rfl⟩
    · obtain ⟨g, group, m, member, _, _, _, _, _, _, _, ctors, _⟩ := aux r auxiliary
      have listed : row.ctor ∈ m.ctors.map (·.index) := ctors ▸ List.mem_map.mpr ⟨row, inside, rfl⟩
      obtain ⟨k, hk, same⟩ := List.mem_map.mp listed
      have typed := source_ctor small.reaches group member hk
      rw [same] at typed
      exact .inl typed
  exact ⟨cvj, np, nf, parent, minor, ctor, left, (push_find view _ _ available).trans found, right,
    iotaRelation_move (roles_move env old small fun c hc => (cert.fresh.2 c hc).2)
      (found_fits view terms available found) right related⟩

end VLean.EndToEnd.Selection.Nested

#print axioms VLean.EndToEnd.Selection.Nested.roles_move
#print axioms VLean.EndToEnd.Selection.Nested.iota_move
