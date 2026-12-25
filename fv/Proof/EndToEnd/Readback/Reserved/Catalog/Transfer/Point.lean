import Proof.EndToEnd.Readback.Reserved.Catalog.Transfer.Terms

/-! The type and value of every reserved point mention only declarations of
the catalog, including the owners of projections. -/
set_option autoImplicit false
namespace VLean.EndToEnd.ReservedNames.Catalog
open Core Core.Admission TermAdmission
open K.History (Assignment Admitted)
open K.History.Batch (TypedPoint)

private def inScope (e : ConLeche.Expr) : Bool := within scope.contains e

private def pointOk : Reserved.PointIdentity → Bool
  | .axiomRecord cv | .theoremRecord cv => inScope cv.type
  | .definitionRecord cv v | .opaqueRecord cv v => inScope cv.type && inScope v

private def declarationOk : ConLeche.Declaration → Bool
  | .axiomDecl cv | .thmDecl cv _ => inScope cv.type
  | .defnDecl cv v _ | .opaqueDecl cv v => inScope cv.type && inScope v
  | _ => true

private theorem generated : Reserved.generatedPoints.all (fun e => pointOk e.2) = true := by
  decide +kernel

private theorem generated_ok {name : ConLeche.Name} {id : Reserved.PointIdentity}
    (found : Reserved.generatedPoints.lookup name = some id) : pointOk id = true := by
  obtain ⟨l, r, eq, _⟩ := List.lookup_eq_some_iff.mp found
  exact List.all_eq_true.mp generated _ (eq ▸ List.mem_append_right l (.head r))

private theorem record_ok {name : ConLeche.Name} {d : ConLeche.Declaration}
    (found : Reserved.record name = some d) : declarationOk d = true := by
  unfold Reserved.record at found
  dsimp only at found
  split at found <;> try split at found <;> try split at found <;> try split at found
  all_goals first
    | (obtain rfl := Option.some.inj found.symm; rfl)
    | contradiction

variable {ids : Assignment} {log : J0.Log} {ds : List Declaration}
  {Γ : Core.Families.Context} {q : Core.Admission.Point}

/-- A typed point that matches its record over the names of all slots also
matches it over the canonical names of the earlier history. -/
theorem Covered.point (covered : Covered ds) (admitted : Admitted ids log ds Γ)
    (typed : TypedPoint Γ q) (matched : Reserved.pointMatches (AllNamed ids) q = true) :
    Reserved.pointMatches (canonical ds) q = true := by
  have agree : ∀ i, HasType Γ i →
      scope.contains ((AllNamed ids i).getD .anonymous) = true →
      AllNamed ids i = canonical ds i :=
    fun i known inside => covered.typed admitted known (List.contains_iff_mem.mp inside)
  have type {cv : ConLeche.ConstantVal} (inside : inScope cv.type = true) :
      Reserved.matchesType (AllNamed ids) ⟨q.index, q.name, q.type⟩ q.universes cv = true →
      Reserved.matchesType (canonical ds) ⟨q.index, q.name, q.type⟩ q.universes cv = true :=
    type_congr agree typed.type inside
  have body {v : Expr} {ps : List ConLeche.Name} {r : ConLeche.Expr}
      (has : q.value.body? = some v) (inside : inScope r = true) :
      Reserved.namedTerm (AllNamed ids) ps v = r → Reserved.namedTerm (canonical ds) ps v = r :=
    named_congr agree (typed.body v has) inside
  unfold Reserved.pointMatches at matched ⊢
  cases record : Reserved.record q.name with
  | some d =>
    have good := record_ok record
    cases value : q.value <;> cases d <;>
      simp only [record, value, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq, declarationOk]
        at matched good ⊢
    all_goals first
      | exact type good matched
      | exact ⟨type good.1 matched.1, body (by rw [value]; rfl) good.2 matched.2⟩
  | none =>
    simp only [record, Reserved.generatedPointMatches] at matched ⊢
    cases found : Reserved.generatedPoints.lookup q.name with
    | none => simp [found] at matched
    | some id =>
      have good := generated_ok found
      cases value : q.value <;> cases id <;>
        simp only [found, value, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq, pointOk]
          at matched good ⊢
      all_goals first
        | exact type good matched
        | exact ⟨type good.1 matched.1, body (by rw [value]; rfl) good.2 matched.2⟩

end VLean.EndToEnd.ReservedNames.Catalog
