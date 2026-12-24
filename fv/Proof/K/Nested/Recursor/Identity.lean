import Proof.K.Nested.ConstructorNames
import Proof.K.Nested.Header.Tables
import Proof.K.Nested.Recursor.Clauses

/-! Equality of the decoded constructors of two rules in one recursor
forces equality of their local identifiers. The class constructors
determine the rule ordinal, and the header chain fixes its record. -/

set_option autoImplicit false
namespace VLean.K.Nested.Recursor
open Swirl Expressions Core Core.Families Core.Families.Nested Core.Families.Nested.PublicCheck
open Typing (Request GeneratedScope Typed)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {b first : F} {p : PublicBlock} {w : RelaxedWitness}
  {before : Context} {groups : List SourceGroup} {src : Sources before groups} {roles : Roles}

private theorem rule_fields (batch : Batch key params pvs heights traces events)
    (headers : Header.checkInventory key = true)
    {r j id : F} {fields : List F}
    (sent : Request events 229 ([b, first, r, j, id] ++ fields)) :
    ∃ nf rhs gen, fields = [nf, rhs, gen] := by
  obtain ⟨m, hm, _, row, _, eq⟩ :=
    Header.row_of_request batch headers (members := Header.bus229) (by simp [Header.buses])
      (by decide) sent
  simp only [Header.bus229, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  all_goals
    change [_, _, _, _, _, _, _, _] = _ at eq
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at eq
    exact ⟨_, _, _, eq.2.2.2.2.2.symm⟩

private theorem slot_at_rule (batch : Batch key params pvs heights traces events)
    (headers : Header.checkInventory key = true)
    {r j i i' : F} {xs ys : List F}
    (firstRead : Request events 229 ([b, first, r, j, i] ++ xs))
    (otherRead : Request events 229 ([b, first, r, j, i'] ++ ys)) : i = i' := by
  obtain ⟨m, hm, _, row, live, eq⟩ :=
    Header.row_of_request batch headers (members := Header.bus229) (by simp [Header.buses])
      (by decide) firstRead
  obtain ⟨m', hm', _, row', live', eq'⟩ :=
    Header.row_of_request batch headers (members := Header.bus229) (by simp [Header.buses])
      (by decide) otherRead
  have same := Header.row_unique batch headers (tab := 3) (by simp [Header.kinds]) hm hm' live live'
    (by rw [eq, eq']; rfl)
  obtain ⟨rfl, rfl, rfl⟩ := same
  exact (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj
    (List.cons.inj (eq.symm.trans eq')).2).2).2).2).1

/-- Only records addressed by the same certificate and recursor are compared.
No global injectivity assumption on the decoder is needed. -/
theorem constructorIds_of_request (set : Setting key params pvs heights traces events d b first p w)
    (headers : Header.checkInventory key = true) (classes : ClassLiterals src p w)
    (scope : Typing.BlockScope before p)
    (typed₃ : Typed events d traces b first 3 before.1 p.original.large (ctorRecBundle roles src p))
    (typed₄ : GeneratedScope p w →
      Typed events d traces b first 4 before.1 p.original.large (rulesBundle roles src p w))
    (sent : Request events 384 [b, first]) : ConstructorIds events d b first := by
  intro r j j' id id' fields fields' xs ys read read' _ _ eq
  have batch := set.store.batch
  obtain ⟨_, _, _, rfl⟩ := rule_fields batch headers read
  obtain ⟨_, _, _, rfl⟩ := rule_fields batch headers read'
  obtain ⟨rc, x, _, hr, hx, name, _⟩ := set.entries.rules read
  obtain ⟨rc', y, _, hr', hy, name', _⟩ := set.entries.rules read'
  cases Option.some.inj (hr'.symm.trans hr)
  have gen := generatedScope set sent
  have finished := (npRecsDone_of_request set sent).1 r (List.getElem?_eq_some_iff.mp hr).1
  obtain ⟨rc', i, M, _, same, atClass, hit, _, checked⟩ :=
    npRecOk_of_request set gen typed₃ (typed₄ gen) finished.1
  cases Option.some.inj (same.symm.trans hr)
  have keys := ruleKeys_of_shapes hr atClass hit checked.ruleCount checked.ruleShapes
    (classes.distinct scope.distinct hit)
  have atX := List.getElem?_eq_some_iff.mp hx
  have atY := List.getElem?_eq_some_iff.mp hy
  have ordinal : j.val = j'.val := by
    apply (keys.getElem_inj_iff (i := j.val) (j := j'.val)
      (hi := by simpa using atX.1) (hj := by simpa using atY.1)).mp
    rw [List.getElem_map, List.getElem_map, atX.2, atY.2, name, name', eq]
  have sameIndex : j = j' := Fin.ext ordinal
  subst j'
  exact slot_at_rule batch headers read read'

end VLean.K.Nested.Recursor
