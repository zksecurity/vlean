/-
Regression for the unrestricted Quot.sound name. The public reader
replaces an ordinary axiom's type at that name with the canonical type.
A transparent alias makes both types constrain the same model value.
Admission now rejects that history before the replacement can matter.
-/
import Spec.TermAdmission.Translation
import ConLeche.IsModel
import ConLeche.SetTheory.Derive.Univ

set_option autoImplicit false
namespace VLean.TermAdmission.PublicModelCounterexample
open Core Core.Admission
open ConLeche (σ₀ ρ₀ constantsOf)
open ConLeche.SetTheory hiding empty
open ConLeche.SetModel

private def p : Point :=
  ⟨0, ConLeche.quotSoundName, 1, .pi (.sort .zero) (.sort .zero), .axiomDecl⟩

private def aliasBody : Expr := .const 0 [.param 0]

private def alias : Point :=
  ⟨1, .str .anonymous "Alias", 1, p.type, .definition aliasBody⟩

def history : List Declaration := [.point alias, .point p]

theorem rejected (Γ : Families.Context) : ¬ Admits history Γ := by
  intro run
  change Admits [.point alias, .point p] Γ at run
  cases run with
  | point priorRun _ _ =>
    cases priorRun with
    | point _ _ step =>
      cases step with
      | admit _ auth _ _ _ _ _ =>
        have hit := auth (by decide : p.name ∈ Reserved.protectedNames)
        have miss : Reserved.pointMatchesWithAutoParam (nestedBlocks []) (canonical []) p = false := by decide
        rw [miss] at hit
        cases hit

-- The two points, translated as their declared kinds, names, types and values.
private def translate (u : ConLeche.Name) (e : Expr) : ConLeche.Expr :=
  let indices := history.flatMap Declaration.constants
  CoreSoundness.term ⟨fun i => (indices.lookup i).getD .anonymous,
    fun i => [u][i]?.getD .anonymous⟩ id e

def records (uAlias uAxiom : ConLeche.Name) (hint : ConLeche.ReducibilityHint) :
    List ConLeche.Declaration :=
  [.defnDecl ⟨alias.name, [uAlias], translate uAlias alias.type⟩
      (translate uAlias aliasBody) hint,
   .axiomDecl ⟨p.name, [uAxiom], translate uAxiom p.type⟩]

/-- The non-standard axiom has a realizer independent of the model and of the
level assignment. It is the only axiom, so there is no later axiom choice. -/
theorem axiomRealizer (V : Type _) [ConLeche.SetTheory V] :
    ∃ v : List Nat → V, ∀ (u : ConLeche.Name) (vs : List Nat)
      (model : ConLeche.Name → List Nat → V),
      v vs ∈ˢ ConLeche.Expr.eval model (ConLeche.Level.assign [u] vs) σ₀ ρ₀
        (.forallE (.sort .zero) (.sort .zero)) := by
  refine ⟨fun _ => lamV (univ 0) id, fun _ _ _ => ?_⟩
  change lamV (univ 0) id ∈ˢ piV (univ 0) (fun _ : V => univ 0)
  exact lamV_mem (fun _ h => h) (fun _ _ => IsTy_of_mem_univ (univ_mem_univ 0))

/-- The two faithful point records have no model, regardless of the choice of
universe parameter spelling, reducibility hint or interpretations of the
constants referenced by the quotient pin. -/
theorem noPublicModel (V : Type _) [ConLeche.SetTheory V] (uAlias uAxiom : ConLeche.Name)
    (hint : ConLeche.ReducibilityHint) :
    ¬ ∃ model, ConLeche.IsModel V model (· ∈ constantsOf (records uAlias uAxiom hint)) := by
  rintro ⟨m, hm⟩
  let ty : ConLeche.Expr := .forallE (.sort .zero) (.sort .zero)
  let cv : ConLeche.ConstantVal := ⟨p.name, [uAxiom], ty⟩
  let d : ConLeche.ConstantVal := ⟨alias.name, [uAlias], ty⟩
  let value := ConLeche.Expr.const p.name [.param uAlias]
  let ci : ConLeche.ConstantInfo :=
    .defnInfo d value hint
  have ha : ci ∈ constantsOf (records uAlias uAxiom hint) := by
    change ci ∈ constantsOf [.defnDecl d value hint, .axiomDecl cv]
    unfold constantsOf
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    apply List.mem_append_left
    simp [ConLeche.Declaration.constants, ConLeche.usesSorry, ConLeche.Expr.mentionsAnyConst,
      p, ConLeche.quotSoundName, ConLeche.quotName, ConLeche.sorryAxName, ci, value]
  have hq : ConLeche.quotAt .sound cv ∈ constantsOf (records uAlias uAxiom hint) := by
    change ConLeche.quotAt .sound cv ∈ constantsOf [.defnDecl d value hint, .axiomDecl cv]
    unfold constantsOf
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    apply List.mem_append_right
    simp [ConLeche.Declaration.constants, cv, p, ty]
  have α := hm ci ha [1] rfl
  change m alias.name [1] ∈ˢ piV (univ 0) (fun _ : V => univ 0) ∧
    m alias.name [1] = m p.name [ConLeche.Level.assign [uAlias] [1] uAlias] at α
  rw [show ConLeche.Level.assign [uAlias] [1] uAlias = 1 by simp [ConLeche.Level.assign]] at α
  have hzero := α.2 ▸ α.1
  have proper : ¬ (univ 0 : V) ∈ˢ univZero := by
    rw [← univ_zero]
    exact not_mem_self _
  have zGraph : m p.name [1] ∈ˢ piSet (univ 0) (fun _ : V => univ 0) := by
    rw [piV_eq_pos (v := 1) (by decide) (empty_mem_univ 0) proper, piR_pos (by decide)] at hzero
    exact hzero
  have q := (hm _ hq [1] rfl).1
  change m p.name [1] ∈ˢ ConLeche.Expr.eval m (ConLeche.Level.assign [uAxiom] [1]) σ₀ ρ₀
    (ConLeche.quotAt .sound cv).toConstantVal.type at q
  have shape : ∃ body, (ConLeche.quotAt .sound cv).toConstantVal.type =
      .forallE (.sort (.param uAxiom)) body := by
    refine ⟨?_, ?_⟩
    case refine_2 => rfl
  obtain ⟨body, shape⟩ := shape
  rw [shape] at q
  change m p.name [1] ∈ˢ piV (univ (ConLeche.Level.assign [uAxiom] [1] uAxiom))
    (fun x => ConLeche.Expr.eval m (ConLeche.Level.assign [uAxiom] [1]) σ₀
      (ConLeche.push x ρ₀) body) at q
  rw [show ConLeche.Level.assign [uAxiom] [1] uAxiom = 1 by simp [ConLeche.Level.assign]] at q
  have oGraph := mem_piSet_of_mem_piV q (ne_pt_of_mem_piSet zGraph)
  have eq := graph_dom_unique ((eq_graph_app_of_mem_piSet zGraph).trans
    (eq_graph_app_of_mem_piSet oGraph).symm)
  exact not_mem_self _ (eq.symm ▸ (univ_mem_univ 0 : (univ 0 : V) ∈ˢ univ 1))

end VLean.TermAdmission.PublicModelCounterexample
