/-
A point axiom may use the name Quot.sound at an ordinary type. The public
reader replaces that type with the canonical Quot.sound type, even in a
history that has not admitted the quotient package. An alias makes both
types constrain the same model value. They require incompatible domains.
-/
import Proof.Families.ExampleTyping
import Spec.TermAdmission.Semantics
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

private theorem formed (Γ : Families.Context) :
    Families.HasSort Γ p.type (.succ .zero) := by
  have sort : Core.Check Γ.1 Γ.2 (.sort .zero) (.sort (.succ .zero)) :=
    Recursive.baseFull (.check_sort _ ⟨rfl, rfl⟩)
  exact ⟨_, Families.Example.piCheck (Γ := Γ) sort sort (.limax_same _) rfl, .inl rfl⟩

theorem admitted : ∃ Γ, Admits history Γ ∧ ∀ d ∈ history, Covered d := by
  let before := publishPoint Core.Admission.empty p
  have pOrdinary : p.name ∉ Reserved.protectedNames := by decide
  have aliasOrdinary : alias.name ∉ Reserved.protectedNames := by decide
  have closed : Families.Closed 1 p.type := ⟨rfl, rfl, by decide⟩
  have first : Admits [.point p] before := by
    apply Admits.point .empty (by simp [NewNames])
    exact PointStep.admit (fun _ _ _ h => h.elim) (fun h => (pOrdinary h).elim)
      closed (.succ .zero) (formed _) (by intro v h; cases h) (by intro v h; cases h)
  have last : Admits history (publishPoint before alias) := by
    apply Admits.point first
    · simp [NewNames, Declaration.constants, p, alias]
      decide
    apply PointStep.admit (u := .succ .zero)
    · rintro _ _ _ (h | ⟨he, _⟩) <;> contradiction
    · exact fun h => (aliasOrdinary h).elim
    · exact closed
    · exact formed _
    · intro v hv
      have hv' : some (Expr.const 0 [.param 0]) = some v := hv
      obtain rfl := (Option.some.inj hv').symm
      exact ⟨⟨rfl, rfl, by decide⟩, p.type,
        Recursive.baseFull (.check_const 0 1 0 _ p.type _ rfl (.inr ⟨rfl, rfl, rfl⟩)
          (.linsts_skip _ _ rfl rfl) ⟨rfl, rfl⟩), .inl rfl⟩
    · intro v h; cases h
  refine ⟨_, last, ?_⟩
  intro d hd
  rcases List.mem_cons.mp hd with rfl | hd
  · exact fun h => (aliasOrdinary h).elim
  · obtain rfl := List.mem_singleton.mp hd
    exact fun h => (pOrdinary h).elim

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

/-- The existing sequential hypothesis also holds for this history. -/
theorem sequential (V : Type _) [ConLeche.SetTheory V] :
    Sequential V history.reverse [] (fun _ _ => ConLeche.SetTheory.empty) := by
  intro n E m _
  obtain ⟨v, member⟩ := axiomRealizer V
  refine ⟨v, ?_, trivial⟩
  intro _ vs _ _ _
  exact member .anonymous vs m.M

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
