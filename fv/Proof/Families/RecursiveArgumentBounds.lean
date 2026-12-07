import Proof.Families.RecursiveOrdinaryBounds
import Proof.Families.RecursiveSpineBound
import Proof.Families.RecursiveCrest

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem

/-- Only the argument domains, not the recursive endpoint, are absent
from the family. -/
def PiDomainsAbsent (block : List Expr) : Nat → Expr → Prop
  | 0, _ => True
  | count+1, .pi A B => Occurs A block false ∧ PiDomainsAbsent block count B
  | _+1, _ => False

theorem PiDomainsAbsent.abstracted {block count e} (clear : PiDomainsAbsent block count e)
    (depth index : Nat) : PiDomainsAbsent block count (abstractLocal depth index e) := by
  induction count generalizing e index with
  | zero => trivial
  | succ count ih =>
    cases e <;> try contradiction
    case pi A B =>
      exact ⟨VLean.Core.Families.Occurs.abstractLocal clear.1 depth index,
        ih clear.2 (index+1)⟩

/-- A field view closes its actual domains into a Pi spine whose
argument domains remain family-free. -/
theorem OpensWith.walkedArgumentDomains {ann Γ raw shared t args domains cursor block terminal}
    (opening : Opens ann Γ raw shared t args domains cursor)
    (absent : ∀ a ∈ domains, Occurs a block false) :
    PiDomainsAbsent block args.length (closeArguments args domains terminal) := by
  induction opening with
  | nil => trivial
  | pi =>
    rename_i rest ih
    exact ⟨absent _ List.mem_cons_self,
      (ih (fun a h => absent a (List.mem_cons_of_mem _ h))).abstracted _ 0⟩

/-- Translate and erase the carried annotations without changing which
actual Pi domains are family-free. -/
theorem PiDomainsAbsent.translated {block count e} (clear : PiDomainsAbsent block count e)
    (n : Names) (idx : Nat → Nat) (injective : Function.Injective n.constant) :
    ∃ domains terminal, ((term n idx e).eraseFVarTys).stripPis count = some (domains,terminal) ∧
      ∀ D ∈ domains, D.nestOcc (memberNames n block) 0 0 = false := by
  induction count generalizing e with
  | zero => exact ⟨[],_,rfl,by simp⟩
  | succ count ih =>
    cases e <;> try contradiction
    case pi A B =>
      obtain ⟨ds,last,strip,absent⟩ := ih clear.2
      refine ⟨(term n idx A).eraseFVarTys :: ds,last,?_,?_⟩
      · simp only [term,ConLeche.Expr.eraseFVarTys,ConLeche.Expr.replaceFVars] at strip ⊢
        simp only [ConLeche.Expr.stripPis,strip,Option.map_some]
      · intro D mem
        rcases List.mem_cons.mp mem with rfl | mem
        · exact (occursAfterErase _ _).trans (occurrenceAtRoot n injective idx clear.1)
        · exact absent D mem

/-- A raw Pi domain is a subterm; its local mentions already occur in
the whole walked field, before replacing the family by its hole. -/
theorem stripDomainMention {count : Nat} {e terminal D : ConLeche.Expr} {domains : List ConLeche.Expr}
    (strip : e.stripPis count = some (domains,terminal)) (mem : D ∈ domains)
    (q : Nat) (mentioned : D.nestOcc [] q (q+1) = true) : e.nestOcc [] q (q+1) = true := by
  induction count generalizing e domains with
  | zero =>
    obtain ⟨rfl,_⟩ := Prod.mk.inj (Option.some.inj strip)
    contradiction
  | succ count ih =>
    cases e <;> try contradiction
    case forallE A B =>
      obtain ⟨⟨ds,last⟩,rest,eq⟩ := Option.map_eq_some_iff.mp strip
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      rcases List.mem_cons.mp mem with rfl | mem
      · simp [ConLeche.Expr.nestOcc,mentioned]
      · have tail := ih rest mem
        simp [ConLeche.Expr.nestOcc,tail]

/-- Actual argument domains inherit the walked field's separation.
The endpoint is unrestricted because it is the recursive target. -/
theorem RecursiveOpening.argumentDomainInvariants {b member ctor Γ params level names}
    (opening : RecursiveOpening b member ctor Γ params level names)
    (nameInjective : Function.Injective names.constant) {i count : Nat} {W : Expr}
    (hit : opening.walkedDomains[i]? = some W)
    (arguments : PiDomainsAbsent [recursiveFamily b member] count W)
    {V : Type _} [ConLeche.SetTheory V] (M : ConLeche.Name → List Nat → V)
    (φ : ConLeche.Name → Nat) :
    ∃ domains terminal, (opening.walkedTerm W).stripPis count = some (domains,terminal) ∧
      ∀ D ∈ domains, ∀ ρ, InvOnF (RecursiveBoundLevels params.length 1
        (ordinaryField opening.fields opening.recursiveFields) i)
        (fun σ => eval M φ σ ρ D) := by
  let ns := declarationNames names b.recFormals
  let idx := recursiveDepth params.length 1 opening.depths
  let raw := (term ns idx W).eraseFVarTys
  let substitute := ConLeche.nestCanonSub [names.constant member.former.index]
    ((familyFormals b.numUniverses).map ConLeche.Level.param) params.length
  obtain ⟨ds,last,strip,absent⟩ := arguments.translated ns idx nameInjective
  have unchanged : ds.map (fun D => D.replaceApps substitute 0 params.length) = ds := by
    have every : ∀ D ∈ ds, D.replaceApps substitute 0 params.length = D := by
      intro D mem
      apply plainDomainUnchanged
      simpa [memberNames,recursiveFamily,ns,declarationNames] using absent D mem
    calc
      ds.map (fun D => D.replaceApps substitute 0 params.length) = ds.map (fun D => D) :=
        List.map_congr_left every
      _ = ds := by simp
  have transformed := replaceRawFields (f := substitute) (p := params.length) strip
  rw [unchanged] at transformed
  refine ⟨ds,_,transformed,?_⟩
  intro D mem ρ σ τ agree
  apply eval_congr_ment D ρ
  intro q mentioned
  apply agree
  apply opening.separated.fieldMentAllowed ns opening.depths opening.injective params.length 1
    (fun j x h => FieldOpeningAt.fieldPosition opening.frame h) hit q
  rw [← erasedMention (term ns idx W) [] q (q+1)]
  exact stripDomainMention strip mem q mentioned

/-- The recursive argument bound reads no hole and no earlier recursive
field. The endpoint may be the family target; only the actual Pi domains
contribute to the bound. -/
theorem RecursiveOpening.argumentBoundInvariant {b member ctor Γ params level names}
    (opening : RecursiveOpening b member ctor Γ params level names)
    (nameInjective : Function.Injective names.constant) {i count : Nat} {W : Expr}
    (hit : opening.walkedDomains[i]? = some W)
    (arguments : PiDomainsAbsent [recursiveFamily b member] count W)
    (base : Nat) (later : params.length+1+i ≤ base)
    {V : Type _} [ConLeche.SetTheory V] (M : ConLeche.Name → List Nat → V)
    (φ : ConLeche.Name → Nat) (w : Nat) :
    InvOnF (RecursiveBoundLevels params.length 1
      (ordinaryField opening.fields opening.recursiveFields) i)
      (recursiveSpineBound M φ w base count (opening.walkedTerm W)) := by
  obtain ⟨ds,last,strip,invariant⟩ := opening.argumentDomainInvariants nameInjective hit arguments M φ
  apply recursiveSpineBoundInvariant M φ w _ count base _ last ds strip invariant
  intro j _
  refine ⟨by omega,?_⟩
  intro k before _ eq
  omega

end VLean.Core.Families
