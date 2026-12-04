import Proof.Families.BinderValues
import Proof.Families.Elimination

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.AdmissionSoundness ConLeche.Model ConLeche.Sem ConLeche.SetModel
open ConLeche.SetTheory ConLeche.SetTheory.Tower

variable {V : Type _} [ConLeche.SetTheory V] {M : ConLeche.Name → List Nat → V} {φ : ConLeche.Name → Nat}

def argumentValues (σ : Nat → V) (args : List Expr) := args.map (fun x => σ (localDepth x))

theorem placeArguments {xs : List Expr} (order : OrderedBinders xs) (vs : List V) (len : vs.length = xs.length) :
    ∃ σ : Nat → V, argumentValues σ xs = vs := by
  let keys := xs.map localDepth
  let σ := fun d => vs.getD (keys.idxOf d) empty
  refine ⟨σ,List.ext_getElem (by simp [argumentValues,len]) ?_⟩
  intro i hi hv
  have hx : i < xs.length := by simpa [argumentValues] using hi
  have hk : i < keys.length := by simpa [keys] using hx
  have nd : keys.Nodup := order.increasing.imp Nat.ne_of_lt
  simp only [argumentValues,List.getElem_map]
  rw [show σ (localDepth xs[i]) = vs.getD (keys.idxOf keys[i]) empty by simp [keys,σ],nd.idxOf_getElem _ hk]
  simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hv]

theorem argumentsEval (n : Names) (σ ρ : Nat → V) (xs : List Expr) (ord : OrderedBinders xs) :
    (xs.map (term n id)).map (eval M φ σ ρ) = argumentValues σ xs := by
  rw [List.map_map]; apply List.map_congr_left
  intro x hx
  change eval M φ σ ρ (term n id x) = σ (localDepth x)
  conv => lhs; arg 5; arg 3; rw [ord.locals _ hx]
  rfl

theorem RecursorOpening.Checked.readPrefix {ann Γ b member roles} {o : FormerOpening ann Γ b member}
    {r : RecursorOpening o} (h : r.Checked roles) (n : Names) (σ : Nat → V) (xs : List V)
    (placed : argumentValues σ r.pre = xs)
    (closed : Closed (b.numUniverses+b.large.toNat) member.recursor.type)
    (fit : FitsS (teleS M φ r.pre.length (member.recursor.translate n b.recFormals).type) xs) :
    ∀ x ∈ r.pre, σ (localDepth x) ∈ˢ eval M φ σ ConLeche.ρ₀
      (term (declarationNames n b.recFormals) id (localDomain x)) := by
  let ns := declarationNames n b.recFormals
  let T := (member.recursor.translate n b.recFormals).type
  have orig := reopenBinders (fun _ _ _ _ _ => id) h.close ns id
  rw [List.map_append] at orig
  obtain ⟨_,opened⟩ := orig.first
  have ord : OrderedBinders r.pre := (orderedOfLocals h.order).left
  have noVar : T.hasFvar = false := by
    suffices ∀ t : Expr, t.fvb = 0 → (term ns id t).hasFvar = false from this _ closed.1
    intro t; induction t <;> simp_all [term,Expr.fvb,ConLeche.Expr.hasFvar]
  have vals : FitsS (evalTele M φ σ (r.pre.map (term ns id)).length ConLeche.ρ₀ T)
      ((r.pre.map (term ns id)).map (eval M φ σ ConLeche.ρ₀)) := by
    rw [argumentsEval ns σ _ _ ord,placed,List.length_map,evalTele_fvar_irrel σ ConLeche.σ₀ _ _ noVar]; exact fit
  intro x hx
  have hit := List.mem_map_of_mem (f := term ns id) hx
  rw [ord.locals _ hx] at hit
  exact opened.members σ ConLeche.ρ₀ vals _ _ hit

theorem readApplication (b : Block) (n : Names) (σ : Nat → V) (k : Nat) (args : List Expr)
    (allVars : ∀ x ∈ args, x = .fvar (localDepth x) (localDomain x)) :
    eval M φ σ ConLeche.ρ₀ (term (declarationNames n b.recFormals) id
      (apps (.const k (universes b.numUniverses b.large.toNat)) args)) =
      appList (M (n.constant k) ((familyFormals b.numUniverses).map φ)) (argumentValues σ args) := by
  let ns := declarationNames n b.recFormals
  unfold apps
  rw [RecursorProof.translateApps,eval_mkAppN_appList]
  simp only [term,eval_const,selectedFormals,List.map_map,Function.comp_def,ConLeche.Level.eval]
  congr 1
  apply List.map_congr_left
  intro x hx; conv => lhs; arg 5; arg 3; rw [allVars _ hx]
  rfl

/-- At the actual parameter values, the motive sends each element of the
former to a type at the grade of the recursor. -/
theorem RecursorOpening.Checked.motiveAtPrefix {ann Γ b member roles} {o : FormerOpening ann Γ b member}
    {r : RecursorOpening o} (h : r.Checked roles) (n : Names) (xs : List V) (len : xs.length = r.pre.length)
    (closed : Closed (b.numUniverses+b.large.toNat) member.recursor.type)
    (fit : FitsS (teleS M φ r.pre.length (member.recursor.translate n b.recFormals).type) xs) :
    ∀ v, v ∈ˢ appList (M (n.constant member.former.index) ((familyFormals b.numUniverses).map φ)) (xs.take b.numParams) →
      app (xs.getD b.numParams empty) v ∈ˢ (univ (b.motiveUniverse n φ) : V) := by
  let ns := declarationNames n b.recFormals
  have ord : OrderedBinders r.pre := (orderedOfLocals h.order).left
  obtain ⟨σ,place⟩ := placeArguments ord xs len
  have read := h.readPrefix n σ xs place closed fit r.motive (by simp [RecursorOpening.pre])
  have split : xs = argumentValues σ o.params ++ σ r.motiveDepth :: argumentValues σ r.minors := by
    simpa [argumentValues,RecursorOpening.pre,RecursorOpening.motive,localDepth] using place.symm
  have lps : (argumentValues σ o.params).length = b.numParams := by simp [argumentValues,o.count]
  have ps : xs.take b.numParams = argumentValues σ o.params := by rw [split,List.take_left' lps]
  have mot : xs.getD b.numParams empty = σ r.motiveDepth := by
    simp [split,List.getD_eq_getElem?_getD,lps]
  have major := readApplication (M := M) (φ := φ) b n σ member.former.index o.params
    (fun x hx => ord.locals _ (List.mem_append_left _ hx))
  change eval M φ σ ConLeche.ρ₀ (term ns id r.majorType) = _ at major
  change σ r.motiveDepth ∈ˢ piV (eval M φ σ ConLeche.ρ₀ (term ns id r.majorType)) _ at read
  intro v hv
  rw [ps,← major] at hv
  rw [mot]
  have appMem := app_mem_piV read hv
  cases flag : b.large <;> simpa [Block.motiveUniverse,flag,term,level,ConLeche.Level.eval] using appMem

end VLean.Core.Families
