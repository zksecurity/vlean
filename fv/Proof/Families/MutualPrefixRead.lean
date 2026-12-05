import Proof.Families.MutualFrame
import Proof.Families.MutualOpening
import Proof.Families.IndexedMotive
import Proof.Families.IndexedBranch

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel
open ConLeche.SetTheory ConLeche.SetTheory.Tower

/-- The motive of each member occupies its own slot in the common prefix. -/
theorem MutualFamily.motiveAt {roles ann Γ b L} (family : MutualFamily roles ann Γ b L)
    (i : Fin b.members.length) : L.motives[i.val]? = some (family.memberLayout i).motive := by
  simp only [MutualLayout.motives,List.getElem?_map]
  rw [List.getElem?_eq_getElem (by rw [family.memberCount]; exact i.isLt)]
  rfl

/-- Any member recursor types every binder of the common parameter,
motive and minor prefix at each fitting prefix valuation. -/
theorem MutualFamily.readPrefix {roles ann Γ b L} (family : MutualFamily roles ann Γ b L)
    (i : Fin b.members.length) (n : Names)
    {V : Type _} [ConLeche.SetTheory V] {M : ConLeche.Name → List Nat → V}
    (φ : ConLeche.Name → Nat) (σ : Nat → V) (xs : List V)
    (placed : argumentValues σ L.prefixVars = xs)
    (closed : Closed (b.numUniverses+b.large.toNat) b.members[i].recursor.type)
    (fit : FitsS (teleS M φ L.prefixVars.length (b.members[i].recursor.translate n b.recFormals).type) xs) :
    ∀ x ∈ L.prefixVars, σ (localDepth x) ∈ˢ eval M φ σ ConLeche.ρ₀
      (term (declarationNames n b.recFormals) id (localDomain x)) := by
  let ns := declarationNames n b.recFormals
  let T := (b.members[i].recursor.translate n b.recFormals).type
  let ml := family.memberLayout i
  let major := Expr.fvar ml.majorDepth (apps (recursiveFamily b b.members[i]) (L.params ++ ml.indices))
  have checked :=  (family.memberAt i).recursor
  have orig := reopenBinders (fun _ _ _ _ _ => id) checked.typeShape ns id
  change OpensAs (((L.prefixVars ++ ml.indices) ++ [major]).map (term ns id)) T _ at orig
  simp only [List.append_assoc,List.map_append] at orig
  obtain ⟨_,opened⟩ := orig.first
  have order : OrderedBinders L.prefixVars := (orderedOfLocals checked.localOrder).left.left
  have noVar : T.hasFvar = false := by
    suffices ∀ t : Expr, t.fvb = 0 → (term ns id t).hasFvar = false from this _ closed.1
    intro t; induction t <;> simp_all [term,Expr.fvb,ConLeche.Expr.hasFvar]
  have vals : FitsS (evalTele M φ σ (L.prefixVars.map (term ns id)).length ConLeche.ρ₀ T)
      ((L.prefixVars.map (term ns id)).map (eval M φ σ ConLeche.ρ₀)) := by
    rw [argumentsEval ns σ _ _ order,placed,List.length_map,evalTele_fvar_irrel σ ConLeche.σ₀ _ _ noVar]
    exact fit
  intro x hx
  have hit := List.mem_map_of_mem (f := term ns id) hx
  rw [order.locals _ hx] at hit
  exact opened.members σ ConLeche.ρ₀ vals _ _ hit

/-- Values at the shared motive slots follow the members' declaration order. -/
theorem MutualFamily.motiveValues {roles ann Γ b L} (family : MutualFamily roles ann Γ b L)
    {V : Type _} [ConLeche.SetTheory V] (σ : Nat → V) (xs : List V)
    (placed : argumentValues σ L.prefixVars = xs) (i : Fin b.members.length) :
    xs.getD (b.numParams+i.val) empty = σ (family.memberLayout i).motiveDepth := by
  have atMotive : L.prefixVars[L.params.length+i.val]? = some (family.memberLayout i).motive := by
    rw [L.prefixVars_eq,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
      List.getElem?_append_left (by rw [family.motivesCount]; exact i.isLt)]
    exact family.motiveAt i
  rw [← placed,← family.paramsCount,List.getD_eq_getElem?_getD]
  simp only [argumentValues,List.getElem?_map,atMotive,Option.map_some,Option.getD_some,
    MutualMemberLayout.motive,localDepth]

end VLean.Core.Families
