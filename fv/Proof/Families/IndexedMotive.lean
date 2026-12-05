import Proof.Families.IndexedRecursorShape
import Proof.Families.RecursorArguments

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower

variable {V : Type _} [ConLeche.SetTheory V]

-- Read all the former's binder annotations at the *recursor's* level
-- assignment. The graded open telescope and the stored former denote the
-- same type. A fully applied former returns a type, not the point, so a
-- spine fitting its stored type also fits the opened telescope. This uses
-- only complete fits and does not infer a bound on a partial telescope.
theorem IndexedFrame.annotatedMembers {roles ann Γ b member} (o : IndexedFrame roles ann Γ b member)
    (family : IndexedMember roles ann Γ b member)
    (opening : Opens ann Γ false 0 o.shifted (o.params ++ o.indices) (o.paramDomains ++ o.indexDomains) o.terminal)
    (ending : Reduces Γ o.terminal (.sort o.result)) (closed : Closed b.numUniverses member.former.type)
    (n : Names) {E : ConLeche.Env} (m : EnvModel V E) (ag : CoreSoundness.Agreements Γ.1 Γ.2 n E)
    (φ : ConLeche.Name → Nat) (σ : Nat → V) (f : V)
    (former : f ∈ˢ evalS m.M φ (member.former.translate n (familyFormals b.numUniverses)).type)
    (spine : SpineOk f (argumentValues σ (o.params ++ o.indices)))
    (nonPoint : appList f (argumentValues σ (o.params ++ o.indices)) ≠ pt) :
    ∀ x ∈ o.params ++ o.indices, σ (localDepth x) ∈ˢ eval m.M φ σ ConLeche.ρ₀
      (term (declarationNames n b.recFormals) id (localDomain x)) := by
  let ns := declarationNames n b.recFormals
  let xs := o.params ++ o.indices
  let vars := binderDomains ns emptyWorld xs
  let T := ConLeche.closeTelescope vars 0 (.sort (level ns o.result))
  have cs {e e' : Expr} {us : List Level} (h : LInst e us e') : e'.fvb = e.fvb ∧ e'.lbr = e.lbr := by
    induction h <;> simp_all [Expr.fvb,Expr.lbr]
  have bounds := cs o.former.shift
  let formedOpen := formedShift closed family.formed o.former.shift n m ag
  have prior := agreementsAtFormals (Γ := Γ) ag b.recFormals
  obtain ⟨⟨doms,raw⟩,read⟩ := normalizedFormer opening ending ns m prior
    ⟨bounds.1.trans closed.1,bounds.2.trans closed.2.1⟩ (fun ψ => (formedOpen ψ).type)
  have stored : evalS m.M φ (term ns id o.shifted) = evalS m.M φ T := read φ
  rw [translatedShift b n id o.former.shift] at stored
  have strip : (T.stripPis xs.length).isSome = true := by
    change (T.stripPis (o.params ++ o.indices).length).isSome = true
    rw [show T.stripPis _ = _ from raw]; rfl
  have inType : f ∈ˢ piTele (evalTele m.M φ ConLeche.σ₀ xs.length ConLeche.ρ₀ T)
      (fun vals => eval m.M φ ConLeche.σ₀ (pushList vals ConLeche.ρ₀) (piBody xs.length T)) := by
    rw [← eval_piTele _ _ strip]
    change f ∈ˢ evalS m.M φ T
    rw [← stored]
    exact former
  have fit := fitsS_of_spineOk inType spine nonPoint (by simp [argumentValues,xs])
  have bound : CloseOk ConLeche.closeTelescope 0 vars (.sort (level ns o.result)) := by
    apply closeOk_closeTelescope_of_scoped _ (ConLeche.ScB.sort _ _)
    intro j a mem
    have shape := opening.domainFrames m prior emptyWorld (formedOpen φ).scope (formedOpen φ).frame j a mem
    exact ⟨shape.1,shape.2.1⟩
  have length : vars.length = xs.length := opening.binderCount _ _
  have edit : HEq (evalTele m.M φ ConLeche.σ₀ xs.length ConLeche.ρ₀ T)
      (evalTele m.M φ ConLeche.σ₀ vars.length ConLeche.ρ₀ T) := by rw [length]
  have sem := evalTele_closeTelescope (M := m.M) (φ := φ) (σ := ConLeche.σ₀) ConLeche.ρ₀ vars bound
  have first := (edit.trans (heq_of_eq sem.1)).trans
    (sharedAtFormer (M := m.M) (φ := φ) (σ := ConLeche.σ₀) (n := ns) (w := emptyWorld) opening).symm
  have localFit : FitsS (parameterTele m.M φ ns emptyWorld ConLeche.σ₀ xs) (argumentValues σ xs) := by
    rw [← eq_of_heq first]; exact fit
  exact (opening.sharedLocals m prior (formedOpen φ)).members σ (by intro i h; exact h.elim) localFit

theorem IndexedFrame.readPrefix {roles ann Γ b member} (o : IndexedFrame roles ann Γ b member)
    (n : Names) {M : ConLeche.Name → List Nat → V} (φ : ConLeche.Name → Nat) (σ : Nat → V) (xs : List V)
    (placed : argumentValues σ o.prefixVars = xs)
    (closed : Closed (b.numUniverses+b.large.toNat) member.recursor.type)
    (fit : FitsS (teleS M φ o.prefixVars.length (member.recursor.translate n b.recFormals).type) xs) :
    ∀ x ∈ o.prefixVars, σ (localDepth x) ∈ˢ eval M φ σ ConLeche.ρ₀
      (term (declarationNames n b.recFormals) id (localDomain x)) := by
  let ns := declarationNames n b.recFormals
  let T := (member.recursor.translate n b.recFormals).type
  have orig := reopenBinders (fun _ _ _ _ _ => id) o.recursor.typeShape ns id
  change OpensAs (((o.prefixVars ++ o.indices) ++ [o.major]).map (term ns id)) T _ at orig
  simp only [List.append_assoc,List.map_append] at orig
  obtain ⟨_,opened⟩ := orig.first
  have ord : OrderedBinders o.prefixVars := (orderedOfLocals o.recursor.localOrder).left.left
  have noVar : T.hasFvar = false := by
    suffices ∀ t : Expr, t.fvb = 0 → (term ns id t).hasFvar = false from this _ closed.1
    intro t; induction t <;> simp_all [term,Expr.fvb,ConLeche.Expr.hasFvar]
  have vals : FitsS (evalTele M φ σ (o.prefixVars.map (term ns id)).length ConLeche.ρ₀ T)
      ((o.prefixVars.map (term ns id)).map (eval M φ σ ConLeche.ρ₀)) := by
    rw [argumentsEval ns σ _ _ ord,placed,List.length_map,evalTele_fvar_irrel σ ConLeche.σ₀ _ _ noVar]; exact fit
  intro x hx
  have hit := List.mem_map_of_mem (f := term ns id) hx
  rw [ord.locals _ hx] at hit
  exact opened.members σ ConLeche.ρ₀ vals _ _ hit

theorem IndexedFrame.motiveAtPrefix {roles ann Γ b member} (o : IndexedFrame roles ann Γ b member)
    (family : IndexedMember roles ann Γ b member)
    (opening : Opens ann Γ false 0 o.shifted (o.params ++ o.indices) (o.paramDomains ++ o.indexDomains) o.terminal)
    (ending : Reduces Γ o.terminal (.sort o.result)) (closed : Closed b.numUniverses member.former.type)
    (n : Names) {E : ConLeche.Env} (m : EnvModel V E) (ag : CoreSoundness.Agreements Γ.1 Γ.2 n E)
    (φ : ConLeche.Name → Nat) (xs ys : List V) (ni : ys.length = o.indices.length)
    (recClosed : Closed (b.numUniverses+b.large.toNat) member.recursor.type)
    (fit : FitsS (teleS m.M φ o.prefixVars.length (member.recursor.translate n b.recFormals).type) xs) :
    let f := m.M (n.constant member.former.index) ((familyFormals b.numUniverses).map φ)
    let args := xs.take b.numParams ++ ys
    f ∈ˢ evalS m.M φ (member.former.translate n (familyFormals b.numUniverses)).type →
    SpineOk f args → appList f args ≠ pt →
    ∀ a, a ∈ˢ appList f args → appList (xs.getD b.numParams empty) (ys ++ [a]) ∈ˢ (univ (b.motiveUniverse n φ) : V) := by
  intro f args inType sp nonPt major hm
  let ns := declarationNames n b.recFormals
  have order : OrderedBinders (o.prefixVars ++ o.indices) := (orderedOfLocals o.recursor.localOrder).left
  have size : (xs ++ ys).length = (o.prefixVars ++ o.indices).length := by simp [ni,fit.length_eq]
  obtain ⟨σ,place⟩ := placeArguments order (xs ++ ys) size
  have place : argumentValues σ o.prefixVars ++ argumentValues σ o.indices = xs ++ ys := by
    simpa only [argumentValues,List.map_append] using place
  have pLen : (argumentValues σ o.prefixVars).length = xs.length := by simp [argumentValues,fit.length_eq]
  have head : argumentValues σ o.prefixVars = xs := by
    have x := congrArg (List.take xs.length) place
    rw [List.take_left' pLen,List.take_append_length] at x
    exact x
  have tail : argumentValues σ o.indices = ys := List.append_cancel_left (head ▸ place)
  have split : xs = argumentValues σ o.params ++ σ o.motiveDepth :: argumentValues σ o.minors := by
    simpa [argumentValues,IndexedFrame.prefixVars,IndexedFrame.motive,localDepth] using head.symm
  have lps : (argumentValues σ o.params).length = b.numParams := by simp [argumentValues,o.former.paramCount]
  have params : xs.take b.numParams = argumentValues σ o.params := by rw [split,List.take_left' lps]
  have mot : xs.getD b.numParams empty = σ o.motiveDepth := by simp [split,List.getD_eq_getElem?_getD,lps]
  have spineValues : argumentValues σ (o.params ++ o.indices) = args := by
    change argumentValues σ (o.params ++ o.indices) = xs.take b.numParams ++ ys
    simp only [argumentValues,List.map_append] at params tail ⊢
    rw [← params,tail]
  have memberValues := o.annotatedMembers family opening ending closed n m ag φ σ f inType
    (spineValues.symm ▸ sp) (spineValues.symm ▸ nonPt)
  have atM := o.readPrefix n φ σ xs head recClosed fit o.motive (by simp [IndexedFrame.prefixVars])
  change σ o.motiveDepth ∈ˢ eval m.M φ σ ConLeche.ρ₀ (term ns id o.motiveType) at atM
  have motiveOpened := reopenBinders (fun _ _ _ _ _ => id) o.recursor.motiveShape ns id
  have opened := motiveOpened.applyValues σ ConLeche.ρ₀ (σ o.motiveDepth) atM (by
    intro d A hit
    obtain ⟨x,hx,eq⟩ := List.mem_map.mp hit
    have realized := memberValues x (List.mem_append_right _ hx)
    have var := order.locals x (List.mem_append_right _ hx)
    rw [var] at eq
    simp only [term,id_eq,ConLeche.Expr.fvar.injEq] at eq
    exact eq.1 ▸ eq.2 ▸ realized)
  have majorType := readApplication (M := m.M) (φ := φ) b n σ member.former.index (o.params ++ o.indices) (by
    intro a ha
    rcases List.mem_append.mp ha with hp | hi
    · exact order.locals a (List.mem_append_left _ (List.mem_append_left _ hp))
    · exact order.locals a (List.mem_append_right _ hi))
  change eval m.M φ σ ConLeche.ρ₀ (term ns id o.majorType) = appList f _ at majorType
  change appList (σ o.motiveDepth) ((o.indices.map (term ns id)).map (eval m.M φ σ ConLeche.ρ₀)) ∈ˢ
    piV (eval m.M φ σ ConLeche.ρ₀ (term ns id o.majorType)) (fun _ => univ ((level ns (if b.large then .param 0 else .zero)).eval φ)) at opened
  have indexOrder : OrderedBinders o.indices := by
    refine ⟨fun x hx => order.locals x (List.mem_append_right _ hx),?_⟩
    exact (List.pairwise_append.mp (by simpa only [List.map_append] using order.increasing)).2.1
  rw [argumentsEval ns σ _ _ indexOrder,tail,majorType,spineValues] at opened
  rw [mot,appList_append]
  have res := app_mem_piV opened hm
  cases flag : b.large <;> simpa [Block.motiveUniverse,flag,term,level,ConLeche.Level.eval] using res

end VLean.Core.Families
