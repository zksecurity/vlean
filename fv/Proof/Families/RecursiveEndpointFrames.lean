import Proof.Families.RecursiveEndpointTyping
import Proof.Families.RecursiveSpineReading
import Proof.Families.RecursiveDomainValue
import ConLeche.Verify.Inductives.ReplaceApps

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel
open ConLeche.SetTheory ConLeche.SetTheory.Tower

/-! Endpoint typing in the frames reached under a walked function field.
The walked term is read at its own opened argument levels; the raw
endpoint is read at the field's original local depths. -/

/-- The walked reading of a term at a chosen local renumbering. -/
def walkedAt (n : Names) (sub : ConLeche.Name → List ConLeche.Level → Option ConLeche.Expr)
    (p : Nat) (idx : Nat → Nat) (e : Expr) : ConLeche.Expr :=
  ((term n idx e).eraseFVarTys).replaceApps sub 0 p

theorem walkedAtPi (n : Names) (sub : ConLeche.Name → List ConLeche.Level → Option ConLeche.Expr)
    (p : Nat) (idx : Nat → Nat) (A B : Expr) :
    walkedAt n sub p idx (.pi A B) = .forallE (walkedAt n sub p idx A) (walkedAt n sub p idx B) := rfl

/-- Abstracting a local and reopening it at a new level renumbers that
local. Annotations differ only up to erasure. -/
theorem abstractLocalReopen (n : Names) (idx : Nat → Nat) (depth target : Nat) (ty : ConLeche.Expr) :
    ∀ (e : Expr) (k : Nat), e.lbr ≤ k →
      ConLeche.Expr.ErasedEq ((term n idx (abstractLocal depth k e)).instantiate1 (.fvar target ty) k)
        (term n (fun d => if d = depth then target else idx d) e) := by
  intro e
  induction e with
  | bvar i =>
    intro k bound
    have below : i < k := by change i+1 ≤ k at bound; omega
    simp [abstractLocal,term,ConLeche.Expr.ErasedEq,
      Nat.ne_of_lt below,Nat.not_lt_of_gt below]
  | fvar d A _ =>
    intro k _
    by_cases same : depth = d
    · subst d
      simp [abstractLocal,term,ConLeche.Expr.ErasedEq]
    · simp [abstractLocal,term,ConLeche.Expr.ErasedEq,same,Ne.symm same]
  | sort | const | natLit | strLit => intro k _; exact ConLeche.Expr.ErasedEq.rfl _
  | app a b iha ihb =>
    intro k bound
    exact ⟨iha k (Nat.max_le.mp bound).1,ihb k (Nat.max_le.mp bound).2⟩
  | lam A B ihA ihB | pi A B ihA ihB =>
    intro k bound
    obtain ⟨ba,bb⟩ := Nat.max_le.mp bound
    exact ⟨ihA k ba,ihB (k+1) (by omega)⟩
  | letE A val body ihA ihV ihB =>
    intro k bound
    obtain ⟨ba,rest⟩ := Nat.max_le.mp bound
    obtain ⟨bv,bb⟩ := Nat.max_le.mp rest
    exact ⟨ihA k ba,ihV k bv,ihB (k+1) (by omega)⟩
  | proj c i a ih =>
    intro k bound
    exact ⟨rfl,rfl,ih k bound⟩

theorem nestCanonSubClosed (names : List ConLeche.Name) (us : List ConLeche.Level) (p : Nat) :
    ∀ c vs h, ConLeche.nestCanonSub names us p c vs = some h → h.looseBVarsBounded 0 = true := by
  intro c vs h hit
  unfold ConLeche.nestCanonSub at hit
  split at hit
  · obtain ⟨m,_,rfl⟩ := Option.map_eq_some_iff.mp hit
    rfl
  · contradiction

/-- Opening one walked argument binder at a level outside the parameter
placeholders gives the walked reading of the remaining closure. -/
theorem walkedReopen (n : Names) (sub : ConLeche.Name → List ConLeche.Level → Option ConLeche.Expr)
    (closedSub : ∀ c vs h, sub c vs = some h → h.looseBVarsBounded 0 = true)
    (p : Nat) (idx : Nat → Nat) (depth target : Nat) (ty : ConLeche.Expr) (outside : p ≤ target)
    (e : Expr) (closed : e.lbr = 0) :
    ConLeche.Expr.ErasedEq ((walkedAt n sub p idx (abstractLocal depth 0 e)).instantiate1 (.fvar target ty))
      (walkedAt n sub p (fun d => if d = depth then target else idx d) e) := by
  unfold walkedAt
  rw [← ConLeche.Expr.replaceApps_instantiate1_fvar closedSub (by omega)]
  apply ConLeche.Expr.replaceApps_erasedEq
  · intro c vs
    cases sub c vs with
    | none => exact Option.Rel.none
    | some h => exact Option.Rel.some (ConLeche.Expr.ErasedEq.rfl h)
  · apply ConLeche.Expr.ErasedEq.trans
      (ConLeche.Expr.ErasedEq.instantiate1 (erasedEq_eraseFVarTys _).symm (ConLeche.Expr.ErasedEq.rfl _))
    exact (abstractLocalReopen n idx depth target ty e 0 (by omega)).trans (erasedEq_eraseFVarTys _)

theorem openRestErased : ∀ (count : Nat) (e e' : ConLeche.Expr) (base : Nat),
    ConLeche.Expr.ErasedEq e e' → ConLeche.Expr.ErasedEq (openRestE e base count) (openRestE e' base count) := by
  intro count
  induction count with
  | zero => exact fun _ _ _ h => h
  | succ count ih =>
    intro e e' base h
    cases e <;> cases e' <;> simp only [ConLeche.Expr.ErasedEq] at h <;> try exact h
    case forallE.forallE A B A' B' =>
      exact ih _ _ (base+1) (ConLeche.Expr.ErasedEq.instantiate1 h.2 rfl)

variable {V : Type _} [ConLeche.SetTheory V]

theorem spineDomainsErased (M : ConLeche.Name → List Nat → V) (φ : ConLeche.Name → Nat) :
    ∀ (count : Nat) (e e' : ConLeche.Expr) (base : Nat), ConLeche.Expr.ErasedEq e e' →
      recursiveSpineDomains M φ count base e = recursiveSpineDomains M φ count base e' := by
  intro count
  induction count with
  | zero => exact fun _ _ _ _ => rfl
  | succ count ih =>
    intro e e' base h
    cases e <;> cases e' <;> simp only [ConLeche.Expr.ErasedEq] at h <;> try rfl
    case forallE.forallE A B A' B' =>
      simp only [recursiveSpineDomains]
      congr 1
      · funext σ
        exact eval_erasedEq σ h.1 ConLeche.ρ₀
      · exact ih _ _ (base+1) (ConLeche.Expr.ErasedEq.instantiate1 h.2 rfl)

/-- Frames reached by supplying successive argument values. -/
def SpineReach : Nat → List ((Nat → V) → V) → (Nat → V) → (Nat → V) → Prop
  | _, [], σ, τ => τ = σ
  | base, D :: domains, σ, τ => ∃ x, x ∈ˢ D σ ∧ SpineReach (base+1) domains (setF σ base x) τ

/-- Both sides of the frame relation after the argument binders come
from related frames by reached argument values. -/
theorem recursiveUnderReach (R : FrameRel V) :
    ∀ (base : Nat) (domains : List ((Nat → V) → V)) (σ τ : Nat → V),
      recursiveUnder base domains R σ τ →
      ∃ σ₀ τ₀, R σ₀ τ₀ ∧ SpineReach base domains σ₀ σ ∧ SpineReach base domains τ₀ τ := by
  intro base domains
  induction domains generalizing R base with
  | nil => exact fun σ τ h => ⟨σ,τ,h,rfl,rfl⟩
  | cons D domains ih =>
    intro σ τ h
    obtain ⟨σ₁,τ₁,⟨x,σ₀,τ₀,rfl,rfl,related,left,right⟩,reachL,reachR⟩ := ih _ (base+1) σ τ h
    exact ⟨σ₀,τ₀,related,⟨x,left,reachL⟩,⟨x,right,reachR⟩⟩

/-- The endpoint premise of recursivePiInputsOfEndpoint follows from
typing at the frames reached from each side of the base relation. -/
theorem recursiveUnderTyped (R : FrameRel V) (base : Nat) (domains : List ((Nat → V) → V))
    (target : (Nat → V) → V)
    (left : ∀ σ₀ τ₀, R σ₀ τ₀ → ∀ σ, SpineReach base domains σ₀ σ → IsTy (target σ))
    (right : ∀ σ₀ τ₀, R σ₀ τ₀ → ∀ τ, SpineReach base domains τ₀ τ → IsTy (target τ)) :
    ∀ σ τ, recursiveUnder base domains R σ τ → IsTy (target σ) ∧ IsTy (target τ) := by
  intro σ τ related
  obtain ⟨σ₀,τ₀,base',reachL,reachR⟩ := recursiveUnderReach R base domains σ τ related
  exact ⟨left σ₀ τ₀ base' σ reachL,right σ₀ τ₀ base' τ reachR⟩

/-- Every argument is an opened local satisfying the depth test. -/
def ArgDepths (ok : Nat → Prop) : List Expr → List Expr → Prop
  | [], [] => True
  | .fvar d _ :: args, _ :: domains => ok d ∧ ArgDepths ok args domains
  | _, _ => False

/-- Generic endpoint transfer through the walked argument binders. The
reading hypothesis is used only at domains and the endpoint, only at
renumberings that differ on argument depths, and only at frames in P. -/
theorem closedEndpointTyped (n : Names) (sub : ConLeche.Name → List ConLeche.Level → Option ConLeche.Expr)
    (closedSub : ∀ c vs h, sub c vs = some h → h.looseBVarsBounded 0 = true) (p : Nat)
    (M M' : ConLeche.Name → List Nat → V) (φ : ConLeche.Name → Nat)
    (ok : Nat → Prop) (idx₀ : Nat → Nat) (P : (Nat → V) → Prop) (lo : Nat) (outside : p ≤ lo)
    (frames : ∀ σ j x, P σ → lo ≤ j → P (setF σ j x))
    (terminal : Expr) (endpoint : terminal.lbr = 0) :
    ∀ (args domains : List Expr) (idx : Nat → Nat) (base : Nat) (σ source : Nat → V),
      ArgDepths ok args domains → (∀ A ∈ domains, A.lbr = 0) → lo ≤ base →
      (∀ d, idx d ≠ idx₀ d → ok d) →
      (∀ idx' σ' e, (∀ d, idx' d ≠ idx₀ d → ok d) → P σ' → e ∈ terminal :: domains →
        eval M φ σ' ConLeche.ρ₀ (walkedAt n sub p idx' e) = eval M' φ σ' ConLeche.ρ₀ (term n idx' e)) →
      P σ →
      (∀ d, usesLocal d (closeArguments args domains terminal) = true → idx d < base ∧ σ (idx d) = source d) →
      OpenedEndpointTyped n M' φ source args domains terminal →
      ∀ τ, SpineReach base (recursiveSpineDomains M φ args.length base
          (walkedAt n sub p idx (closeArguments args domains terminal))) σ τ →
        IsTy (evalF M φ (openRestE (walkedAt n sub p idx (closeArguments args domains terminal)) base args.length) τ) := by
  intro args
  induction args with
  | nil =>
    intro domains idx base σ source shape _ _ changed reading framed agree typed τ reach
    cases domains with
    | cons => exact shape.elim
    | nil =>
      change τ = σ at reach
      subst reach
      change IsTy (eval M φ τ ConLeche.ρ₀ (walkedAt n sub p idx terminal))
      rw [reading idx τ terminal changed framed List.mem_cons_self,termReindexValue n idx M' φ τ terminal,
        evalUsesLocal n id M' φ terminal _ source (fun d h => (agree d h).2)]
      exact typed
  | cons x args ih =>
    intro domains idx base σ source shape inputs lower changed reading framed agree typed τ reach
    cases domains with
    | nil => cases x <;> exact shape.elim
    | cons A domains =>
      cases x <;> try exact shape.elim
      case fvar d X =>
        obtain ⟨okd,shape⟩ := shape
        have restInputs : ∀ A ∈ domains, A.lbr = 0 := fun A h => inputs A (List.mem_cons_of_mem _ h)
        have closed := closeArgumentsLoose args domains terminal restInputs endpoint
        let C := closeArguments args domains terminal
        let idx' := fun d' => if d' = d then base else idx d'
        have reopened := walkedReopen n sub closedSub p idx d base (walkedAt n sub p idx A)
          (by omega) C closed
        change SpineReach base (evalF M φ (walkedAt n sub p idx A) ::
          recursiveSpineDomains M φ args.length (base+1)
            ((walkedAt n sub p idx (abstractLocal d 0 C)).instantiate1 (.fvar base (walkedAt n sub p idx A))))
          σ τ at reach
        obtain ⟨value,member,reach⟩ := reach
        rw [spineDomainsErased M φ _ _ _ _ reopened] at reach
        change IsTy (eval M φ τ ConLeche.ρ₀ (openRestE
          ((walkedAt n sub p idx (abstractLocal d 0 C)).instantiate1 (.fvar base (walkedAt n sub p idx A)))
          (base+1) args.length))
        rw [eval_erasedEq τ (openRestErased _ _ _ _ reopened) ConLeche.ρ₀]
        have usedHead : ∀ d', usesLocal d' A = true →
            usesLocal d' (closeArguments (.fvar d X :: args) (A :: domains) terminal) = true := by
          intro d' h
          change (usesLocal d' A || usesLocal d' (abstractLocal d 0 C)) = true
          simp [h]
        have carried : value ∈ˢ eval M' φ source ConLeche.ρ₀ (term n id A) := by
          have read := reading idx σ A changed framed (List.mem_cons_of_mem _ List.mem_cons_self)
          rw [termReindexValue n idx M' φ σ A,
            evalUsesLocal n id M' φ A _ source (fun d' h => (agree d' (usedHead d' h)).2)] at read
          rw [← read]
          exact member
        apply ih domains idx' (base+1) (setF σ base value) (setF source d value) shape restInputs
          (by omega) ?_ ?_ (frames σ base value framed lower) ?_ (typed value carried) τ reach
        · intro d' different
          by_cases same : d' = d
          · subst d'; exact okd
          · apply changed d'
            simpa [idx',same] using different
        · intro idx'' σ' e changed' framed' member'
          apply reading idx'' σ' e changed' framed'
          rcases List.mem_cons.mp member' with rfl | tail
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ tail)
        · intro d' used
          by_cases same : d' = d
          · subst d'
            simp [idx',setF]
          · have before : usesLocal d' (closeArguments (.fvar d X :: args) (A :: domains) terminal) = true := by
              change (usesLocal d' A || usesLocal d' (abstractLocal d 0 C)) = true
              simp [(abstractLocalUses d' d 0 C).mpr ⟨same,used⟩]
            obtain ⟨below,same'⟩ := agree d' before
            simp only [idx',same,ite_false,setF,Nat.ne_of_lt below]
            exact ⟨by omega,same'⟩

/-- Locals of an opened prefix are the opened variables. -/
theorem openedWorldAvailable : ∀ (vars : List Expr) (w : World) (q : Nat),
    (openedWorld w vars).available q → w.available q ∨ ∃ (i : Nat) (A : Expr), vars[i]? = some (Expr.fvar q A) := by
  intro vars
  induction vars with
  | nil => exact fun w q h => Or.inl h
  | cons x vars ih =>
    intro w q h
    cases x
    case fvar d A =>
      rcases ih (w.bind d) q h with (⟨old,_⟩ | rfl) | ⟨i,B,hit⟩
      · exact Or.inl old
      · exact Or.inr ⟨0,A,rfl⟩
      · exact Or.inr ⟨i+1,B,hit⟩
    all_goals
      rcases ih w q h with old | ⟨i,B,hit⟩
      · exact Or.inl old
      · exact Or.inr ⟨i+1,B,hit⟩

theorem OpensWith.argDepths {ann Γ raw shared t args domains cursor} (opening : Opens ann Γ raw shared t args domains cursor)
    (ok : Nat → Prop) (each : ∀ x ∈ args, ok (localDepth x)) : ArgDepths ok args domains := by
  induction opening with
  | nil => trivial
  | pi =>
    rename_i ih
    exact ⟨each _ List.mem_cons_self,ih (fun x h => each x (List.mem_cons_of_mem _ h))⟩

/-- The raw facts about a selected field view at a fitting prefix of the
full constructor telescope: the endpoint is typed after every fitting
argument sequence, the closure reads only earlier locals, and the actual
domains and endpoint have no loose bound variables. -/
theorem OpensWith.fieldEndpoint {ann Γ p t z vars domains}
    (opening : Opens ann Γ true p t vars domains z)
    {V : Type _} [ConLeche.SetTheory V] {env : ConLeche.Env} (m : EnvModel V env)
    {n : Names} (ag : CoreSoundness.Agreements Γ.1 Γ.2 n env) {φ : ConLeche.Name → Nat}
    (formed : FormedAt m.M φ n emptyWorld ConLeche.σ₀ t)
    (shared : SharedLocals m.M φ n emptyWorld ConLeche.σ₀ (vars.take p))
    (idx : Nat → Nat)
    (positions : ∀ i x, vars[i]? = some x → ∃ d A, x = .fvar d A ∧ idx d = i)
    {k : Nat} {D : Expr} (hit : domains[k]? = some D)
    {b member params depth terminal args argDomains cursor}
    (view : RecursiveFieldView ann Γ b member params depth D terminal args argDomains cursor)
    (values : List V)
    (fit : FitsS (evalTele m.M φ ConLeche.σ₀ k ConLeche.ρ₀ (term n emptyWorld.index t)) values) :
    OpenedEndpointTyped n m.M φ (fun d => values.getD (idx d) empty) args argDomains terminal ∧
      (∀ d, usesLocal d (closeArguments args argDomains terminal) = true → idx d < k) ∧
      (∀ A ∈ argDomains, A.lbr = 0) ∧ terminal.lbr = 0 := by
  let source := fun d => values.getD (idx d) empty
  let current := openedWorld emptyWorld (vars.take k)
  let compact := openedValues ConLeche.σ₀ 0 values
  have atField := opening.fieldFormed m ag formed shared k D hit values fit
  have lengths : domains.length = vars.length := OpensWith.domainLength opening
  have valid : k < vars.length := lengths ▸ (List.getElem?_eq_some_iff.mp hit).1
  have selectedCount : (vars.take k).length = k := by simp [Nat.min_eq_left (Nat.le_of_lt valid)]
  have same : ∀ d, current.available d → compact (current.index d) = source d := by
    apply openedValuesSame (vars.take k) values emptyWorld ConLeche.σ₀ source
      (fit.length_eq.trans selectedCount.symm)
    · intro i x v hx hv
      have before : i < k := selectedCount ▸ (List.getElem?_eq_some_iff.mp hx).1
      have atRaw : vars[i]? = some x := by simpa [List.getElem?_take,before] using hx
      obtain ⟨d,A,rfl,position⟩ := positions i x atRaw
      refine ⟨d,A,rfl,?_⟩
      simp only [source,position,List.getD_eq_getElem?_getD,hv,Option.getD_some]
    · intro i impossible
      exact impossible.elim
  have typed := view.opens.terminalTyped view.reduces m ag atField source same
  have available := view.opens.walkedAvailable view.reduces m ag current atField.scope
  obtain ⟨inputs,scope,frame⟩ := view.opens.actualDomainFrames m ag current atField.scope atField.frame
  let after := openedWorld current args
  have terminalFrame : Frame after.depth (term n after.index terminal) := by
    rcases view.reduces with rfl | red
    · exact frame
    · let r : Reindexing := ⟨after.available,after.index,after.depth,after.below,after.ordered⟩
      exact ((soundness V Γ.1 Γ.2 n env m (fun _ => 0) ag r).1 _ _ red scope frame).1
  have terminalLoose : terminal.lbr = 0 := by
    have bound := ConLeche.Expr.looseBVarsBounded_iff.mp terminalFrame.2.1
    rw [boundedTerm] at bound
    omega
  refine ⟨typed,?_,inputs,terminalLoose⟩
  intro d used
  rcases openedWorldAvailable (vars.take k) emptyWorld d (available d used) with impossible | ⟨i,A,atTake⟩
  · exact impossible.elim
  · have before : i < k := selectedCount ▸ (List.getElem?_eq_some_iff.mp atTake).1
    have atRaw : vars[i]? = some (.fvar d A) := by simpa [List.getElem?_take,before] using atTake
    obtain ⟨d',A',eq,position⟩ := positions i _ atRaw
    obtain ⟨rfl,rfl⟩ := Expr.fvar.inj eq
    omega

theorem usesLocalBelow (d : Nat) : ∀ (e : Expr), usesLocal d e = true → d < e.fvb := by
  intro e
  induction e with
  | fvar k A _ =>
    intro used
    have : d = k := by simpa [usesLocal] using used
    change d < k+1
    omega
  | app a b iha ihb | pi a b iha ihb | lam a b iha ihb =>
    intro used
    simp only [usesLocal,Bool.or_eq_true] at used
    change d < max a.fvb b.fvb
    rcases used with h | h
    · have := iha h; omega
    · have := ihb h; omega
  | letE A val body ihA ihV ihB =>
    intro used
    simp only [usesLocal,Bool.or_eq_true] at used
    change d < max A.fvb (max val.fvb body.fvb)
    rcases used with (h | h) | h
    · have := ihA h; omega
    · have := ihV h; omega
    · have := ihB h; omega
  | proj c i a ih => exact ih
  | _ => intro used; simp [usesLocal] at used

/-- Erased translation reads only the renumbering of used locals. -/
theorem termErasedCongr (n : Names) (idx idx' : Nat → Nat) :
    ∀ (e : Expr), (∀ d, usesLocal d e = true → idx d = idx' d) →
      (term n idx e).eraseFVarTys = (term n idx' e).eraseFVarTys := by
  intro e
  induction e with
  | fvar d A _ =>
    intro same
    have eq := same d (by simp [usesLocal])
    simp [term,ConLeche.Expr.eraseFVarTys,ConLeche.Expr.replaceFVars,eq]
  | app a b iha ihb | pi a b iha ihb | lam a b iha ihb =>
    intro same
    have ea := iha (fun d h => same d (by simp [usesLocal,h]))
    have eb := ihb (fun d h => same d (by simp [usesLocal,h]))
    simp only [ConLeche.Expr.eraseFVarTys,term,ConLeche.Expr.replaceFVars] at ea eb ⊢
    rw [ea,eb]
  | letE A val body ihA ihV ihB =>
    intro same
    have ea := ihA (fun d h => same d (by simp [usesLocal,h]))
    have ev := ihV (fun d h => same d (by simp [usesLocal,h]))
    have eb := ihB (fun d h => same d (by simp [usesLocal,h]))
    simp only [ConLeche.Expr.eraseFVarTys,term,ConLeche.Expr.replaceFVars] at ea ev eb ⊢
    rw [ea,ev,eb]
  | proj c i a ih =>
    intro same
    have ea := ih same
    simp only [ConLeche.Expr.eraseFVarTys,term,ConLeche.Expr.replaceFVars] at ea ⊢
    rw [ea]
  | _ => intro _; rfl

/-- The candidate reading of a uniform term at a renumbering that may
move argument locals beyond the parameter depths. -/
theorem RecursiveOpening.candidateReadingAt {b member ctor Γ params level names}
    (opening : RecursiveOpening b member ctor Γ params level names)
    (injective : Function.Injective names.constant) (numParams : params.length = b.numParams)
    {e : Expr} (uniform : Uniform e [recursiveFamily b member] params (universes b.numUniverses b.large.toNat))
    (idx : Nat → Nat)
    (moved : ∀ d, idx d ≠ recursiveDepth params.length 1 opening.depths d → opening.minimumDepth ≤ d)
    {V : Type _} [ConLeche.SetTheory V] (M M' : ConLeche.Name → List Nat → V)
    (normal : ConLeche.Expr) (result : ConLeche.Level) (isorts : List (List ConLeche.Level))
    (agree : ∀ c, [names.constant member.former.index].contains c = false → M c = M' c)
    (literals : ∀ c ∈ ConLeche.litGuardNames, M c = M' c)
    (φ : ConLeche.Name → Nat) (ps prior : List V) (X : Nat → V) (count : ps.length = b.numParams)
    (read : let d := BlockData.ofRun M (singleBlock b member names normal result) isorts
      appList (M' (names.constant member.former.index) ((familyFormals b.numUniverses).map φ)) ps =
        d.toLfp.holeVal φ ps X 0) :
    let d := BlockData.ofRun M (singleBlock b member names normal result) isorts
    let σ := blockFrame d.nP d.k ps (d.toLfp.holes φ ps X) prior
    eval M φ σ ConLeche.ρ₀ (walkedAt (declarationNames names b.recFormals)
      (ConLeche.nestCanonSub [names.constant member.former.index]
        ((familyFormals b.numUniverses).map ConLeche.Level.param) params.length) params.length idx e) =
      eval M' φ σ ConLeche.ρ₀ (term (declarationNames names b.recFormals) idx e) := by
  intro d σ
  let ns := declarationNames names b.recFormals
  have canonical : params.map (fun x => (term ns idx x).eraseFVarTys) = ConLeche.nestPhs params.length := by
    rw [← FieldOpeningAt.parametersCanonical opening.frame]
    apply List.map_congr_left
    intro x member
    apply termErasedCongr
    intro q used
    apply Classical.byContradiction
    intro different
    have far := moved q different
    have near := Nat.lt_of_lt_of_le (usesLocalBelow q x used)
      (Nat.le_trans (memberFvbBound member) opening.parameterDepthBound)
    omega
  have named : memberNames ns [recursiveFamily b member] = d.names := by
    simp [memberNames,recursiveFamily,d,BlockData.ofRun,BlockData.ofStored,singleBlock,
      ConLeche.BlockShape.memberNames,Constant.translate,ns,declarationNames]
  have arity : params.length = d.nP := numParams
  have familyLevels : (universes b.numUniverses b.large.toNat).map (VLean.CoreSoundness.level ns) =
      d.lps.map ConLeche.Level.param := selectedFormals b names
  have equation := uniformCandidateReading uniform ns idx injective d named familyLevels arity
    (by change 1 = 1; rfl) canonical
    M M' agree literals φ ps prior X count (by
      intro i valid
      have zero : i = 0 := by change i < 1 at valid; omega
      subst i
      exact read) ConLeche.ρ₀
  have namedD : d.names = [names.constant member.former.index] := rfl
  have levelsD : d.lps = familyFormals b.numUniverses := rfl
  dsimp only [σ]
  rw [← arity] at equation ⊢
  simpa only [walkedAt,namedD,levelsD,ns] using equation

/-- Supplying a value beyond the holes keeps a candidate block frame. -/
theorem blockFrameSet {V : Type _} [ConLeche.SetTheory V] (nP k : Nat) (ps hs prior : List V)
    (j : Nat) (x : V) (beyond : nP+k ≤ j) :
    ∃ prior', setF (blockFrame nP k ps hs prior) j x = blockFrame nP k ps hs prior' := by
  let at' := j-(nP+k)
  refine ⟨(List.range (max prior.length (at'+1))).map
    (fun l => if l = at' then x else prior.getD l empty),?_⟩
  funext l
  unfold setF blockFrame
  by_cases parameter : l < nP
  · simp only [show l ≠ j by omega,parameter,ite_true,ite_false]
  · by_cases hole : l < nP+k
    · simp only [show l ≠ j by omega,parameter,hole,ite_true,ite_false]
    · simp only [parameter,hole,ite_false]
      simp only [List.getD_eq_getElem?_getD (l := List.map _ _),List.getElem?_map]
      by_cases hit : l = j
      · subst l
        rw [List.getElem?_range (by omega)]
        simp [at']
      · by_cases inside : l-(nP+k) < max prior.length (at'+1)
        · rw [List.getElem?_range inside]
          simp [hit,show l-(nP+k) ≠ at' by omega,List.getD_eq_getElem?_getD]
        · rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_lt inside)]
          simp only [hit,ite_false,Option.map_none,Option.getD_none]
          rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega)]
          rfl

/-- The selected endpoint of a walked function field is a type at every
frame reached from a fitting candidate prefix by fitting walked argument
values. The fit is the raw constructor fit at that prefix. -/
theorem RecursiveOpening.endpointFramesTyped {b member ctor Γ params level names}
    (opening : RecursiveOpening b member ctor Γ params level names)
    (injective : Function.Injective names.constant) (numParams : params.length = b.numParams)
    {V : Type _} [ConLeche.SetTheory V] {env : ConLeche.Env} (m : EnvModel V env)
    (ag : CoreSoundness.Agreements Γ.1 Γ.2 names env) (φ : ConLeche.Name → Nat)
    (formed : FormedAt m.M φ (declarationNames names b.recFormals) emptyWorld ConLeche.σ₀ opening.shifted)
    (shared : SharedLocals m.M φ (declarationNames names b.recFormals) emptyWorld ConLeche.σ₀ params)
    {i : Nat} {domain terminal cursor : Expr} {args argDomains : List Expr}
    (hit : opening.fieldDomains[i]? = some domain)
    (view : RecursiveFieldView opening.annotation Γ b member params opening.minimumDepth
      domain terminal args argDomains cursor)
    (uniform : Uniform terminal [recursiveFamily b member] params (universes b.numUniverses b.large.toNat))
    (M : ConLeche.Name → List Nat → V) (normal : ConLeche.Expr) (result : ConLeche.Level)
    (isorts : List (List ConLeche.Level))
    (agree : ∀ c, [names.constant member.former.index].contains c = false → M c = m.M c)
    (literals : ∀ c ∈ ConLeche.litGuardNames, M c = m.M c)
    (ps prior : List V) (X : Nat → V) (count : ps.length = b.numParams)
    (read : let d := BlockData.ofRun M (singleBlock b member names normal result) isorts
      appList (m.M (names.constant member.former.index) ((familyFormals b.numUniverses).map φ)) ps =
        d.toLfp.holeVal φ ps X 0)
    (fit : FitsS (evalTele m.M φ ConLeche.σ₀ (params.length+i) ConLeche.ρ₀
      (term (declarationNames names b.recFormals) emptyWorld.index opening.shifted)) (ps ++ prior))
    (base : Nat) (later : params.length+1+i ≤ base) :
    let d := BlockData.ofRun M (singleBlock b member names normal result) isorts
    let W := opening.walkedTerm (closeArguments args argDomains terminal)
    ∀ τ, SpineReach base (recursiveSpineDomains M φ args.length base W)
        (blockFrame d.nP d.k ps (d.toLfp.holes φ ps X) prior) τ →
      IsTy (evalF M φ (openRestE W base args.length) τ) := by
  intro d W
  let ns := declarationNames names b.recFormals
  let idx₀ := recursiveDepth params.length 1 opening.depths
  let sub := ConLeche.nestCanonSub [names.constant member.former.index]
    ((familyFormals b.numUniverses).map ConLeche.Level.param) params.length
  have size : ps.length = params.length := count.trans numParams.symm
  have parameters : d.nP = params.length := numParams.symm
  have members : d.k = 1 := rfl
  have atAll : (opening.paramDomains ++ opening.fieldDomains)[params.length+i]? = some domain := by
    rw [← opening.paramDomainCount,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
    exact hit
  obtain ⟨typed,below,inputs,endpoint⟩ := opening.rawTelescope.fieldEndpoint m
    (agreementsAtFormals (Γ := Γ) ag b.recFormals) formed (by simpa using shared) opening.depths
    (fun j x h => FieldOpeningAt.position opening.frame h) atAll view (ps ++ prior) fit
  let P : (Nat → V) → Prop := fun σ => ∃ prior', σ = blockFrame d.nP d.k ps (d.toLfp.holes φ ps X) prior'
  have frames : ∀ σ j x, P σ → params.length+1 ≤ j → P (setF σ j x) := by
    rintro σ j x ⟨prior',rfl⟩ beyond
    exact blockFrameSet d.nP d.k ps _ prior' j x (by rw [parameters,members]; exact beyond)
  have shape := view.opens.argDepths (fun q => opening.minimumDepth ≤ q)
    (fun x member => localsAfterDepth view.order member)
  apply closedEndpointTyped ns sub (nestCanonSubClosed _ _ _) params.length M m.M φ
    (fun q => opening.minimumDepth ≤ q) idx₀ P (params.length+1) (Nat.le_succ _) frames terminal endpoint
    args argDomains idx₀ base (blockFrame d.nP d.k ps (d.toLfp.holes φ ps X) prior)
    (fun q => (ps ++ prior).getD (opening.depths q) empty) shape inputs (by omega) (fun q h => (h rfl).elim)
  · intro idx' σ' e moved framed mem
    obtain ⟨prior',rfl⟩ := framed
    have uniformE : Uniform e [recursiveFamily b member] params (universes b.numUniverses b.large.toNat) := by
      rcases List.mem_cons.mp mem with rfl | inside
      · exact uniform
      · exact .uniform_plain _ _ _ _ (view.independentDomains e inside)
    exact opening.candidateReadingAt injective numParams uniformE idx' moved M m.M normal result isorts
      agree literals φ ps prior' X count read
  · exact ⟨prior,rfl⟩
  · intro q used
    have early := below q used
    refine ⟨?_,?_⟩
    · simp only [idx₀,recursiveDepth]
      split <;> omega
    · change blockFrame d.nP d.k ps _ prior (recursiveDepth params.length 1 opening.depths q) = _
      rw [parameters,members]
      exact recursiveFramePullback params.length 1 ps _ prior size opening.depths q
  · exact typed

end VLean.Core.Families
