import Proof.Families.RecursiveOpening
import Proof.Families.RecursiveCallReadout
import Proof.Families.RecursorArguments

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower

variable {V : Type _} [ConLeche.SetTheory V]

private theorem orderedRight {xs ys : List Expr} (h : OrderedBinders (xs ++ ys)) : OrderedBinders ys :=
  ⟨fun x hx => h.locals x (List.mem_append_right _ hx),
    (List.pairwise_append.mp (List.map_append ▸ h.increasing)).2.1⟩

private theorem translatedMembers (ns : Names) {M : ConLeche.Name → List Nat → V} {φ : ConLeche.Name → Nat}
    (σ : Nat → V) {xs : List Expr} (order : OrderedBinders xs)
    (mem : ∀ x ∈ xs, σ (localDepth x) ∈ˢ eval M φ σ ConLeche.ρ₀ (term ns id (localDomain x))) :
    ∀ d A, ConLeche.Expr.fvar d A ∈ xs.map (term ns id) → σ d ∈ˢ eval M φ σ ConLeche.ρ₀ A := by
  intro d A hit
  obtain ⟨x,hx,eq⟩ := List.mem_map.mp hit
  rw [order.locals x hx] at eq
  simp only [term,id_eq,ConLeche.Expr.fvar.injEq] at eq
  exact eq.1 ▸ eq.2 ▸ mem x hx

/-- A recursive minor, read at one valuation of its fields and induction
hypotheses, returns the motive at the constructor's result indices and
application. The binders are read from the minor's actual Pi closure. -/
theorem RecursiveMinor.branchValues {fields prefixVars resultIndices hyps calls : List Expr}
    {motive minor ctorApp : Expr} {minorDepth : Nat} {minorType rhs : Expr}
    (shape : RecursiveMinor fields prefixVars resultIndices hyps calls motive minor ctorApp minorDepth minorType rhs)
    (fieldOrder : OrderedBinders fields) (ns : Names)
    {M : ConLeche.Name → List Nat → V} {φ : ConLeche.Name → Nat} (σ : Nat → V)
    (minorMem : σ minorDepth ∈ˢ eval M φ σ ConLeche.ρ₀ (term ns id minorType))
    (fieldMem : ∀ x ∈ fields, σ (localDepth x) ∈ˢ eval M φ σ ConLeche.ρ₀ (term ns id (localDomain x)))
    (hypMem : ∀ x ∈ hyps, σ (localDepth x) ∈ˢ eval M φ σ ConLeche.ρ₀ (term ns id (localDomain x))) :
    appList (σ minorDepth) (argumentValues σ fields ++ argumentValues σ hyps) ∈ˢ
      app (appList (eval M φ σ ConLeche.ρ₀ (term ns id motive))
          (resultIndices.map fun a => eval M φ σ ConLeche.ρ₀ (term ns id a)))
        (eval M φ σ ConLeche.ρ₀ (term ns id ctorApp)) := by
  have hypOrder : OrderedBinders hyps := orderedOfLocals shape.orderedHyps
  have readPi := reopenBinders (fun _ _ _ _ _ => id) shape.typeShape ns id
  have fit := readPi.applyValues σ ConLeche.ρ₀ (σ minorDepth) minorMem (by
    intro d A hit
    rw [List.map_append] at hit
    rcases List.mem_append.mp hit with h | h
    · exact translatedMembers ns σ fieldOrder fieldMem d A h
    · exact translatedMembers ns σ hypOrder hypMem d A h)
  rw [List.map_append,List.map_append,argumentsEval ns σ _ _ fieldOrder,argumentsEval ns σ _ _ hypOrder] at fit
  simp only [term,eval_app] at fit
  rw [show term ns id (apps motive resultIndices) =
      ConLeche.Expr.mkAppN (term ns id motive) (resultIndices.map (term ns id)) from RecursorProof.translateApps ..,
    eval_mkAppN_appList,List.map_map] at fit
  exact fit

/-- The readout's minor is applied to its actual fields and then to the
hypotheses of its actual recursive rows, in constructor order. The rows
retain the calls used by the rule equation. Hypothesis membership is read
at each row's own closed hypothesis type. -/
theorem RecursiveConstructorReadout.minorBranch {ann ΓF ΓR b member ctor params prefixVars motive minor
      blockLevel recursive names}
    (r : RecursiveConstructorReadout ann ΓF ΓR b member ctor params prefixVars motive minor blockLevel recursive names)
    (order : OrderedBinders (params ++ r.fields))
    {M : ConLeche.Name → List Nat → V} {φ : ConLeche.Name → Nat} (σ : Nat → V)
    (minorMem : σ r.minorDepth ∈ˢ eval M φ σ ConLeche.ρ₀
      (term (declarationNames names b.recFormals) id r.minorType))
    (fieldMem : ∀ x ∈ r.fields, σ (localDepth x) ∈ˢ eval M φ σ ConLeche.ρ₀
      (term (declarationNames names b.recFormals) id (localDomain x))) :
    let ns := declarationNames names b.recFormals
    let recApplied := apps (.const member.recursor.index (universes (b.numUniverses+b.large.toNat) 0)) prefixVars
    ∃ infos : List (RecursiveCallInfo ann ΓF b member params r.minimumDepth motive recApplied),
      infos.map RecursiveCallInfo.hypothesis = r.hypotheses ∧ infos.map RecursiveCallInfo.call = r.calls ∧
      infos.map RecursiveCallInfo.field = r.recursiveFields ∧
      RecursiveCallsAligned r.fields r.fieldDomains r.walkedDomains infos ∧
      ((∀ info ∈ infos, σ info.hypothesisDepth ∈ˢ eval M φ σ ConLeche.ρ₀ (term ns id info.hypothesisType)) →
        appList (σ r.minorDepth) (argumentValues σ r.fields ++ infos.map fun info => σ info.hypothesisDepth) ∈ˢ
          app (appList (eval M φ σ ConLeche.ρ₀ (term ns id motive))
              (r.resultExprs.map fun a => eval M φ σ ConLeche.ρ₀ (term ns id a)))
            (appList (M (names.constant ctor.index) ((familyFormals b.numUniverses).map φ))
              (argumentValues σ (params ++ r.fields)))) := by
  intro ns recApplied
  obtain ⟨infos,hyps,calls,fields,aligned⟩ := r.folded.callReadout
  refine ⟨infos,hyps,calls,fields,aligned,?_⟩
  intro hypMem
  have hypValues : argumentValues σ r.hypotheses = infos.map fun info => σ info.hypothesisDepth := by
    rw [← hyps,argumentValues,List.map_map]
    rfl
  have branch := r.minorShape.branchValues (orderedRight order) ns σ minorMem fieldMem (by
    intro x hx
    rw [← hyps] at hx
    obtain ⟨info,mem,rfl⟩ := List.mem_map.mp hx
    exact hypMem info mem)
  rw [hypValues,readApplication b names σ ctor.index (params ++ r.fields) order.locals] at branch
  exact branch

/-- Valuations reached by assigning the closed arguments in order, each a
member of its annotation at the valuation reached so far. -/
inductive ArgumentReach (M : ConLeche.Name → List Nat → V) (φ : ConLeche.Name → Nat) (ns : Names) (σ : Nat → V) :
    List Expr → (Nat → V) → Prop
  | nil : ArgumentReach M φ ns σ [] σ
  | snoc {p : List Expr} {τ : Nat → V} {d : Nat} {A : Expr} {x : V}
      (prev : ArgumentReach M φ ns σ p τ) (mem : x ∈ˢ eval M φ τ ConLeche.ρ₀ (term ns id A)) :
      ArgumentReach M φ ns σ (p ++ [.fvar d A]) (setF τ d x)

private theorem termFvarsBelow (ns : Names) {k : Nat} : ∀ e : Expr, e.fvb ≤ k → (term ns id e).fvarsBelow k := by
  intro e
  induction e <;> intro h <;> simp_all [term,Expr.fvb,ConLeche.Expr.fvarsBelow,Nat.max_le] <;> omega

private theorem abstractedFvb {e out : Expr} {d k : Nat} {a : Expr} (h : Abs e [.fvar d a] d k out)
    (bound : out.fvb ≤ d) : e.fvb ≤ d+1 := by
  generalize hs : [Expr.fvar d a] = xs at h
  induction h with
  | abs_skip _ _ _ _ _ b => omega
  | abs_hit i j t xs d k _ lookup =>
    rw [← hs] at lookup
    have eq := lookupExpr lookup
    cases j with
    | zero => simp at eq; obtain ⟨rfl,rfl⟩ := eq; simp [Expr.fvb]
    | succ j => simp at eq
  | abs_keep => exact Nat.le_succ_of_le bound
  | _ => simp_all [Expr.fvb,Nat.max_le] <;> omega

private theorem readAbstracted (ns : Names) {M : ConLeche.Name → List Nat → V} {φ : ConLeche.Name → Nat}
    {e out ty : Expr} {d : Nat} (h : Abs e [.fvar d ty] d 0 out) (bound : out.fvb ≤ d) (closed : e.lbr = 0)
    (τ : Nat → V) (x : V) :
    eval M φ τ (ConLeche.push x ConLeche.ρ₀) (term ns id out) = eval M φ (setF τ d x) ConLeche.ρ₀ (term ns id e) := by
  rw [singletonAbstraction ns d 0 e ty out h bound,← instE_zero]
  apply eval_abstract1F
  · rw [ConLeche.Expr.looseBVarsBounded_iff,boundedTerm,closed]; exact Nat.le_refl _
  · exact termFvarsBelow ns e (abstractedFvb h bound)

/-- A lambda and a Pi closed over the same actual arguments: the closed
lambda lies in the closed Pi when its body lies in the Pi's body, a type,
at every valuation reached through the arguments. -/
theorem closedLambdaMember (ns : Names) {M : ConLeche.Name → List Nat → V} {φ : ConLeche.Name → Nat}
    (σ : Nat → V) {ePi outPi : Expr} {xs : List Expr} (pi : ClosePi Abs ePi xs outPi) :
    ∀ {eLam outLam : Expr}, CloseLam Abs eLam xs outLam →
      (∀ τ, ArgumentReach M φ ns σ xs τ →
        eval M φ τ ConLeche.ρ₀ (term ns id eLam) ∈ˢ eval M φ τ ConLeche.ρ₀ (term ns id ePi) ∧
          IsTy (eval M φ τ ConLeche.ρ₀ (term ns id ePi))) →
      eval M φ σ ConLeche.ρ₀ (term ns id outLam) ∈ˢ eval M φ σ ConLeche.ρ₀ (term ns id outPi) := by
  induction pi with
  | close_pi_nil e _ =>
    intro eLam outLam lam reading
    generalize hxs : ([] : List Expr) = xs at lam
    cases lam with
    | close_lam_nil => exact (reading σ .nil).1
    | close_lam_snoc => simp at hxs
  | close_pi_snoc e ty bPi outPi d p boundPi absPi prevPi srcPi _ ih =>
    intro eLam outLam lam reading
    generalize hxs : p ++ [Expr.fvar d ty] = xs at lam
    cases lam with
    | close_lam_nil => simp at hxs
    | close_lam_snoc _ ty' bLam _ d' p' boundLam absLam prevLam srcLam _ =>
      obtain ⟨rfl,last⟩ := List.append_inj' hxs rfl
      simp only [List.cons.injEq,Expr.fvar.injEq,and_true] at last
      obtain ⟨rfl,rfl⟩ := last
      apply ih prevLam
      intro τ reached
      refine ⟨?_,by simp only [term,eval_forallE]; exact IsTy_piV⟩
      simp only [term,eval_lam,eval_forallE]
      apply lamV_mem
      · intro x mem
        rw [readAbstracted ns absLam boundLam srcLam,readAbstracted ns absPi boundPi srcPi]
        exact (reading _ (.snoc reached mem)).1
      · intro x mem
        rw [readAbstracted ns absPi boundPi srcPi]
        exact (reading _ (.snoc reached mem)).2

/-- The actual call of one recursive row lies in that row's hypothesis
type, given the recursor's value in the motive fibre at each argument
valuation reached through the row's actual argument telescope. -/
theorem RecursiveCallInfo.callMember {ann Γ b member params depth motive recApplied}
    (info : RecursiveCallInfo ann Γ b member params depth motive recApplied) (ns : Names)
    {M : ConLeche.Name → List Nat → V} {φ : ConLeche.Name → Nat} (σ : Nat → V)
    (reading : ∀ τ, ArgumentReach M φ ns σ info.arguments τ →
      eval M φ τ ConLeche.ρ₀ (term ns id (.app (apps recApplied info.indices) (apps info.field info.arguments))) ∈ˢ
        eval M φ τ ConLeche.ρ₀ (term ns id (.app (apps motive info.indices) (apps info.field info.arguments))) ∧
      IsTy (eval M φ τ ConLeche.ρ₀ (term ns id (.app (apps motive info.indices) (apps info.field info.arguments))))) :
    eval M φ σ ConLeche.ρ₀ (term ns id info.call) ∈ˢ eval M φ σ ConLeche.ρ₀ (term ns id info.hypothesisType) :=
  closedLambdaMember ns σ info.hypothesisShape info.callShape reading

/-- The readout's minor at its actual fields and, at each hypothesis
slot, the value of that row's actual call. Each call is checked against
its own hypothesis type through the recursor's reading at that row. -/
theorem RecursiveConstructorReadout.minorBranchCalls {ann ΓF ΓR b member ctor params prefixVars motive minor
      blockLevel recursive names}
    (r : RecursiveConstructorReadout ann ΓF ΓR b member ctor params prefixVars motive minor blockLevel recursive names)
    (order : OrderedBinders (params ++ r.fields))
    {M : ConLeche.Name → List Nat → V} {φ : ConLeche.Name → Nat} (σ : Nat → V)
    (minorMem : σ r.minorDepth ∈ˢ eval M φ σ ConLeche.ρ₀
      (term (declarationNames names b.recFormals) id r.minorType))
    (fieldMem : ∀ x ∈ r.fields, σ (localDepth x) ∈ˢ eval M φ σ ConLeche.ρ₀
      (term (declarationNames names b.recFormals) id (localDomain x))) :
    let ns := declarationNames names b.recFormals
    let recApplied := apps (.const member.recursor.index (universes (b.numUniverses+b.large.toNat) 0)) prefixVars
    ∃ infos : List (RecursiveCallInfo ann ΓF b member params r.minimumDepth motive recApplied),
      infos.map RecursiveCallInfo.hypothesis = r.hypotheses ∧ infos.map RecursiveCallInfo.call = r.calls ∧
      infos.map RecursiveCallInfo.field = r.recursiveFields ∧
      RecursiveCallsAligned r.fields r.fieldDomains r.walkedDomains infos ∧
      ((∀ info ∈ infos, σ info.hypothesisDepth = eval M φ σ ConLeche.ρ₀ (term ns id info.call) ∧
        ∀ τ, ArgumentReach M φ ns σ info.arguments τ →
          eval M φ τ ConLeche.ρ₀ (term ns id (.app (apps recApplied info.indices) (apps info.field info.arguments))) ∈ˢ
            eval M φ τ ConLeche.ρ₀ (term ns id (.app (apps motive info.indices) (apps info.field info.arguments))) ∧
          IsTy (eval M φ τ ConLeche.ρ₀ (term ns id (.app (apps motive info.indices) (apps info.field info.arguments))))) →
        appList (σ r.minorDepth) (argumentValues σ r.fields ++
            r.calls.map fun call => eval M φ σ ConLeche.ρ₀ (term ns id call)) ∈ˢ
          app (appList (eval M φ σ ConLeche.ρ₀ (term ns id motive))
              (r.resultExprs.map fun a => eval M φ σ ConLeche.ρ₀ (term ns id a)))
            (appList (M (names.constant ctor.index) ((familyFormals b.numUniverses).map φ))
              (argumentValues σ (params ++ r.fields)))) := by
  intro ns recApplied
  obtain ⟨infos,hyps,calls,fields,aligned,branch⟩ := r.minorBranch order σ minorMem fieldMem
  refine ⟨infos,hyps,calls,fields,aligned,?_⟩
  intro rows
  have values : (infos.map fun info => σ info.hypothesisDepth) =
      r.calls.map fun call => eval M φ σ ConLeche.ρ₀ (term ns id call) := by
    rw [← calls,List.map_map]
    exact List.map_congr_left fun info mem => (rows info mem).1
  rw [← values]
  apply branch
  intro info mem
  rw [(rows info mem).1]
  exact info.callMember ns σ (rows info mem).2

end VLean.Core.Families
