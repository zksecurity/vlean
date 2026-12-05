import Proof.Families.RecursiveHypothesisRead
import Proof.Families.GeneratedScope

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness Locality VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel
open ConLeche.SetTheory ConLeche.SetTheory.Tower

/-! The model transfer consumed by `RecursiveCallInfo.hypothesisValue`.
A row's argument domains and indices reference only kept constants and
never the recursive former, so any two models that agree on the kept
constants other than the former, and on the literal guard names, read
them alike. Annotations of locals and projection names are not read. -/

variable {V : Type _} [ConLeche.SetTheory V] {M N : ConLeche.Name → List Nat → V}

private theorem memberSingleton {slot c : Nat} {block : List Expr} {b : Bool}
    (h : IndMember slot block b) {us : List Level} (eq : block = [.const c us]) (no : b = false) :
    slot ≠ c := by
  cases h with
  | ind_member_nil => cases eq
  | ind_member_snoc entry us' p b' prev =>
    have empty : p = [] := by
      have := congrArg List.length eq
      simp only [List.length_append, List.length_cons, List.length_nil] at this
      exact List.eq_nil_of_length_eq_zero (by omega)
    subst empty
    simp only [List.nil_append, List.cons.injEq, Expr.const.injEq, and_true] at eq
    obtain ⟨rfl,_⟩ := eq
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at no
    exact no.1

private theorem natValAgree (literals : ∀ nm ∈ ConLeche.litGuardNames, M nm = N nm) (k : Nat) :
    ConLeche.natLitVal M k = ConLeche.natLitVal N k := by
  induction k with
  | zero => simp [ConLeche.natLitVal,literals ConLeche.natZeroName (by decide)]
  | succ k ih => simp [ConLeche.natLitVal,ih,literals ConLeche.natSuccName (by decide)]

/-- Two models agreeing on the kept constants other than `former`, and on
the literal guard names, read a kept term without `former` alike. -/
theorem keptClearEval {K : Nat → Prop} (n : Names) (idx : Nat → Nat) (former : Nat) (us : List Level)
    (same : ∀ c, K c → c ≠ former → M (n.constant c) = N (n.constant c))
    (literals : ∀ nm ∈ ConLeche.litGuardNames, M nm = N nm)
    (φ : ConLeche.Name → Nat) {t : Expr} {b : Bool} (occ : Occurs t [.const former us] b) (no : b = false)
    (h : Kept K t) (σ ρ : Nat → V) :
    eval M φ σ ρ (term n idx t) = eval N φ σ ρ (term n idx t) := by
  generalize hb : [Expr.const former us] = block at occ
  induction occ generalizing ρ with
  | occurs_leaf e block leaf =>
    cases e <;> simp only [occurrenceLeaf, Bool.false_eq_true] at leaf <;> first | rfl | skip
    case natLit k => exact natValAgree literals k
    case strLit s =>
      simp only [term,eval_strLit,ConLeche.strLitVal,natValAgree literals,
        literals ConLeche.stringOfListName (by decide), literals ConLeche.listNilName (by decide),
        literals ConLeche.charName (by decide),literals ConLeche.listConsName (by decide),
        literals ConLeche.charOfNatName (by decide)]
  | occurs_const slot us' block b member =>
    subst no
    simp only [term,eval_const,same slot h (memberSingleton member hb.symm rfl)]
  | occurs_proj slot i x block b target ih => simp only [term,eval_proj,ih no h _ hb]
  | occurs_app a c block l r first second iha ihc =>
    obtain ⟨hl,hr⟩ := Bool.or_eq_false_iff.mp no
    simp only [term,eval_app,iha hl h.1 _ hb,ihc hr h.2 _ hb]
  | occurs_lam a c block l r first second iha ihc =>
    obtain ⟨hl,hr⟩ := Bool.or_eq_false_iff.mp no
    simp only [term,eval_lam,iha hl h.1 _ hb,ihc hr h.2 _ hb]
  | occurs_pi a c block l r first second iha ihc =>
    obtain ⟨hl,hr⟩ := Bool.or_eq_false_iff.mp no
    simp only [term,eval_forallE,iha hl h.1 _ hb,ihc hr h.2 _ hb]
  | occurs_let a c v block l r w first second val iha ihc ihv =>
    simp only [Bool.or_eq_false_iff] at no
    simp only [term,eval_letE,ihv no.2 h.2.1 _ hb,ihc no.1.2 h.2.2 _ hb]

/-- A checked row's argument domains and indices keep the references of
its field domain: opening its telescope, optionally reducing the cursor
and reading the family application add none. -/
theorem RecursiveCallInfo.kept {ann Γ b member params depth motive recApplied}
    (info : RecursiveCallInfo ann Γ b member params depth motive recApplied)
    {K : Nat → Prop} (cl : Locality.Closed Γ.1 Γ.2 K) (domain : Kept K info.domain) :
    ∀ x ∈ info.argumentDomains ++ info.indices, Kept K x := by
  obtain ⟨_,domains,cursor⟩ := info.view.opens.references cl domain (by simp)
  have terminal : Kept K info.terminal := by
    rcases info.view.reduces with e | red
    · exact e ▸ cursor
    · exact (Locality.replayFull true cl (A := K) (fun _ => id) red cursor).1
  rw [info.target] at terminal
  have all := ((Locality.foldKept _ _).mp terminal).2
  intro x mem
  rcases List.mem_append.mp mem with d | i
  · exact domains x d
  · exact all x (List.mem_append_right _ i)

/-- A row's indices do not mention the recursive family. -/
theorem RecursiveCallInfo.indicesAbsent {ann Γ b member params depth motive recApplied}
    (info : RecursiveCallInfo ann Γ b member params depth motive recApplied) :
    ∀ x ∈ info.indices, Occurs x [recursiveFamily b member] false := by
  obtain ⟨tail,form,_,absent⟩ := IndApp.recursiveTail info.result
  have tailEq : tail = info.indices :=
    List.append_cancel_left (appsConstInj _ _ (form.symm.trans info.target))
  exact tailEq ▸ absent

/-- The transfer premise of `RecursiveCallInfo.hypothesisValue`, from
kept references: two models agreeing on every kept constant other than
the recursive former, and on the literal guard names, read the row's
argument domains and indices alike. -/
theorem RecursiveCallInfo.transfer {ann Γ b member params depth motive recApplied}
    (info : RecursiveCallInfo ann Γ b member params depth motive recApplied)
    {K : Nat → Prop} (cl : Locality.Closed Γ.1 Γ.2 K) (domain : Kept K info.domain)
    (names : Names) (M N : ConLeche.Name → List Nat → V)
    (same : ∀ c, K c → c ≠ member.former.index → M (names.constant c) = N (names.constant c))
    (literals : ∀ nm ∈ ConLeche.litGuardNames, M nm = N nm) (φ : ConLeche.Name → Nat) :
    ∀ x ∈ info.argumentDomains ++ info.indices, ∀ (idx : Nat → Nat) (τ : Nat → V),
      eval M φ τ ConLeche.ρ₀ (term (declarationNames names b.recFormals) idx x) =
        eval N φ τ ConLeche.ρ₀ (term (declarationNames names b.recFormals) idx x) := by
  intro x mem idx τ
  have absent : Occurs x [recursiveFamily b member] false := by
    rcases List.mem_append.mp mem with d | i
    · exact info.view.independentDomains x d
    · exact info.indicesAbsent x i
  exact keptClearEval (declarationNames names b.recFormals) idx member.former.index _ same literals φ
    absent rfl (info.kept cl domain x mem) τ ConLeche.ρ₀

/-- The selected field domain keeps the references of the shifted
constructor type and of the parameters. -/
theorem RecursiveCallInfo.domainKept {ann Γ b member params depth motive recApplied}
    (info : RecursiveCallInfo ann Γ b member params depth motive recApplied)
    {ctor level names} (opening : RecursiveOpening b member ctor Γ params level names)
    (domainHit : opening.fieldDomains[info.position]? = some info.domain)
    {K : Nat → Prop} (cl : Locality.Closed Γ.1 Γ.2 K)
    (shifted : Kept K opening.shifted) (parameters : ∀ x ∈ params, Kept K x) :
    Kept K info.domain := by
  obtain ⟨_,domains,_⟩ := opening.rawTelescope.references cl shifted
    (by simpa using parameters)
  exact domains _ (List.mem_append_right _ (List.mem_of_getElem? domainHit))

/-- `hypothesisValue` with its model transfer read from kept references. -/
theorem RecursiveCallInfo.hypothesisValueOfKept {ann Γ b member params depth motive recApplied}
    (info : RecursiveCallInfo ann Γ b member params depth motive recApplied)
    {ctor level names} (opening : RecursiveOpening b member ctor Γ params level names)
    (injective : Function.Injective names.constant)
    (annotation : opening.annotation = ann) (minimum : opening.minimumDepth = depth)
    (fieldHit : opening.fields[info.position]? = some info.field)
    (domainHit : opening.fieldDomains[info.position]? = some info.domain)
    (motiveBound : motive.fvb ≤ depth) (fieldsBound : arrayFvb opening.fields ≤ depth)
    {E : ConLeche.Env} (m : EnvModel V E) (ag : Agreements Γ.1 Γ.2 names E)
    (φ : ConLeche.Name → Nat)
    (formed : FormedAt m.M φ (declarationNames names b.recFormals) emptyWorld ConLeche.σ₀ opening.shifted)
    (shared : SharedLocals m.M φ (declarationNames names b.recFormals) emptyWorld ConLeche.σ₀ params)
    (M : ConLeche.Name → List Nat → V)
    {K : Nat → Prop} (cl : Locality.Closed Γ.1 Γ.2 K)
    (shiftedKept : Kept K opening.shifted) (parameters : ∀ x ∈ params, Kept K x)
    (same : ∀ c, K c → c ≠ member.former.index → M (names.constant c) = m.M (names.constant c))
    (literals : ∀ nm ∈ ConLeche.litGuardNames, M nm = m.M nm)
    (ps fs : List V) (σ : Nat → V) (count : ps.length = params.length)
    (raw : argumentValues σ (params ++ opening.fields) = ps ++ fs)
    (fit : FitsS (evalTele m.M φ ConLeche.σ₀ (params.length+info.position) ConLeche.ρ₀
      (term (declarationNames names b.recFormals) emptyWorld.index opening.shifted))
        (ps ++ fs.take info.position)) :
    let q := info.generated opening M φ ps fs
    eval m.M φ σ ConLeche.ρ₀ (term (declarationNames names b.recFormals) id info.hypothesisType) =
      piTele q.tele (fun values => app (appList
        (eval m.M φ σ ConLeche.ρ₀ (term (declarationNames names b.recFormals) id motive)) (q.is values)) (q.x values)) :=
  info.hypothesisValue opening injective annotation minimum fieldHit domainHit motiveBound fieldsBound
    m ag φ formed shared M
    (info.transfer cl (info.domainKept opening domainHit cl shiftedKept parameters) names M m.M
      same literals φ)
    ps fs σ count raw fit

end VLean.Core.Families
