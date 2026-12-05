import Proof.Families.MutualCallData
import Proof.Families.RecursiveCallTransfer

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness Locality VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel
open ConLeche.SetTheory ConLeche.SetTheory.Tower

private theorem indMemberAbsent {slot : Nat} {block : List Expr} {bit : Bool}
    (h : IndMember slot block bit) (no : bit = false) :
    ∀ c us, Expr.const c us ∈ block → slot ≠ c := by
  induction h with
  | ind_member_nil => simp
  | ind_member_snoc entry us p bit prev ih =>
    obtain ⟨different,off⟩ := Bool.or_eq_false_iff.mp no
    intro c vs mem
    rcases List.mem_append.mp mem with old | new
    · exact ih off c vs old
    · obtain eq := List.mem_singleton.mp new
      obtain ⟨rfl,_⟩ := Expr.const.inj eq
      exact of_decide_eq_false different

variable {V : Type _} [ConLeche.SetTheory V] {M N : ConLeche.Name → List Nat → V}

private theorem mutualNatValAgree (literals : ∀ nm ∈ ConLeche.litGuardNames, M nm = N nm) (k : Nat) :
    ConLeche.natLitVal M k = ConLeche.natLitVal N k := by
  induction k with
  | zero => simp [ConLeche.natLitVal,literals ConLeche.natZeroName (by decide)]
  | succ k ih => simp [ConLeche.natLitVal,ih,literals ConLeche.natSuccName (by decide)]

/-- Kept terms absent from a block read alike in models agreeing on
kept constants outside that block and on the literal guard values. -/
theorem keptBlockClearEval {K : Nat → Prop} (n : Names) (idx : Nat → Nat) {block : List Expr}
    (same : ∀ c, K c → (∀ us, Expr.const c us ∉ block) → M (n.constant c) = N (n.constant c))
    (literals : ∀ nm ∈ ConLeche.litGuardNames, M nm = N nm)
    (φ : ConLeche.Name → Nat) {t : Expr} {bit : Bool} (occ : Occurs t block bit) (no : bit = false)
    (h : Kept K t) (σ ρ : Nat → V) :
    eval M φ σ ρ (term n idx t) = eval N φ σ ρ (term n idx t) := by
  induction occ generalizing ρ with
  | occurs_leaf e block leaf =>
    cases e <;> simp only [occurrenceLeaf,Bool.false_eq_true] at leaf <;> first | rfl | skip
    case natLit k => exact mutualNatValAgree literals k
    case strLit str =>
      simp only [term,eval_strLit,ConLeche.strLitVal,mutualNatValAgree literals,
        literals ConLeche.stringOfListName (by decide),literals ConLeche.listNilName (by decide),
        literals ConLeche.charName (by decide),literals ConLeche.listConsName (by decide),
        literals ConLeche.charOfNatName (by decide)]
  | occurs_const slot us block bit member =>
    have absent : ∀ vs, Expr.const slot vs ∉ block := by
      intro vs mem
      exact indMemberAbsent member no slot vs mem rfl
    simp only [term,eval_const,same slot h absent]
  | occurs_proj slot i x block bit target ih => simp only [term,eval_proj,ih same no h _]
  | occurs_app a c block l r first second iha ihc =>
    obtain ⟨hl,hr⟩ := Bool.or_eq_false_iff.mp no
    simp only [term,eval_app,iha same hl h.1 _,ihc same hr h.2 _]
  | occurs_lam a c block l r first second iha ihc =>
    obtain ⟨hl,hr⟩ := Bool.or_eq_false_iff.mp no
    simp only [term,eval_lam,iha same hl h.1 _,ihc same hr h.2 _]
  | occurs_pi a c block l r first second iha ihc =>
    obtain ⟨hl,hr⟩ := Bool.or_eq_false_iff.mp no
    simp only [term,eval_forallE,iha same hl h.1 _,ihc same hr h.2 _]
  | occurs_let a c v block l r w first second val iha ihc ihv =>
    simp only [Bool.or_eq_false_iff] at no
    simp only [term,eval_letE,ihv same no.2 h.2.1 _,ihc same no.1.2 h.2.2 _]

/-- A mutual row's argument domains and result indices retain the
references of its checked field domain. -/
theorem MutualCallInfo.kept {ann Γ b params prefixVars motives depth}
    (info : MutualCallInfo ann Γ b params prefixVars motives depth)
    {K : Nat → Prop} (cl : Locality.Closed Γ.1 Γ.2 K) (domain : Kept K info.domain) :
    ∀ x ∈ info.argumentDomains ++ info.indices, Kept K x := by
  obtain ⟨_,domains,cursor⟩ := info.view.opens.references cl domain (by simp)
  have terminal : Kept K info.terminal := by
    rcases info.view.reduces with eq | red
    · exact eq ▸ cursor
    · exact (Locality.replayFull true cl (A := K) (fun _ => id) red cursor).1
  rw [info.target] at terminal
  have all := ((Locality.foldKept _ _).mp terminal).2
  intro x mem
  rcases List.mem_append.mp mem with d | i
  · exact domains x d
  · exact all x (List.mem_append_right _ i)

theorem MutualCallInfo.indicesAbsent {ann Γ b params prefixVars motives depth}
    (info : MutualCallInfo ann Γ b params prefixVars motives depth) :
    ∀ x ∈ info.indices, Occurs x (blockHeads b) false := by
  obtain ⟨tail,form,_,absent⟩ := IndApp.memberTail info.memberAt info.result
  have tailEq : tail = info.indices :=
    List.append_cancel_left (appsConstInj _ _ (form.symm.trans info.target))
  exact tailEq ▸ absent

/-- The selected call's domains and indices transfer from the earlier
model without assuming agreement on any former in the mutual block. -/
theorem MutualCallInfo.transfer {ann Γ b params prefixVars motives depth}
    (info : MutualCallInfo ann Γ b params prefixVars motives depth)
    {K : Nat → Prop} (cl : Locality.Closed Γ.1 Γ.2 K) (domain : Kept K info.domain)
    (names : Names) (M N : ConLeche.Name → List Nat → V)
    (same : ∀ c, K c → (∀ m ∈ b.members, c ≠ m.former.index) → M (names.constant c) = N (names.constant c))
    (literals : ∀ nm ∈ ConLeche.litGuardNames, M nm = N nm) (φ : ConLeche.Name → Nat) :
    ∀ x ∈ info.argumentDomains ++ info.indices, ∀ (idx : Nat → Nat) (τ : Nat → V),
      eval M φ τ ConLeche.ρ₀ (term (declarationNames names b.recFormals) idx x) =
        eval N φ τ ConLeche.ρ₀ (term (declarationNames names b.recFormals) idx x) := by
  intro x mem idx τ
  have absent : Occurs x (blockHeads b) false := by
    rcases List.mem_append.mp mem with d | i
    · exact info.view.independentDomains x d
    · exact info.indicesAbsent x i
  refine keptBlockClearEval (declarationNames names b.recFormals) idx ?_ literals φ
    absent rfl (info.kept cl domain x mem) τ ConLeche.ρ₀
  intro c hc outside
  apply same c hc
  intro member mem eq
  apply outside (universes b.numUniverses b.large.toNat)
  exact List.mem_map.mpr ⟨member,mem,by simp [recursiveFamily,eq]⟩

/-- A selected field domain retains the references of the raw telescope
and the common parameter annotations. -/
theorem MutualCallInfo.domainKept {ann Γ b params prefixVars motives depth}
    (info : MutualCallInfo ann Γ b params prefixVars motives depth)
    {L own member ctor cl names} (opening : MutualOpening b L own member ctor cl Γ names)
    (sameParams : params = L.params) (domainHit : cl.domains[info.position]? = some info.domain)
    {K : Nat → Prop} (closed : Locality.Closed Γ.1 Γ.2 K)
    (shifted : Kept K cl.shifted) (parameters : ∀ x ∈ params, Kept K x) : Kept K info.domain := by
  obtain ⟨_,domains,_⟩ := opening.rawTelescope.references closed shifted
    (by simpa only [List.take_append_length,← sameParams] using parameters)
  exact domains _ (List.mem_append_right _ (List.mem_of_getElem? domainHit))

end VLean.Core.Families
