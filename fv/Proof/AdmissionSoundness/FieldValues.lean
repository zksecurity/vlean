import Proof.AdmissionSoundness.FieldParameters
import Proof.AdmissionSoundness.FieldOpening
import ConLeche.Model.Inductives.GenRuleFree
import ConLeche.Model.Inductives.GenFrame
import ConLeche.Semantics.EvalGen

set_option autoImplicit false
namespace VLean.AdmissionSoundness
open ConLeche.Sem ConLeche.Model ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower

variable {V : Type _} [ConLeche.SetTheory V]

-- targetPiDomsWith uses the variables supplied by the circuit. Their
-- annotations may differ from the raw domains. A consecutive renumbering
-- suffices because instantiate1 inserts their values at those positions.
theorem domainsAtVariables (M : ConLeche.Name → List Nat → V) (φ : ConLeche.Name → Nat)
    (ρ σ : Nat → V) {args domains : List ConLeche.Expr} {T : ConLeche.Expr} {d : Nat}
    (vars : ∀ (i : Nat) (x : ConLeche.Expr), args[i]? = some x → ∃ A, x = .fvar (d+i) A) (scope : T.fvarsBelow d)
    (dom : ConLeche.targetPiDomsWith args T = some domains) :
    domains.length = args.length ∧ (T.stripPis args.length).isSome = true ∧
    HEq (openTele M φ ρ σ d domains) (evalTele M φ σ args.length ρ T) := by
  induction args generalizing domains T d σ with
  | nil => obtain rfl : [] = domains := Option.some.inj dom; exact ⟨rfl,rfl,HEq.rfl⟩
  | cons x args ih =>
    obtain ⟨A,hx⟩ := vars 0 x rfl
    simp only [Nat.add_zero] at hx
    subst x
    cases T <;> try contradiction
    case forallE a body =>
      obtain ⟨ds,h,rfl⟩ := Option.map_eq_some_iff.mp dom
      have tail i x (hx : args[i]? = some x) := vars (i+1) x (by simpa using hx)
      have bounds : (body.instantiate1 (.fvar d A)).fvarsBelow (d+1) :=
        ConLeche.Expr.fvarsBelow_instantiate1 0 scope.2
      have rest (y : V) := ih (setF σ d y) (d := d+1) (by intro i x hx; simpa [Nat.add_assoc,Nat.add_comm, Nat.add_left_comm] using tail i x hx)
        bounds h
      have len := (rest empty).1
      have strip := stripPis_isSome_of_inst_fvar args.length body 0 (rest empty).2.1
      refine ⟨by simp [len],by simpa [ConLeche.Expr.stripPis] using strip,?_⟩
      apply heq_cons len
      intro y
      have ho := evalTele_open (M := M) (φ := φ) (σ := σ) y (dom := A) args.length 0 ρ scope.2 strip
      rw [← instE_zero,← ho.1]
      exact (rest y).2.2

-- Write the parameter values and the already supplied fields in the
-- earlier slots of σ. All later field domains ignore the unused suffix.
private theorem frameSnoc (xs : List V) (a : V) :
    setF (fun k => xs.getD k empty) xs.length a = fun k => (xs ++ [a]).getD k empty := by
  funext k
  by_cases lt : k < xs.length
  · simp [setF,Nat.ne_of_lt lt,List.getD_eq_getElem?_getD,List.getElem?_append_left lt]
  · have le := Nat.le_of_not_lt lt
    rcases Nat.eq_or_lt_of_le le with eq | gt
    · subst k; simp [setF,List.getD_eq_getElem?_getD,List.getElem?_append_right]
    · have h : k-xs.length ≥ 1 := by omega
      simp [setF,Nat.ne_of_gt gt,List.getD_eq_getElem?_getD,List.getElem?_append_right le,
        List.getElem?_eq_none (by omega : xs.length ≤ k),List.getElem?_eq_none (by simpa using h : [a].length ≤ k-xs.length)]

theorem openedDomainValues (M : ConLeche.Name → List Nat → V) (φ : ConLeche.Name → Nat)
    (ps : List V) (ds : List ConLeche.Expr) (fallback : ConLeche.Expr) :
    openTele M φ ConLeche.ρ₀ (fun k => ps.getD k empty) ps.length ds =
      teleOfDom (fun i xs _ => eval M φ (fun k => (ps ++ xs).getD k empty) ConLeche.ρ₀ (ds.getD i fallback))
        [] 0 ds.length [] := by
  suffices ∀ (rest pre : List ConLeche.Expr) (xs : List V), ds = pre ++ rest → pre.length = xs.length →
      openTele M φ ConLeche.ρ₀ (fun k => (ps ++ xs).getD k empty) (ps ++ xs).length rest =
        teleOfDom (fun i ys _ => eval M φ (fun k => (ps ++ ys).getD k empty) ConLeche.ρ₀ (ds.getD i fallback))
          [] pre.length rest.length xs by simpa using this ds [] [] rfl rfl
  intro rest
  induction rest with
  | nil => intros; rfl
  | cons a rest ih =>
    intro pre xs h len
    simp only [List.length_cons,openTele,teleOfDom]
    have atHead : ds.getD pre.length fallback = a := by
      simp [h,List.getD_eq_getElem?_getD,List.getElem?_append_right]
    rw [atHead]
    congr 1
    funext y
    rw [frameSnoc,List.append_assoc]
    have q := ih (pre ++ [a]) (xs ++ [y]) (by simp [h]) (by simp [len])
    simpa [List.length_append,Nat.add_assoc] using q

private theorem teleIn_heq {i j : Nat} {t : TeleS V i} {u : TeleS V j}
    (len : i = j) (h : HEq t u) (w : Nat) : TeleIn w t ↔ TeleIn w u := by
  subst j
  rw [eq_of_heq h]

private theorem openIn {M : ConLeche.Name → List Nat → V} {φ : ConLeche.Name → Nat}
    (ρ σ : Nat → V) (d : Nat) (xs : List VLean.Expr) (tr : VLean.Expr → ConLeche.Expr) (w : Nat) :
    TeleIn w (openTele M φ ρ σ d (xs.map (fun x => (tr x).eraseFVarTys))) ↔
    TeleIn w (openTele M φ ρ σ d (xs.map tr)) := by
  induction xs generalizing σ d with
  | nil => rfl
  | cons a xs ih =>
    change (eval M φ σ ρ (tr a).eraseFVarTys ∈ˢ (univ w : V) ∧ ∀ x, x ∈ˢ eval M φ σ ρ (tr a).eraseFVarTys →
      TeleIn w (openTele M φ ρ (setF σ d x) (d+1) (xs.map (fun x => (tr x).eraseFVarTys)))) ↔
      (eval M φ σ ρ (tr a) ∈ˢ (univ w : V) ∧ ∀ x, x ∈ˢ eval M φ σ ρ (tr a) →
      TeleIn w (openTele M φ ρ (setF σ d x) (d+1) (xs.map tr)))
    rw [← eval_erasedEq σ (erasedEq_eraseFVarTys (tr a)) ρ]
    apply and_congr_right
    intro _
    apply forall_congr' ; intro x
    apply forall_congr' ; intro _
    exact ih _ _

-- The field bounds proved at the actual circuit opens apply to the
-- parameter-instantiated constructor, including dependent fields.
theorem fieldOpeningSmall (n : VLean.CoreSoundness.Names) (index : Nat → Nat)
    {params fs fd : List VLean.Expr} {B : ConLeche.Expr} (opening : FieldOpeningAt n index params fs fd B)
    (M : ConLeche.Name → List Nat → V) (φ : ConLeche.Name → Nat) (ps : List V)
    (len : ps.length = params.length) (scope : B.fvarsBelow params.length) (w : Nat)
    (small : TeleIn w (teleOfDom (fun i xs _ => eval M φ (fun k => (ps ++ xs).getD k empty) ConLeche.ρ₀
      (VLean.CoreSoundness.term n index (fd.getD i (.sort .zero)))) [] 0 fd.length [])) :
    TeleIn w (evalTele M φ (fun k => ps.getD k empty) fs.length ConLeche.ρ₀ B) := by
  let tr := VLean.CoreSoundness.term n index
  let erase := fun e => (tr e).eraseFVarTys
  have vars (i : Nat) (x : ConLeche.Expr) (h : (fs.map erase)[i]? = some x) : ∃ A, x = .fvar (ps.length+i) A := by
    obtain ⟨a,ha,eq⟩ := Option.map_eq_some_iff.mp (List.getElem?_map ▸ h)
    subst x
    refine ⟨ConLeche.Expr.sort .zero,?_⟩
    rw [len]
    exact opening.1 _ _ (by rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]; exact ha)
  have read := domainsAtVariables M φ ConLeche.ρ₀ (fun k => ps.getD k empty) vars (len.symm ▸ scope) opening.2
  have opened : TeleIn w (openTele M φ ConLeche.ρ₀ (fun k => ps.getD k empty) ps.length (fd.map tr)) := by
    rw [openedDomainValues _ _ _ _ (tr (.sort .zero))]
    have vals (i : Nat) : (fd.map tr).getD i (tr (.sort .zero)) = tr (fd.getD i (.sort .zero)) := by
      simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
      cases fd[i]? <;> rfl
    rw [List.length_map]
    simpa only [vals,tr] using small
  have erased := (openIn ConLeche.ρ₀ _ ps.length fd tr w).mpr opened
  have h := (teleIn_heq read.1 read.2.2 w).mp erased
  rw [List.length_map] at h
  exact h

end VLean.AdmissionSoundness
