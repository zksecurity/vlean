import Proof.AdmissionSoundness.FamilyRules
import ConLeche.Kernel.Inductives.Positivity

set_option autoImplicit false
namespace VLean.AdmissionSoundness
open VLean.Core VLean.CoreSoundness VLean.AdmissionRules

def memberNames (n : Names) (block : List Expr) : List ConLeche.Name :=
  block.filterMap fun e => match e with | .const i _ => some (n.constant i) | _ => none

private theorem memberHit (n : Names) (inj : Function.Injective n.constant) {i : Nat}
    {block : List Expr} {b : Bool} (h : IndMember i block b) :
    (memberNames n block).contains (n.constant i) = b := by
  induction h with
  | ind_member_nil => rfl
  | ind_member_snoc entry us p b prev ih =>
    by_cases same : i = entry
    · subst entry
      simp [memberNames,List.filterMap_append]
    · have diff : ¬ n.constant entry = n.constant i := fun eq => same (inj eq).symm
      simpa [memberNames,List.filterMap_append,same,diff,Ne.symm diff,List.contains_append] using ih

-- This is the occurrence test used by the positivity walk at its root.
-- The separate raw recursion flag traverses annotations and projection names.
theorem occurrenceAtRoot (n : Names) (inj : Function.Injective n.constant) (index : Nat → Nat)
    {e : Expr} {block : List Expr} {b : Bool} (h : Occurs e block b) :
    (term n index e).nestOcc (memberNames n block) 0 0 = b := by
  induction h with
  | occurs_leaf e block leaf => cases e <;> simp_all [occurrenceLeaf,term,ConLeche.Expr.nestOcc]
  | occurs_const _ _ _ _ member => exact memberHit n inj member
  | occurs_let => simp_all [term,ConLeche.Expr.nestOcc,Bool.or_comm,Bool.or_left_comm]
  | _ => simp_all [term,ConLeche.Expr.nestOcc]

theorem plainFieldOccurrences {s : Store} {j : Inputs s} {reserved buses} (v : s.Valid j reserved buses)
    (providers : PlainHypsRows s j) {b r p u pre ms d fs ds hs cs rank : Cell}
    (read : j.available (.familyHyps b r p u pre ms d fs ds hs cs 0 rank))
    (n : Names) (inj : Function.Injective n.constant) (index : Nat → Nat) :
    ∀ a ∈ s.terms ds, (term n index a).nestOcc (memberNames n (s.terms b)) 0 0 = false := by
  generalize he : (s.terms ds).length = size
  induction size using Nat.strongRecOn generalizing fs ds rank with
  | ind size ih =>
    cases providers _ _ _ _ _ _ _ _ _ _ _ _ read <;> expose_names
    case family_hyps_nil =>
      rw [nilArray v (by apply ‹s.allStored .exprArray _›; simp) (by assumption)]
      simp
    case family_hyps_plain =>
      have eq := snocArray v (xs := ds) (by apply ‹s.allStored .exprArray _›; simp) (by assumption)
      rw [‹(s.exprArray ds).prev = previousDomains›,‹(s.exprArray ds).entry = domain›] at eq
      rw [eq,List.length_append,List.length_singleton] at he
      intro a mem
      rw [eq,List.mem_append,List.mem_singleton] at mem
      rcases mem with prev | rfl
      · exact ih _ (by omega : (s.terms previousDomains).length < size) ‹j.read (.familyHyps ..)›.1 rfl _ prev
      · exact occurrenceAtRoot n inj index ‹j.read (.occurs domain b 0)›.2

-- The raw recursion test includes the projection's owner. A clear circuit
-- Occurs fact by itself proves only the root positivity test above.
theorem projectionOwnerOccurrence (n : Names) :
    let block : List Expr := [.const 0 []]
    let domain : Expr := .proj 0 0 (.bvar 0)
    Occurs domain block false ∧ (term n id domain).mentionsAnyConst (memberNames n block) = true := by
  exact ⟨.occurs_proj _ _ _ _ _ (.occurs_leaf _ _ rfl),by simp [term,memberNames,ConLeche.Expr.mentionsAnyConst]⟩

private theorem splitArgs {args params block : List Expr} (h : IndArgs args params block) :
    ∃ tail, args = params ++ tail ∧ ∀ e ∈ tail, Occurs e block false := by
  induction h with
  | ind_args_base => exact ⟨[],by simp,by simp⟩
  | ind_args_snoc p params block x prev absent ih =>
    obtain ⟨tail,rfl,h⟩ := ih
    refine ⟨tail ++ [x],by simp [List.append_assoc],?_⟩
    intro e mem
    rcases List.mem_append.mp mem with old | last
    · exact h _ old
    · exact List.mem_singleton.mp last ▸ absent

-- Both recursive fields and constructor results use IndApp. The selected
-- member, exact level instance and whole parameter prefix survive translation.
theorem recursiveTarget (n : Names) (inj : Function.Injective n.constant) (index : Nat → Nat)
    {e : Expr} {block pars : List Expr} {member indices : Nat} {us : List Level}
    (row : IndApp e block member us pars indices) :
    ∃ slot vs tail, block[member]? = some (.const slot vs) ∧ tail.length = indices ∧
      (term n index e).getAppFn = .const (n.constant slot) (us.map (level n)) ∧
      (term n index e).getAppArgs = (pars ++ tail).map (term n index) ∧
      ∀ a ∈ tail, (term n index a).nestOcc (memberNames n block) 0 0 = false := by
  cases row
  case ind_app =>
    expose_names
    obtain ⟨tail,rfl,clear⟩ := splitArgs ‹IndArgs ..›
    obtain ⟨head,children⟩ := spineAgreement n index _ _ _ ‹Spine ..›
    refine ⟨_,_,tail,lookupExpr ‹Get ..›,?_,head,children,?_⟩
    · simp_all
    · exact fun a h => occurrenceAtRoot n inj index (clear a h)

end VLean.AdmissionSoundness
