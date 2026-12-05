import Proof.Families.RecursiveWalkData
import Proof.Families.UniformCrest

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission

/-- Abstraction leaves an expression unchanged when it does not read the
selected local. Carried annotations are unchanged in either case. -/
theorem abstractLocalOfClear {depth : Nat} {e : Expr} (clear : usesLocal depth e = false) (index : Nat) :
    abstractLocal depth index e = e := by
  induction e generalizing index with
  | fvar d A _ =>
    have apart : depth ≠ d := by simpa [usesLocal] using clear
    simp [abstractLocal,apart]
  | _ => simp_all [usesLocal,abstractLocal]

private theorem abstractApps (depth index : Nat) (head : Expr) (args : List Expr) :
    abstractLocal depth index (apps head args) =
      apps (abstractLocal depth index head) (args.map (abstractLocal depth index)) := by
  induction args generalizing head with
  | nil => rfl
  | cons a args ih => simpa [apps,abstractLocal] using ih (.app head a)

private theorem constAppsSpine (c : Nat) (us : List Level) (args : List Expr) :
    Spine (apps (.const c us) args) (.const c us) args := by
  have extend : ∀ (xs : List Expr) (head : Expr) (prior : List Expr), Spine head (.const c us) prior →
      Spine (apps head xs) (.const c us) (prior ++ xs) := by
    intro xs
    induction xs with
    | nil => intro head prior spine; simpa [apps] using spine
    | cons x xs ih =>
      intro head prior spine
      simpa [apps,List.append_assoc] using ih (.app head x) (prior ++ [x]) (.spine_app _ _ _ _ spine)
  simpa using extend args (.const c us) [] (.spine_head _ (fun _ _ h => by contradiction))

private theorem indArgsUniform {block params args : List Expr} {i c : Nat} {us vs : List Level}
    (member : Get block i (.const c vs)) (arguments : IndArgs args params block) :
    Uniform (apps (.const c us) args) block params us := by
  induction arguments with
  | ind_args_base ps block =>
    exact .uniform_target _ _ _ _ i (.ind_app _ _ _ _ _ _ _ _ _ (constAppsSpine c us ps)
      member (.ind_args_base _ _) (by simp))
  | ind_args_snoc p params block x prev absent ih =>
    simpa [apps,List.foldl_append] using Uniform.uniform_app _ _ _ _ _ (ih member) (.uniform_plain _ _ _ _ absent)

private theorem indAppUniform {e : Expr} {block params : List Expr} {i : Nat} {us : List Level} {count : Nat}
    (application : IndApp e block i us params count) : Uniform e block params us := by
  cases application
  rename_i member spine arguments length
  rw [LiftProof.spineForm spine]
  exact indArgsUniform member arguments

/-- A recursive function's argument abstraction does not change its
uniform family parameters, all of which precede those arguments. -/
theorem Uniform.abstractAt {e : Expr} {block params : List Expr} {us : List Level}
    (uniform : Uniform e block params us) (depth : Nat)
    (parameters : ∀ p ∈ params, usesLocal depth p = false) (index : Nat) :
    Uniform (abstractLocal depth index e) block params us := by
  have mapped (index : Nat) : params.map (abstractLocal depth index) = params := by
    calc
      params.map (abstractLocal depth index) = params.map (fun x => x) :=
        List.map_congr_left (fun p h => abstractLocalOfClear (parameters p h) index)
      _ = params := by simp
  induction uniform generalizing index with
  | uniform_plain e block params us absent =>
    exact .uniform_plain _ _ _ _ (VLean.Core.Families.Occurs.abstractLocal absent depth index)
  | uniform_target e block params us i application =>
    obtain ⟨c,levels,member,eq⟩ := IndApp.appliedAtParams application
    rw [eq,abstractApps,mapped index]
    exact .uniform_target _ _ _ _ i (eq ▸ application)
  | uniform_app =>
    rename_i iha ihb
    exact .uniform_app _ _ _ _ _ (iha parameters index mapped) (ihb parameters index mapped)
  | uniform_lam =>
    rename_i iha ihb
    exact .uniform_lam _ _ _ _ _ (iha parameters index mapped) (ihb parameters (index+1) mapped)
  | uniform_pi =>
    rename_i iha ihb
    exact .uniform_pi _ _ _ _ _ (iha parameters index mapped) (ihb parameters (index+1) mapped)
  | uniform_let =>
    rename_i iha ihv ihb
    exact .uniform_let _ _ _ _ _ _ (iha parameters index mapped) (ihv parameters index mapped) (ihb parameters (index+1) mapped)
  | uniform_proj =>
    rename_i ih
    exact .uniform_proj _ _ _ _ _ _ (ih parameters index mapped)

/-- Close a uniform target over family-free argument domains. -/
theorem closeArgumentsUniform {block params : List Expr} {us : List Level}
    (args domains : List Expr) (terminal : Expr)
    (inputs : ∀ A ∈ domains, Occurs A block false)
    (target : Uniform terminal block params us)
    (parameters : ∀ d A, .fvar d A ∈ args → ∀ p ∈ params, usesLocal d p = false) :
    Uniform (closeArguments args domains terminal) block params us := by
  induction args generalizing domains with
  | nil => exact target
  | cons x args ih =>
    cases domains with
    | nil => cases x <;> exact target
    | cons A domains =>
      have rest := ih domains (fun A h => inputs A (List.mem_cons_of_mem _ h))
        (fun d A h => parameters d A (List.mem_cons_of_mem _ h))
      cases x <;> try exact rest
      case fvar d X =>
        exact .uniform_pi _ _ _ _ _ (.uniform_plain _ _ _ _ (inputs A List.mem_cons_self))
          (Uniform.abstractAt rest d (parameters d X List.mem_cons_self) 0)

private theorem localClearAbove (e : Expr) (d : Nat) (bound : e.fvb ≤ d) : usesLocal d e = false := by
  induction e with
  | fvar k A _ =>
    have apart : d ≠ k := by change k+1 ≤ d at bound; omega
    simpa [usesLocal] using apart
  | app a b iha ihb | pi a b iha ihb | lam a b iha ihb =>
    simp [usesLocal,iha (Nat.max_le.mp bound).1,ihb (Nat.max_le.mp bound).2]
  | letE A val body ihA ihV ihB =>
    obtain ⟨ba,bb⟩ := Nat.max_le.mp bound
    obtain ⟨bv,br⟩ := Nat.max_le.mp bb
    simp [usesLocal,ihA ba,ihV bv,ihB br]
  | proj c i a ih => exact ih bound
  | _ => rfl

/-- Every selected field is uniform at the same parameters as its raw
constructor. The argument-depth bound is retained from that certificate. -/
theorem FieldWalk.uniform {ann Γ b member params depth recursiveFields field domain walked}
    (walk : FieldWalk ann Γ b member params depth recursiveFields field domain walked)
    (earlier : arrayFvb params ≤ depth) :
    Uniform walked [recursiveFamily b member] params (universes b.numUniverses b.large.toNat) := by
  cases walk with
  | plain absent => exact .uniform_plain _ _ _ _ absent
  | erased terminal cursor args domains view absent =>
    exact .uniform_plain _ _ _ _ (closeArgumentsAbsent args domains terminal view.independentDomains absent)
  | recursive terminal cursor args domains indices view target result marked =>
    apply closeArgumentsUniform args domains terminal view.independentDomains (indAppUniform result)
    intro d A mem p atParam
    have bound := localsAfterDepth view.order mem
    change depth ≤ d at bound
    exact localClearAbove p d (Nat.le_trans (memberFvbBound atParam) (Nat.le_trans earlier bound))

end VLean.Core.Families
