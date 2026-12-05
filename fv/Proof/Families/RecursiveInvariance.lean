import Proof.Families.RecursiveSeparation
import Proof.Families.RecursiveArguments
import Proof.Families.RecursiveBoundFrames
import ConLeche.Semantics.Inductives.TeleAccF

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness ConLeche.Model ConLeche.Sem

/-- Stripping a wrapper cannot introduce a use of an opened local. -/
theorem Strips.clearLocal {ann e x} (strip : Strips ann e x) (depth : Nat)
    (clear : usesLocal depth e = false) : usesLocal depth x = false := by
  apply strip.subexpression (fun e => usesLocal depth e = false)
  · intro f a h
    exact (Bool.or_eq_false_iff.mp h).1
  · intro f a h
    exact (Bool.or_eq_false_iff.mp h).2
  · exact clear

/-- Evaluation only reads the local depths counted by usesLocal. Carried
annotations are ignored by both the test and evaluation. -/
theorem evalUsesLocal {V : Type _} [ConLeche.SetTheory V]
    (n : Names) (idx : Nat → Nat) (M : ConLeche.Name → List Nat → V)
    (φ : ConLeche.Name → Nat) (e : Expr) (σ τ : Nat → V)
    (agree : ∀ d, usesLocal d e = true → σ (idx d) = τ (idx d)) (ρ : Nat → V) :
    eval M φ σ ρ (term n idx e) = eval M φ τ ρ (term n idx e) := by
  induction e generalizing ρ with
  | bvar | sort | const | natLit | strLit => rfl
  | fvar d A _ => exact agree d (by simp [usesLocal])
  | app f a ihf iha =>
    simp only [term,eval_app]
    rw [ihf (fun d h => agree d (by simp [usesLocal,h])),
      iha (fun d h => agree d (by simp [usesLocal,h]))]
  | lam A body ihA ihB =>
    simp only [term,eval_lam]
    rw [ihA (fun d h => agree d (by simp [usesLocal,h]))]
    congr 1
    funext x
    exact ihB (fun d h => agree d (by simp [usesLocal,h])) _
  | pi A body ihA ihB =>
    simp only [term,eval_forallE]
    rw [ihA (fun d h => agree d (by simp [usesLocal,h]))]
    congr 1
    funext x
    exact ihB (fun d h => agree d (by simp [usesLocal,h])) _
  | letE A val body _ ihV ihB =>
    simp only [term,eval_letE]
    rw [ihV (fun d h => agree d (by simp [usesLocal,h]))]
    exact ihB (fun d h => agree d (by simp [usesLocal,h])) _
  | proj c i a ih =>
    simp only [term,eval_proj]
    rw [ih (fun d h => agree d h)]

/-- The selected local is absent after abstraction, including inside
binder domains. -/
theorem abstractLocalClear (depth index : Nat) (e : Expr) :
    usesLocal depth (abstractLocal depth index e) = false := by
  induction e generalizing index with
  | fvar d A _ =>
    by_cases same : depth = d
    · subst d; simp [abstractLocal,usesLocal]
    · simp [abstractLocal,usesLocal,same]
  | _ => simp_all [abstractLocal,usesLocal]

/-- The complete local-use calculation for a closed argument binder. -/
theorem abstractLocalUses (depth selected index : Nat) (e : Expr) :
    usesLocal depth (abstractLocal selected index e) = true ↔
      depth ≠ selected ∧ usesLocal depth e = true := by
  by_cases same : depth = selected
  · subst selected; simp [abstractLocalClear]
  · rw [usesLocalAbstract same]
    simp [same]

/-- A scoped term reads only available local depths. -/
theorem Scoped.localUse {available : Nat → Prop} {e : Expr}
    (scope : Scoped available e) {depth : Nat} (used : usesLocal depth e = true) :
    available depth := by
  induction e with
  | fvar d A _ =>
    have same : depth = d := by simpa [usesLocal] using used
    subst d
    exact scope.1
  | app a b iha ihb | pi a b iha ihb | lam a b iha ihb =>
    simp only [usesLocal,Bool.or_eq_true] at used
    rcases used with h | h
    · exact iha scope.1 h
    · exact ihb scope.2 h
  | letE A val body ihA ihV ihB =>
    simp only [usesLocal,Bool.or_eq_true] at used
    rcases used with (h | h) | h
    · exact ihA scope.1 h
    · exact ihV scope.2.1 h
    · exact ihB scope.2.2 h
  | proj c i a ih => exact ih scope used
  | _ => simp [usesLocal] at used

/-- A reading is invariant under agreement on its available, unexcluded
locals. This is the frame-invariance interface for recursive separation. -/
theorem invariantOfSeparation {V : Type _} [ConLeche.SetTheory V]
    (n : Names) (idx : Nat → Nat) (M : ConLeche.Name → List Nat → V)
    (φ : ConLeche.Name → Nat) (e : Expr) (ρ : Nat → V)
    (available excluded allowed : Nat → Prop) (scope : Scoped available e)
    (clear : ∀ d, excluded d → usesLocal d e = false)
    (cover : ∀ d, available d → ¬ excluded d → allowed (idx d)) :
    InvOnF allowed (fun σ => eval M φ σ ρ (term n idx e)) := by
  intro σ τ agree
  apply evalUsesLocal n idx M φ e σ τ _ ρ
  intro d used
  exact agree _ (cover d (Scoped.localUse scope used) (fun h => by rw [clear d h] at used; contradiction))

/-- Field locals are placed after the parameters and member holes in
canonical frames. -/
def recursiveDepth (numParams holes : Nat) (idx : Nat → Nat) (depth : Nat) : Nat :=
  if idx depth < numParams then idx depth else idx depth + holes

noncomputable def ordinaryField (fields recursiveFields : List Expr) (index : Nat) : Bool :=
  open Classical in
  match fields[index]? with
  | none => true
  | some x => decide (x ∉ recursiveFields)

/-- The available locals before a field: parameters and earlier fields. -/
def fieldLocals (params fields : List Expr) (position depth : Nat) : Prop :=
  (∃ A, .fvar depth A ∈ params) ∨
    ∃ i A, i < position ∧ fields[i]? = some (.fvar depth A)

/-- Separation turns a walked domain into a reading of only parameters
and ordinary earlier fields, the exact predicate used by TeleAccF. -/
theorem RecursiveSeparation.fieldInvariant {V : Type _} [ConLeche.SetTheory V]
    {params fields walked recursiveFields resultIndices : List Expr}
    (separated : RecursiveSeparation fields walked recursiveFields resultIndices)
    (n : Names) (idx : Nat → Nat) (holes : Nat)
    (positions : ∀ i x, (params ++ fields)[i]? = some x →
      ∃ d A, x = .fvar d A ∧ idx d = i)
    {j : Nat} {D : Expr} (hit : walked[j]? = some D)
    (scope : Scoped (fieldLocals params fields j) D)
    (M : ConLeche.Name → List Nat → V) (φ : ConLeche.Name → Nat) (ρ : Nat → V) :
    InvOnF (TMent params.length holes (ordinaryField fields recursiveFields) j)
      (fun σ => eval M φ σ ρ (term n (recursiveDepth params.length holes idx) D)) := by
  let excluded := fun d => ∃ i A, i < j ∧ fields[i]? = some (.fvar d A) ∧
    .fvar d A ∈ recursiveFields
  apply invariantOfSeparation n _ M φ D ρ (fieldLocals params fields j) excluded _ scope
  · rintro d ⟨i,A,lt,atField,recursive⟩
    exact separated.1 i j d A D atField recursive lt hit
  · intro d available keep
    rcases available with ⟨A,parameter⟩ | ⟨i,A,prior,atField⟩
    · obtain ⟨i,atParam⟩ := List.getElem?_of_mem parameter
      have lt : i < params.length := (List.getElem?_eq_some_iff.mp atParam).1
      obtain ⟨d',A',eq,atIndex⟩ := positions i (.fvar d A) (by rwa [List.getElem?_append_left lt])
      obtain ⟨rfl,rfl⟩ := Expr.fvar.inj eq
      exact Or.inl (by simpa [recursiveDepth,atIndex,lt])
    · obtain ⟨d',A',eq,atIndex⟩ := positions (params.length+i) (.fvar d A) (by
        rwa [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left])
      obtain ⟨rfl,rfl⟩ := Expr.fvar.inj eq
      have ordinary : .fvar d A ∉ recursiveFields := fun h => keep ⟨i,A,prior,atField,h⟩
      have flag : ordinaryField fields recursiveFields i = true := by
        simp [ordinaryField,atField,ordinary]
      have after : ¬ params.length+i < params.length := by omega
      unfold TMent
      apply Or.inr
      simp only [recursiveDepth,atIndex,after,ite_false]
      refine ⟨by omega,by omega,?_⟩
      simpa [show params.length+i+holes-(params.length+holes) = i by omega] using flag

theorem recursiveDepthInjective (numParams holes : Nat) {idx : Nat → Nat}
    (injective : Function.Injective idx) : Function.Injective (recursiveDepth numParams holes idx) := by
  intro a b eq
  apply injective
  unfold recursiveDepth at eq
  split at eq <;> split at eq <;> omega

theorem recursiveDepthNoHole (numParams holes : Nat) (idx : Nat → Nat) (d : Nat) :
    ¬ (numParams ≤ recursiveDepth numParams holes idx d ∧
      recursiveDepth numParams holes idx d < numParams+holes) := by
  unfold recursiveDepth
  split <;> omega

/-- The actual accessibility producer only compares filled block frames.
Separation therefore suffices without a scope restriction on unfilled
positions, which have the same empty value in both frames. -/
theorem RecursiveSeparation.fieldBoundInvariant {V : Type _} [ConLeche.SetTheory V]
    {fields walked recursiveFields resultIndices : List Expr}
    (separated : RecursiveSeparation fields walked recursiveFields resultIndices)
    (n : Names) (idx : Nat → Nat) (injective : Function.Injective idx) (numParams holes : Nat)
    (positions : ∀ i x, fields[i]? = some x → ∃ d A, x = .fvar d A ∧ idx d = numParams+i)
    {j : Nat} {D : Expr} (hit : walked[j]? = some D)
    (M : ConLeche.Name → List Nat → V) (φ : ConLeche.Name → Nat) (ρ : Nat → V) :
    InvOnF (RecursiveBoundLevels numParams holes (ordinaryField fields recursiveFields) j)
      (fun σ => eval M φ σ ρ (term n (recursiveDepth numParams holes idx) D)) := by
  intro σ τ agree
  apply evalUsesLocal n _ M φ D σ τ _ ρ
  intro d used
  apply agree
  refine ⟨recursiveDepthNoHole numParams holes idx d,?_⟩
  intro i prior recursive eq
  cases atField : fields[i]? with
  | none => simp [ordinaryField,atField] at recursive
  | some x =>
    obtain ⟨d',A,rfl,position⟩ := positions i x atField
    have isRecursive : .fvar d' A ∈ recursiveFields := by
      simpa [ordinaryField,atField] using recursive
    have fieldDepth : recursiveDepth numParams holes idx d' = numParams+holes+i := by
      have later : ¬ numParams+i < numParams := by omega
      simp only [recursiveDepth,position,later,ite_false]
      omega
    have same : d = d' := recursiveDepthInjective numParams holes injective (eq.trans fieldDepth.symm)
    subst d'
    have clear := separated.1 i j d A D atField isRecursive prior hit
    rw [clear] at used
    contradiction

/-- Every local mentioned after translation comes from an opened source
local. This ignores carried annotations on both sides. -/
theorem termLocalMention (n : Names) (idx : Nat → Nat) (e : Expr) (q : Nat)
    (mentioned : (term n idx e).nestOcc [] q (q+1) = true) :
    ∃ d, idx d = q ∧ usesLocal d e = true := by
  induction e with
  | fvar d A _ =>
    have bounds : q ≤ idx d ∧ idx d < q+1 := by simpa [term,ConLeche.Expr.nestOcc] using mentioned
    exact ⟨d,by omega,by simp [usesLocal]⟩
  | app a b iha ihb | pi a b iha ihb | lam a b iha ihb =>
    simp only [term,ConLeche.Expr.nestOcc,Bool.or_eq_true] at mentioned
    rcases mentioned with h | h
    · obtain ⟨d,eq,use⟩ := iha h
      exact ⟨d,eq,by simp [usesLocal,use]⟩
    · obtain ⟨d,eq,use⟩ := ihb h
      exact ⟨d,eq,by simp [usesLocal,use]⟩
  | letE A val body ihA ihV ihB =>
    simp only [term,ConLeche.Expr.nestOcc,Bool.or_eq_true] at mentioned
    rcases mentioned with (h | h) | h
    · obtain ⟨d,eq,use⟩ := ihA h
      exact ⟨d,eq,by simp [usesLocal,use]⟩
    · obtain ⟨d,eq,use⟩ := ihV h
      exact ⟨d,eq,by simp [usesLocal,use]⟩
    · obtain ⟨d,eq,use⟩ := ihB h
      exact ⟨d,eq,by simp [usesLocal,use]⟩
  | proj c i a ih =>
    obtain ⟨d,eq,use⟩ := ih mentioned
    exact ⟨d,eq,use⟩
  | _ => simp [term,ConLeche.Expr.nestOcc] at mentioned

/-- Separation controls the mentioned levels themselves, so the same
invariance argument applies to every actual Pi domain of a walked field. -/
theorem RecursiveSeparation.fieldMentAllowed {fields walked recursiveFields resultIndices : List Expr}
    (separated : RecursiveSeparation fields walked recursiveFields resultIndices)
    (n : Names) (idx : Nat → Nat) (injective : Function.Injective idx) (numParams holes : Nat)
    (positions : ∀ i x, fields[i]? = some x → ∃ d A, x = .fvar d A ∧ idx d = numParams+i)
    {j : Nat} {D : Expr} (hit : walked[j]? = some D) (q : Nat)
    (mentioned : (term n (recursiveDepth numParams holes idx) D).nestOcc [] q (q+1) = true) :
    RecursiveBoundLevels numParams holes (ordinaryField fields recursiveFields) j q := by
  obtain ⟨d,rfl,used⟩ := termLocalMention n _ D q mentioned
  refine ⟨recursiveDepthNoHole numParams holes idx d,?_⟩
  intro i prior recursive eq
  cases atField : fields[i]? with
  | none => simp [ordinaryField,atField] at recursive
  | some x =>
    obtain ⟨d',A,rfl,position⟩ := positions i x atField
    have isRecursive : .fvar d' A ∈ recursiveFields := by simpa [ordinaryField,atField] using recursive
    have fieldDepth : recursiveDepth numParams holes idx d' = numParams+holes+i := by
      have later : ¬ numParams+i < numParams := by omega
      simp only [recursiveDepth,position,later,ite_false]
      omega
    have same : d = d' := recursiveDepthInjective numParams holes injective (eq.trans fieldDepth.symm)
    subst d'
    have clear := separated.1 i j d A D atField isRecursive prior hit
    rw [clear] at used
    contradiction

/-- Erasing carried annotations leaves all term-level occurrence tests
unchanged, at arbitrary ranges of local depths. -/
theorem erasedMention (e : ConLeche.Expr) (names : List ConLeche.Name) (lo hi : Nat) :
    e.eraseFVarTys.nestOcc names lo hi = e.nestOcc names lo hi := by
  induction e <;> simp_all [ConLeche.Expr.eraseFVarTys,ConLeche.Expr.replaceFVars,ConLeche.Expr.nestOcc]

end VLean.Core.Families
