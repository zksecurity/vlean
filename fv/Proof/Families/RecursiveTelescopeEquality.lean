import ConLeche.Model.Inductives.NestPosAcc

set_option autoImplicit false
namespace VLean.Core.Families
open ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower

variable {V : Type _} [ConLeche.SetTheory V]

/-- A prefix can fit without requiring a value in any later field. -/
def TelePrefixFits : {n : Nat} → TeleS V n → List V → Prop
  | _, _, [] => True
  | 0, .nil, _ :: _ => False
  | _+1, .cons A rest, x :: xs => x ∈ˢ A ∧ TelePrefixFits (rest x) xs

/-- Pointwise domain equations at fitting prefixes suffice to identify
a telescope with its normalized field readings. -/
theorem teleEqOfPrefix {n : Nat} (T : TeleS V n)
    (Dom : Nat → List V → List V → V) (hs : List V) (level : Nat) (prior : List V)
    (equation : ∀ values, values.length < n → TelePrefixFits T values →
      teleNth T values.length values = Dom (level+values.length) (prior ++ values) hs) :
    TeleEq T (teleOfDom Dom hs level n prior) := by
  induction T generalizing level prior with
  | nil => trivial
  | @cons count A rest ih =>
    have head := equation [] (Nat.zero_lt_succ _) trivial
    refine TeleEq_cons.mpr ⟨by simpa [teleNth] using head,?_⟩
    intro x member
    apply ih x (level+1) (prior ++ [x])
    intro values bound fits
    have eq := equation (x :: values) (by simp only [List.length_cons]; omega) ⟨member,fits⟩
    simpa [teleNth,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,List.append_assoc] using eq

/-- Equivalent telescopes have exactly the same fitting prefixes. -/
theorem TeleEq.prefixFits {n : Nat} {T U : TeleS V n} (same : TeleEq T U) (values : List V) :
    TelePrefixFits T values ↔ TelePrefixFits U values := by
  induction n generalizing values with
  | zero =>
    rw [TeleS.eq_nil T,TeleS.eq_nil U]
  | succ n ih =>
    cases T with
    | cons A rest =>
      cases U with
      | cons B rest' =>
        obtain ⟨rfl,tailSame⟩ := TeleEq_cons.mp same
        cases values with
        | nil => rfl
        | cons x values =>
          exact and_congr_right (fun fit => ih (tailSame x fit) values)

/-- Telescope universe bounds apply at every fitting prefix, including
prefixes that cannot extend through later fields. -/
theorem TeleIn.prefixNth {w n : Nat} {T : TeleS V n} (small : TeleIn w T) :
    ∀ values, values.length < n → TelePrefixFits T values →
      teleNth T values.length values ∈ˢ (univ w : V) := by
  intro values
  induction values generalizing n with
  | nil =>
    intro bound fit
    cases T with
    | nil => simp at bound
    | cons A rest => exact small.1
  | cons x values ih =>
    intro bound fit
    cases T with
    | nil => simp at bound
    | cons A rest => exact ih (small.2 x fit.1) (by simp at bound; omega) fit.2

/-- A prefix of the declared value telescope fits precisely when it fits
the shorter evaluation used by the field-formation lemma. -/
theorem prefixFitsEvalTele (M : ConLeche.Name → List Nat → V) (φ : ConLeche.Name → Nat)
    (σ : Nat → V) (ρ : Nat → V) (e : ConLeche.Expr) (count : Nat) (values : List V)
    (length : values.length ≤ count) :
    TelePrefixFits (evalTele M φ σ count ρ e) values ↔
      FitsS (evalTele M φ σ values.length ρ e) values := by
  induction values generalizing count ρ e with
  | nil => simp [TelePrefixFits,evalTele,FitsS]
  | cons x values ih =>
    cases count with
    | zero => simp at length
    | succ count =>
      cases e <;> simp only [evalTele,TelePrefixFits,List.length_cons,FitsS_cons]
      all_goals first
        | exact and_congr_right (fun _ => ih _ _ _ (by simp only [List.length_cons] at length; omega))
        | (constructor <;> intro impossible <;> exact False.elim (not_mem_empty x impossible.1))

end VLean.Core.Families
