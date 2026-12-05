import Proof.Families.Annotations
import Proof.CoreSoundness.LocalFull

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness Locality

theorem appsKept {K : Nat → Prop} {e : Expr} {xs : List Expr}
    (head : Kept K e) (args : ∀ a ∈ xs, Kept K a) : Kept K (apps e xs) := by
  induction xs generalizing e with
  | nil => exact head
  | cons a xs ih =>
    exact ih ⟨head,args _ List.mem_cons_self⟩ (fun x mem => args x (List.mem_cons_of_mem _ mem))

theorem closePiKept {K : Nat → Prop} {e out : Expr} {xs : List Expr}
    (close : ClosePi Abs e xs out) (body : Kept K e) (binders : ∀ x ∈ xs, Kept K x) :
    Kept K out := by
  induction close with
  | close_pi_nil => exact body
  | close_pi_snoc _ ty _ _ d pre _ ab _ _ _ ih =>
    exact ih ⟨binders (.fvar d ty) (List.mem_append_right _ List.mem_cons_self),absKept ab body⟩
      (fun x mem => binders x (List.mem_append_left _ mem))

/-- Opening a telescope introduces no reference outside the inputs
of the opening. The initial shared parameters may supply their annotations. -/
theorem Opens.references {Γ : Context} {ann : Nat → Option Nat} {raw : Bool} {K : Nat → Prop}
    (cl : Locality.Closed Γ.1 Γ.2 K) {t z : Expr} {xs ds : List Expr} {shared : Nat}
    (h : Opens ann Γ raw shared t xs ds z) (ht : Kept K t)
    (previous : ∀ x ∈ xs.take shared, Kept K x) :
    (∀ x ∈ xs, Kept K x) ∧ (∀ a ∈ ds, Kept K a) ∧ Kept K z := by
  induction h with
  | nil => exact ⟨by simp,by simp,ht⟩
  | @pi t A X B body z d shared xs ds head strip cv typed fresh scope closed inst tail ih =>
    have piKept : Kept K (.pi A B) := by
      rcases head with h | ⟨_,red⟩
      · exact h ▸ ht
      · exact (Locality.replayFull true cl (A := K) (fun _ => id) red ht).1
    have var : Kept K (.fvar d X) := by
      cases shared with
      | zero =>
        exact (strip rfl).subexpression (Kept K) (fun _ _ h => h.1) (fun _ _ h => h.2) piKept.1
      | succ k => exact previous _ List.mem_cons_self
    have smaller : ∀ x ∈ xs.take (shared-1), Kept K x := by
      cases shared with
      | zero => simp
      | succ k => exact fun x mem => previous x (List.mem_cons_of_mem _ mem)
    obtain ⟨rest,domains,endTerm⟩ := ih (Locality.openKept inst piKept.2 var) smaller
    exact ⟨fun x mem => (List.mem_cons.mp mem).elim (· ▸ var) (rest x),
      fun a mem => (List.mem_cons.mp mem).elim (· ▸ piKept.1) (domains a),endTerm⟩

/-- Replaying the former's telescope drops staged types outside its
references and retains exactly the same opened variables and domains. -/
theorem Opens.replayFresh {Γ : Context} {ann : Nat → Option Nat} {raw : Bool} {K : Nat → Prop}
    (cl : Locality.Closed Γ.1 Γ.2 K) {t z : Expr} {xs ds : List Expr}
    (h : Opens ann Γ raw 0 t xs ds z) (ht : Kept K t) :
    Opens ann (source Γ.1 K,tables Γ.2 K) raw 0 t xs ds z ∧ Kept K z := by
  let G : Context := (source Γ.1 K,tables Γ.2 K)
  generalize eq : 0 = shared at h
  induction h with
  | nil => exact ⟨.nil _ (by assumption),ht⟩
  | @pi t A X B body z d shared xs ds head strip cv typed fresh scope closed inst tail ih =>
    subst shared
    have replayRed {a b : Expr} (red : Checked.Red Γ.1 Γ.2 a b) (ha : Kept K a) :
        Kept K b ∧ Checked.Red G.1 G.2 a b :=
      Locality.replayFull true cl (A := K) (fun _ => id) red ha
    have bracket : Kept K (.pi A B) ∧ (t = .pi A B ∨ (raw = false ∧ Checked.Red G.1 G.2 t (.pi A B))) := by
      rcases head with e | ⟨rawEq,red⟩
      · exact ⟨e ▸ ht,.inl e⟩
      · obtain ⟨kept,checked⟩ := replayRed red ht
        exact ⟨kept,.inr ⟨rawEq,checked⟩⟩
    have var : Kept K (.fvar d X) := (strip rfl).subexpression (Kept K)
      (fun _ _ h => h.1) (fun _ _ h => h.2) bracket.1.1
    have cv' : Converts G A X := by
      rcases cv with e | h
      · exact .inl e
      · exact .inr (Locality.replayFull true cl (A := K) (fun _ => id) h ⟨bracket.1.1,var⟩).2
    have typed' : A = X ∨ ∃ u, HasSort G X u := by
      rcases typed with e | ⟨u,T,check,red⟩
      · exact .inl e
      · obtain ⟨keep,ck⟩ := Locality.replayFull true cl (A := K) (fun _ => id) check var
        refine .inr ⟨u,T,ck,?_⟩
        rcases red with e | red
        · exact .inl e
        · exact .inr (replayRed red keep).2
    obtain ⟨replayed,last⟩ := ih (Locality.openKept inst bracket.1.2 var) rfl
    exact ⟨.pi bracket.2 strip cv' typed' fresh scope closed inst replayed,last⟩

end VLean.Core.Families
