import Spec.CoreSoundness.Locality
import Proof.CoreSoundness.Substitution

set_option autoImplicit false
namespace VLean.CoreSoundness.Locality
open VLean.Core
variable {K : Nat → Prop} {e t : Expr} {xs : List Expr}
abbrev All (K : Nat → Prop) (xs : List Expr) := ∀ x ∈ xs, Kept K x

theorem instKept {d : Nat} (h : Inst e xs d t) (he : Kept K e) (hs : All K xs) : Kept K t := by
  induction h <;> (try simp only [Kept] at *) <;> first
    | exact hs _ (List.mem_of_getElem? (lookupExpr (by assumption)))
    | grind

theorem absKept {d i : Nat} (h : Abs e xs d i t) (he : Kept K e) : Kept K t := by
  induction h <;> (try simp only [Kept] at *) <;> grind

theorem levelsKept {us : List Level} (h : LInstS e us t) (he : Kept K e) : Kept K t := by
  induction h <;> (try simp only [Kept] at *) <;> grind

theorem plainKept {us : List Level} (h : LInst e us t) (he : Kept K e) : Kept K t := by
  induction h <;> (try simp only [Kept] at *) <;> grind

theorem openKept {x : Expr} (h : Inst e [x] 0 t) (he : Kept K e) (hx : Kept K x) : Kept K t :=
  instKept h he (by simpa [All] using hx)

theorem foldKept (h : Expr) (args : List Expr) :
    Kept K (args.foldl Expr.app h) ↔ Kept K h ∧ All K args := by
  induction args generalizing h with
  | nil => simp [All]
  | cons a xs ih => simp [List.foldl,ih,Kept,All,and_assoc]

theorem spineKept (h : Spine e t xs) (he : Kept K e) : Kept K t ∧ All K xs := by
  induction h with
  | spine_head => simpa [All] using he
  | spine_app _ a _ args _ ih =>
    obtain ⟨kh,ka⟩ := ih he.1
    exact ⟨kh, by intro x hx; rcases List.mem_append.mp hx with hx | hx; exact ka _ hx; simp only [List.mem_singleton] at hx; exact hx ▸ he.2⟩

end VLean.CoreSoundness.Locality
