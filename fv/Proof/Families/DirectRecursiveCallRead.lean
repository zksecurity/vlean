import Proof.Families.DirectRecursiveBranches
import Proof.Families.RecursorFit

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower

variable {V : Type _} [ConLeche.SetTheory V]

/-- At a fitting prefix any well-typed recursive field is a fitting major
for the same stored recursor. -/
theorem directRecursiveCallFit {ann Γ b member} {o : FormerOpening ann Γ b member}
    (np : b.numParams = 0) (n : Names) {E : ConLeche.Env} (m : EnvModel V E)
    (M₀ : ConLeche.Name → List Nat → V)
    (recorded : (BlockData.ofRun M₀ (o.blockShape n) [[]]).toLfp ∈ m.lfpBlocks)
    (ψ : ConLeche.Name → Nat) (xs : List V) (x : V)
    (formed : WellDenoted m.M ψ ConLeche.σ₀ ConLeche.ρ₀ (member.recursor.translate n b.recFormals).type)
    {ds : List ConLeche.Expr} {body : ConLeche.Expr}
    (major : (member.recursor.translate n b.recFormals).type.stripPis b.recPrefix =
      some (ds,.forallE (.const (n.constant member.former.index) ((familyFormals b.numUniverses).map .param)) body))
    (prefixFit : FitsS (teleS m.M ψ b.recPrefix (member.recursor.translate n b.recFormals).type) xs)
    (field : x ∈ˢ m.M (n.constant member.former.index) ((familyFormals b.numUniverses).map ψ)) :
    FitsS (teleS m.M ψ (b.recPrefix+1) (member.recursor.translate n b.recFormals).type) (xs ++ [x]) := by
  let D := (BlockData.ofRun M₀ (o.blockShape n) [[]]).toLfp
  have nP : D.nP = 0 := np
  have enough : D.nP ≤ b.recPrefix := by rw [nP]; exact Nat.zero_le _
  have sec : (member.recursor.translate n b.recFormals).type.stripPis b.recPrefix =
      some (ds,.forallE (ConLeche.Expr.mkAppN (.const (n.constant member.former.index)
        ((familyFormals b.numUniverses).map .param)) ((List.range D.nP).map (fun i => .bvar (b.recPrefix-1-i)))) body) := by
    simpa [nP,ConLeche.Expr.mkAppN] using major
  have read := (gradedMajorPrefix m recorded (i := 0) (Nat.zero_lt_succ _) enough sec
    ψ ConLeche.σ₀ ConLeche.ρ₀ xs formed prefixFit).2 x
  apply read.mpr
  rw [nP,List.take_zero]
  exact field

theorem directRecursiveCallRead {ann Γ b member} {o : FormerOpening ann Γ b member}
    (np : b.numParams = 0) (n : Names) {E : ConLeche.Env} (m : EnvModel V E) (M₀ : ConLeche.Name → List Nat → V)
    (recorded : (BlockData.ofRun M₀ (o.blockShape n) [[]]).toLfp ∈ m.lfpBlocks)
    (paramsSize : b.recPrefix = b.numParams+1+member.ctors.length)
    (recursive : Nat → Bool)
    (ψ : ConLeche.Name → Nat) (xs : List V) (x : V)
    (formed : WellDenoted m.M ψ ConLeche.σ₀ ConLeche.ρ₀ (member.recursor.translate n b.recFormals).type)
    {ds : List ConLeche.Expr} {body : ConLeche.Expr}
    (major : (member.recursor.translate n b.recFormals).type.stripPis b.recPrefix =
      some (ds,.forallE (.const (n.constant member.former.index) ((familyFormals b.numUniverses).map .param)) body))
    (prefixFit : FitsS (teleS m.M ψ b.recPrefix (member.recursor.translate n b.recFormals).type) xs)
    (field : x ∈ˢ m.M (n.constant member.former.index) ((familyFormals b.numUniverses).map ψ))
    (split : (directRecursorFamily m _ recorded (Nat.zero_lt_succ _) ψ
      (member.recursor.translate n b.recFormals).type (b.motiveUniverse n ψ) recursive).Split)
    (leaf : V)
    (interpret : leaf = ((directRecursorFamily m _ recorded (Nat.zero_lt_succ _) ψ
      (member.recursor.translate n b.recFormals).type (b.motiveUniverse n ψ) recursive).fam split).leaf 0) :
    SpineOk leaf (xs ++ [x]) ∧ appList leaf (xs ++ [x]) ∈ˢ app (xs.getD 0 empty) x := by
  let D := (BlockData.ofRun M₀ (o.blockShape n) [[]]).toLfp
  let cv := member.recursor.translate n b.recFormals
  let G := directRecursorFamily m D recorded (Nat.zero_lt_succ _) ψ cv.type (b.motiveUniverse n ψ) recursive
  have np' : D.nP = 0 := np
  have count : D.nctors 0 = member.ctors.length := o.countCtors n
  have size : D.nP+1+D.nctors 0 = b.recPrefix := by rw [count]; exact paramsSize.symm
  have fit := directRecursiveCallFit np n m M₀ recorded ψ xs x formed major prefixFit field
  have fitG : FitsS (G.T 0) (xs ++ [x]) := by
    change FitsS (teleS _ _ (D.nP+1+D.nctors 0+1) _) _
    rw [size]
    exact fit
  have stripped : (cv.type.stripPis (b.recPrefix+1)).isSome = true := by
    have read := ConLeche.stripPis_append b.recPrefix major
      (rfl : (ConLeche.Expr.forallE _ body).stripPis 1 = some ([_],body))
    rw [read]; rfl
  have wt : TeleTy (G.T 0) := by
    change TeleTy (teleS m.M ψ (D.nP+1+D.nctors 0+1) cv.type)
    rw [size]
    exact teleTy_of_WD _ stripped formed
  rw [interpret]
  refine ⟨spineOk_of_mem _ ((G.fam split).leaf_mem (by decide : 0 < 1)) wt fitG,?_⟩
  have result := (RecFam.leaf_app_mem (G.fam split) (by decide : 0 < 1) fitG).1
  change appList ((G.fam split).leaf 0) _ ∈ˢ app (((xs ++ [x]).dropLast.take G.rP).getD D.nP empty)
    ((xs ++ [x]).getLastD pt) at result
  have len : xs.length = G.rP := prefixFit.length_eq.trans size.symm
  have target : app (((xs ++ [x]).dropLast.take G.rP).getD D.nP empty) ((xs ++ [x]).getLastD pt) =
      app (xs.getD 0 empty) x := by rw [← len,np']; simp
  rw [target] at result
  exact result

end VLean.Core.Families
