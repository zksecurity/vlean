import Proof.Families.DirectRecursiveBody
import Proof.Families.DirectRecursiveSyntax

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower

variable {V : Type _} [ConLeche.SetTheory V]

theorem DirectRecursiveConstructor.compute {roles ann Γ b member l minors flag}
    {j : Fin member.ctors.length} {minor : Expr}
    (h : DirectRecursiveConstructor ann Γ (withTypes Γ b roles b.entries) b member l j member.ctors[j] minor flag)
    (shape : DirectRecursorShape (withTypes Γ b roles b.entries) b member minors)
    (atMinor : minors[j.val]? = some minor) (single : b.members = [member]) (np : b.numParams = 0)
    (n : Names) (M : ConLeche.Name → List Nat → V) (φ : ConLeche.Name → Nat)
    (formed : WellDenoted M φ ConLeche.σ₀ ConLeche.ρ₀ (member.recursor.translate n b.recFormals).type)
    (call : flag = true →
      ∀ xs, FitsS (teleS M φ b.recPrefix (member.recursor.translate n b.recFormals).type) xs →
      ∀ x, x ∈ˢ M (n.constant member.former.index) ((familyFormals b.numUniverses).map φ) →
      let f := M (n.constant member.recursor.index) (b.recFormals.map φ)
      SpineOk f (xs ++ [x]) ∧ appList f (xs ++ [x]) ∈ˢ app (xs.getD 0 empty) x) :
    let rhs := (blockRule b n member.ctors[j]).rhs
    WellDenoted M φ ConLeche.σ₀ ConLeche.ρ₀ rhs ∧
    ∀ xs fs, FitsS (teleS M φ b.recPrefix (member.recursor.translate n b.recFormals).type) xs →
      FitsS (teleS M φ member.ctors[j].numFields (member.ctors[j].translate n (familyFormals b.numUniverses)).type) fs →
      appList (evalS M φ rhs) (xs ++ fs) = appList (xs.getD (1+j.val) empty) (fs ++
        if flag then [appList (M (n.constant member.recursor.index) (b.recFormals.map φ)) (xs ++ [fs.getD 0 empty])]
        else []) ∧ SpineOk (evalS M φ rhs) (xs ++ fs) := by
  let ns := declarationNames n b.recFormals
  let c := member.ctors[j]
  let T := term ns id member.recursor.type
  have presize : b.recPrefix = member.ctors.length+1 := by
    simp [Block.recPrefix,single,np,Block.constructors,List.zipIdx,Nat.add_comm]
  have atPrefix (xs) (fit : FitsS (teleS M φ (member.ctors.length+1) T) xs) :=
    directMinorRead ns M φ ConLeche.σ₀ shape.typeShape xs ConLeche.ρ₀ formed
      (by rw [shape.minorCount]; exact fit) atMinor
  cases h with
  | ordinary step =>
    obtain ⟨field,form,eq,lams⟩ := step.shape
    have supply (xs) (fit : FitsS (teleS M φ (member.ctors.length+1) T) xs) :=
      form.ruleBody n M φ xs j.isLt fit.length_eq (eq ▸ atPrefix xs fit)
    refine ⟨LamPrefix.denoted ns M φ ConLeche.σ₀ lams ConLeche.ρ₀ formed (fun xs hf => (supply xs hf).1),?_⟩
    intro xs fs fit fields
    rw [presize] at fit
    obtain ⟨evalBody,spine⟩ := LamPrefix.beta ns M φ ConLeche.σ₀ lams ConLeche.ρ₀ xs formed fit
    obtain ⟨evalMinor,remaining⟩ := (supply xs fit).2 fs fields
    change appList (evalS M φ (term ns id c.rhs)) (xs ++ fs) = _ ∧ _
    rw [appList_append,evalBody]
    refine ⟨by simpa only [Bool.false_eq_true,ite_false,List.append_nil,Nat.add_comm] using evalMinor,?_⟩
    change SpineOk (eval M φ ConLeche.σ₀ ConLeche.ρ₀ (term ns id c.rhs)) (xs ++ fs)
    rw [SpineOk_append,evalBody]
    exact ⟨spine,remaining⟩
  | recursive count raw eq lams equation =>
    have supply (xs) (fit : FitsS (teleS M φ (member.ctors.length+1) T) xs) :=
      directRecursiveBodyComputation b member c n M φ xs j.isLt fit.length_eq count raw
        (eq ▸ atPrefix xs fit) (call rfl xs (presize.symm ▸ fit))
    refine ⟨LamPrefix.denoted ns M φ ConLeche.σ₀ lams ConLeche.ρ₀ formed (fun xs hf => (supply xs hf).1),?_⟩
    intro xs fs fit fields
    rw [presize] at fit
    obtain ⟨evalBody,spine⟩ := LamPrefix.beta ns M φ ConLeche.σ₀ lams ConLeche.ρ₀ xs formed fit
    obtain ⟨evalMinor,remaining⟩ := (supply xs fit).2 fs fields
    obtain ⟨x,rfl,_⟩ := directRecursiveFieldMember b member c n M φ count raw fields
    change appList (evalS M φ (term ns id c.rhs)) (xs ++ [x]) = _ ∧ _
    rw [appList_append,evalBody]
    refine ⟨evalMinor,?_⟩
    change SpineOk (eval M φ ConLeche.σ₀ ConLeche.ρ₀ (term ns id c.rhs)) (xs ++ [x])
    rw [SpineOk_append,evalBody]
    exact ⟨spine,remaining⟩

end VLean.Core.Families
