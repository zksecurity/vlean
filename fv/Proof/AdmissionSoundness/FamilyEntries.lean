import Proof.AdmissionSoundness.FamilyEquation
import Proof.AdmissionSoundness.ReadFamily
import ConLeche.Kernel.CoreDefs

set_option autoImplicit false
namespace VLean.AdmissionSoundness
open VLean.Core VLean.CoreSoundness VLean.AdmissionRules

namespace CtorPosition

variable {s : Store} {j : Inputs s} {f : FamilyContext} {i : Nat}

-- The coordinate is part of the address even for private constructors.
noncomputable def opening (c : CtorPosition s j f i) : Cell × Digest :=
  (c.addressAt.choose,c.addressAt.choose_spec.choose)

theorem openingFacts (c : CtorPosition s j f i) : c.opening.1.val = i ∧
    (s.slot c.slot).address = s.tagged .addrMember [1,f.i,c.opening.1] [c.opening.2] :=
  c.addressAt.choose_spec.choose_spec

def recRule (c : CtorPosition s j f i) (n : Names) (lps : List ConLeche.Name) : ConLeche.RecRule :=
  ⟨n.constant c.slot.val,(s.exprArray c.fields).len.val,.plain,
    term (declarationNames n lps) id (s.term c.rhs)⟩

end CtorPosition

-- Only the ADDR_MEMBER hashes actually opened in the selected finite fold
-- are compared. The public-name AIR alone would not distinguish two reads
-- of the very same slot at different constructor ordinals.
theorem distinctCtorSlots {s : Store} {j : Inputs s} {f : FamilyContext} {count : Nat}
    (row : (i : Fin count) → CtorPosition s j f i.val)
    (binding : ∀ x ∈ List.ofFn (fun i => (row i).opening), ∀ y ∈ List.ofFn (fun i => (row i).opening),
      s.tagged .addrMember [1,f.i,x.1] [x.2] = s.tagged .addrMember [1,f.i,y.1] [y.2] → x = y) :
    Function.Injective (fun i => (row i).slot) := by
  intro i k same
  have hr := congrArg (fun z => (s.slot z).address) same
  have ord := binding _ (List.mem_ofFn.mpr ⟨i,rfl⟩) _ (List.mem_ofFn.mpr ⟨k,rfl⟩)
    (((row i).openingFacts.2.symm.trans hr).trans (row k).openingFacts.2)
  exact Fin.ext (((row i).openingFacts.1.symm.trans (congrArg (fun x : Cell × Digest => x.1.val) ord)).trans
    (row k).openingFacts.1)

private theorem findAtUnique {α : Type _} {xs : List α} (p : α → Bool) (x : α)
    (hit : x ∈ xs) (yes : p x) (only : ∀ y ∈ xs, p y → y = x) : xs.find? p = some x := by
  cases h : xs.find? p with
  | none => exact ((List.find?_eq_none.mp h _ hit) yes).elim
  | some y => exact congrArg some (only y (List.mem_of_find?_eq_some h) (List.find?_some h))

-- The first matching rule belongs to precisely this row. Its matched level
-- list has the former's universe arity independently of the recursor's
-- universe assignment and the supplied spine.
theorem publishedRuleLookup {s : Store} {j : Inputs s} {f : FamilyContext} {count : Nat}
    (row : (i : Fin count) → CtorPosition s j f i.val)
    (distinct : Function.Injective (fun i => (row i).slot)) (n : Names) (inj : Function.Injective n.constant)
    (formals recFormals : List ConLeche.Name) (arity : formals.length = (s.slot f.ind).u.val)
    (i : Fin count) :
    let c := row i
    let rl := c.recRule n recFormals
    let rules := List.ofFn (fun k => (row k).recRule n recFormals)
    rules.find? (fun x => x.ctor == n.constant c.slot.val) = some rl ∧
      rl.nfields = (s.exprArray c.fields).len.val ∧ rl.rhs = term (declarationNames n recFormals) id (s.term c.rhs) ∧
      (∀ np us args rp, (ConLeche.recFireComparands rl np recFormals us formals args rp).1.length =
        (s.slot c.slot).u.val) ∧
      ∃ (q : Cell) (d : Digest), q.val = i.val ∧ j.available (.exprHash c.rhs d) ∧
        (⟨1,.free,.recItem f.recursor q (s.tagged .recRule [(s.exprArray c.fields).len] [(s.slot c.slot).address,d])⟩ :
          Publication) ∈ c.pubs := by
  refine ⟨findAtUnique _ _ (List.mem_ofFn.mpr ⟨i,rfl⟩) (by simp [CtorPosition.recRule]) ?_,
    rfl,rfl,?_,(row i).ruleAt⟩
  · intro y mem eq
    obtain ⟨k,rfl⟩ := List.mem_ofFn.mp mem
    obtain rfl : k = i := distinct (Fin.ext (inj (beq_iff_eq.mp eq)))
    rfl
  · intro np us args rp
    simp [CtorPosition.recRule,ConLeche.recFireComparands,arity,(row i).universes]

end VLean.AdmissionSoundness
