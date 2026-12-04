import Proof.AdmissionSoundness.QuotientAuthentication

set_option autoImplicit false
namespace VLean.AdmissionSoundness.QuotientPackage
open VLean.AdmissionRules VLean.Core VLean.CoreSoundness

-- A closed template without constants needs no choice of slot identifiers.
private theorem recoverClosed {f g : Nat → Value} {a b : Expr} (free : References [] b)
    (closed : b.fvb = 0) (same : Value.ofTerm f a = Value.ofTerm g b) : a = b := by
  induction a generalizing b <;> cases b <;>
    simp_all [Value.ofTerm,References,Expr.fvb] <;> grind

-- An arbitrary modeled prefix that serves a quotient row already supplies
-- the Eq type lookup, including universe renaming at the stored declaration.
theorem eqPrefixType {s : Store} {j : Inputs s} {eq slot names base order reserved buses}
    (tr : CheckedPackage s j eq slot names base order reserved buses)
    {V : Type _} [ConLeche.SetTheory V] (m : ConLeche.Model.EnvModel V base) :
    ∃ ci, base.find? (names.constant eq.val) = some ci ∧ ci.toConstantVal.levelParams.Nodup ∧
      ci.toConstantVal.levelParams.length = 1 ∧
      ci.toConstantVal.type = term (declarationNames names ci.toConstantVal.levelParams) id
        (s.term (s.slot eq).ty) := by
  obtain ⟨i,_,_,addr,typed,_,_⟩ :=
    (quotientReads .former _ (tr.kinds _) (tr.rows _).1.choose_spec).2.2.2.2.2
  have xi := eqAddressHeader _ addr.2.2.symm
  have ei := eqAddressHeader _ tr.equality.2.1
  have same := tr.valid.publicNamesUnique i eq addr.2.1 tr.equality.1 xi.2 ei.2 (xi.1.trans ei.1.symm)
  subst i
  have raw : s.term (s.slot eq).ty = eqType := recoverClosed (b := eqType)
    (by exact ⟨trivial,trivial,trivial,trivial⟩) rfl typed
  obtain ⟨ci,found⟩ := Option.isSome_iff_exists.mp tr.equality.2.2.2
  have copy := (m.laws.basis_pinned ConLeche.eqName ci found (by decide)).1
  have len : ci.toConstantVal.levelParams.length = 1 := copy.2.2
  refine ⟨ci,tr.equality.2.2.1 ▸ found,copy.2.1,len,?_⟩
  rw [raw]
  obtain ⟨p,hp⟩ := List.length_eq_one_iff.mp len
  rw [hp]
  have atP := congrArg ConLeche.ConstantInfo.toConstantVal copy.1
  rw [hp] at atP
  exact congrArg ConLeche.ConstantVal.type atP

end VLean.AdmissionSoundness.QuotientPackage
