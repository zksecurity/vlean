import Proof.Families.FieldTelescopeTransfer
import Proof.Families.RuleBinders

set_option autoImplicit false
namespace VLean.TermAdmission
open ConLeche ConLeche.Model ConLeche.Sem ConLeche.SetTheory ConLeche.SetTheory.Tower

/-- A fit of the fields as the public reader lifts them gives membership in
the minor's original carried annotations. The prefix is split immediately
before this minor; the rest of the prefix is skipped in every field domain. -/
theorem OpensAs.minorFieldMembers {V : Type _} [SetTheory V]
    {M : Name → List Nat → V} {φ : LevelParam → Nat} {raw : Nat → V}
    {before fields : List ConLeche.Expr} {rec domain rest opened rawDomain rawRest tip : ConLeche.Expr}
    {pre ds : List ConLeche.Expr} (outer : OpensAs before rec (.forallE domain rest))
    (inner : OpensAs fields domain opened)
    (reads : rec.stripPis before.length = some (pre,.forallE rawDomain rawRest))
    (fieldsRead : rawDomain.stripPis fields.length = some (ds,tip))
    (noLocals : rawDomain.hasFvar = false)
    {xs ys fs : List V} (prefixValues : before.map (eval M φ raw ρ₀) = xs)
    (fieldValues : fields.map (eval M φ raw ρ₀) = fs)
    (fit : FitsS (evalTele M φ σ₀ ds.length (pushList (xs ++ ys) ρ₀)
      ((ds.mapIdx fun i d => d.liftLooseBVars ys.length i).foldr .forallE (.sort .zero))) fs) :
    BinderMembers (M := M) (φ := φ) raw ρ₀ fields := by
  obtain ⟨pre',D,R,strip,_,semantic⟩ :=
    outer.nextDomainTele (M := M) (φ := φ) (σ := raw) fields.length inner.spine
  have same := (ConLeche.Expr.forallE.inj (Prod.mk.inj (Option.some.inj (strip.symm.trans reads))).2).1
  subst D
  obtain ⟨literal,len⟩ := stripPis_eq_foldr _ fieldsRead
  have rawFit := (PublicIotaBridge.fits_liftDomains (.sort .zero) tip).mp fit
  rw [← literal,len] at rawFit
  have names := evalTele_fvar_irrel (M := M) (φ := φ) raw σ₀ fields.length (pushList xs ρ₀) noLocals
  rw [← names,← prefixValues,semantic ρ₀,← fieldValues] at rawFit
  exact inner.members raw ρ₀ rawFit

end VLean.TermAdmission
