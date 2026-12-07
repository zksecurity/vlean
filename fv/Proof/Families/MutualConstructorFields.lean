import Spec.Rules.Families.Mutual
import Proof.Families.IndexedFields
import Proof.Families.FormerDomainBounds

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness Locality VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory.Tower

-- Each field domain is a type whose sort is below the block level, or the block is a proposition.
theorem IndexedFieldSorts.domainSorts {ΓF : Context} {fields domains resultIndices : List Expr}
    {blockLevel : Level} {sorts : List Level} {erasable : Bool}
    (h : IndexedFieldSorts ΓF fields domains resultIndices blockLevel sorts erasable) :
    ∀ a ∈ domains, ∃ l, HasSort ΓF a l ∧ (Zero blockLevel ∨ Leq l blockLevel) := by
  intro a ha
  obtain ⟨i,hi⟩ := List.getElem?_of_mem ha
  have bound : i < sorts.length := h.count ▸ (List.getElem?_eq_some_iff.mp hi).1
  exact ⟨sorts[i],h.formed i _ _ hi (List.getElem?_eq_getElem bound)⟩

-- The raw constructor telescope of a mutual constructor, read in the model of
-- its own stage. The common parameter variables are supplied as SharedLocals
-- evidence, which the first former's opening provides (see
-- `MutualConstructor.fieldTelescopeOfFormer`). The stored parameter telescope
-- equals the single parameter reader, and every field lies in the block level.
theorem MutualConstructor.fieldTelescope {ΓF ΓR : Context}
    {ann : Nat → Option Nat} {b : Block} {L : MutualLayout} {member : Member} {motive : Expr}
    {c : Constructor} {cl : MutualConstructorLayout}
    (ctor : MutualConstructor ann ΓF ΓR b L member motive c cl)
    (ctorClosed : Closed b.numUniverses c.type)
    (n : Names) {V : Type _} [ConLeche.SetTheory V] {env : ConLeche.Env} (m : EnvModel V env)
    (staged : CoreSoundness.Agreements ΓF.1 ΓF.2 n env)
    (φ : ConLeche.Name → Nat)
    (locals : SharedLocals m.M φ (declarationNames n b.recFormals) emptyWorld ConLeche.σ₀ L.params) :
    let ns := declarationNames n b.recFormals
    let T := (c.toConstant.translate n (familyFormals b.numUniverses)).type
    let pars := parameterTele m.M φ ns emptyWorld ConLeche.σ₀ L.params
    TeleEq (teleS m.M φ L.params.length T) pars ∧
    ∀ ps, FitsS pars ps → (∃ η, (level ns L.blockLevel).eval η ≠ 0) →
      TeleIn ((level ns L.blockLevel).eval φ)
        (evalTele m.M φ ConLeche.σ₀ c.numFields (pushList ps ConLeche.ρ₀) (piBody L.params.length T)) := by
  intro ns T pars
  have op := ctor.opening
  have fieldSorts := ctor.sorts
  have well := formedShift ctorClosed ctor.formed op.shift n m staged φ
  have g := agreementsAtFormals (Γ := ΓF) staged b.recFormals
  have eq := sharedTele op.telescope m g well locals
  have tr : term ns emptyWorld.index cl.shifted = T := translatedShift b n _ op.shift
  rw [tr] at eq
  refine ⟨eq,fun ps hp positive => ?_⟩
  have inputs : ∀ a ∈ cl.domains, ∃ l, HasSort ΓF a l ∧
      (level ns l).eval φ ≤ (level ns L.blockLevel).eval φ := by
    intro a ha
    obtain ⟨i,hi⟩ := List.getElem?_of_mem ha
    have bound : i < cl.sorts.length := fieldSorts.count ▸ (List.getElem?_eq_some_iff.mp hi).1
    obtain ⟨h,cmp⟩ := fieldSorts.formed i _ _ hi (List.getElem?_eq_getElem bound)
    refine ⟨cl.sorts[i],h,?_⟩
    rcases cmp with hz | le
    · obtain ⟨η,hn⟩ := positive
      exact (hn (zeroEval _ _ hz)).elim
    · exact levelComparison ns φ cl.sorts[i] L.blockLevel le
  have size := op.telescope.fieldUniverse m g _ well
    (by simpa using locals) (by simpa only [← op.paramCount,List.drop_append_length] using inputs)
  have strip := op.telescope.rawSpine ns emptyWorld.index
  have num : cl.fields.length = c.numFields := op.fieldCount
  rw [tr,List.length_append,num] at size strip
  exact size.afterParams _ _ _ _ ps _ (Rules.stripPis_mono strip (Nat.le_add_right ..)) (eq.fitsS_iff.mpr hp)

-- The common parameters come from an opening of the first former that starts
-- with fresh parameter binders. That opening may live in any context whose
-- agreements hold in the same model; the indices after the parameters are dropped.
theorem MutualConstructor.fieldTelescopeOfFormer {Γ ΓF ΓR : Context}
    {ann : Nat → Option Nat} {b : Block} {L : MutualLayout} {member first : Member} {motive : Expr}
    {c : Constructor} {cl : MutualConstructorLayout}
    {indices ds : List Expr} {shifted z : Expr} {raw : Bool}
    (ctor : MutualConstructor ann ΓF ΓR b L member motive c cl)
    (formed : ∃ u, HasSort Γ first.former.type u)
    (shift : LInst first.former.type (universes b.numUniverses b.large.toNat) shifted)
    (openFormer : Opens ann Γ raw 0 shifted (L.params ++ indices) ds z)
    (formerClosed : Closed b.numUniverses first.former.type) (ctorClosed : Closed b.numUniverses c.type)
    (n : Names) {V : Type _} [ConLeche.SetTheory V] {env : ConLeche.Env} (m : EnvModel V env)
    (old : CoreSoundness.Agreements Γ.1 Γ.2 n env) (staged : CoreSoundness.Agreements ΓF.1 ΓF.2 n env)
    (φ : ConLeche.Name → Nat) :
    let ns := declarationNames n b.recFormals
    let T := (c.toConstant.translate n (familyFormals b.numUniverses)).type
    let pars := parameterTele m.M φ ns emptyWorld ConLeche.σ₀ L.params
    TeleEq (teleS m.M φ L.params.length T) pars ∧
    ∀ ps, FitsS pars ps → (∃ η, (level ns L.blockLevel).eval η ≠ 0) →
      TeleIn ((level ns L.blockLevel).eval φ)
        (evalTele m.M φ ConLeche.σ₀ c.numFields (pushList ps ConLeche.ρ₀) (piBody L.params.length T)) := by
  have previous := formedShift formerClosed formed shift n m old φ
  have locals := (openFormer.sharedLocals m (agreementsAtFormals (Γ := Γ) old _) previous).take L.params.length
  rw [List.take_append_length] at locals
  exact ctor.fieldTelescope ctorClosed n m staged φ locals

-- The field bound as BoundedFields over the raw constructor telescope, with the
-- parameters still bound: the form `OpensWith.fieldUniverse` produces.
theorem MutualConstructor.boundedFields {ΓF ΓR : Context}
    {ann : Nat → Option Nat} {b : Block} {L : MutualLayout} {member : Member} {motive : Expr}
    {c : Constructor} {cl : MutualConstructorLayout}
    (ctor : MutualConstructor ann ΓF ΓR b L member motive c cl)
    (ctorClosed : Closed b.numUniverses c.type)
    (n : Names) {V : Type _} [ConLeche.SetTheory V] {env : ConLeche.Env} (m : EnvModel V env)
    (staged : CoreSoundness.Agreements ΓF.1 ΓF.2 n env)
    (φ : ConLeche.Name → Nat)
    (locals : SharedLocals m.M φ (declarationNames n b.recFormals) emptyWorld ConLeche.σ₀ L.params)
    (positive : ∃ η, (level (declarationNames n b.recFormals) L.blockLevel).eval η ≠ 0) :
    BoundedFields ((level (declarationNames n b.recFormals) L.blockLevel).eval φ) L.params.length
      (teleS m.M φ (L.params.length + c.numFields)
        (c.toConstant.translate n (familyFormals b.numUniverses)).type) := by
  have op := ctor.opening
  have well := formedShift ctorClosed ctor.formed op.shift n m staged φ
  have g := agreementsAtFormals (Γ := ΓF) staged b.recFormals
  have size := op.telescope.fieldBounds m g _ positive well (by simpa using locals)
    (by simpa only [← op.paramCount,List.drop_append_length] using ctor.sorts.domainSorts)
  have tr := translatedShift b n emptyWorld.index op.shift
  rw [tr,List.length_append,op.fieldCount] at size
  exact size

end VLean.Core.Families
