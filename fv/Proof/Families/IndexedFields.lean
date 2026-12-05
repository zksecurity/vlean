import Spec.Rules.Families.Indexed
import Proof.Families.IndexedParameters
import Proof.Families.FixedPointFields

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness Locality VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory.Tower

theorem fieldTelescopeFromOpening {Γ ΓF : Context}
    {ann : Nat → Option Nat} {b : Block} {member : Member} {c : Constructor}
    {params indices ds fields paramDomains domains resultIndices : List Expr}
    {shifted z ctorShifted ctorTarget : Expr} {u : Level} {erased : Bool} {sorts : List Level}
    (formed : ∃ v, HasSort Γ member.former.type v)
    (shift : LInst member.former.type (universes b.numUniverses b.large.toNat) shifted)
    (openFormer : Opens ann Γ false 0 shifted (params ++ indices) ds z)
    (constructorFormed : ∃ v, HasSort ΓF c.type v)
    (ctorShift : LInst c.type (universes b.numUniverses b.large.toNat) ctorShifted)
    (opening : Opens ann ΓF true params.length ctorShifted (params ++ fields) (paramDomains ++ domains) ctorTarget)
    (paramCount : paramDomains.length = params.length) (fieldCount : fields.length = c.numFields)
    (fieldSorts : IndexedFieldSorts ΓF fields domains resultIndices u sorts erased)
    (formerClosed : Closed b.numUniverses member.former.type) (ctorClosed : Closed b.numUniverses c.type)
    (n : Names) {V : Type _} [ConLeche.SetTheory V] {env : ConLeche.Env} (m : EnvModel V env)
    (old : CoreSoundness.Agreements Γ.1 Γ.2 n env) (staged : CoreSoundness.Agreements ΓF.1 ΓF.2 n env)
    (φ : ConLeche.Name → Nat) :
    let ns := declarationNames n b.recFormals
    let T := (c.toConstant.translate n (familyFormals b.numUniverses)).type
    let pars := parameterTele m.M φ ns emptyWorld ConLeche.σ₀ params
    TeleEq (teleS m.M φ params.length T) pars ∧
    ∀ ps, FitsS pars ps → (∃ η, (level ns u).eval η ≠ 0) → TeleIn ((level ns u).eval φ)
      (evalTele m.M φ ConLeche.σ₀ c.numFields (pushList ps ConLeche.ρ₀) (piBody params.length T)) := by
  intro ns T pars
  have well := formedShift ctorClosed constructorFormed ctorShift n m staged φ
  have previous := formedShift formerClosed formed shift n m old φ
  have locals := (openFormer.sharedLocals m (agreementsAtFormals (Γ := Γ) old _) previous).take params.length
  rw [List.take_append_length] at locals
  have g := agreementsAtFormals (Γ := ΓF) staged b.recFormals
  have eq := sharedTele opening m g well locals
  have tr : term ns emptyWorld.index ctorShifted = T := translatedShift b n _ ctorShift
  rw [tr] at eq
  refine ⟨eq,fun ps hp positive => ?_⟩
  have inputs : ∀ a ∈ domains, ∃ l, HasSort ΓF a l ∧ (level ns l).eval φ ≤ (level ns u).eval φ := by
    intro a ha
    obtain ⟨i,hi⟩ := List.getElem?_of_mem ha
    have bound : i < sorts.length := fieldSorts.count ▸ (List.getElem?_eq_some_iff.mp hi).1
    obtain ⟨h,cmp⟩ := fieldSorts.formed i _ _ hi (List.getElem?_eq_getElem bound)
    refine ⟨sorts[i],h,?_⟩
    rcases cmp with hz | le
    · obtain ⟨η,hn⟩ := positive
      exact (hn (zeroEval _ _ hz)).elim
    · exact levelComparison ns φ sorts[i] u le
  have size := opening.fieldUniverse m g _ well (by simpa using locals)
    (by simpa only [← paramCount,List.drop_append_length] using inputs)
  have strip := opening.rawSpine ns emptyWorld.index
  have num : fields.length = c.numFields := fieldCount
  rw [tr,List.length_append,num] at size strip
  exact size.afterParams _ _ _ _ ps _ (Rules.stripPis_mono strip (Nat.le_add_right ..)) (eq.fitsS_iff.mpr hp)

theorem IndexedConstructor.fieldTelescope {Γ ΓF ΓR : Context}
    {ann : Nat → Option Nat} {b : Block} {member : Member} {c : Constructor}
    {params indices pre ds : List Expr} {motive minor shifted z : Expr} {u : Level} {erased : Bool}
    (formed : ∃ v, HasSort Γ member.former.type v)
    (shift : LInst member.former.type (universes b.numUniverses b.large.toNat) shifted)
    (openFormer : Opens ann Γ false 0 shifted (params ++ indices) ds z)
    (ctor : IndexedConstructor ann ΓF ΓR b member c params pre motive minor u erased)
    (formerClosed : Closed b.numUniverses member.former.type) (ctorClosed : Closed b.numUniverses c.type)
    (n : Names) {V : Type _} [ConLeche.SetTheory V] {env : ConLeche.Env} (m : EnvModel V env)
    (old : CoreSoundness.Agreements Γ.1 Γ.2 n env) (staged : CoreSoundness.Agreements ΓF.1 ΓF.2 n env)
    (φ : ConLeche.Name → Nat) :
    let ns := declarationNames n b.recFormals
    let T := (c.toConstant.translate n (familyFormals b.numUniverses)).type
    let pars := parameterTele m.M φ ns emptyWorld ConLeche.σ₀ params
    TeleEq (teleS m.M φ params.length T) pars ∧
    ∀ ps, FitsS pars ps → (∃ η, (level ns u).eval η ≠ 0) → TeleIn ((level ns u).eval φ)
      (evalTele m.M φ ConLeche.σ₀ c.numFields (pushList ps ConLeche.ρ₀) (piBody params.length T)) := by
  obtain ⟨_,_,_,_,_,_,_,_,op,sorts,_⟩ := ctor.shape
  exact fieldTelescopeFromOpening formed shift openFormer ctor.formed op.shift op.telescope
    op.paramCount op.fieldCount sorts formerClosed ctorClosed n m old staged φ

-- Transport the parameters of the normalized, indexed former through the
-- actual stage extension. Universe grades are unchanged by BlockLevel.
theorem fixedPointFieldsFromOpening {Γ ΓF : Context}
    {ann : Nat → Option Nat} {b : Block} {member : Member} {c : Constructor}
    {params indices ds fields paramDomains domains resultIndices : List Expr}
    {shifted z ctorShifted ctorTarget : Expr} {result blockLevel : Level} {erased : Bool} {sorts : List Level}
    (formed : ∃ u, HasSort Γ member.former.type u)
    (shift : LInst member.former.type (universes b.numUniverses b.large.toNat) shifted)
    (opening : Opens ann Γ false 0 shifted (params ++ indices) ds z)
    (constructorFormed : ∃ v, HasSort ΓF c.type v)
    (ctorShift : LInst c.type (universes b.numUniverses b.large.toNat) ctorShifted)
    (ctorOpen : Opens ann ΓF true params.length ctorShifted (params ++ fields) (paramDomains ++ domains) ctorTarget)
    (paramCount : paramDomains.length = params.length) (fieldCount : fields.length = c.numFields)
    (fieldSorts : IndexedFieldSorts ΓF fields domains resultIndices blockLevel sorts erased)
    (levels : BlockLevel result blockLevel)
    (fClosed : Closed b.numUniverses member.former.type) (cClosed : Closed b.numUniverses c.type)
    (n : Names) {V : Type _} [ConLeche.SetTheory V] {E EF : ConLeche.Env} (m : EnvModel V E)
    (mF : EnvModel V EF) (ag : CoreSoundness.Agreements Γ.1 Γ.2 n E)
    (old : CoreSoundness.Agreements Γ.1 Γ.2 n EF) (stageF : CoreSoundness.Agreements ΓF.1 ΓF.2 n EF)
    (agree : AgreeOn E m.M mF.M)
    (literals : ∀ nm ∈ ConLeche.litGuardNames, m.M nm = mF.M nm)
    (cl : Locality.Closed Γ.1 Γ.2 (fun i => (E.find? (n.constant i)).isSome = true))
    (φ : ConLeche.Name → Nat) :
    let T := (c.toConstant.translate n (familyFormals b.numUniverses)).type
    let normalized := preparedFormer b n member.former.type (params ++ indices) result
    let w := preparedLevel b n result
    let pars := teleS m.M φ params.length normalized
    TeleEq (teleS mF.M φ params.length T) pars ∧
    ∀ ps, FitsS pars ps → (∃ η, w.eval η ≠ 0) →
      TeleIn (w.eval φ) (evalTele mF.M φ ConLeche.σ₀ c.numFields
        (pushList ps ConLeche.ρ₀) (piBody params.length T)) := by
  intro T normalized w pars
  let ps := familyFormals b.numUniverses
  let ns := declarationNames n b.recFormals
  let ψ := restrictLv ps φ
  have eqPrior := indexedPreparedParameters (w := result) fClosed formed shift opening n m ag φ
  obtain ⟨_,_,ck,_⟩ := formed
  have refs := TermAdmission.closedCheckResolves m (agreementsAtFormals (Γ := Γ) ag ps).environment ck fClosed.1
  have kept := Locality.plainKept shift (resolvedNames (declarationNames n ps) _ id refs)
  obtain ⟨_,cut⟩ := opening.takePrefix params.length
  rw [List.take_append_length] at cut
  have carry := parameterTele_agree ns params (cut.parameterReferences cl kept)
    (fun c h => agree _ h) literals ψ emptyWorld ConLeche.σ₀
  change TeleEq pars (parameterTele m.M ψ ns emptyWorld ConLeche.σ₀ params) at eqPrior
  rw [carry] at eqPrior
  obtain ⟨shape,size⟩ := fieldTelescopeFromOpening ⟨_,_,ck,by assumption⟩ shift opening constructorFormed
    ctorShift ctorOpen paramCount fieldCount fieldSorts fClosed cClosed n mF old stageF ψ
  have types : T.allLevelParamsDefined ps = true :=
    templateLevels n ps _ (by simpa [ps,familyFormals] using cClosed.2.2)
  have agrees (p) (hp : p ∈ ps) : φ p = ψ p := by simp [ψ,restrictLv,hp]
  refine ⟨?_,?_⟩
  · rw [show teleS mF.M φ params.length T = teleS mF.M ψ params.length T from evalTele_congr_φ agrees _ _ types]
    exact teleEq_trans shape eqPrior.symm
  · intro values fit positive
    obtain ⟨η,hw⟩ := positive
    rw [show w.eval φ = (level ns result).eval ψ from formalLevel_eval ..,levels.eval ns ψ,
      evalTele_congr_φ agrees c.numFields _ (piBody_allLevelParamsDefined params.length types)]
    refine size values (eqPrior.fitsS_iff.mp fit) ⟨restrictLv ps η,?_⟩
    rwa [← levels.eval ns,← formalLevel_eval ps η (level ns result)]

theorem IndexedConstructor.fixedPointFields {Γ ΓF ΓR : Context}
    {ann : Nat → Option Nat} {b : Block} {member : Member} {c : Constructor}
    {params indices pre ds : List Expr} {motive minor shifted z : Expr} {result blockLevel : Level} {erased : Bool}
    (formed : ∃ u, HasSort Γ member.former.type u)
    (shift : LInst member.former.type (universes b.numUniverses b.large.toNat) shifted)
    (opening : Opens ann Γ false 0 shifted (params ++ indices) ds z)
    (ctor : IndexedConstructor ann ΓF ΓR b member c params pre motive minor blockLevel erased)
    (levels : BlockLevel result blockLevel)
    (fClosed : Closed b.numUniverses member.former.type) (cClosed : Closed b.numUniverses c.type)
    (n : Names) {V : Type _} [ConLeche.SetTheory V] {E EF : ConLeche.Env} (m : EnvModel V E)
    (mF : EnvModel V EF) (ag : CoreSoundness.Agreements Γ.1 Γ.2 n E)
    (old : CoreSoundness.Agreements Γ.1 Γ.2 n EF) (stageF : CoreSoundness.Agreements ΓF.1 ΓF.2 n EF)
    (agree : AgreeOn E m.M mF.M)
    (literals : ∀ nm ∈ ConLeche.litGuardNames, m.M nm = mF.M nm)
    (cl : Locality.Closed Γ.1 Γ.2 (fun i => (E.find? (n.constant i)).isSome = true))
    (φ : ConLeche.Name → Nat) :
    let T := (c.toConstant.translate n (familyFormals b.numUniverses)).type
    let normalized := preparedFormer b n member.former.type (params ++ indices) result
    let w := preparedLevel b n result
    let pars := teleS m.M φ params.length normalized
    TeleEq (teleS mF.M φ params.length T) pars ∧
    ∀ ps, FitsS pars ps → (∃ η, w.eval η ≠ 0) →
      TeleIn (w.eval φ) (evalTele mF.M φ ConLeche.σ₀ c.numFields
        (pushList ps ConLeche.ρ₀) (piBody params.length T)) := by
  obtain ⟨_,_,_,_,_,_,_,_,op,sorts,_⟩ := ctor.shape
  exact fixedPointFieldsFromOpening formed shift opening ctor.formed op.shift op.telescope
    op.paramCount op.fieldCount sorts levels fClosed cClosed n m mF ag old stageF agree literals cl φ

end VLean.Core.Families
