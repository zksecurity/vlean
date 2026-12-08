import Proof.Families.RecursiveInstallRecursor
import Proof.Families.RecursiveEquationDenoted

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel
open ConLeche.SetTheory ConLeche.SetTheory.Tower

/-- Install the recursive recursor using the denotation of its actual
closed equations, derived from the typed recursive value. -/
theorem RecursiveFrame.installRecursor {ann Γ b member roles} (o : RecursiveFrame roles ann Γ b member)
    (family : RecursiveMember roles ann Γ b member)
    (openFormer : Opens ann Γ false 0 o.shifted (o.params ++ o.indices) (o.paramDomains ++ o.indexDomains) o.terminal)
    (endFormer : Reduces Γ o.terminal (.sort o.result))
    (n : Names) (inj : Function.Injective n.constant)
    (branches : ∀ j : Fin member.ctors.length, RecursiveBranchReadout o n j)
    (fc : Closed b.numUniverses member.former.type) (cc : ∀ c ∈ member.ctors, Closed b.numUniverses c.type)
    (rc : Closed (b.numUniverses+b.large.toNat) member.recursor.type)
    (rr : ∀ c ∈ member.ctors, Closed (b.numUniverses+b.large.toNat) c.rhs)
    {V : Type _} [ConLeche.SetTheory V] {E E₀ : ConLeche.Env} (m : EnvModel V E) (m₀ : EnvModel V E₀)
    (initial : Agreements Γ.1 Γ.2 n E₀) (isorts : List (List ConLeche.Level))
    (old : CoreSoundness.Agreements Γ.1 Γ.2 n E)
    (formers : let G := withTypes Γ b roles b.formers; CoreSoundness.Agreements G.1 G.2 n E)
    (ctors : let G := withTypes Γ b roles (b.formers ++ b.constructors); CoreSoundness.Agreements G.1 G.2 n E)
    (formed : let G := withTypes Γ b roles (b.formers ++ b.constructors)
      ∃ u, Core.Check G.1 G.2 member.recursor.type (.sort u))
    (recorded : (BlockData.ofRun m₀.M (o.shape n) isorts).toLfp ∈ m.lfpBlocks)
    (cover : LfpCover m [])
    (foundFormer : E.find? (n.constant member.former.index) = some
      (.indInfo (member.former.translate n (familyFormals b.numUniverses))
        (ConLeche.blockCapsAt (o.shape n) 0 b.recursive)))
    (stored : ∀ j : Fin member.ctors.length, E.find? (n.constant member.ctors[j].index) = some (.ctorInfo
      (member.ctors[j].translate n (familyFormals b.numUniverses)) b.numParams member.ctors[j].numFields
      (n.constant member.former.index)))
    (vacant : E.find? (n.constant member.recursor.index) = none)
    (ordinary : let name := n.constant member.recursor.index
      ConLeche.reservedBasisNames.contains name = false ∧ ConLeche.litGuardNames.contains name = false ∧
        ConLeche.natOpName name = false)
    (owners : OwnersTyped Γ)
    (closure : Locality.Closed Γ.1 Γ.2 (fun c => (E₀.find? (n.constant c)).isSome = true))
    (freshIndices : ∀ e ∈ b.entries, Admission.Fresh Γ e.constant.index)
    (noRole : ∀ e ∈ b.entries, roles b e.position = none)
    (freshFormer : E₀.find? (n.constant member.former.index) = none)
    (formerOrdinary : let name := n.constant member.former.index
      ConLeche.reservedBasisNames.contains name = false ∧ ConLeche.litGuardNames.contains name = false ∧
        ConLeche.natOpName name = false)
    (base : OffBase E₀ m₀.M) (coverBase : LfpCover m₀ [])
    (basePresent : ∀ k, (E₀.find? k).isSome = true → (E.find? k).isSome = true)
    (agreeBase : AgreeOn E₀ m₀.M m.M) (literals : ∀ c ∈ ConLeche.litGuardNames, m₀.M c = m.M c)
 :
    ∃ out : EnvModel V (E.consC (recursiveRecursorInfo b member n)),
      AgreeOn E m.M out.M ∧ out.lfpBlocks = m.lfpBlocks ∧ LfpCover out [] := by
  apply o.installRecursorOfDenoted family openFormer endFormer n inj branches fc cc rc rr m m₀ initial isorts
    old formers ctors formed recorded cover foundFormer stored vacant ordinary owners closure freshIndices noRole
    freshFormer formerOrdinary base coverBase basePresent agreeBase literals
  intro M agree leaf φ j
  let D := (BlockData.ofRun m₀.M (o.shape n) isorts).toLfp
  let cv := member.recursor.translate n b.recFormals
  let ΓC := withTypes Γ b roles (b.formers ++ b.constructors)
  obtain ⟨u,ck⟩ := formed
  have checked : HasSort ΓC member.recursor.type u := ⟨_,ck,Or.inl rfl⟩
  have graded := checked.closedDenotation m (agreementsAtFormals (Γ := ΓC) ctors b.recFormals) rc
  have refs : cv.type.constsResolve E = true :=
    closedCheckResolves m (agreementsAtFormals (Γ := ΓC) ctors b.recFormals).environment ck rc.1
  have defined : cv.type.allLevelParamsDefined b.recFormals = true :=
    templateLevels n b.recFormals member.recursor.type (b.recArity ▸ rc.2.2)
  have split := o.semanticSplit family openFormer endFormer fc cc rc n inj branches m₀ m initial old formers ctors
    ⟨u,ck⟩ isorts recorded foundFormer stored owners closure freshIndices noRole freshFormer formerOrdinary
    base coverBase agreeBase literals
  obtain ⟨ds,result⟩ := o.resultType family.single n
  have count : D.nctors 0 = member.ctors.length := by change (member.ctors.map _).length = _; simp
  have size : b.recPrefix = D.nP+1+D.nctors 0 := by
    rw [count]; simp [Block.recPrefix,Block.constructors,family.single,List.zipIdx]; rfl
  have idx : member.numIndices = D.nIdx 0 := rfl
  rw [size,idx] at result
  let vals := b.recFormals.map φ
  let ψ := ConLeche.Level.assign b.recFormals vals
  have value : M (n.constant member.recursor.index) vals ∈ˢ evalS m.M ψ cv.type := by
    rw [leaf vals]
    exact recursiveRecursorTyped m D recorded (Nat.zero_lt_succ _) ψ cv.type (b.motiveUniverse n ψ)
      (recursiveBranchCalls branches m₀.M ψ) (split ψ) result
  unfold evalS at value
  rw [eval_congr_M agree ConLeche.ρ₀ refs,
    eval_congr_φ (BlockData.assign_map_local φ b.recFormals) ConLeche.ρ₀ defined] at value
  exact (branches j).equationDenoted rc (rr _ (List.getElem_mem j.isLt))
    ((WD_congr_M agree ConLeche.ρ₀ refs).mp (graded φ).1) value

end VLean.Core.Families
