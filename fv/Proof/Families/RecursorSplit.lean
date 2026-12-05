import Proof.Families.RecursorBranch

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel
open ConLeche.SetTheory ConLeche.SetTheory.Tower

/-- All motive, branch and large-elimination obligations for the semantic
recursor, at the same recorded fixed point as its constructors. -/
theorem RecursorOpening.Checked.semanticSplit {ann Γ b member roles} {o : FormerOpening ann Γ b member}
    {r : RecursorOpening o} (h : r.Checked roles) (family : PlainMember roles ann Γ b member)
    (fc : Closed b.numUniverses member.former.type) (cc : ∀ c ∈ member.ctors, Closed b.numUniverses c.type)
    (rc : Closed (b.numUniverses+b.large.toNat) member.recursor.type)
    (n : Names) {V : Type _} [ConLeche.SetTheory V] {E : ConLeche.Env} (m : EnvModel V E)
    (M₀ : ConLeche.Name → List Nat → V)
    (recorded : (BlockData.ofRun M₀ (o.blockShape n) [[]]).toLfp ∈ m.lfpBlocks)
    (old : CoreSoundness.Agreements Γ.1 Γ.2 n E)
    (formers : let G := withTypes Γ b roles b.formers; CoreSoundness.Agreements G.1 G.2 n E)
    (constructors : let G := withTypes Γ b roles (b.formers ++ b.constructors); CoreSoundness.Agreements G.1 G.2 n E)
    (formed : let G := withTypes Γ b roles (b.formers ++ b.constructors)
      ∃ u, Core.Check G.1 G.2 member.recursor.type (.sort u))
    (read : ∀ j : Fin member.ctors.length, CarrierRead M₀ m.M (o.blockShape n) j) (φ : ConLeche.Name → Nat) :
    (plainRecursorFamily m _ recorded (Nat.zero_lt_succ _) φ (member.recursor.translate n b.recFormals).type
      (b.motiveUniverse n φ)).Split := by
  let D := (BlockData.ofRun M₀ (o.blockShape n) [[]]).toLfp
  let cv := member.recursor.translate n b.recFormals
  let ΓC := withTypes Γ b roles (b.formers ++ b.constructors)
  have nc : D.nctors 0 = member.ctors.length := o.countCtors n
  have num : D.nP + 1 + D.nctors 0 = b.recPrefix := by
    rw [nc]; simp [Block.recPrefix,Block.constructors,family.single,List.zipIdx]; rfl
  have presize := h.prefixLength family.single
  obtain ⟨ds,body,maj⟩ := h.majorType family.single n
  obtain ⟨u,ck⟩ := formed
  have check : HasSort ΓC member.recursor.type u := ⟨_,ck,Or.inl rfl⟩
  have graded := check.closedDenotation m (agreementsAtFormals (Γ := ΓC) constructors b.recFormals) rc φ
  apply plainRecursorSplit m D recorded (Nat.zero_lt_succ _) family.indexFree
  intro xs major full
  change FitsS (teleS m.M φ (D.nP+1+D.nctors 0+1) cv.type) (xs ++ [major]) at full
  rw [num] at full
  have len := full.length_eq
  have hl : xs.length = b.recPrefix := by simpa using len
  have strip : (cv.type.stripPis b.recPrefix).isSome = true := by rw [maj]; rfl
  have pfit := (fitsS_evalTele_split b.recPrefix 1 ConLeche.ρ₀ _ strip full).1
  rw [List.take_left' hl] at pfit
  have majorFit := gradedMajorPrefix m recorded (i := 0) (Nat.zero_lt_succ _) (rp := b.recPrefix)
    (by change D.nP ≤ b.recPrefix; omega) maj φ ConLeche.σ₀ ConLeche.ρ₀ xs graded.1 pfit
  have prefixFit := presize ▸ pfit
  refine ⟨majorFit.1,(majorFit.2 major).mp full,?_,?_,h.license family fc cc n m M₀ old formers read φ _ majorFit.1⟩
  · exact h.motiveAtPrefix n xs (hl.trans presize.symm) rc (presize ▸ pfit)
  · intro j i fs _ hf
    let k : Fin member.ctors.length := ⟨j,nc ▸ hf.1⟩
    have ct := o.ctorAt n k k.isLt
    let ps := xs.take D.nP
    have pl : ps.length = (o.blockShape n).nP := majorFit.1.length_eq
    have fl : fs.length = (blkCtor (o.blockShape n) 0 j).2 := hf.2.1.length_eq
    have yl : (ps ++ fs).length = (o.blockShape n).nP + (blkCtor (o.blockShape n) 0 j).2 := by simp [pl,fl]
    have fitted := (read k).fits φ (ps ++ fs) yl
    simp only [List.take_left' pl,List.drop_left' pl] at fitted
    have raw := fitted.mpr ⟨majorFit.1,hf.2.1⟩
    rw [yl,ct] at raw
    have branch := h.branch family fc cc rc n m old formers φ xs fs k (presize ▸ pfit) raw
    have nm := congrArg (fun z => z.1.name) ct
    change D.ctorName 0 j = n.constant member.ctors[k].index at nm
    rw [nm]
    exact branch

end VLean.Core.Families
