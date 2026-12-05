import Proof.Families.RecursiveBranchesCrest
import Proof.Families.RecursiveInstances
import Proof.Families.RecursiveShape
import Proof.Families.RecursiveSpine
import Proof.Families.IndexedMajor

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel
open ConLeche.SetTheory ConLeche.SetTheory.Tower

variable {V : Type _} [ConLeche.SetTheory V]

/-- A fitting recursor prefix, indices fitting the recorded index
telescope at its parameters and a major of the former at those
parameters and indices make a fitting full recursor spine. -/
theorem RecursiveFrame.majorSpineFit {roles ann Γ b member} (o : RecursiveFrame roles ann Γ b member)
    (family : RecursiveMember roles ann Γ b member)
    (openFormer : Opens ann Γ false 0 o.shifted (o.params ++ o.indices) (o.paramDomains ++ o.indexDomains) o.terminal)
    (endFormer : Reduces Γ o.terminal (.sort o.result))
    (fc : Closed b.numUniverses member.former.type)
    (rc : Closed (b.numUniverses+b.large.toNat) member.recursor.type)
    (n : Names) {E C : ConLeche.Env} (m₀ : EnvModel V E) (mC : EnvModel V C)
    (isorts : List (List ConLeche.Level))
    (initial : Agreements Γ.1 Γ.2 n E) (old : Agreements Γ.1 Γ.2 n C)
    (recorded : (BlockData.ofRun m₀.M (o.shape n) isorts).toLfp ∈ mC.lfpBlocks)
    (foundFormer : C.find? (n.constant member.former.index) = some
      (.indInfo (member.former.translate n (familyFormals b.numUniverses))
        (ConLeche.blockCapsAt (o.shape n) 0 b.recursive)))
    (φ : ConLeche.Name → Nat)
    (graded : WellDenoted mC.M φ ConLeche.σ₀ ConLeche.ρ₀ (member.recursor.translate n b.recFormals).type)
    (xs is : List V) (x : V) :
    let D := (BlockData.ofRun m₀.M (o.shape n) isorts).toLfp
    FitsS (teleS mC.M φ (D.nP+1+D.nctors 0) (member.recursor.translate n b.recFormals).type) xs →
    FitsS (D.params φ) (xs.take D.nP) →
    FitsS (D.ids 0 φ (xs.take D.nP)) is →
    x ∈ˢ appList (mC.M (D.member 0) (D.lps.map φ)) (xs.take D.nP ++ is) →
    FitsS (teleS mC.M φ (D.nP+1+D.nctors 0+D.nIdx 0+1) (member.recursor.translate n b.recFormals).type)
      (xs ++ is ++ [x]) := by
  intro D prefixFit hp hi hx
  let rP := D.nP + 1 + D.nctors 0
  have hc : 0 < D.k := Nat.zero_lt_succ _
  have nc : D.nctors 0 = member.ctors.length := by
    change (member.ctors.map _).length = _
    simp
  have nI : D.nIdx 0 = member.numIndices := rfl
  have snapLen : rP = b.recPrefix := by
    dsimp only [rP]; rw [nc]
    change b.numParams+1+member.ctors.length = b.recPrefix
    simp [Block.recPrefix,Block.constructors,family.single,List.zipIdx]
  have preLen : o.prefixVars.length = rP := (o.prefixLength family.single).trans snapLen.symm
  obtain ⟨ds,body,hmajor⟩ := o.majorDomain family.single n
  rw [← snapLen,← nI] at hmajor
  have hpars := o.parameterTypes family openFormer fc n m₀ initial isorts φ
  have hf := indexedFormerInstance mC recorded hc hpars hp hi
  obtain ⟨other,caps,look,_,_,_,read,_⟩ := (mC.lfp_ok D recorded).2.2.1 0 hc
  change C.find? (n.constant member.former.index) = _ at look
  rw [foundFormer] at look
  obtain rfl := (ConLeche.ConstantInfo.indInfo.inj (Option.some.inj look)).1
  have inType : mC.M (n.constant member.former.index) ((familyFormals b.numUniverses).map φ) ∈ˢ
      evalS mC.M φ (member.former.translate n (familyFormals b.numUniverses)).type := by
    rw [read φ]; exact mC.member_mem_tower recorded hc φ
  have both := o.indexArguments family openFormer endFormer fc n mC old φ xs is
    (hi.length_eq.trans (nI.trans o.former.indexCount.symm)) rc (preLen.symm ▸ prefixFit) inType hf.1 hf.2
  rw [preLen,o.former.indexCount,← nI] at both
  have extend := gradedIndexedMajor mC (D := D) recorded hc (pre := rP) (by dsimp only [rP]; omega)
    hmajor φ ConLeche.σ₀ ConLeche.ρ₀ (xs ++ is) graded both
  apply (extend.2.2 x).mpr
  have hlen : xs.length = rP := prefixFit.length_eq
  have enough : D.nP ≤ xs.length := by rw [hlen]; omega
  rw [List.take_append_of_le_length enough,List.drop_left' hlen]
  exact hx

/-- Every recursive call of a fitting branch targets the single class
and, at every fit of its telescope, gives a fitting full recursor spine
at the actual fitting prefix. The call condition comes from the crest. -/
theorem RecursiveFrame.callFits {roles ann Γ b member} (o : RecursiveFrame roles ann Γ b member)
    (family : RecursiveMember roles ann Γ b member)
    (openFormer : Opens ann Γ false 0 o.shifted (o.params ++ o.indices) (o.paramDomains ++ o.indexDomains) o.terminal)
    (endFormer : Reduces Γ o.terminal (.sort o.result))
    (fc : Closed b.numUniverses member.former.type)
    (rc : Closed (b.numUniverses+b.large.toNat) member.recursor.type)
    (n : Names) (branches : ∀ j : Fin member.ctors.length, RecursiveBranchReadout o n j)
    {E C : ConLeche.Env} (m₀ : EnvModel V E) (mC : EnvModel V C)
    (isorts : List (List ConLeche.Level))
    (initial : Agreements Γ.1 Γ.2 n E) (old : Agreements Γ.1 Γ.2 n C)
    (recorded : (BlockData.ofRun m₀.M (o.shape n) isorts).toLfp ∈ mC.lfpBlocks)
    (foundFormer : C.find? (n.constant member.former.index) = some
      (.indInfo (member.former.translate n (familyFormals b.numUniverses))
        (ConLeche.blockCapsAt (o.shape n) 0 b.recursive)))
    (φ : ConLeche.Name → Nat)
    (graded : WellDenoted mC.M φ ConLeche.σ₀ ConLeche.ρ₀ (member.recursor.translate n b.recFormals).type)
    (ℓ : Nat) (xs : List V) (i : V) (j : Nat) (fs : List V) :
    let D := (BlockData.ofRun m₀.M (o.shape n) isorts).toLfp
    let G := recursiveRecursorFamily mC D recorded (Nat.zero_lt_succ _) φ
      (member.recursor.translate n b.recFormals).type ℓ (recursiveBranchCalls branches m₀.M φ)
    FitsS (teleS mC.M φ (D.nP+1+D.nctors 0) (member.recursor.translate n b.recFormals).type) xs →
    FitsS (D.params φ) (xs.take D.nP) →
    GenCallCrest (TgtCls.single D φ (fun xs => xs.take b.numParams) (fun _ => 0) (fun _ _ => True))
      1 D φ (fun xs => xs.take b.numParams) (recursiveBranchCalls branches m₀.M φ) xs →
    i ∈ˢ D.idx φ (xs.take D.nP) 0 →
    D.HFits φ (xs.take D.nP) (D.carrier φ (xs.take D.nP)) i 0 j fs →
    ∀ q ∈ G.ihd xs 0 j fs, q.t < 1 ∧
      ∀ bs, FitsS q.tele bs → FitsS (G.T q.t) (xs ++ q.is bs ++ [q.x bs]) := by
  intro D G prefixFit hp crest atIndex hf q atCall
  have hc : 0 < D.k := Nat.zero_lt_succ _
  let ps := xs.take D.nP
  have sized := lfpTuple_mem (D.w φ) D.N (D.idx φ ps) (D.Φ φ ps)
  obtain ⟨target,live,_,field,callValues,inField⟩ := crest (D.carrier φ ps) sized
    (fun _ _ _ _ _ h => h) 0 (by decide) ⟨trivial,hp⟩ i atIndex j fs hf q atCall
  refine ⟨target,?_⟩
  intro bs fits
  obtain ⟨indices,applied⟩ := callValues bs fits
  change FitsS (D.ids 0 φ ps) (q.is bs) at indices
  have value := appList_mem _ inField fits
  have hole : (D.holes φ ps (D.carrier φ ps)).getD 0 empty = D.holeVal φ ps (D.carrier φ ps) 0 := by
    rw [LfpDatum.holes,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range hc,
      Option.map_some,Option.getD_some]
  change appList (fs.getD field empty) bs ∈ˢ appList
    ((D.holes φ ps (D.carrier φ ps)).getD 0 empty) (q.is bs) at value
  rw [hole,LfpDatum.holeVal_app indices,← applied] at value
  have former := TgtCls.former_eq G.ok (c := 0) (by decide) (xs := xs) ⟨trivial,hp⟩ (is := q.is bs) indices
  have major : q.x bs ∈ˢ appList (mC.M (D.member 0) (D.lps.map φ)) (ps ++ q.is bs) := by
    change q.x bs ∈ˢ appList (mC.M (D.member 0) (D.lps.map φ)) (xs.take D.nP ++ q.is bs)
    rw [show xs.take D.nP = xs.take b.numParams from rfl]
    exact former ▸ value
  have zero : q.t = 0 := by omega
  rw [zero]
  exact o.majorSpineFit family openFormer endFormer fc rc n m₀ mC isorts initial old recorded
    foundFormer φ graded xs (q.is bs) (q.x bs) prefixFit hp indices major

end VLean.Core.Families
