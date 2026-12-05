import Proof.Families.RecursiveInstances
import Proof.Families.RecursiveSpine
import Proof.Families.RecursiveRuleInputs
import Proof.Families.RecursiveMotiveLevel

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel
open ConLeche.SetTheory ConLeche.SetTheory.Tower

variable {V : Type _} [ConLeche.SetTheory V]

theorem RecursiveFrame.ruleFit {ann Γ b member roles} (o : RecursiveFrame roles ann Γ b member)
    (family : RecursiveMember roles ann Γ b member) (n : Names) (j : Fin member.ctors.length)
    (openFormer : Opens ann Γ false 0 o.shifted (o.params ++ o.indices) (o.paramDomains ++ o.indexDomains) o.terminal)
    (endFormer : Reduces Γ o.terminal (.sort o.result))
    (fc : Closed b.numUniverses member.former.type) (cc : Closed b.numUniverses member.ctors[j].type)
    (rc : Closed (b.numUniverses+b.large.toNat) member.recursor.type)
    {E C F : ConLeche.Env} (m : EnvModel V E) (mC : EnvModel V C) (isorts : List (List ConLeche.Level))
    (old : Agreements Γ.1 Γ.2 n E) (stagedOld : Agreements Γ.1 Γ.2 n C)
    (formers : let G := withTypes Γ b roles b.formers; Agreements G.1 G.2 n C)
    (recorded : (BlockData.ofRun m.M (o.shape n) isorts).toLfp ∈ mC.lfpBlocks)
    (own : LfpOwn C (BlockData.ofRun m.M (o.shape n) isorts).toLfp)
    (calls : (ConLeche.Name → Nat) → List V → Nat → Nat → List V → List (GenIh V))
    (split : ∀ ψ, (recursiveRecursorFamily mC _ recorded (Nat.zero_lt_succ _) ψ
      (member.recursor.translate n b.recFormals).type (b.motiveUniverse n ψ) (calls ψ)).Split)
    (stored : C.find? (n.constant member.ctors[j].index) = some (.ctorInfo
      (member.ctors[j].translate n (familyFormals b.numUniverses)) b.numParams member.ctors[j].numFields
      (n.constant member.former.index)))
    (foundFormer : C.find? (n.constant member.former.index) = some
      (.indInfo (member.former.translate n (familyFormals b.numUniverses))
        (ConLeche.blockCapsAt (o.shape n) 0 b.recursive)))
    (resolved : (member.recursor.translate n b.recFormals).type.constsResolve C = true)
    (defined : (member.recursor.translate n b.recFormals).type.allLevelParamsDefined b.recFormals = true)
    (graded : ∀ ψ, WellDenoted mC.M ψ ConLeche.σ₀ ConLeche.ρ₀ (member.recursor.translate n b.recFormals).type)
    (extended : EnvExtS C F) {M : ConLeche.Name → List Nat → V} (agree : AgreeOn C mC.M M)
    (φ : ConLeche.Name → Nat) : RecRuleFit F M φ (member.recursor.translate n b.recFormals)
      (b.recPrefix+member.numIndices) b.recPrefix (blockRule b n member.ctors[j]) := by
  let D := (BlockData.ofRun m.M (o.shape n) isorts).toLfp
  let cv := member.recursor.translate n b.recFormals
  let rl := blockRule b n member.ctors[j]
  let rP := D.nP+1+D.nctors 0
  let nI := D.nIdx 0
  have hc : 0 < D.k := Nat.zero_lt_succ _
  let G := fun ψ => recursiveRecursorFamily mC D recorded hc ψ cv.type (b.motiveUniverse n ψ) (calls ψ)
  have count : D.nctors 0 = member.ctors.length := by change (member.ctors.map _).length = _; simp
  have ord : j.val < D.nctors 0 := by rw [count]; exact j.isLt
  have rp : b.recPrefix = rP := by
    change b.recPrefix = D.nP+1+D.nctors 0
    rw [count]; simp [Block.recPrefix,Block.constructors,family.single,List.zipIdx]; rfl
  have ni : nI = member.numIndices := rfl
  have plen := (o.prefixLength family.single).trans rp
  have ctor := o.ctorAt n j
  have nm : rl.ctor = D.ctorName 0 j := (congrArg (·.1.name) ctor).symm
  have nf : rl.nfields = D.nF 0 j := (congrArg Prod.snd ctor).symm
  have uq (q : ConLeche.Name) (hq : q ∈ D.lps) : q ∈ cv.levelParams := by
    change q ∈ familyFormals b.numUniverses at hq
    change q ∈ b.recFormals; unfold Block.recFormals; split <;> simp [hq]
  have atCtor := recursiveRuleConstructor mC D recorded hc cv (b.motiveUniverse n) calls extended ord nm nf
  have lev := recursiveRuleLevels mC D recorded hc cv (b.motiveUniverse n) calls extended φ
    ord nm (by rfl : rl.fire = .plain) (familyFormalsDistinct _) uq
  have pars := (recursiveRuleParameters mC D recorded hc cv (b.motiveUniverse n) calls M φ
    (by rfl : rl.fire = .plain)).1
  obtain ⟨ds,res⟩ := o.resultType family.single n
  obtain ⟨spaces,body,maj⟩ := o.majorDomain family.single n
  rw [rp,← ni] at res maj
  have spine := recursiveRuleSpine mC D recorded hc cv (b.motiveUniverse n) calls agree resolved defined res φ
  have transport (k : Nat) (us : List ConLeche.Level) (len : us.length = cv.levelParams.length) :
      teleS M φ k (cv.type.instantiateLevelParams cv.levelParams us) =
      teleS mC.M (ConLeche.Level.assign cv.levelParams (lv φ us)) k cv.type := by
    rw [teleS_instLevels_assign len defined]
    exact (evalTele_congr_M agree k ConLeche.ρ₀ resolved).symm
  have h₁ : GenFit1 F M φ cv rP rl := by
    apply genFit1_of mC agree extended atCtor (recRuleLevelsS_plain rfl) lev
      (fun _ => recorded) (fun _ => own.ctorConcl) pars
    intro us hu xs _ fit
    rw [transport _ _ hu] at fit
    let ψ := ConLeche.Level.assign cv.levelParams (lv φ us)
    have c := o.constructorParameterFit family openFormer fc j cc rc n mC stagedOld formers ψ xs
      (plen.symm ▸ fit)
    have findC : C.find? (D.ctorName 0 j) = some (.ctorInfo
        (member.ctors[j].translate n (familyFormals b.numUniverses)) D.nP (D.nF 0 j)
        (n.constant member.former.index)) := by rw [← nm,← nf]; exact stored
    exact (mC.lfp_ok D recorded).2.2.2.2.2.1 0 hc j ord _ _ findC ψ _ c
  have back : GenBackL M G φ cv (rP+nI) rP 0 := by
    intro us hu xs ys x hlen fit live hi hx
    let ψ := ConLeche.Level.assign cv.levelParams (lv φ us)
    let ps := xs.take D.nP
    have hp : FitsS (D.params ψ) ps := live.2
    have hf := indexedFormerInstance mC recorded hc (o.parameterTypes family openFormer fc n m old isorts ψ) hp hi
    have htype := (mC.lfp_ok D recorded).2.2.1 0 hc
    obtain ⟨other,caps,look,_,_,_,read,_⟩ := htype
    change C.find? (n.constant member.former.index) = _ at look
    rw [foundFormer] at look
    obtain rfl := (ConLeche.ConstantInfo.indInfo.inj (Option.some.inj look)).1
    have inType : mC.M (n.constant member.former.index) ((familyFormals b.numUniverses).map ψ) ∈ˢ
        evalS mC.M ψ (member.former.translate n (familyFormals b.numUniverses)).type := by
      rw [read ψ]; exact mC.member_mem_tower recorded hc ψ
    rw [transport _ _ hu] at fit ⊢
    have both := o.indexArguments family openFormer endFormer fc n mC stagedOld ψ xs ys
      (hi.length_eq.trans (ni.trans o.former.indexCount.symm)) rc (plen.symm ▸ fit) inType hf.1 hf.2
    rw [plen,o.former.indexCount,← ni] at both
    have extend := gradedIndexedMajor mC (D := D) recorded hc (pre := rP) (by dsimp only [rP]; omega)
      maj ψ ConLeche.σ₀ ConLeche.ρ₀ (xs ++ ys) (graded ψ) both
    apply (extend.2.2 x).mpr
    change xs.length = rP at hlen
    have enough : D.nP ≤ xs.length := by rw [hlen]; omega
    rw [
      List.take_append_of_le_length enough,List.drop_left' (show xs.length = rP from hlen)]
    exact hx
  rw [rp,← ni]
  apply genRecRuleFitL split (by decide : 0 < 1) spine (recRuleLevelsS_plain rfl) h₁
    (recursiveRuleFit mC D recorded hc cv (b.motiveUniverse n) calls extended agree own φ ord nm nf rfl uq) back
  intro us len params indices rest body u peel tail level
  rw [Nat.add_sub_cancel_left] at tail level
  change (cv.type.instantiateLevelParams b.recFormals us).stripPis rP = _ at peel
  change rest.stripPis (nI + 1) = _ at tail
  change ConLeche.motiveLevel? params nI body = _ at level
  rw [← rp] at peel
  rw [ni] at tail level
  exact o.motiveLevel family.single n us φ len peel tail level

end VLean.Core.Families
