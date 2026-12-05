import Proof.Families.IndexedInstances
import Proof.Families.IndexedMajor
import Proof.Families.IndexedRecursor

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel
open ConLeche.SetTheory ConLeche.SetTheory.Tower

variable {V : Type _} [ConLeche.SetTheory V]

/-- At every fitting spine of the admitted recursor type, the recorded
fixed point supplies its major, all motive and minor instances, and the
large-elimination law. -/
theorem IndexedFrame.semanticSplit {roles ann Γ b member} (o : IndexedFrame roles ann Γ b member)
    (family : IndexedMember roles ann Γ b member)
    (openFormer : Opens ann Γ false 0 o.shifted (o.params ++ o.indices) (o.paramDomains ++ o.indexDomains) o.terminal)
    (endFormer : Reduces Γ o.terminal (.sort o.result))
    (fc : Closed b.numUniverses member.former.type) (cc : ∀ c ∈ member.ctors, Closed b.numUniverses c.type)
    (rc : Closed (b.numUniverses+b.large.toNat) member.recursor.type)
    (n : Names) {E F : ConLeche.Env} (m₀ : EnvModel V E) (m : EnvModel V F)
    (initial : Agreements Γ.1 Γ.2 n E) (old : Agreements Γ.1 Γ.2 n F)
    (formers : let G := withTypes Γ b roles b.formers; Agreements G.1 G.2 n F)
    (ctors : let G := withTypes Γ b roles (b.formers ++ b.constructors); Agreements G.1 G.2 n F)
    (formed : let G := withTypes Γ b roles (b.formers ++ b.constructors)
      ∃ u, Core.Check G.1 G.2 member.recursor.type (.sort u))
    (isorts : List (List ConLeche.Level))
    (recorded : (BlockData.ofRun m₀.M (o.shape n) isorts).toLfp ∈ m.lfpBlocks)
    (foundFormer : F.find? (n.constant member.former.index) = some
      (.indInfo (member.former.translate n (familyFormals b.numUniverses))
        (ConLeche.blockCapsAt (o.shape n) 0 b.recursive)))
    (foundCtors : ∀ j : Fin member.ctors.length, F.find? (n.constant member.ctors[j].index) =
      some (.ctorInfo (member.ctors[j].toConstant.translate n (familyFormals b.numUniverses))
        b.numParams member.ctors[j].numFields (n.constant member.former.index)))
    (φ : ConLeche.Name → Nat) :
    (indexedRecursorFamily m _ recorded (Nat.zero_lt_succ _) φ
      (member.recursor.translate n b.recFormals).type (b.motiveUniverse n φ)).Split := by
  let D := (BlockData.ofRun m₀.M (o.shape n) isorts).toLfp
  let cv := member.recursor.translate n b.recFormals
  let rP := D.nP + 1 + D.nctors 0
  let G := withTypes Γ b roles (b.formers ++ b.constructors)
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
  obtain ⟨u,ck⟩ := formed
  have checked : HasSort G member.recursor.type u := ⟨_,ck,Or.inl rfl⟩
  have graded := checked.closedDenotation m (agreementsAtFormals (Γ := G) ctors b.recFormals) rc φ
  have hpars := o.parameterTypes family openFormer fc n m₀ initial isorts φ
  have readFormer := (m.lfp_ok D recorded).2.2.1 0 hc
  obtain ⟨other,caps,look,_,_,_,read,_⟩ := readFormer
  have nominal : D.member 0 = n.constant member.former.index := rfl
  rw [nominal,foundFormer] at look
  obtain rfl := (ConLeche.ConstantInfo.indInfo.inj (Option.some.inj look)).1
  have tower := m.member_mem_tower recorded hc φ
  have formerType : m.M (D.member 0) (D.lps.map φ) ∈ˢ evalS m.M φ
      (member.former.translate n (familyFormals b.numUniverses)).type := by
    rw [read φ]; exact tower
  apply indexedRecursorSplit m D recorded hc
  intro xs major full
  have len : xs.length = rP + D.nIdx 0 := by
    have := full.length_eq
    simp only [List.length_append,List.length_singleton] at this
    exact Nat.add_right_cancel this
  have strip : (cv.type.stripPis (rP + D.nIdx 0)).isSome = true := by rw [hmajor]; rfl
  have atMajor := (fitsS_evalTele_split (rP + D.nIdx 0) 1 ConLeche.ρ₀ (xs ++ [major]) strip full).1
  rw [List.take_left' len] at atMajor
  have fitting := gradedIndexedMajor m (D := D) recorded hc (pre := rP) (by dsimp only [rP]; omega)
    hmajor φ ConLeche.σ₀ ConLeche.ρ₀ xs graded.1 atMajor
  dsimp only at fitting
  let pre := xs.take rP
  let ps := pre.take D.nP
  have lenPre : pre.length = rP := by simp [pre,len]
  have enough : D.nP ≤ rP := by dsimp only [rP]; omega
  have psEq : ps = xs.take D.nP := by simp [ps,pre,List.take_take,Nat.min_eq_left enough]
  have hp : FitsS (D.params φ) ps := psEq ▸ fitting.1
  have hi : FitsS (D.ids 0 φ ps) (xs.drop rP) := psEq ▸ fitting.2.1
  have hmaj := psEq ▸ (fitting.2.2 major).mp full
  have pfit : FitsS (teleS m.M φ o.prefixVars.length cv.type) pre := by
    have short := Rules.stripPis_mono strip (Nat.le_add_right ..)
    have h := (fitsS_evalTele_split rP (D.nIdx 0) ConLeche.ρ₀ xs short atMajor).1
    rwa [preLen]
  refine ⟨hp,hi,hmaj,?_,?_,?_⟩
  · intro ys hy a ha
    have sp := indexedFormerInstance m recorded hc hpars hp hy
    exact o.motiveAtPrefix family openFormer endFormer fc n m old φ pre ys
      (hy.length_eq.trans (nI.trans o.former.indexCount.symm)) rc pfit formerType sp.1 sp.2 a ha
  · intro j i fs _ hf
    let k : Fin member.ctors.length := ⟨j,nc ▸ hf.1⟩
    obtain ⟨ds,ix,strip,fits,values⟩ := o.constructorInstance n m m₀.M isorts recorded foundCtors k hp hf
    have out := o.branch family openFormer k fc (cc _ (List.getElem_mem k.isLt)) rc n m old formers φ
      pre fs (projList (D.nIdx 0) i) pfit fits strip values
    have nm : D.ctorName 0 j = n.constant member.ctors[k].index := congrArg (·.1.name) (o.ctorAt n k)
    rw [nm]; exact out
  · intro wide prop j k i fs gs _ hf hg
    have zp : (preparedLevel b n o.result).eval φ = 0 := prop
    obtain ⟨hc,flags⟩ := o.propElimination n φ wide zp
    have jEq : j = k := by
      have jLt := hf.1
      have kLt := hg.1
      rw [nc] at jLt kLt
      omega
    subst k
    let k : Fin member.ctors.length := ⟨j,nc ▸ hf.1⟩
    obtain ⟨ds,ix,strip,fits,values⟩ := o.constructorInstance n m m₀.M isorts recorded foundCtors k hp hf
    obtain ⟨ds',ix',strip',fits',values'⟩ := o.constructorInstance n m m₀.M isorts recorded foundCtors k hp hg
    have same : ix = ix' := by
      have h := (Prod.mk.inj (Option.some.inj (strip.symm.trans strip'))).2
      have as := congrArg ConLeche.Expr.getAppArgs h
      simp only [ConLeche.Expr.getAppArgs_mkAppN,ConLeche.Expr.getAppArgs,List.nil_append] at as
      exact List.append_cancel_left as
    subst ix'
    exact ⟨rfl,o.erasedFields family openFormer k (flags k) fc (cc _ (List.getElem_mem k.isLt))
      n m old formers φ ps fs gs _ hp.length_eq fits fits' strip values values'⟩

end VLean.Core.Families
