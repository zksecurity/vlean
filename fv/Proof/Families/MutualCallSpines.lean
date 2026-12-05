import Proof.Families.MutualFit
import Proof.Families.MutualBranchesCrest
import Proof.Families.RecursiveCallSpines

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel
open ConLeche.SetTheory ConLeche.SetTheory.Tower

variable {V : Type _} [ConLeche.SetTheory V]

/-- Every member recursor opens the same common prefix, so a prefix fitting
one recursor's telescope fits every other recursor's telescope. -/
theorem MutualFamily.prefixTransfer {roles ann Γ b L} (family : MutualFamily roles ann Γ b L)
    (source target : Fin b.members.length) (n : Names)
    (sourceClosed : Closed (b.numUniverses+b.large.toNat) b.members[source].recursor.type)
    (targetClosed : Closed (b.numUniverses+b.large.toNat) b.members[target].recursor.type)
    {M : ConLeche.Name → List Nat → V} (φ : ConLeche.Name → Nat) (xs : List V)
    (fit : FitsS (teleS M φ L.prefixVars.length (b.members[source].recursor.translate n b.recFormals).type) xs) :
    FitsS (teleS M φ L.prefixVars.length (b.members[target].recursor.translate n b.recFormals).type) xs := by
  let ns := declarationNames n b.recFormals
  let T := (b.members[target].recursor.translate n b.recFormals).type
  let ml := family.memberLayout target
  let major := Expr.fvar ml.majorDepth (apps (recursiveFamily b b.members[target]) (L.params ++ ml.indices))
  have checked := (family.memberAt target).recursor
  have order : OrderedBinders L.prefixVars := (orderedOfLocals (family.memberAt source).recursor.localOrder).left.left
  obtain ⟨σ,placed⟩ := placeArguments order xs fit.length_eq
  have members := family.readPrefix source n (M := M) φ σ xs placed sourceClosed fit
  have typeRead := reopenBinders (fun _ _ _ _ _ => id) checked.typeShape ns id
  change OpensAs (((L.prefixVars ++ ml.indices) ++ [major]).map (term ns id)) T _ at typeRead
  simp only [List.append_assoc,List.map_append] at typeRead
  obtain ⟨_,opened⟩ := typeRead.first
  have hf := opened.fitsValues (M := M) (φ := φ) σ ConLeche.ρ₀ (by
    intro k A hit
    obtain ⟨a,mem,eq⟩ := List.mem_map.mp hit
    have av := order.locals a mem
    rw [av] at eq
    obtain ⟨rfl,rfl⟩ := ConLeche.Expr.fvar.inj eq
    exact members a mem)
  have noVar : T.hasFvar = false := translatedNoFvar ns targetClosed.1
  rw [argumentsEval ns σ _ _ order,placed,List.length_map,evalTele_fvar_irrel σ ConLeche.σ₀ _ _ noVar] at hf
  exact hf

/-- A fitting recursor prefix of member `c`, indices fitting the recorded
index telescope of `c` at its parameters, and a major of former `c` make a
fitting full spine of recursor `c`. -/
theorem MutualFamily.majorSpineFit {roles ann Γ b L} (family : MutualFamily roles ann Γ b L)
    (closed : ∀ member ∈ b.members, Closed b.numUniverses member.former.type)
    (replayed : family.Replayed) (n : Names) (c : Fin b.members.length)
    (rc : Closed (b.numUniverses+b.large.toNat) b.members[c].recursor.type)
    {E C : ConLeche.Env} (m₀ : EnvModel V E) (mC : EnvModel V C)
    (isorts : List (List ConLeche.Level))
    (initial : Agreements Γ.1 Γ.2 n E) (old : Agreements Γ.1 Γ.2 n C)
    (recorded : (BlockData.ofRun m₀.M (family.shape n) isorts).toLfp ∈ mC.lfpBlocks)
    (foundFormer : C.find? (n.constant b.members[c].former.index) = some
      (.indInfo (b.members[c].former.translate n (familyFormals b.numUniverses))
        (ConLeche.blockCapsAt (family.shape n) c b.recursive)))
    (φ : ConLeche.Name → Nat)
    (graded : WellDenoted mC.M φ ConLeche.σ₀ ConLeche.ρ₀ (b.members[c].recursor.translate n b.recFormals).type)
    (xs is : List V) (x : V) :
    let D := (BlockData.ofRun m₀.M (family.shape n) isorts).toLfp
    FitsS (teleS mC.M φ (mutualRecursorPrefix D) (b.members[c].recursor.translate n b.recFormals).type) xs →
    FitsS (D.params φ) (xs.take D.nP) →
    FitsS (D.ids c φ (xs.take D.nP)) is →
    x ∈ˢ appList (mC.M (D.member c) (D.lps.map φ)) (xs.take D.nP ++ is) →
    FitsS (teleS mC.M φ (mutualRecursorPrefix D+D.nIdx c+1) (b.members[c].recursor.translate n b.recFormals).type)
      (xs ++ is ++ [x]) := by
  intro D prefixFit hp hi hx
  let rP := mutualRecursorPrefix D
  have hc : c.val < D.k := by change c.val < (family.shape n).k; rw [family.shape_k]; exact c.isLt
  have memAt : blkMem (family.shape n) c = _ := mutualBlock_memberAt b n (family.normalized n) (family.shape n).resSort c
  have nI : D.nIdx c = b.members[c].numIndices := by
    change (blkMem (family.shape n) c).nIdx = _
    rw [memAt]
  have snapLen : rP = b.recPrefix := mutualBlock_prefix b n (family.normalized n) (family.shape n).resSort m₀.M isorts
  have preLen : L.prefixVars.length = rP := family.prefixLength.trans snapLen.symm
  have lpsEq : D.lps = familyFormals b.numUniverses := family.shape_lps n
  have memberName : D.member c = n.constant b.members[c].former.index := by
    change (family.shape n).memberNames.getD c .anonymous = _
    rw [show (family.shape n).memberNames = blockFormerNames b n from mutualBlock_memberNames _ _ _ _]
    simp [blockFormerNames,List.getD_eq_getElem?_getD]
  obtain ⟨ds,body,hmajor⟩ := family.majorDomain c n
  rw [← snapLen,← nI] at hmajor
  have majD : (b.members[c].recursor.translate n b.recFormals).type.stripPis (rP + D.nIdx c) = some
      (ds,.forallE (ConLeche.Expr.mkAppN (.const (D.member c) (D.lps.map .param))
        (((List.range D.nP).map (fun j => .bvar (rP+D.nIdx c-1-j))) ++ ConLeche.structPsAt 0 (D.nIdx c))) body) := by
    rw [memberName,lpsEq]; exact hmajor
  have hpars := family.parameterTypesOf closed replayed m₀ initial isorts c φ
  have hf := indexedFormerInstance mC recorded hc hpars hp hi
  obtain ⟨other,caps,look,_,_,_,read,_⟩ := (mC.lfp_ok D recorded).2.2.1 c hc
  rw [memberName,foundFormer] at look
  obtain rfl := (ConLeche.ConstantInfo.indInfo.inj (Option.some.inj look)).1
  have tower := mC.member_mem_tower recorded hc φ
  rw [memberName,lpsEq] at tower hf
  have inType : mC.M (n.constant b.members[c].former.index) ((familyFormals b.numUniverses).map φ) ∈ˢ
      evalS mC.M φ (b.members[c].former.translate n (familyFormals b.numUniverses)).type := by
    rw [read φ]; exact tower
  have both := family.indexArgumentsOf closed replayed mC old c φ xs is
    (hi.length_eq.trans (nI.trans (family.memberAt c).former.indexCount.symm)) rc (preLen.symm ▸ prefixFit)
    inType hf.1 hf.2
  rw [preLen,(family.memberAt c).former.indexCount,← nI] at both
  have extend := gradedIndexedMajor mC (D := D) recorded hc (pre := rP)
    (by dsimp only [rP,mutualRecursorPrefix]; omega) majD φ ConLeche.σ₀ ConLeche.ρ₀ (xs ++ is) graded both
  apply (extend.2.2 x).mpr
  have hlen : xs.length = rP := prefixFit.length_eq
  have enough : D.nP ≤ xs.length := by rw [hlen]; dsimp only [rP,mutualRecursorPrefix]; omega
  rw [List.take_append_of_le_length enough,List.drop_left' hlen]
  exact hx

/-- Every recursive call of a fitting branch of member `c` targets a member
`q.t` and, at every fit of its telescope, gives a fitting full spine of
recursor `q.t` at the same prefix. The call condition comes from the crest. -/
theorem MutualFamily.callFits {roles ann Γ b L} (family : MutualFamily roles ann Γ b L)
    (closed : ∀ member ∈ b.members, Closed b.numUniverses member.former.type)
    (replayed : family.Replayed) (n : Names)
    (rc : ∀ k : Fin b.members.length, Closed (b.numUniverses+b.large.toNat) b.members[k].recursor.type)
    (branches : ∀ (i : Fin b.members.length) (j : Fin b.members[i].ctors.length),
      MutualBranchReadout family n i j)
    {E C : ConLeche.Env} (m₀ : EnvModel V E) (mC : EnvModel V C)
    (isorts : List (List ConLeche.Level))
    (initial : Agreements Γ.1 Γ.2 n E) (old : Agreements Γ.1 Γ.2 n C)
    (recorded : (BlockData.ofRun m₀.M (family.shape n) isorts).toLfp ∈ mC.lfpBlocks)
    (foundFormers : ∀ k : Fin b.members.length, C.find? (n.constant b.members[k].former.index) = some
      (.indInfo (b.members[k].former.translate n (familyFormals b.numUniverses))
        (ConLeche.blockCapsAt (family.shape n) k b.recursive)))
    (types : Nat → ConLeche.Expr)
    (typeAt : ∀ k : Fin b.members.length, types k = (b.members[k].recursor.translate n b.recFormals).type)
    (φ : ConLeche.Name → Nat)
    (graded : ∀ k : Fin b.members.length,
      WellDenoted mC.M φ ConLeche.σ₀ ConLeche.ρ₀ (b.members[k].recursor.translate n b.recFormals).type)
    (ℓ : Nat) (source : Fin b.members.length) (xs : List V) (i : V) (j : Nat) (fs : List V) :
    let D := (BlockData.ofRun m₀.M (family.shape n) isorts).toLfp
    let G := mutualRecursorFamily mC D recorded φ types ℓ (mutualBranchCalls branches m₀.M φ)
    FitsS (teleS mC.M φ (mutualRecursorPrefix D) (b.members[source].recursor.translate n b.recFormals).type) xs →
    FitsS (D.params φ) (xs.take D.nP) →
    GenCallCrest (TgtCls.single D φ (fun xs => xs.take b.numParams) (fun c => c) (fun _ _ => True))
      b.members.length D φ (fun xs => xs.take b.numParams) (mutualBranchCalls branches m₀.M φ) xs →
    i ∈ˢ D.idx φ (xs.take D.nP) source →
    D.HFits φ (xs.take D.nP) (D.carrier φ (xs.take D.nP)) i source j fs →
    ∀ q ∈ G.ihd xs source j fs, q.t < D.k ∧
      ∀ bs, FitsS q.tele bs → FitsS (G.T q.t) (xs ++ q.is bs ++ [q.x bs]) := by
  intro D G prefixFit hp crest atIndex hf q atCall
  have kD : D.k = b.members.length := by change (family.shape n).k = _; rw [family.shape_k]
  let ps := xs.take D.nP
  have sized := lfpTuple_mem (D.w φ) D.N (D.idx φ ps) (D.Φ φ ps)
  obtain ⟨target,live,_,field,callValues,inField⟩ := crest (D.carrier φ ps) sized
    (fun _ _ _ _ _ h => h) source source.isLt ⟨trivial,hp⟩ i atIndex j fs hf q atCall
  have targetD : q.t < D.k := by rw [kD]; exact target
  refine ⟨targetD,?_⟩
  intro bs fits
  obtain ⟨indices,applied⟩ := callValues bs fits
  change FitsS (D.ids q.t φ ps) (q.is bs) at indices
  have value := appList_mem _ inField fits
  have hole : (D.holes φ ps (D.carrier φ ps)).getD q.t empty = D.holeVal φ ps (D.carrier φ ps) q.t := by
    rw [LfpDatum.holes,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range targetD,
      Option.map_some,Option.getD_some]
  change appList (fs.getD field empty) bs ∈ˢ appList
    ((D.holes φ ps (D.carrier φ ps)).getD q.t empty) (q.is bs) at value
  rw [hole,LfpDatum.holeVal_app indices,← applied] at value
  have former := TgtCls.former_eq G.ok (c := q.t) targetD (xs := xs) ⟨trivial,hp⟩ (is := q.is bs) indices
  have major : q.x bs ∈ˢ appList (mC.M (D.member q.t) (D.lps.map φ)) (ps ++ q.is bs) := by
    change q.x bs ∈ˢ appList (mC.M (D.member q.t) (D.lps.map φ)) (xs.take D.nP ++ q.is bs)
    rw [show xs.take D.nP = xs.take b.numParams from rfl]
    exact former ▸ value
  let t : Fin b.members.length := ⟨q.t,target⟩
  have targetFit := family.prefixTransfer source t n (rc source) (rc t) φ xs (by
    rw [show L.prefixVars.length = mutualRecursorPrefix D from
      family.prefixLength.trans (mutualBlock_prefix b n (family.normalized n) (family.shape n).resSort m₀.M isorts).symm]
    exact prefixFit)
  rw [show L.prefixVars.length = mutualRecursorPrefix D from
    family.prefixLength.trans (mutualBlock_prefix b n (family.normalized n) (family.shape n).resSort m₀.M isorts).symm]
    at targetFit
  have spine := family.majorSpineFit closed replayed n t (rc t) m₀ mC isorts initial old recorded
    (foundFormers t) φ (graded t) xs (q.is bs) (q.x bs) targetFit hp indices major
  change FitsS (evalTele mC.M φ ConLeche.σ₀ _ ConLeche.ρ₀ (types q.t)) _
  rw [show types q.t = types t from rfl,typeAt t]
  exact spine

end VLean.Core.Families
