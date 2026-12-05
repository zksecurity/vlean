import Proof.Families.RecursorFit
import Proof.Families.CarrierStage

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower

/-- At a Prop instance, a large recursor has either no minor or a single
minor whose fields are all proofs. The level test uses the same assignment
as the recorded former, including for a polymorphic family. -/
theorem RecursorOpening.Checked.propElimination {ann Γ b member roles} {o : FormerOpening ann Γ b member}
    {r : RecursorOpening o} (h : r.Checked roles) (n : Names) (φ : ConLeche.Name → Nat)
    (wide : b.motiveUniverse n φ ≠ 0) (prop : (preparedLevel b n o.w).eval φ = 0) :
    member.ctors.length ≤ 1 ∧ ∀ j : Fin member.ctors.length, r.erasure[j.val]? = some true := by
  let ns := declarationNames n b.recFormals
  let ψ := restrictLv (familyFormals b.numUniverses) φ
  have eq : (level ns o.blockLevel).eval ψ = 0 :=
    (o.sameLevel.eval ns ψ).symm.trans ((formalLevel_eval _ _ _).symm.trans prop)
  have nonpos : positive o.blockLevel = false := by
    cases hp : positive o.blockLevel with
    | false => rfl
    | true =>
      rw [readLevel] at eq
      have := positiveValue (fun i => ψ (ns.levelParam i)) o.blockLevel hp
      omega
  have large : b.large = true := by
    cases e : b.large <;> simp_all [Block.motiveUniverse]
  have flags := h.large.symm.trans large
  rw [nonpos,Bool.false_or] at flags
  cases hc : member.ctors with
  | nil => simp
  | cons c cs =>
    simp only [hc,List.isEmpty_cons,Bool.false_or,Bool.and_eq_true,beq_iff_eq] at flags
    obtain ⟨len,allProof⟩ := flags
    constructor
    · exact Nat.le_of_eq len
    · intro j
      have hj : j.val < r.erasure.length := by simpa [h.flags,hc] using j.isLt
      rw [List.getElem?_eq_getElem hj]
      exact congrArg some (List.all_eq_true.mp allProof r.erasure[j.val] (List.getElem_mem ..))

/-- A constructor whose erasure flag is set has proof-valued fields at every
fitting instance of its declared telescope. Shared parameters can be data. -/
theorem PlainConstructor.erasedFields {ann Γ ΓF ΓR b member roles c pre motive minor}
    {o : FormerOpening ann Γ b member} (family : PlainMember roles ann Γ b member)
    (row : PlainConstructor ann ΓF ΓR b member c o.params pre motive minor o.blockLevel true)
    (fc : Closed b.numUniverses member.former.type) (cc : Closed b.numUniverses c.type)
    (n : Names) {V : Type _} [ConLeche.SetTheory V] {E : ConLeche.Env} (m : EnvModel V E)
    (old : CoreSoundness.Agreements Γ.1 Γ.2 n E) (staged : CoreSoundness.Agreements ΓF.1 ΓF.2 n E)
    (φ : ConLeche.Name → Nat) (ps fs : List V) (len : ps.length = b.numParams)
    (fit : FitsS (teleS m.M φ (b.numParams+c.numFields) (c.toConstant.translate n
      (familyFormals b.numUniverses)).type) (ps ++ fs)) : ∀ x ∈ fs, x = pt := by
  let ns := declarationNames n b.recFormals
  let T := (c.toConstant.translate n (familyFormals b.numUniverses)).type
  obtain ⟨pars,small⟩ := row.fieldTelescopeAt family o.shift o.opened fc cc n m old staged φ
  obtain ⟨ct,fields,pds,ds,_,_,_,shift,op,_,nf,_⟩ := row.shape
  have raw := op.rawSpine ns emptyWorld.index
  rw [show term ns emptyWorld.index ct = T from translatedShift b n _ shift,
    List.length_append,o.count,nf] at raw
  have strip := Rules.stripPis_mono raw (Nat.le_add_right ..)
  obtain ⟨hp,hf⟩ := fitsS_evalTele_split b.numParams c.numFields ConLeche.ρ₀ (ps ++ fs) strip fit
  rw [← len,List.take_left] at hp
  rw [← len,List.take_left,List.drop_left] at hf
  have hp0 : FitsS (teleS m.M φ o.params.length T) ps := by rw [o.count,← len]; exact hp
  have smallF := small 0 (fun l _ erased => Nat.le_of_eq (zeroLevel ns φ l (erased rfl))) ps
    (pars.fitsS_iff.mp hp0)
  exact TgtCls.eq_pt_of_fitsS_teleIn_zero (by simpa only [o.count,← len] using smallF) hf

/-- The large-elimination condition for the graph recursor follows from the
constructor declarations at the recorded fixed point. -/
theorem RecursorOpening.Checked.license {ann Γ b member roles} {o : FormerOpening ann Γ b member}
    {r : RecursorOpening o} (h : r.Checked roles) (family : PlainMember roles ann Γ b member)
    (fc : Closed b.numUniverses member.former.type) (cc : ∀ c ∈ member.ctors, Closed b.numUniverses c.type)
    (n : Names) {V : Type _} [ConLeche.SetTheory V] {E : ConLeche.Env} (m : EnvModel V E)
    (M₀ : ConLeche.Name → List Nat → V) (old : CoreSoundness.Agreements Γ.1 Γ.2 n E)
    (staged : let G := withTypes Γ b roles b.formers; CoreSoundness.Agreements G.1 G.2 n E)
    (read : ∀ j : Fin member.ctors.length, CarrierRead M₀ m.M (o.blockShape n) j) (φ : ConLeche.Name → Nat) :
    let D := (BlockData.ofRun M₀ (o.blockShape n) [[]]).toLfp
    ∀ ps, FitsS (D.params φ) ps → b.motiveUniverse n φ ≠ 0 → D.w φ = 0 →
      D.nctors 0 ≤ 1 ∧ ∀ j i fs, D.HFits φ ps (D.carrier φ ps) i 0 j fs → ∀ x ∈ fs, x = pt := by
  intro D ps hp large prop
  obtain ⟨count,flags⟩ := h.propElimination n φ large prop
  have nc : D.nctors 0 = member.ctors.length := o.countCtors n
  refine ⟨nc ▸ count,?_⟩
  intro j i fs hf
  have hj : j < member.ctors.length := nc ▸ hf.1
  let c := member.ctors[j]
  have ct := o.ctorAt n j hj
  have nf : (blkCtor (o.blockShape n) 0 j).2 = c.numFields := congrArg Prod.snd ct
  have len : ps.length = b.numParams := hp.length_eq
  have lenF : fs.length = (blkCtor (o.blockShape n) 0 j).2 := hf.2.1.length_eq
  have lengths : (ps ++ fs).length = (o.blockShape n).nP + (blkCtor (o.blockShape n) 0 j).2 :=
    by simp [len,lenF]; rfl
  have fitted := (read ⟨j,hj⟩).fits φ (ps ++ fs) lengths
  have plen : ps.length = (o.blockShape n).nP := len
  simp only [List.take_left' plen,List.drop_left' plen] at fitted
  have raw := fitted.mpr ⟨hp,hf.2.1⟩
  rw [lengths,ct] at raw
  have row := h.rows j c _ true (List.getElem?_eq_getElem hj) (List.getElem?_eq_getElem (h.count ▸ hj)) (flags ⟨j,hj⟩)
  exact row.erasedFields family fc (cc _ (List.getElem_mem ..)) n m old staged φ ps fs len raw

end VLean.Core.Families
