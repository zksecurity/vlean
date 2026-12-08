import Proof.Families.DirectCompute
import Proof.Families.DirectShapeProof
import Proof.Families.DirectRecursiveSplit
import Proof.Families.DirectRecursiveMinor

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower

variable {V : Type _} [ConLeche.SetTheory V]

theorem DirectRecursiveMember.semanticSplit {roles ann Γ b member} {o : FormerOpening ann Γ b member}
    (h : DirectRecursiveMember roles ann Γ b member) (n : Names)
    (l : Level) (eq : o.blockShape n = directBlock b member n l)
    (minors : List Expr) (flags : List Bool)
    (elimination : (Pos l ∧ b.large = true) ∨ (Zero l ∧ b.large = (member.ctors.length == 1)))
    (shape : DirectRecursorShape (withTypes Γ b roles b.entries) b member minors)
    (certs : ∀ j : Fin member.ctors.length, ∃ minor, minors[j.val]? = some minor ∧
      DirectRecursiveConstructor ann Γ (withTypes Γ b roles b.entries)
        b member l j member.ctors[j] minor (flags.getD j false))
    {E EF : ConLeche.Env} (m : EnvModel V E) (M₀ MF : ConLeche.Name → List Nat → V)
    (recorded : (BlockData.ofRun M₀ (o.blockShape n) [[]]).toLfp ∈ m.lfpBlocks)
    (rows : ∀ j : Fin member.ctors.length,
      DirectRecursiveRow (o.blockShape n) j EF M₀ MF (flags.getD j false))
    (read : ∀ j : Fin member.ctors.length, ∀ ψ ys,
      ys.length = (o.blockShape n).nP + (blkCtor (o.blockShape n) 0 j).2 →
      let D := (BlockData.ofRun M₀ (o.blockShape n) [[]]).toLfp
      (FitsS (teleS m.M ψ ys.length (blkCtor (o.blockShape n) 0 j).1.type) ys ↔
        FitsS (D.params ψ) (ys.take D.nP) ∧ FitsS
          (D.fields ψ 0 j (ys.take D.nP) (D.holes ψ (ys.take D.nP) (D.carrier ψ (ys.take D.nP))))
          (ys.drop D.nP)))
    (φ : ConLeche.Name → Nat)
    (formed : WellDenoted m.M φ ConLeche.σ₀ ConLeche.ρ₀ (member.recursor.translate n b.recFormals).type) :
    (directRecursorFamily m _ recorded (Nat.zero_lt_succ _) φ (member.recursor.translate n b.recFormals).type
      (b.motiveUniverse n φ) (fun j => flags.getD j false)).Split := by
  let p := o.blockShape n
  let D := (BlockData.ofRun M₀ p [[]]).toLfp
  let cv := member.recursor.translate n b.recFormals
  let ns := declarationNames n b.recFormals
  have nc : D.nctors 0 = member.ctors.length := o.countCtors n
  have np : D.nP = 0 := h.noParams
  have num : b.recPrefix = member.ctors.length+1 := by
    simp [Block.recPrefix,h.single,h.noParams,Block.constructors,List.zipIdx,Nat.add_comm]
  have size : D.nP+1+D.nctors 0 = b.recPrefix := by omega
  have len := shape.minorCount
  have ty := shape.typeShape
  have levelAt : D.w φ = (level (declarationNames n (familyFormals b.numUniverses)) l).eval φ := by
    change p.resSort.eval φ = _
    change p = directBlock b member n l at eq
    rw [eq]; rfl
  obtain ⟨ds,raw⟩ := shape.spine h.single h.noParams n
  have maj : cv.type.stripPis b.recPrefix = some (ds,.forallE
      (ConLeche.Expr.mkAppN (.const (n.constant member.former.index) ((familyFormals b.numUniverses).map .param))
        ((List.range D.nP).map (fun i => .bvar (b.recPrefix-1-i)))) (.app (.bvar b.recPrefix) (.bvar 0))) := by
    simpa [np,ConLeche.Expr.mkAppN] using raw
  have self (Y : Nat → V) (j : Nat) (t : V) (fs : List V) (yes : flags.getD j false = true)
      (hf : D.HFits φ [] Y t 0 j fs) :
      fs.getD 0 empty ∈ˢ app (Y 0) (unitAt (D.u 0 φ)) := by
    let k : Fin member.ctors.length := ⟨j,nc ▸ hf.1⟩
    have readRow := (rows k).fit φ Y fs
    have tag := ((rows k).viewTag φ).mpr yes
    rw [tag,DirectFitView.fits] at readRow
    obtain ⟨a,rfl,ha⟩ := readRow.mp hf.2.1
    exact ha
  apply directRecursiveSplit m D recorded (Nat.zero_lt_succ _) np h.noIndices _ _ _ _ self
  intro xs major full
  change FitsS (teleS m.M φ (D.nP+1+D.nctors 0+1) cv.type) (xs ++ [major]) at full
  rw [size] at full
  have xl : xs.length = b.recPrefix := by simpa using full.length_eq
  have strip : (cv.type.stripPis b.recPrefix).isSome = true := by rw [maj]; rfl
  have pre := (fitsS_evalTele_split b.recPrefix 1 ConLeche.ρ₀ _ strip full).1
  rw [List.take_left' xl] at pre
  obtain ⟨parameters,majorIn⟩ := gradedMajorPrefix m recorded (i := 0) (Nat.zero_lt_succ _)
    (show D.nP ≤ b.recPrefix by omega) maj φ ConLeche.σ₀ ConLeche.ρ₀ xs formed pre
  have noTake (xs : List V) : xs.take D.nP = [] := by simp [np]
  have majorFit := (majorIn major).mp full
  rw [noTake] at majorFit
  refine ⟨majorFit,?_,?_,?_⟩
  · intro a inside
    have head : FitsS (teleS m.M φ (minors.length+1) cv.type) xs := by rw [len,← num]; exact pre
    change FitsS (teleS m.M φ _ (term ns id member.recursor.type)) xs at head
    rw [ty] at head
    cases xs with
    | nil => simp at xl; omega
    | cons mot tail =>
      have motIn := (FitsS_cons.mp head).1
      have majorTranslation : term ns id (directMajor b member) =
          .const (n.constant member.former.index) ((familyFormals b.numUniverses).map .param) := by
        exact congrArg (ConLeche.Expr.const _) (selectedFormals b n)
      change mot ∈ˢ evalS m.M φ (.forallE (term ns id (directMajor b member))
        (term ns id (.sort (if b.large then .param 0 else .zero)))) at motIn
      rw [majorTranslation] at motIn
      have motiveValue : ∀ ρ : Nat → V, eval m.M φ ConLeche.σ₀ ρ
          (term ns id (.sort (if b.large then .param 0 else .zero))) = univ (b.motiveUniverse n φ) := by
        intro ρ
        cases flag : b.large <;> simp [flag,term,level,Block.motiveUniverse,ns,ConLeche.Level.eval]
      unfold evalS at motIn
      rw [eval_forallE] at motIn
      simp only [motiveValue,eval_const] at motIn
      have pin : D.member 0 = n.constant member.former.index := rfl
      rw [pin,show D.lps = familyFormals b.numUniverses from rfl] at inside
      have inDom : a ∈ˢ m.M (n.constant member.former.index)
          (((familyFormals b.numUniverses).map .param).map (ConLeche.Level.eval φ)) := by
        simpa [appList,List.map_map,Function.comp_def,ConLeche.Level.eval] using inside
      simpa [np] using app_mem_piV motIn inDom
  · intro j i fs _ hf hs nh ih
    let k : Fin member.ctors.length := ⟨j,nc ▸ hf.1⟩
    obtain ⟨minor,atMinor,cert⟩ := certs k
    have bound : j < xs.length := by
      have hn : j < member.ctors.length := k.isLt
      omega
    have pre' : FitsS (teleS m.M φ (minors.length+1) cv.type) xs := by rw [len,← num]; exact pre
    have minorIn := (directMinorRead ns m.M φ ConLeche.σ₀ ty xs ConLeche.ρ₀ formed pre' atMinor).2
    have ct := o.ctorAt n k k.isLt
    have flen : fs.length = (blkCtor p 0 j).2 := hf.2.1.length_eq
    have sz : fs.length = p.nP + (blkCtor p 0 j).2 := by rw [show p.nP = 0 from h.noParams,Nat.zero_add,flen]
    have atField := (read k) φ fs sz
    change (FitsS (teleS m.M φ fs.length (blkCtor p 0 j).1.type) fs ↔
      FitsS (D.params φ) (fs.take D.nP) ∧
      FitsS (D.fields φ 0 j (fs.take D.nP) (D.holes φ (fs.take D.nP) (D.carrier φ (fs.take D.nP)))) (fs.drop D.nP)) at atField
    rw [noTake,show fs.drop D.nP = fs from by simp [np]] at atField
    have raw := atField.mpr ⟨noTake xs ▸ parameters,hf.2.1⟩
    rw [flen,ct] at raw
    have name : D.ctorName 0 j = n.constant member.ctors[k].index := congrArg (fun z => z.1.name) ct
    rw [name,show D.lps = familyFormals b.numUniverses from rfl]
    change DirectRecursiveConstructor ann Γ _ b member l j member.ctors[k] minor (flags.getD j false) at cert
    change hs.length = (directCallData (fun j => flags.getD j false) j fs).length at nh
    change (flags.getD j false = true → _) at ih
    generalize eqFlag : flags.getD j false = bit at cert
    cases cert with
    | ordinary step =>
      obtain ⟨field,form,eq,_⟩ := step.shape
      rw [eq] at minorIn
      have nh' : hs.length = (if flags.getD j false = true then [directIH fs] else []).length := nh
      rw [eqFlag] at nh'
      have emptyHs : hs = [] := List.length_eq_zero_iff.mp nh'
      obtain rfl := emptyHs
      simpa only [List.append_nil,Nat.add_comm] using form.branch n m.M φ xs fs j bound raw minorIn
    | recursive one rawTy eq rhs equation =>
      rw [eq] at minorIn
      have nh' : hs.length = (if flags.getD j false = true then [directIH fs] else []).length := nh
      rw [eqFlag] at nh'
      exact directRecursiveBranch b member _ n m.M φ xs fs hs j bound one rawTy raw nh' (ih eqFlag) minorIn
  · intro wide prop
    have large : b.large = true := by cases flag : b.large <;> simp_all [Block.motiveUniverse]
    rcases elimination with ⟨pos,_⟩ | ⟨zero,count⟩
    · have := positiveEval (declarationNames n (familyFormals b.numUniverses)) φ pos
      omega
    · have one : member.ctors.length = 1 := beq_iff_eq.mp (count.symm.trans large)
      refine ⟨nc ▸ Nat.le_of_eq one,?_⟩
      intro j i fs hf x mem
      let k : Fin member.ctors.length := ⟨j,nc ▸ hf.1⟩
      obtain ⟨minor,_,cert⟩ := certs k
      have nf : D.nF 0 j = member.ctors[k].numFields := congrArg Prod.snd (o.ctorAt n j k.isLt)
      have flen := hf.2.1.length_eq
      rw [nf] at flen
      have tag : flags.getD k.val false = flags.getD j false := rfl
      generalize eqFlag : flags.getD k.val false = bit at cert
      cases cert with
      | ordinary step =>
        obtain ⟨field,ctor,_,_⟩ := step.shape
        cases ctor with
        | nullary cnt _ =>
          rw [cnt] at flen
          obtain rfl := List.length_eq_zero_iff.mp flen
          simp at mem
        | field _ _ _ _ _ _ _ _ pos _ => exact (zeroNotPositive zero pos).elim
      | recursive cnt _ _ _ _ =>
        have yes : flags.getD j false = true := tag.symm.trans eqFlag
        rw [cnt] at flen
        obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp flen
        have same := List.mem_singleton.mp mem
        subst x
        have field := self (D.carrier φ []) j i [a] yes hf
        have root := (directEmptyIndex D φ [] (D.carrier φ []) h.noIndices).1
        have small := famSpace_app_univ (lfpTuple_mem (D.w φ) D.N (D.idx φ []) (D.Φ φ []) 0
          (Nat.lt_of_lt_of_le (Nat.zero_lt_succ _) (m.lfp_ok D recorded).1.kN)) root
        change app (D.carrier φ [] 0) (unitAt (D.u 0 φ)) ∈ˢ (univ (D.w φ) : V) at small
        rw [prop] at small
        exact eq_pt_of_mem_univZero (by simpa only [univ_zero] using small) field

end VLean.Core.Families
