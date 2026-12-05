import Proof.Families.DirectCompute
import Proof.Families.DirectShapeProof
import Proof.Families.RecursorSplit

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower

variable {V : Type _} [ConLeche.SetTheory V]

theorem DirectMember.semanticSplit {roles ann Γ b member} {o : FormerOpening ann Γ b member}
    (h : DirectMember roles ann Γ b member) (n : Names)
    (shape : ∃ l, member.former.type = .sort l ∧ o.blockShape n = directBlock b member n l)
    {E : ConLeche.Env} (m : EnvModel V E) (M₀ : ConLeche.Name → List Nat → V)
    (recorded : (BlockData.ofRun M₀ (o.blockShape n) [[]]).toLfp ∈ m.lfpBlocks)
    (read : ∀ j : Fin member.ctors.length, CarrierRead M₀ m.M (o.blockShape n) j)
    (φ : ConLeche.Name → Nat)
    (formed : WellDenoted m.M φ ConLeche.σ₀ ConLeche.ρ₀ (member.recursor.translate n b.recFormals).type) :
    (plainRecursorFamily m _ recorded (Nat.zero_lt_succ _) φ (member.recursor.translate n b.recFormals).type
      (b.motiveUniverse n φ)).Split := by
  let p := o.blockShape n
  let D := (BlockData.ofRun M₀ p [[]]).toLfp
  let cv := member.recursor.translate n b.recFormals
  let ns := declarationNames n b.recFormals
  have nc : D.nctors 0 = member.ctors.length := o.countCtors n
  have np : D.nP = 0 := h.noParams
  have num : b.recPrefix = member.ctors.length+1 := by
    simp [Block.recPrefix,h.single,h.noParams,Block.constructors,List.zipIdx,Nat.add_comm]
  have size : D.nP+1+D.nctors 0 = b.recPrefix := by omega
  obtain ⟨l,minors,sort,elimination,⟨len,ty,_⟩,rows⟩ := h.shape
  obtain ⟨l',decl,eq⟩ := shape
  have eqLevel : l' = l := Expr.sort.inj (decl.symm.trans sort)
  subst l'
  have levelAt : D.w φ = (level (declarationNames n (familyFormals b.numUniverses)) l).eval φ := by
    change p.resSort.eval φ = _
    change p = directBlock b member n l at eq
    rw [eq]; rfl
  obtain ⟨ds,raw⟩ := h.recursorSpine n
  have maj : cv.type.stripPis b.recPrefix = some (ds,.forallE
      (ConLeche.Expr.mkAppN (.const (n.constant member.former.index) ((familyFormals b.numUniverses).map .param))
        ((List.range D.nP).map (fun i => .bvar (b.recPrefix-1-i)))) (.app (.bvar b.recPrefix) (.bvar 0))) := by
    simpa [np,ConLeche.Expr.mkAppN] using raw
  apply plainRecursorSplit m D recorded (Nat.zero_lt_succ _) h.noIndices
  intro xs major full
  change FitsS (teleS m.M φ (D.nP+1+D.nctors 0+1) cv.type) (xs ++ [major]) at full
  rw [size] at full
  have xl : xs.length = b.recPrefix := by simpa using full.length_eq
  have strip : (cv.type.stripPis b.recPrefix).isSome = true := by rw [maj]; rfl
  have pre := (fitsS_evalTele_split b.recPrefix 1 ConLeche.ρ₀ _ strip full).1
  rw [List.take_left' xl] at pre
  obtain ⟨parameters,majorIn⟩ := gradedMajorPrefix m recorded (i := 0) (Nat.zero_lt_succ _)
    (show D.nP ≤ b.recPrefix by omega) maj φ ConLeche.σ₀ ConLeche.ρ₀ xs formed pre
  refine ⟨parameters,(majorIn major).mp full,?_,?_,?_⟩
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
      rw [np,List.take_zero,pin,show D.lps = familyFormals b.numUniverses from rfl] at inside
      have inDom : a ∈ˢ m.M (n.constant member.former.index)
          (((familyFormals b.numUniverses).map .param).map (ConLeche.Level.eval φ)) := by
        simpa [appList,List.map_map,Function.comp_def,ConLeche.Level.eval] using inside
      simpa [np] using app_mem_piV motIn inDom
  · intro j i fs _ hf
    let k : Fin member.ctors.length := ⟨j,nc ▸ hf.1⟩
    have valid : j < minors.length := by rw [len]; exact k.isLt
    let c := member.ctors[k]
    let a := minors[j]
    obtain ⟨field,form,eq,_⟩ := (rows j c a (List.getElem?_eq_getElem k.isLt) (List.getElem?_eq_getElem valid)).shape
    have bound : j < xs.length := by omega
    have pre' : FitsS (teleS m.M φ (minors.length+1) cv.type) xs := by rw [len,← num]; exact pre
    have minor := (directMinorRead ns m.M φ ConLeche.σ₀ ty xs ConLeche.ρ₀ formed pre'
      (List.getElem?_eq_getElem valid)).2
    change xs.getD (j+1) empty ∈ˢ eval m.M φ ConLeche.σ₀
      (pushList (xs.take (j+1)) ConLeche.ρ₀) (term ns id a) at minor
    rw [eq] at minor
    have ct := o.ctorAt n k k.isLt
    let ps := xs.take D.nP
    have plen : ps.length = p.nP := parameters.length_eq
    have flen : fs.length = (blkCtor p 0 j).2 := hf.2.1.length_eq
    have sz : (ps ++ fs).length = p.nP + (blkCtor p 0 j).2 := by simp [plen,flen]
    have atField := (read k).fits φ (ps ++ fs) sz
    change (FitsS (teleS m.M φ (ps ++ fs).length (blkCtor p 0 j).1.type) (ps ++ fs) ↔
      FitsS (D.params φ) ((ps ++ fs).take p.nP) ∧
      FitsS (D.fields φ 0 j ((ps ++ fs).take p.nP)
        (D.holes φ ((ps ++ fs).take p.nP) (D.carrier φ ((ps ++ fs).take p.nP)))) ((ps ++ fs).drop p.nP)) at atField
    simp only [List.take_left' plen,List.drop_left' plen] at atField
    have fitted := atField.mpr ⟨parameters,hf.2.1⟩
    rw [sz,ct] at fitted
    change FitsS (teleS m.M φ (p.nP+c.numFields)
      (c.toConstant.translate n (familyFormals b.numUniverses)).type) (ps ++ fs) at fitted
    have empty : ps = [] := List.length_eq_zero_iff.mp (plen.trans np)
    have requested : FitsS (teleS m.M φ c.numFields
        (c.toConstant.translate n (familyFormals b.numUniverses)).type) fs := by
      have z : p.nP + c.numFields = c.numFields := congrArg (· + c.numFields) np |>.trans (Nat.zero_add _)
      rw [← z]
      simpa only [empty,List.nil_append] using fitted
    have value := form.branch n m.M φ xs fs j bound requested minor
    have name : D.ctorName 0 j = n.constant c.index := congrArg (fun z => z.1.name) ct
    change appList (xs.getD (D.nP+1+j) (ConLeche.SetTheory.empty : V)) fs ∈ˢ
      app (xs.getD D.nP (ConLeche.SetTheory.empty : V)) (appList (m.M (D.ctorName 0 j) (D.lps.map φ)) (ps ++ fs))
    rw [name,np,empty,show D.lps = familyFormals b.numUniverses from rfl]
    simpa [Nat.add_comm] using value
  · intro wide prop
    have large : b.large = true := by cases flag : b.large <;> simp_all [Block.motiveUniverse]
    rcases elimination with ⟨pos,_,_⟩ | ⟨zero,count,_⟩
    · have := positiveEval (declarationNames n (familyFormals b.numUniverses)) φ pos
      omega
    · have one : member.ctors.length = 1 := beq_iff_eq.mp (count.symm.trans large)
      refine ⟨nc ▸ Nat.le_of_eq one,?_⟩
      intro j i fs hf x mem
      have valid : j < member.ctors.length := nc ▸ hf.1
      have bound : j < minors.length := by rw [len]; exact valid
      obtain ⟨f,constructor,_,_⟩ := (rows j _ _ (List.getElem?_eq_getElem valid) (List.getElem?_eq_getElem bound)).shape
      have nf : D.nF 0 j = member.ctors[j].numFields := congrArg Prod.snd (o.ctorAt n j valid)
      cases constructor with
      | nullary cnt _ =>
        have fslen := hf.2.1.length_eq
        rw [nf,cnt] at fslen
        obtain rfl := List.length_eq_zero_iff.mp fslen
        simp at mem
      | field _ _ _ _ _ _ _ _ pos _ =>
        have := positiveEval (declarationNames n (familyFormals b.numUniverses)) φ pos
        omega

end VLean.Core.Families
