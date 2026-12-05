import Proof.Families.DirectFormation
import Proof.Families.ConstructorRows

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model

def directBlock (b : Block) (m : Member) (n : Names) (l : Level) : ConLeche.BlockShape :=
  let ty := (m.former.translate n (familyFormals b.numUniverses)).type
  singleBlock b m n ty (level (declarationNames n (familyFormals b.numUniverses)) l)

theorem directBlock.ctorAt {b : Block} {m : Member} (n : Names) (l : Level)
    (j : Nat) (hj : j < m.ctors.length) :
    blkCtor (directBlock b m n l) 0 j =
      (m.ctors[j].toConstant.translate n (familyFormals b.numUniverses),m.ctors[j].numFields) := by
  simp [directBlock,singleBlock,blkCtor,blkMem,List.getD_eq_getElem?_getD,List.getElem?_map,
    List.getElem?_eq_getElem hj]

private theorem rawLevels (n : Names) (k : Nat) :
    (universes k 0).map (level (declarationNames n (familyFormals k))) =
      (familyFormals k).map ConLeche.Level.param := by
  simp only [universes, familyFormals, List.map_map]
  apply List.map_congr_left
  intro i hi
  have lt := List.mem_range.mp hi
  simp [level, declarationNames, lt]

private theorem translatedNoVars (n : Names) (t : Expr) (bound : t.fvb = 0) :
    (term n id t).hasFvar = false := by
  induction t <;> simp_all [Expr.fvb,term,ConLeche.Expr.hasFvar]

theorem DirectField.constructorSyntax {ann Γ b m l j field}
    (hj : j < m.ctors.length) (h : DirectField ann Γ b m m.ctors[j] l field)
    (np : b.numParams = 0) (n : Names) (inj : Function.Injective n.constant)
    (closed : Closed b.numUniverses m.ctors[j].type) :
    Nonempty (ConstructorSyntax (directBlock b m n l) 0 j) := by
  let p := directBlock b m n l
  let k := n.constant m.former.index
  let ns := declarationNames n p.lps
  have atCtor := directBlock.ctorAt (b := b) n l j hj
  have pc : p.nP = 0 := np
  have ms : p.memberNames = [k] := rfl
  have noVar : (blkCtor p 0 j).1.type.hasFvar = false := by
    change (blkCtor (directBlock b m n l) 0 j).1.type.hasFvar = false
    rw [atCtor]
    exact translatedNoVars ns _ closed.1
  obtain ⟨ds,raw,independent⟩ :
      ∃ ds, (blkCtor p 0 j).1.type.stripPis (blkCtor p 0 j).2 =
        some (ds,.const k (p.lps.map .param)) ∧ ∀ a ∈ ds, a.nestOcc [k] 0 0 = false := by
    have read : term ns id (.const m.former.index (universes b.numUniverses 0)) =
        .const k (p.lps.map .param) := congrArg (ConLeche.Expr.const k) (rawLevels n b.numUniverses)
    change blkCtor p 0 j = _ at atCtor
    rw [atCtor]
    cases h with
    | nullary count shape =>
      refine ⟨[],?_,by simp⟩
      change ((m.ctors[j]).toConstant.translate n p.lps).type.stripPis m.ctors[j].numFields = _
      rw [count]
      simp only [Constant.translate,shape,ConLeche.Expr.stripPis]
      rw [read]
    | field domain shifted count shape cd noMention form bare pos shift =>
      refine ⟨[term ns id domain],?_,?_⟩
      · change ((m.ctors[j]).toConstant.translate n p.lps).type.stripPis m.ctors[j].numFields = _
        rw [count]
        simp only [Constant.translate,shape,term,ConLeche.Expr.stripPis,Option.map_some]
        exact congrArg (fun t => some ([term ns id domain],t)) read
      · intro a ha
        obtain rfl := List.mem_singleton.mp ha
        exact occurrenceAtRoot ns inj id noMention
  obtain ⟨canonical,crest,clear,indices⟩ := plainCrest ms pc 0 j raw independent
  have op : ConLeche.instPisWith (ConLeche.nestPhs p.nP) (blkCtor p 0 j).1.type =
    some (blkCtor p 0 j).1.type := by rw [pc]; rfl
  change Nonempty (ConstructorSyntax p 0 j)
  refine ⟨⟨ds,canonical,by simpa only [ms] using clear,indices,?_,
    rawBelow (wscoped_instPisWith_phs noVar op).fvarsBelow raw,⟨_,_,op,raw⟩,ds,?_⟩⟩
  · simpa only [pc,Nat.add_zero] using crest
  · simpa [pc,ConLeche.structPsAt,ConLeche.Expr.mkAppN,ms,List.getD] using raw

end VLean.Core.Families
