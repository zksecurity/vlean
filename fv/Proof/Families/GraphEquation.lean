import Proof.Families.FiredConstructor
import Proof.Families.RuleComputation

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel
open ConLeche.SetTheory ConLeche.SetTheory.Tower

/-- The nonrecursive graph reduces to the minor at a fitting constructor.
The actual computation of the stored RHS is supplied by its admission path. -/
theorem graphFromComputation {ann Γ b member} {o : FormerOpening ann Γ b member}
    {j : Fin member.ctors.length} (single : b.members = [member]) (indexFree : member.numIndices = 0)
    (n : Names) {V : Type _} [ConLeche.SetTheory V] {E : ConLeche.Env} (m : EnvModel V E)
    (M₀ : ConLeche.Name → List Nat → V)
    (read : CarrierRead M₀ m.M (o.blockShape n) j) (syn : ConstructorSyntax (o.blockShape n) 0 j)
    (ψ : ConLeche.Name → Nat) (xs ys : List V) (x : V)
    (hx : xs.length = b.recPrefix) (hy : ys.length = b.numParams+member.ctors[j].numFields)
    (fired : x = appList (m.M (n.constant member.ctors[j].index) ((familyFormals b.numUniverses).map ψ)) ys)
    (compare : x = pt → ys.take b.numParams = xs.take b.numParams)
    (wt : WellDenoted m.M ψ ConLeche.σ₀ ConLeche.ρ₀ (member.recursor.translate n b.recFormals).type)
    (fitR : FitsS (teleS m.M ψ (b.recPrefix+1) (member.recursor.translate n b.recFormals).type) (xs ++ [x]))
    (fitC : FitsS (teleS m.M ψ ys.length (member.ctors[j].toConstant.translate n (familyFormals b.numUniverses)).type) ys)
    (recorded : (BlockData.ofRun M₀ (o.blockShape n) [[]]).toLfp ∈ m.lfpBlocks)
    (split : (plainRecursorFamily m _ recorded (Nat.zero_lt_succ _) ψ
      (member.recursor.translate n b.recFormals).type (b.motiveUniverse n ψ)).Split)
    {ds : List ConLeche.Expr} {endBody : ConLeche.Expr}
    (major : (member.recursor.translate n b.recFormals).type.stripPis b.recPrefix = some (ds,.forallE
      (ConLeche.Expr.mkAppN (.const (n.constant member.former.index) ((familyFormals b.numUniverses).map .param))
        ((List.range b.numParams).map (fun i => .bvar (b.recPrefix-1-i)))) endBody))
    (computes : ∀ fs, FitsS (teleS m.M ψ b.recPrefix (member.recursor.translate n b.recFormals).type) xs →
      FitsS (teleS m.M ψ (b.numParams+member.ctors[j].numFields)
        (member.ctors[j].toConstant.translate n (familyFormals b.numUniverses)).type) (xs.take b.numParams ++ fs) →
      let rhs := evalS m.M ψ (blockRule b n member.ctors[j]).rhs
      appList rhs (xs ++ fs) = appList (xs.getD (b.numParams+1+j) empty) fs ∧ SpineOk rhs (xs ++ fs)) :
    let G := plainRecursorFamily m _ recorded (Nat.zero_lt_succ _) ψ
      (member.recursor.translate n b.recFormals).type (b.motiveUniverse n ψ)
    let rhs := evalS m.M ψ (blockRule b n member.ctors[j]).rhs
    appList ((G.fam split).leaf 0) (xs ++ [x]) = appList rhs (xs ++ ys.drop b.numParams) ∧
      SpineOk rhs (xs ++ ys.drop b.numParams) := by
  intro G rhs
  let D := (BlockData.ofRun M₀ (o.blockShape n) [[]]).toLfp
  let ps := xs.take D.nP
  let fs := ys.drop D.nP
  let qs := ys.take D.nP
  let cv := member.recursor.translate n b.recFormals
  have nc : D.nctors 0 = member.ctors.length := o.countCtors n
  have num : D.nP+1+D.nctors 0 = b.recPrefix := by
    rw [nc]; simp [Block.recPrefix,Block.constructors,single,List.zipIdx]; rfl
  have ct := o.ctorAt n j j.isLt
  have nf : D.nF 0 j = member.ctors[j].numFields := congrArg Prod.snd ct
  have enough : D.nP ≤ b.recPrefix := by omega
  have hp : ps.length = D.nP := by simp [ps,List.length_take,hx,enough]
  have atCtor := read.fits ψ ys (by rw [ct]; exact hy)
  rw [ct] at atCtor
  obtain ⟨ctorPs,ctorFs⟩ := atCtor.mp fitC
  have raw : (cv.type.stripPis b.recPrefix).isSome = true := by rw [major]; rfl
  have pre := (fitsS_evalTele_split b.recPrefix 1 ConLeche.ρ₀ _ raw fitR).1
  rw [List.take_left' hx] at pre
  obtain ⟨pars,maj⟩ := gradedMajorPrefix m recorded (i := 0) (Nat.zero_lt_succ _) enough major ψ
    ConLeche.σ₀ ConLeche.ρ₀ xs wt pre
  have name : D.ctorName 0 j = n.constant member.ctors[j].index := congrArg (fun z => z.1.name) ct
  have ctorEq : x = appList (m.M (D.ctorName 0 j) (D.lps.map ψ)) (qs ++ fs) := by
    rw [name,show D.lps = familyFormals b.numUniverses from rfl,show qs ++ fs = ys from List.take_append_drop ..]; exact fired
  obtain ⟨tag,hole⟩ := firedConstructor (m.lfp_ok _ recorded).1 (Nat.zero_lt_succ _) indexFree
    (by rw [nc]; exact j.isLt) pars ctorPs ctorFs (fun params holes => by
      change (blkIdxArgs (o.blockShape n) 0 j).map _ = _
      rw [syn.indexFree]; rfl) (ctorEq ▸ (maj x).mp fitR) (fun point => compare (ctorEq.trans point))
  have recon := read.fits ψ (ps ++ fs) (by
    change (ps ++ fs).length = D.nP + D.nF 0 j
    rw [List.length_append,hp]; exact congrArg _ ctorFs.length_eq)
  have hpn : ps.length = (o.blockShape n).nP := hp
  rw [List.take_left' hpn,List.drop_left' hpn,ct] at recon
  have fitted := recon.mpr ⟨pars,hole.2.1⟩
  have len : (ps ++ fs).length = b.numParams+member.ctors[j].numFields :=
    by rw [List.length_append, hp, show fs.length = member.ctors[j].numFields from ctorFs.length_eq.trans nf]; rfl
  rw [len] at fitted
  have compute := computes fs pre fitted
  refine ⟨?_,compute.2⟩
  have full : FitsS (G.T 0) (xs ++ [] ++ [x]) := by
    simp only [List.append_nil]; change FitsS (teleS _ _ (D.nP+1+D.nctors 0+1) _) _
    rw [num]; exact fitR
  suffices he : appList ((G.fam split).leaf 0) (xs ++ [] ++ [x]) = appList rhs (xs ++ fs) by
    rw [List.append_nil] at he; exact he
  apply recLeaf_iota_rule (G.fam split) (by decide : 0 < 1) (j := j.val) (is := []) (fs := fs)
    (show xs.length = G.rP from hx.trans num.symm) full
  · exact GenFam.iota_dec split (by decide) (hx.trans num.symm) full hole.1 hole (ctorEq.trans tag)
  · change appList rhs (xs ++ fs) = _
    calc
      _ = appList (xs.getD (b.numParams + 1 + j.val) ConLeche.SetTheory.empty) fs := compute.1
      _ = _ := by
        change appList (G.mn xs 0 j) fs = _
        simpa only [show G.ihd xs 0 j fs = [] from rfl, List.map_nil,List.append_nil] using
          (GenFam.iota_step (G := G) (c := 0) (j := j.val) (fs := fs) split
            (hx.trans num.symm) (by intro q mem; contradiction)).symm

/-- At one universe assignment, the fixed-point recursor and the stored
lambda compute the same selected minor. Constructor parameters need
agree explicitly only at the collapsed proof value. -/
theorem Equation.graph {ann Γ b member roles} {o : FormerOpening ann Γ b member}
    {r : RecursorOpening o} {j} (eq : Equation r roles j) (h : r.Checked roles)
    (family : PlainMember roles ann Γ b member) (n : Names)
    (fc : Closed b.numUniverses member.former.type) (cc : ∀ c ∈ member.ctors, Closed b.numUniverses c.type)
    (rc : Closed (b.numUniverses+b.large.toNat) member.recursor.type)
    (rhsClosed : Closed (b.numUniverses+b.large.toNat) member.ctors[j].rhs)
    {V : Type _} [ConLeche.SetTheory V] {E : ConLeche.Env} (m : EnvModel V E)
    (M₀ : ConLeche.Name → List Nat → V)
    (old : CoreSoundness.Agreements Γ.1 Γ.2 n E)
    (formers : let G := withTypes Γ b roles b.formers; CoreSoundness.Agreements G.1 G.2 n E)
    (read : CarrierRead M₀ m.M (o.blockShape n) j) (syn : ConstructorSyntax (o.blockShape n) 0 j)
    (ψ : ConLeche.Name → Nat) (xs ys : List V) (x : V)
    (hx : xs.length = b.recPrefix) (hy : ys.length = b.numParams+member.ctors[j].numFields)
    (fired : x = appList (m.M (n.constant member.ctors[j].index) ((familyFormals b.numUniverses).map ψ)) ys)
    (compare : x = pt → ys.take b.numParams = xs.take b.numParams)
    (wt : WellDenoted m.M ψ ConLeche.σ₀ ConLeche.ρ₀ (member.recursor.translate n b.recFormals).type)
    (fitR : FitsS (teleS m.M ψ (b.recPrefix+1) (member.recursor.translate n b.recFormals).type) (xs ++ [x]))
    (fitC : FitsS (teleS m.M ψ ys.length (member.ctors[j].toConstant.translate n (familyFormals b.numUniverses)).type) ys)
    (recorded : (BlockData.ofRun M₀ (o.blockShape n) [[]]).toLfp ∈ m.lfpBlocks)
    (split : (plainRecursorFamily m _ recorded (Nat.zero_lt_succ _) ψ
      (member.recursor.translate n b.recFormals).type (b.motiveUniverse n ψ)).Split) :
    let G := plainRecursorFamily m _ recorded (Nat.zero_lt_succ _) ψ
      (member.recursor.translate n b.recFormals).type (b.motiveUniverse n ψ)
    let rhs := evalS m.M ψ (blockRule b n member.ctors[j]).rhs
    appList ((G.fam split).leaf 0) (xs ++ [x]) = appList rhs (xs ++ ys.drop b.numParams) ∧
      SpineOk rhs (xs ++ ys.drop b.numParams) := by
  obtain ⟨ds,endBody,major⟩ := h.majorType family.single n
  exact graphFromComputation family.single family.indexFree n m M₀ read syn ψ xs ys x hx hy fired compare wt
    fitR fitC recorded split major (fun fs pre fit =>
      eq.compute h family fc cc rc rhsClosed n m old formers ψ xs fs wt
        (h.prefixLength family.single ▸ pre) fit)

end VLean.Core.Families
