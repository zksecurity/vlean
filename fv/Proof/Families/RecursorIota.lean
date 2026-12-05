import Proof.Families.GraphEquation
import Proof.Families.RuleReferences

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel
open ConLeche.SetTheory ConLeche.SetTheory.Tower

private theorem earlierTelescope {V : Type _} [ConLeche.SetTheory V] {E : ConLeche.Env}
    {M M' : ConLeche.Name → List Nat → V} (agree : AgreeOn E M M')
    {φ ψ : ConLeche.Name → Nat} {ps : List ConLeche.Name} {us : List ConLeche.Level}
    (len : us.length = ps.length) (levels : ∀ q ∈ ps, ConLeche.Level.assign ps (lv φ us) q = ψ q)
    {t : ConLeche.Expr} (refs : t.constsResolve E = true) (defined : t.allLevelParamsDefined ps = true)
    (k : Nat) : teleS M' φ k (t.instantiateLevelParams ps us) = teleS M ψ k t := by
  rw [teleS_instLevels_assign len defined]
  unfold teleS
  rw [evalTele_congr_φ levels _ ConLeche.ρ₀ defined,← evalTele_congr_M agree _ ConLeche.ρ₀ refs]

/-- Instantiate the fired constructor and the recursor at the same
universe assignment before computing the stored equation. -/
theorem iotaFromComputation {ann Γ b member} {o : FormerOpening ann Γ b member}
    {j : Fin member.ctors.length} (single : b.members = [member]) (indexFree : member.numIndices = 0)
    (n : Names) (rc : Closed (b.numUniverses+b.large.toNat) member.recursor.type)
    (rhsClosed : Closed (b.numUniverses+b.large.toNat) member.ctors[j].rhs)
    {V : Type _} [ConLeche.SetTheory V] {E F : ConLeche.Env} (m : EnvModel V E)
    (M₀ : ConLeche.Name → List Nat → V)
    (read : CarrierRead M₀ m.M (o.blockShape n) j) (syn : ConstructorSyntax (o.blockShape n) 0 j)
    (recorded : (BlockData.ofRun M₀ (o.blockShape n) [[]]).toLfp ∈ m.lfpBlocks)
    (split : ∀ ψ, (plainRecursorFamily m _ recorded (Nat.zero_lt_succ _) ψ
      (member.recursor.translate n b.recFormals).type (b.motiveUniverse n ψ)).Split)
    (extended : EnvExtS E F) {M : ConLeche.Name → List Nat → V} (agree : AgreeOn E m.M M)
    (leaf : ∀ vals : List Nat, let ψ := ConLeche.Level.assign b.recFormals vals
      M (n.constant member.recursor.index) vals =
        ((plainRecursorFamily m _ recorded (Nat.zero_lt_succ _) ψ
          (member.recursor.translate n b.recFormals).type (b.motiveUniverse n ψ)).fam (split ψ)).leaf 0)
    (stored : E.find? (n.constant member.ctors[j].index) = some (.ctorInfo
      (member.ctors[j].translate n (familyFormals b.numUniverses)) b.numParams member.ctors[j].numFields
      (n.constant member.former.index)))
    (resolved : (member.recursor.translate n b.recFormals).type.constsResolve E = true)
    (rhsRef : (blockRule b n member.ctors[j]).rhs.constsResolve E = true)
    (graded : ∀ ψ, WellDenoted m.M ψ ConLeche.σ₀ ConLeche.ρ₀ (member.recursor.translate n b.recFormals).type)
    (gradedCtor : ∀ ψ, WellDenoted m.M ψ ConLeche.σ₀ ConLeche.ρ₀
      (member.ctors[j].toConstant.translate n (familyFormals b.numUniverses)).type)
    {ds : List ConLeche.Expr} {endBody : ConLeche.Expr}
    (major : (member.recursor.translate n b.recFormals).type.stripPis b.recPrefix = some (ds,.forallE
      (ConLeche.Expr.mkAppN (.const (n.constant member.former.index) ((familyFormals b.numUniverses).map .param))
        ((List.range b.numParams).map (fun i => .bvar (b.recPrefix-1-i)))) endBody))
    (computes : ∀ ψ xs fs, FitsS (teleS m.M ψ b.recPrefix (member.recursor.translate n b.recFormals).type) xs →
      FitsS (teleS m.M ψ (b.numParams+member.ctors[j].numFields)
        (member.ctors[j].toConstant.translate n (familyFormals b.numUniverses)).type) (xs.take b.numParams ++ fs) →
      let rhs := evalS m.M ψ (blockRule b n member.ctors[j]).rhs
      appList rhs (xs ++ fs) = appList (xs.getD (b.numParams+1+j) empty) fs ∧ SpineOk rhs (xs ++ fs))
    (φ : ConLeche.Name → Nat) : GenIotaLaw F M φ (n.constant member.recursor.index)
      (member.recursor.translate n b.recFormals) b.recPrefix b.recPrefix (blockRule b n member.ctors[j]) := by
  let D := (BlockData.ofRun M₀ (o.blockShape n) [[]]).toLfp
  let cv := member.recursor.translate n b.recFormals
  let ctor := member.ctors[j].toConstant.translate n (familyFormals b.numUniverses)
  let rl := blockRule b n member.ctors[j]
  have present : 0 < D.k := Nat.zero_lt_succ _
  have ct := o.ctorAt n j j.isLt
  have name : D.ctorName 0 j = rl.ctor := congrArg (fun z => z.1.name) ct
  have count : D.nctors 0 = member.ctors.length := o.countCtors n
  have ordinal : j.val < D.nctors 0 := by rw [count]; exact j.isLt
  have rp : b.recPrefix = D.nP+1+D.nctors 0 := by
    rw [count]; simp [Block.recPrefix,Block.constructors,single,List.zipIdx]; rfl
  have plenty : D.nP ≤ b.recPrefix := by omega
  have uq (q : ConLeche.Name) (hq : q ∈ D.lps) : q ∈ cv.levelParams := by
    change q ∈ familyFormals b.numUniverses at hq
    change q ∈ b.recFormals; unfold Block.recFormals; split <;> simp [hq]
  have lev := plainRuleLevels m D recorded present cv (b.motiveUniverse n) extended φ
    ordinal name.symm (by rfl : rl.fire = .plain) (familyFormalsDistinct _) uq
  have levels := (genLv_of (recRuleLevelsS_plain (rl := rl) rfl) lev).1
  have arity : b.recFormals.length = b.numUniverses+b.large.toNat := by
    cases flag : b.large <;> simp [Block.recFormals,flag,familyFormals]
  have slot := m.wf.consts _ (ConLeche.Env.find?_mem stored)
  have ext := extended.find _ _ stored
  change F.find? rl.ctor = some (.ctorInfo ctor _ _ _) at ext
  intro us hus _ cj np nf parent hit usj xs ys hx hy husj sub _ _ _ fr fy pa
  change F.find? rl.ctor = _ at hit
  rw [ext] at hit
  cases hit
  let ψ := ConLeche.Level.assign cv.levelParams (lv φ us)
  let x := ctorApp M φ rl usj ys
  have inst : lv φ usj = D.lps.map ψ := levels us hus ctor _ _ _ ext usj husj (by change _ = ConLeche.Level.substFn φ ctor.levelParams (cmpLevels rl b.numParams cv ctor (D.nP+1+D.nctors 0) us); rw [← rp]; exact sub)
  have fired : x = appList (m.M rl.ctor (D.lps.map ψ)) ys := by
    unfold x ctorApp
    rw [inst,agree rl.ctor (by change (E.find? (n.constant member.ctors[j].index)).isSome = true; rw [stored]; rfl)]
  have formed : FitsS (teleS m.M ψ (b.recPrefix+1) cv.type) (xs ++ [x]) := by
    change FitsS (teleS M φ _ (cv.type.instantiateLevelParams cv.levelParams us)) _ at fr
    rw [earlierTelescope agree hus (ψ := ψ) (fun _ _ => rfl) resolved
      (templateLevels n _ _ (arity ▸ rc.2.2))] at fr
    exact fr
  have fitted : FitsS (teleS m.M ψ ys.length ctor.type) ys := by
    change FitsS (teleS M φ ys.length (ctor.type.instantiateLevelParams ctor.levelParams usj)) ys at fy
    rw [earlierTelescope agree husj (ψ := ψ) (t := ctor.type) (φ := φ) (fun q hq => by rw [inst]; exact assign_map_of_mem ψ hq)
      slot.2.2.1 slot.2.1] at fy
    exact fy
  have raw : (cv.type.stripPis b.recPrefix).isSome = true := by rw [major]; rfl
  have pre := (fitsS_evalTele_split b.recPrefix 1 ConLeche.ρ₀ _ raw formed).1
  rw [List.take_left' hx] at pre
  have pars := (gradedMajorPrefix m recorded (i := 0) present plenty major ψ
    ConLeche.σ₀ ConLeche.ρ₀ xs (graded ψ) pre).1
  obtain ⟨v,iT,vhit,_,_,fwd,_⟩ := (m.lfp_ok D recorded).2.2.2.1.2 0 present j ordinal
  rw [name,show rl.ctor = n.constant member.ctors[j].index from rfl,stored] at vhit
  injection vhit with same
  have sameCv := congrArg ConLeche.ConstantInfo.toConstantVal same
  change ctor = v at sameCv
  subst v
  obtain ⟨ds,strip⟩ := syn.storedResult
  rw [ct] at strip
  have allBinders : (ctor.type.stripPis (b.numParams + member.ctors[j].numFields)).isSome = true := by
    change (ctor.type.stripPis (b.numParams + member.ctors[j].numFields)) = _ at strip
    rw [strip]; rfl
  have part : (ctor.type.stripPis b.numParams).isSome = true :=
    Rules.stripPis_mono allBinders (Nat.le_add_right ..)
  have gx := fwd ψ _ pars part
  change ys.length = b.numParams + member.ctors[j].numFields at hy
  have gy : FitsS (teleS m.M ψ b.numParams ctor.type) (ys.take b.numParams) := (fitsS_evalTele_split b.numParams member.ctors[j].numFields ConLeche.ρ₀ ys part (by rw [← hy]; exact fitted)).1
  have compare (point : x = pt) := comparedParameterLists (by rfl : rl.fire = .plain) pa point plenty
    (teleTy_of_WD _ part (gradedCtor ψ)) gy gx
  have law := graphFromComputation single indexFree n m M₀ read syn ψ xs ys x hx hy fired compare
    (graded ψ) formed fitted recorded (split ψ) major (computes ψ xs)
  have rhsVal : evalS M φ (rl.rhs.instantiateLevelParams cv.levelParams us) = evalS m.M ψ rl.rhs := by
    unfold evalS
    have defined : rl.rhs.allLevelParamsDefined cv.levelParams = true :=
      templateLevels n b.recFormals member.ctors[j].rhs (arity ▸ rhsClosed.2.2)
    rw [eval_instLevels_assign hus defined ConLeche.ρ₀]
    exact (eval_congr_M agree ConLeche.ρ₀ rhsRef).symm
  change appList (M _ (lv φ us)) (xs ++ [x]) = appList (evalS M φ (rl.rhs.instantiateLevelParams cv.levelParams us)) _ ∧ _
  rw [leaf,rhsVal,← hx,List.take_length]
  exact law

/-- At the universe instances of a fired equation, the recorded constructor and
the recursor read their parameter arguments in one typed telescope. -/
theorem Equation.iota {ann Γ b member roles} {o : FormerOpening ann Γ b member}
    {r : RecursorOpening o} {j} (eq : Equation r roles j) (h : r.Checked roles)
    (family : PlainMember roles ann Γ b member) (n : Names)
    (fc : Closed b.numUniverses member.former.type) (cc : ∀ c ∈ member.ctors, Closed b.numUniverses c.type)
    (rc : Closed (b.numUniverses+b.large.toNat) member.recursor.type)
    (rhsClosed : Closed (b.numUniverses+b.large.toNat) member.ctors[j].rhs)
    {V : Type _} [ConLeche.SetTheory V] {E F : ConLeche.Env} (m : EnvModel V E)
    (M₀ : ConLeche.Name → List Nat → V)
    (old : CoreSoundness.Agreements Γ.1 Γ.2 n E)
    (formers : let G := withTypes Γ b roles b.formers; CoreSoundness.Agreements G.1 G.2 n E)
    (read : CarrierRead M₀ m.M (o.blockShape n) j) (syn : ConstructorSyntax (o.blockShape n) 0 j)
    (recorded : (BlockData.ofRun M₀ (o.blockShape n) [[]]).toLfp ∈ m.lfpBlocks)
    (split : ∀ ψ, (plainRecursorFamily m _ recorded (Nat.zero_lt_succ _) ψ
      (member.recursor.translate n b.recFormals).type (b.motiveUniverse n ψ)).Split)
    (extended : EnvExtS E F) {M : ConLeche.Name → List Nat → V} (agree : AgreeOn E m.M M)
    (leaf : ∀ vals : List Nat, let ψ := ConLeche.Level.assign b.recFormals vals
      M (n.constant member.recursor.index) vals =
        ((plainRecursorFamily m _ recorded (Nat.zero_lt_succ _) ψ
          (member.recursor.translate n b.recFormals).type (b.motiveUniverse n ψ)).fam (split ψ)).leaf 0)
    (stored : E.find? (n.constant member.ctors[j].index) = some (.ctorInfo
      (member.ctors[j].translate n (familyFormals b.numUniverses)) b.numParams member.ctors[j].numFields
      (n.constant member.former.index)))
    (resolved : (member.recursor.translate n b.recFormals).type.constsResolve E = true)
    (graded : ∀ ψ, WellDenoted m.M ψ ConLeche.σ₀ ConLeche.ρ₀ (member.recursor.translate n b.recFormals).type)
    (φ : ConLeche.Name → Nat) : GenIotaLaw F M φ (n.constant member.recursor.index)
      (member.recursor.translate n b.recFormals) b.recPrefix b.recPrefix (blockRule b n member.ctors[j]) := by
  obtain ⟨ds,endBody,major⟩ := h.majorType family.single n
  obtain ⟨_,checked⟩ := eq.formed
  have gradedCtor ψ := (checked.closedDenotation m
    (agreementsAtFormals (Γ := withTypes Γ b roles b.formers) formers (familyFormals b.numUniverses))
    (cc _ (List.getElem_mem ..)) ψ).1
  exact iotaFromComputation family.single family.indexFree n rc rhsClosed m M₀ read syn recorded split
    extended agree leaf stored resolved (eq.syntax h family.single n resolved).1 graded gradedCtor major
    (fun ψ xs fs pre fit =>
      eq.compute h family fc cc rc rhsClosed n m old formers ψ xs fs (graded ψ)
        (h.prefixLength family.single ▸ pre) fit) φ

end VLean.Core.Families
