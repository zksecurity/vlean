import Proof.Families.DirectRecursiveCompute
import Proof.Families.DirectRecursiveIota
import Proof.Families.RecursorRecord

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel
open ConLeche.SetTheory ConLeche.SetTheory.Tower

theorem DirectRecursiveMember.installRecursor {ann Γ b member roles} {o : FormerOpening ann Γ b member}
    (family : DirectRecursiveMember roles ann Γ b member)
    (n : Names) (l : Level) (eq : o.blockShape n = directBlock b member n l)
    (minors : List Expr) (flags : List Bool)
    (elimination : (Pos l ∧ b.large = true) ∨ (Zero l ∧ b.large = (member.ctors.length == 1)))
    (shape : DirectRecursorShape (withTypes Γ b roles b.entries) b member minors)
    (certs : ∀ j : Fin member.ctors.length, ∃ minor, minors[j.val]? = some minor ∧
      DirectRecursiveConstructor ann Γ (withTypes Γ b roles b.entries)
        b member l j member.ctors[j] minor (flags.getD j false))
    (rc : Closed (b.numUniverses+b.large.toNat) member.recursor.type)
    (rr : ∀ c ∈ member.ctors, Closed (b.numUniverses+b.large.toNat) c.rhs)
    {V : Type _} [ConLeche.SetTheory V] {E EF : ConLeche.Env} (m : EnvModel V E)
    (M₀ MF : ConLeche.Name → List Nat → V)
    (ctors : let G := withTypes Γ b roles (b.formers ++ b.constructors); Agreements G.1 G.2 n E)
    (formed : let G := withTypes Γ b roles (b.formers ++ b.constructors)
      ∃ u, Core.Check G.1 G.2 member.recursor.type (.sort u))
    (recorded : (BlockData.ofRun M₀ (o.blockShape n) [[]]).toLfp ∈ m.lfpBlocks)
    (cover : LfpCover m [])
    (rows : ∀ j : Fin member.ctors.length,
      DirectRecursiveRow (o.blockShape n) j EF M₀ MF (flags.getD j false))
    (read : ∀ j : Fin member.ctors.length, ∀ ψ ys,
      ys.length = (o.blockShape n).nP + (blkCtor (o.blockShape n) 0 j).2 →
      let D := (BlockData.ofRun M₀ (o.blockShape n) [[]]).toLfp
      (FitsS (teleS m.M ψ ys.length (blkCtor (o.blockShape n) 0 j).1.type) ys ↔
        FitsS (D.params ψ) (ys.take D.nP) ∧ FitsS
          (D.fields ψ 0 j (ys.take D.nP) (D.holes ψ (ys.take D.nP) (D.carrier ψ (ys.take D.nP))))
          (ys.drop D.nP)))
    (formerStored : (E.find? (n.constant member.former.index)).isSome = true)
    (stored : ∀ j : Fin member.ctors.length, E.find? (n.constant member.ctors[j].index) = some (.ctorInfo
      (member.ctors[j].translate n (familyFormals b.numUniverses)) b.numParams member.ctors[j].numFields
      (n.constant member.former.index)))
    (vacant : E.find? (n.constant member.recursor.index) = none)
    (ordinary : let name := n.constant member.recursor.index
      ConLeche.reservedBasisNames.contains name = false ∧ ConLeche.litGuardNames.contains name = false ∧
        ConLeche.natOpName name = false) :
    ∃ out : EnvModel V (E.consC (recursorInfo b member n)),
      AgreeOn E m.M out.M ∧ out.lfpBlocks = m.lfpBlocks ∧ LfpCover out [] := by
  let D := (BlockData.ofRun M₀ (o.blockShape n) [[]]).toLfp
  let cv := member.recursor.translate n b.recFormals
  let ci := recursorInfo b member n
  let F := E.consC ci
  let ΓC := withTypes Γ b roles (b.formers ++ b.constructors)
  let recursive := fun j => flags.getD j false
  have present : 0 < D.k := Nat.zero_lt_succ _
  have ag := agreementsAtFormals (Γ := ΓC) ctors b.recFormals
  obtain ⟨u,ck⟩ := formed
  have check : HasSort ΓC member.recursor.type u := ⟨_,ck,Or.inl rfl⟩
  have graded := check.closedDenotation m ag rc
  have split (ψ) := family.semanticSplit n l eq minors flags elimination shape certs m M₀ MF recorded rows read ψ (graded ψ).1
  let G := fun ψ => directRecursorFamily m D recorded present ψ cv.type (b.motiveUniverse n ψ) recursive
  let L := fun vs => let ψ := ConLeche.Level.assign cv.levelParams vs; ((G ψ).fam (split ψ)).leaf 0
  let M := MWith m.M ci.name L
  have fresh : E.find? ci.name = none := vacant
  have agree : AgreeOn E m.M M := agreeOn_MWith L fresh
  have leaf (vs : List Nat) : M cv.name vs = L vs := congrFun (MWith_self ..) vs
  have refs : cv.type.constsResolve E = true := closedCheckResolves m ag.environment ck rc.1
  have selfRef : (F.find? cv.name).isSome = true := by
    change ((E.consC ci).find? ci.name).isSome = true
    rw [ConLeche.Env.find?_cons_self]; rfl
  have wf := recordRecursorWFWith n rc rr m.wf ordinary.2.1 refs
    (family.ruleSyntax n F (ConLeche.Expr.constsResolve_mono refs) selfRef)
  have ext : EnvExtS E F := .consC m.wf fresh
  have count : D.nctors 0 = member.ctors.length := o.countCtors n
  have paramsSize : b.recPrefix = b.numParams+1+member.ctors.length := by
    simp [Block.recPrefix,Block.constructors,family.single,List.zipIdx]
  have size : b.recPrefix = D.nP+1+D.nctors 0 := by rw [count]; exact paramsSize
  have defLv : cv.type.allLevelParamsDefined cv.levelParams = true :=
    templateLevels n b.recFormals member.recursor.type (b.recArity ▸ rc.2.2)
  obtain ⟨_,ds,rawResult⟩ := shape.resultType family.single family.noParams n
  obtain ⟨dom,major⟩ := shape.spine family.single family.noParams n
  have majorFit : cv.type.stripPis b.recPrefix = some (dom,.forallE
      (ConLeche.Expr.mkAppN (.const (n.constant member.former.index) ((familyFormals b.numUniverses).map .param))
        ((List.range b.numParams).map (fun i => .bvar (b.recPrefix-1-i))))
      (.app (.bvar b.recPrefix) (.bvar 0))) := by
    simpa [family.noParams,ConLeche.Expr.mkAppN] using major
  have result := rawResult
  rw [size] at result
  have typed : ConstTy M ci := constTyS_of_rows m fresh refs fun vals _ =>
    ⟨graded _,plainRecursorTyped m D recorded present _ _ _ (calls := fun _ _ j fs => directCallData recursive j fs)
      (split _) result⟩
  have lps (q) (hq : q ∈ D.lps) : q ∈ cv.levelParams := by
    change q ∈ familyFormals b.numUniverses at hq
    change q ∈ b.recFormals; unfold Block.recFormals; split <;> simp [hq]
  have kShape (hk : member.isK = true) : D.nctors 0 ≤ 1 ∧ ∀ j, j < D.nctors 0 → D.nF 0 j = 0 := by
    rw [family.noK] at hk; contradiction
  have recRead (vals : List Nat) (len : vals.length = b.recFormals.length) :
      let ψ := ConLeche.Level.assign b.recFormals vals
      M cv.name (b.recFormals.map ψ) = ((G ψ).fam (split ψ)).leaf 0 := by
    intro ψ
    have read := assign_map_param (b.recDistinct) len
    simp only [List.map_map,Function.comp_def,ConLeche.Level.eval] at read
    change b.recFormals.map ψ = vals at read
    rw [read]
    exact leaf vals
  have calls (vals : List Nat) (len : vals.length = b.recFormals.length) :
      let ψ := ConLeche.Level.assign b.recFormals vals
      ∀ xs, FitsS (teleS M ψ b.recPrefix cv.type) xs →
      ∀ x, x ∈ˢ M (n.constant member.former.index) ((familyFormals b.numUniverses).map ψ) →
      SpineOk (M cv.name (b.recFormals.map ψ)) (xs ++ [x]) ∧
        appList (M cv.name (b.recFormals.map ψ)) (xs ++ [x]) ∈ˢ app (xs.getD 0 empty) x := by
    intro ψ xs pre x mem
    have priorPre := pre
    change FitsS (evalTele M ψ ConLeche.σ₀ b.recPrefix ConLeche.ρ₀ cv.type) xs at priorPre
    rw [← evalTele_congr_M agree _ ConLeche.ρ₀ refs] at priorPre
    rw [← agree _ formerStored] at mem
    exact directRecursiveCallRead family.noParams n m M₀ recorded paramsSize recursive ψ xs x
      (graded ψ).1 major priorPre mem (split ψ) _ (recRead vals len)
  have laws (φ) (j : Fin member.ctors.length) :
      RecRuleLaw F M φ cv.name cv b.recPrefix b.recPrefix member.isK (blockRule b n member.ctors[j]) := by
    let rl := blockRule b n member.ctors[j]
    let c := member.ctors[j]
    have rclosed := rr c (List.getElem_mem j.isLt)
    obtain ⟨minor,atMinor,cert⟩ := certs j
    have gradedM (ψ) := (WD_congr_M agree ConLeche.ρ₀ refs).mp (graded ψ).1
    have compute (vs : List Nat) (len : vs.length = b.recFormals.length) :=
      cert.compute shape atMinor family.single family.noParams n M (ConLeche.Level.assign b.recFormals vs)
        (gradedM _) (fun _ => calls vs len)
    have ct := o.ctorAt n j j.isLt
    have fitRow (ψ : ConLeche.Name → Nat) (fs : List V) (len : fs.length = c.numFields)
        (hf : FitsS (teleS m.M ψ fs.length (c.translate n (familyFormals b.numUniverses)).type) fs) :
        FitsS (D.fields ψ 0 j [] (D.holes ψ [] (D.carrier ψ []))) fs := by
      have rr := read j ψ fs (by
        rw [ct,show (o.blockShape n).nP = 0 from family.noParams,Nat.zero_add]
        exact len)
      rw [ct] at rr
      have out := (rr.mp hf).2
      have np : D.nP = 0 := family.noParams
      rwa [np,List.take_zero,List.drop_zero] at out
    have selfField (ψ : ConLeche.Name → Nat) (fs : List V) (yes : recursive j = true)
        (len : fs.length = c.numFields)
        (hf : FitsS (teleS m.M ψ fs.length (c.translate n (familyFormals b.numUniverses)).type) fs) :
        fs.getD 0 empty ∈ˢ m.M (n.constant member.former.index) ((familyFormals b.numUniverses).map ψ) := by
      have typed : DirectRecursiveConstructor ann Γ (withTypes Γ b roles b.entries) b member l j c minor true := yes ▸ cert
      cases typed with
      | recursive one raw _ _ _ =>
        rw [len] at hf
        obtain ⟨x,rfl,mem⟩ := directRecursiveFieldMember b member c n m.M ψ one raw hf
        exact mem
    have fit := ruleFitFromShape family.single n m M₀ recorded (cover.own D recorded) family.noIndices
      refs defLv (fun ψ => (graded ψ).1) (calls := fun _ _ _ j fs => directCallData recursive j fs)
      split ext agree φ j rawResult majorFit (fun us len => shape.motiveLevel family.single family.noParams n us φ len)
    have semantic (vs : List Nat) (len : vs.length = b.recFormals.length) :
        let ψ := ConLeche.Level.assign b.recFormals vs
        ∀ xs fs, fs.length = c.numFields → FitsS (teleS m.M ψ b.recPrefix cv.type) xs →
          FitsS (teleS m.M ψ fs.length (c.translate n (familyFormals b.numUniverses)).type) fs →
          appList (evalS M ψ rl.rhs) (xs ++ fs) = appList (xs.getD (1+j.val) empty) (fs ++
            if recursive j then [appList (((G ψ).fam (split ψ)).leaf 0) (xs ++ [fs.getD 0 empty])] else []) ∧
            SpineOk (evalS M ψ rl.rhs) (xs ++ fs) := by
      intro ψ xs fs fl pst con
      have cr := (m.wf.consts _ (ConLeche.Env.find?_mem (stored j))).2.2.1
      change (c.translate n (familyFormals b.numUniverses)).type.constsResolve E = true at cr
      rw [fl] at con
      have pm : FitsS (teleS M ψ b.recPrefix cv.type) xs := by
        unfold teleS
        rwa [← evalTele_congr_M agree _ ConLeche.ρ₀ refs]
      have cm : FitsS (teleS M ψ c.numFields (c.translate n (familyFormals b.numUniverses)).type) fs := by
        unfold teleS
        rwa [← evalTele_congr_M agree _ ConLeche.ρ₀ cr]
      have result := (compute vs len).2 xs fs pm cm
      change _ = appList _ (fs ++ if recursive j then [appList (M cv.name (b.recFormals.map ψ))
        (xs ++ [fs.getD 0 empty])] else []) ∧ _ at result
      rw [recRead vs len] at result
      exact result
    have iota := directRecursiveIota (o := o) (j := j) family.single family.noParams family.noIndices n rc rclosed
      m M₀ recorded recursive fitRow (rows j).res split ext agree leaf (stored j) refs (fun ψ => (graded ψ).1)
      major selfField semantic φ
    have extra := plainRuleExtra m D recorded present cv (b.motiveUniverse n) ext wf agree (cover.own D recorded)
      refs defLv result (calls := fun _ _ _ j fs => directCallData recursive j fs) split φ (j := j.val)
      (by rw [count]; exact j.isLt) (rl := rl) (congrArg (fun z => z.1.name) ct).symm
      (congrArg Prod.snd ct).symm rfl family.noIndices lps kShape (by
        change GenIota F M φ cv.name cv (D.nP+1+D.nctors 0) (D.nP+1+D.nctors 0) rl
        rw [← size]; exact iota)
    apply recRuleLawS_of (Nat.le_refl _) _ iota _ fit
    · intro us len
      refine ⟨?_,fun _ _ nested => nomatch nested⟩
      have defined : rl.rhs.allLevelParamsDefined cv.levelParams = true :=
        templateLevels n _ _ (b.recArity ▸ rclosed.2.2)
      apply (WD_instLevels_assign len defined ConLeche.ρ₀).mpr
      exact (compute (lv φ us) ((List.length_map ..).trans len)).1
    · rw [size]; exact extra
  have nonreserved {k : ConLeche.Name} (atPin : ConLeche.reservedBasisNames.contains k = true) : ci.name ≠ k := by
    intro same; rw [← same] at atPin; exact Bool.noConfusion (ordinary.1.symm.trans atPin)
  obtain ⟨out,model,blocks⟩ := m.basisCons_exists consTransport (c₀ := ci) L fresh wf ordinary.2.2
    (fun _ _ _ e => nomatch e) (Or.inl (fun _ e => nomatch e))
    (fun v i p k rs same rule mem => by
      change ConLeche.ConstantInfo.recInfo _ _ _ _ _ = .recInfo v i p k rs at same
      obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := ConLeche.ConstantInfo.recInfo.inj same
      obtain ⟨j,rfl⟩ := ruleAtOrdinal mem
      exact ⟨_,_,_,_,stored j⟩)
    (fun pinned => False.elim (Bool.noConfusion (ordinary.1.symm.trans pinned)))
    typed (CtorArity.of_not_ctor (fun _ _ _ _ e => nomatch e))
    (natHeadsS_cons_offNat m.laws.nat_heads agree (nonreserved (by decide)) (nonreserved (by decide)) (nonreserved (by decide)))
    (eqLawS_cons_fresh m.laws.eq_law agree (nonreserved (by decide)))
    (recRulesS_cons consTransport m fresh wf agree fun φ v i p k rs same rule mem => by
      change ConLeche.ConstantInfo.recInfo _ _ _ _ _ = .recInfo v i p k rs at same
      obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := ConLeche.ConstantInfo.recInfo.inj same
      obtain ⟨j,rfl⟩ := ruleAtOrdinal mem
      exact laws φ j)
  exact ⟨out,model ▸ agree,blocks,cover.consValue fresh blocks (fun _ _ e => nomatch e) (fun _ _ _ _ e => nomatch e)⟩

end VLean.Core.Families
