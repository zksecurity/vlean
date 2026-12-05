import Proof.Families.MutualRecursorRecords
import Proof.Families.MutualRecursorValue
import Proof.Families.MutualShape
import Proof.Families.MutualCounts
import Proof.Families.MutualWalkCandidate
import Proof.Families.MutualCallIndexFit
import Proof.Families.Formation
import Proof.TermAdmission.CheckedReferences
import ConLeche.Model.Inductives.GenRec
import ConLeche.Model.Inductives.GenRecLaw
import ConLeche.Model.Cover

set_option autoImplicit false

/-! Every mutual recursor installed at once, at the simultaneous
recursor model `genRecM` of the mutual family. Each record's type law,
and so each equation's denotation, is read from the family before any
rule law is used. -/

namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory

variable {V : Type _} [ConLeche.SetTheory V]

/-! ## Generic facts about several records consed at once -/

omit [ConLeche.SetTheory V] in
private theorem consRecords_freshTail {E : ConLeche.Env} {c : ConLeche.ConstantInfo} {cs : List ConLeche.ConstantInfo}
    (fresh : ∀ d ∈ c :: cs, E.find? d.name = none) (nodup : ((c :: cs).map (·.name)).Nodup) :
    ∀ d ∈ cs, (E.consC c).find? d.name = none := by
  intro d hd
  rw [List.map_cons,List.nodup_cons] at nodup
  rw [ConLeche.Env.consC,ConLeche.Env.find?_cons]
  split
  · rename_i same
    exact absurd (same ▸ List.mem_map_of_mem (f := (·.name)) hd) nodup.1
  · exact fresh d (List.mem_cons_of_mem _ hd)

omit [ConLeche.SetTheory V] in
/-- Records that are no constructors leave every old container reading alone. -/
theorem consRecords_nestContainer : ∀ {E : ConLeche.Env} {cs : List ConLeche.ConstantInfo},
    (∀ c ∈ cs, E.find? c.name = none) → (cs.map (·.name)).Nodup →
    (∀ c ∈ cs, ∀ C, ctorEntry C c = none) →
    ∀ C, (E.find? C).isSome = true →
      ConLeche.nestContainer (envCtx (consRecords E cs)) C = ConLeche.nestContainer (envCtx E) C
  | _, [], _, _, _, _, _ => rfl
  | E, c :: cs, fresh, nodup, entry, C, hC => by
    rw [consRecords]
    have hC' : ((E.consC c).find? C).isSome = true := by
      rw [ConLeche.Env.consC,ConLeche.Env.find?_cons_of_isSome (fresh c List.mem_cons_self) hC]; exact hC
    rw [consRecords_nestContainer (consRecords_freshTail fresh nodup) (List.nodup_cons.mp (List.map_cons ▸ nodup)).2
      (fun d hd => entry d (List.mem_cons_of_mem _ hd)) C hC']
    exact nestContainer_cons (fresh c List.mem_cons_self) hC (entry c List.mem_cons_self C)

/-- Coverage crosses fresh recursor records with the recorded blocks kept. -/
theorem consRecords_cover {E : ConLeche.Env} {m : EnvModel V E} {cs : List ConLeche.ConstantInfo}
    {m' : EnvModel V (consRecords E cs)} (h : LfpCover m [])
    (fresh : ∀ c ∈ cs, E.find? c.name = none) (nodup : (cs.map (·.name)).Nodup)
    (recs : ∀ c ∈ cs, ∃ cv mI rP isK rules, c = .recInfo cv mI rP isK rules)
    (blocks : m'.lfpBlocks = m.lfpBlocks) : LfpCover m' [] := by
  apply h.ext blocks (fun _ _ hf => consRecords_old fresh hf)
  · intro k cv caps hf _ _
    rcases consRecords_cases hf with old | ⟨mem,_⟩
    · exact ⟨old,List.not_mem_nil⟩
    · obtain ⟨_,_,_,_,_,same⟩ := recs _ mem
      exact nomatch same
  · intro _ h; simp at h
  · intro C hC _ _
    apply consRecords_nestContainer fresh nodup _ C hC
    intro c hc C
    obtain ⟨_,_,_,_,_,rfl⟩ := recs c hc
    rfl

/-- A model on an extension, from the old model's agreement, a type law at
every new constant (all recursors), the laws and the recorded blocks. The
model is the given one. -/
theorem stagedModel {envC env₃ : ConLeche.Env} (mC : EnvModel V envC) (hwf : ConLeche.EnvWF env₃)
    (hfind : ∀ (k : ConLeche.Name) (c : ConLeche.ConstantInfo), envC.find? k = some c → env₃.find? k = some c)
    {M' : ConLeche.Name → List Nat → V} (hag : AgreeOn envC mC.M M')
    (hnew : ∀ k ci, env₃.find? k = some ci → envC.find? k = none →
      (∃ cv mI rP isK rules, ci = .recInfo cv mI rP isK rules) ∧ ConstTy M' ci)
    (hlaws : EnvLaws V env₃ M') (hlfp : ∀ D ∈ mC.lfpBlocks, LfpOk env₃ M' D) :
    ∃ m' : EnvModel V env₃, m'.M = M' ∧ m'.lfpBlocks = mC.lfpBlocks := by
  refine ⟨⟨hwf, M', ?_, ?_, ?_, hlaws, mC.lfpBlocks, hlfp⟩, rfl, rfl⟩
  · intro k ci hf vals hlen
    cases hC : envC.find? k with
    | none =>
      have law := (hnew k ci hf hC).2 vals hlen
      have name : ci.name = k := by
        unfold ConLeche.Env.find? at hf
        simpa using List.find?_some hf
      rw [← name]; exact law
    | some ci' =>
      obtain rfl : ci' = ci := Option.some.inj ((hfind k ci' hC).symm.trans hf)
      obtain ⟨-, -, hcr, -, -⟩ := mC.wf.consts _ (ConLeche.Env.find?_mem hC)
      obtain ⟨⟨hwd, hty⟩, hmem⟩ := mC.const_ty k ci' hC vals hlen
      have hn : (envC.find? k).isSome = true := by rw [hC]; rfl
      refine ⟨⟨(WD_congr_M hag ConLeche.ρ₀ hcr).mp hwd, ?_⟩, ?_⟩
      · rw [← eval_congr_M hag ConLeche.ρ₀ hcr]; exact hty
      · rw [← eval_congr_M hag ConLeche.ρ₀ hcr, ← hag k hn]; exact hmem
  · intro k cv value hint hf vals
    cases hC : envC.find? k with
    | none =>
      obtain ⟨cv', mI, rP, isK, rules, h⟩ := (hnew k _ hf hC).1
      exact nomatch h
    | some ci' =>
      obtain rfl : ci' = .defnInfo cv value hint := Option.some.inj ((hfind k ci' hC).symm.trans hf)
      obtain ⟨-, -, -, -, hd, -⟩ := mC.wf.consts _ (ConLeche.Env.find?_mem hC)
      obtain ⟨-, -, hcr, -⟩ := hd cv value hint rfl
      obtain ⟨heq, hwd⟩ := mC.defn k cv value hint hC vals
      have hn : (envC.find? k).isSome = true := by rw [hC]; rfl
      exact ⟨by rw [← hag k hn, heq, eval_congr_M hag ConLeche.ρ₀ hcr], (WD_congr_M hag ConLeche.ρ₀ hcr).mp hwd⟩
  · intro k cv nP nF T hf vals hlen
    cases hC : envC.find? k with
    | none =>
      obtain ⟨cv', mI, rP, isK, rules, h⟩ := (hnew k _ hf hC).1
      exact nomatch h
    | some ci' =>
      obtain rfl : ci' = .ctorInfo cv nP nF T := Option.some.inj ((hfind k ci' hC).symm.trans hf)
      have hn : (envC.find? k).isSome = true := by rw [hC]; rfl
      rw [← hag k hn]
      exact mC.ctor_arity k cv nP nF T hC vals hlen

/-! ## The simultaneous recursor model -/

/-- Every member's recursor value is its leaf of the mutual family, at the
level assignment of the recursor's formals. -/
noncomputable def mutualRecursorModel {E : ConLeche.Env} (m : EnvModel V E) (b : Block) (n : Names)
    (D : LfpDatum V) (recorded : D ∈ m.lfpBlocks) (types : Nat → ConLeche.Expr)
    (ℓ : (ConLeche.Name → Nat) → Nat)
    (calls : (ConLeche.Name → Nat) → List V → Nat → Nat → List V → List (GenIh V))
    (split : ∀ ψ, (mutualRecursorFamily m D recorded ψ types (ℓ ψ) (calls ψ)).Split) :
    ConLeche.Name → List Nat → V :=
  genRecM m.M (b.members.map (fun member => n.constant member.recursor.index)) b.recFormals
    (fun k => (b.members.map (fun member => n.constant member.recursor.index)).idxOf k)
    (fun ψ => (mutualRecursorFamily m D recorded ψ types (ℓ ψ) (calls ψ)).fam (split ψ))

section Model

variable {E : ConLeche.Env} (m : EnvModel V E) {b : Block} {n : Names}
  {D : LfpDatum V} {recorded : D ∈ m.lfpBlocks} {types : Nat → ConLeche.Expr}
  {ℓ : (ConLeche.Name → Nat) → Nat}
  {calls : (ConLeche.Name → Nat) → List V → Nat → Nat → List V → List (GenIh V)}
  {split : ∀ ψ, (mutualRecursorFamily m D recorded ψ types (ℓ ψ) (calls ψ)).Split}

theorem mutualRecursorModel_agree
    (vacant : ∀ member ∈ b.members, E.find? (n.constant member.recursor.index) = none) :
    AgreeOn E m.M (mutualRecursorModel m b n D recorded types ℓ calls split) := by
  apply agreeOn_recConsM
  intro k hk
  obtain ⟨member,hm,rfl⟩ := List.mem_map.mp hk
  exact vacant member hm

theorem mutualRecursorModel_leaf
    (distinct : (b.members.map (fun member => n.constant member.recursor.index)).Nodup)
    (t : Fin b.members.length) (vals : List Nat) :
    mutualRecursorModel m b n D recorded types ℓ calls split (n.constant b.members[t].recursor.index) vals =
      ((mutualRecursorFamily m D recorded (ConLeche.Level.assign b.recFormals vals) types
        (ℓ (ConLeche.Level.assign b.recFormals vals)) (calls (ConLeche.Level.assign b.recFormals vals))).fam
          (split _)).leaf t := by
  have mem : n.constant b.members[t].recursor.index ∈ b.members.map (fun member => n.constant member.recursor.index) :=
    List.mem_map_of_mem (List.getElem_mem t.isLt)
  unfold mutualRecursorModel
  rw [genRecM_leaf mem]
  have idx := distinct.idxOf_getElem t (by simp)
  simp only [List.getElem_map] at idx
  simp only [Fin.getElem_fin]
  rw [idx]

end Model

/-! ## The mutual recursor stage -/

section Stage

variable {roles : Roles} {ann : Nat → Option Nat} {Γ : Context} {b : Block} {L : MutualLayout}

/-- The checked recursor type of every member is graded in the
constructors' model and resolves there. -/
theorem MutualFamily.recursorGraded (_family : MutualFamily roles ann Γ b L) (n : Names)
    {E : ConLeche.Env} (m : EnvModel V E)
    (ctors : let G := withTypes Γ b roles (b.formers ++ b.constructors); Agreements G.1 G.2 n E)
    (formed : ∀ t : Fin b.members.length, let G := withTypes Γ b roles (b.formers ++ b.constructors)
      ∃ u, Core.Check G.1 G.2 b.members[t].recursor.type (.sort u))
    (rc : ∀ t : Fin b.members.length, Closed (b.numUniverses+b.large.toNat) b.members[t].recursor.type)
    (t : Fin b.members.length) :
    (b.members[t].recursor.translate n b.recFormals).type.constsResolve E = true ∧
      ∀ ψ, WellDenotedTy m.M ψ ConLeche.σ₀ ConLeche.ρ₀ (b.members[t].recursor.translate n b.recFormals).type := by
  let ΓC := withTypes Γ b roles (b.formers ++ b.constructors)
  have ag := agreementsAtFormals (Γ := ΓC) ctors b.recFormals
  obtain ⟨u,ck⟩ := formed t
  have check : HasSort ΓC b.members[t].recursor.type u := ⟨_,ck,Or.inl rfl⟩
  exact ⟨closedCheckResolves m ag.environment ck (rc t).1,check.closedDenotation m ag (rc t)⟩

/-- At the simultaneous model every member's record satisfies its type
law. Only the family's leaves and the recursor types are read. -/
theorem MutualFamily.recursorConstTy (family : MutualFamily roles ann Γ b L) (n : Names)
    {E : ConLeche.Env} (m : EnvModel V E) {M₀ : ConLeche.Name → List Nat → V} {isorts : List (List ConLeche.Level)}
    (recorded : (BlockData.ofRun M₀ (family.shape n) isorts).toLfp ∈ m.lfpBlocks)
    (ctors : let G := withTypes Γ b roles (b.formers ++ b.constructors); Agreements G.1 G.2 n E)
    (formed : ∀ t : Fin b.members.length, let G := withTypes Γ b roles (b.formers ++ b.constructors)
      ∃ u, Core.Check G.1 G.2 b.members[t].recursor.type (.sort u))
    (rc : ∀ t : Fin b.members.length, Closed (b.numUniverses+b.large.toNat) b.members[t].recursor.type)
    (vacant : ∀ member ∈ b.members, E.find? (n.constant member.recursor.index) = none)
    (distinct : (b.members.map (fun member => n.constant member.recursor.index)).Nodup)
    {types : Nat → ConLeche.Expr}
    (typesAt : ∀ t : Fin b.members.length, types t = (b.members[t].recursor.translate n b.recFormals).type)
    {ℓ : (ConLeche.Name → Nat) → Nat}
    {calls : (ConLeche.Name → Nat) → List V → Nat → Nat → List V → List (GenIh V)}
    (split : ∀ ψ, (mutualRecursorFamily m (BlockData.ofRun M₀ (family.shape n) isorts).toLfp recorded ψ
      types (ℓ ψ) (calls ψ)).Split)
    (t : Fin b.members.length) :
    ConstTy (mutualRecursorModel m b n _ recorded types ℓ calls split) (recursiveRecursorInfo b b.members[t] n) := by
  let D := (BlockData.ofRun M₀ (family.shape n) isorts).toLfp
  let cv := b.members[t].recursor.translate n b.recFormals
  have kD : D.k = b.members.length :=
    mutualBlockData_k M₀ b n (family.normalized n) (family.shape n).resSort isorts
  have prefixD : mutualRecursorPrefix D = b.recPrefix :=
    mutualBlock_prefix b n (family.normalized n) (family.shape n).resSort M₀ isorts
  have nIdxD : D.nIdx t = b.members[t].numIndices :=
    mutualBlockData_nIdx M₀ b n (family.normalized n) (family.shape n).resSort isorts
      (List.getElem?_eq_getElem t.isLt)
  have nPD : D.nP = b.numParams := rfl
  obtain ⟨refs,graded⟩ := family.recursorGraded n m ctors formed rc t
  have agree := mutualRecursorModel_agree m (recorded := recorded) (types := types) (ℓ := ℓ) (calls := calls)
    (split := split) vacant
  intro vals _
  let ψ := ConLeche.Level.assign b.recFormals vals
  obtain ⟨ds,result⟩ := family.resultType t n
  have result' : (types t).stripPis (mutualRecursorPrefix D+D.nIdx t+1) = some (ds,
      .app (ConLeche.Expr.mkAppN (.bvar (mutualRecursorPrefix D+D.nIdx t-(D.nP+t)))
        (ConLeche.structPsAt 1 (D.nIdx t))) (.bvar 0)) := by
    rw [typesAt,prefixD,nIdxD,nPD]; exact result
  have typed := mutualRecursorTyped m D recorded ψ types (ℓ ψ) (calls ψ) (split ψ) t (by rw [kD]; exact t.isLt) result'
  rw [typesAt] at typed
  change WellDenotedTy (mutualRecursorModel m b n D recorded types ℓ calls split) ψ ConLeche.σ₀ ConLeche.ρ₀ cv.type ∧
    mutualRecursorModel m b n D recorded types ℓ calls split (n.constant b.members[t].recursor.index) vals ∈ˢ
      eval (mutualRecursorModel m b n D recorded types ℓ calls split) ψ ConLeche.σ₀ ConLeche.ρ₀ cv.type
  refine ⟨⟨(WD_congr_M agree ConLeche.ρ₀ refs).mp (graded ψ).1,?_⟩,?_⟩
  · rw [← eval_congr_M agree ConLeche.ρ₀ refs]; exact (graded ψ).2
  · rw [mutualRecursorModel_leaf m distinct t vals,← eval_congr_M agree ConLeche.ρ₀ refs]
    exact typed

/-- Install every member's recursor at once. The type laws and the
equations' denotations come from the family; the remaining rule laws
(iota, extras, fit) are read per constructor at the simultaneous model. -/
theorem MutualFamily.installRecursors (family : MutualFamily roles ann Γ b L) (n : Names)
    (branches : ∀ (i : Fin b.members.length) (j : Fin b.members[i].ctors.length), MutualBranchReadout family n i j)
    {E : ConLeche.Env} (m : EnvModel V E) {M₀ : ConLeche.Name → List Nat → V} {isorts : List (List ConLeche.Level)}
    (recorded : (BlockData.ofRun M₀ (family.shape n) isorts).toLfp ∈ m.lfpBlocks)
    (cover : LfpCover m [])
    (ctors : let G := withTypes Γ b roles (b.formers ++ b.constructors); Agreements G.1 G.2 n E)
    (formed : ∀ t : Fin b.members.length, let G := withTypes Γ b roles (b.formers ++ b.constructors)
      ∃ u, Core.Check G.1 G.2 b.members[t].recursor.type (.sort u))
    (rc : ∀ t : Fin b.members.length, Closed (b.numUniverses+b.large.toNat) b.members[t].recursor.type)
    (rr : ∀ member ∈ b.members, ∀ c ∈ member.ctors, Closed (b.numUniverses+b.large.toNat) c.rhs)
    (vacant : ∀ member ∈ b.members, E.find? (n.constant member.recursor.index) = none)
    (distinct : (b.members.map (fun member => n.constant member.recursor.index)).Nodup)
    (reserved : ∀ member ∈ b.members, ConLeche.reservedRecName (n.constant member.recursor.index) = false ∧
      ConLeche.reservedBasisNames.contains (n.constant member.recursor.index) = false)
    (stored : ∀ member ∈ b.members, ∀ c ∈ member.ctors,
      ∃ cv nP nF T, E.find? (n.constant c.index) = some (.ctorInfo cv nP nF T))
    {types : Nat → ConLeche.Expr}
    (typesAt : ∀ t : Fin b.members.length, types t = (b.members[t].recursor.translate n b.recFormals).type)
    {ℓ : (ConLeche.Name → Nat) → Nat}
    {calls : (ConLeche.Name → Nat) → List V → Nat → Nat → List V → List (GenIh V)}
    (split : ∀ ψ, (mutualRecursorFamily m (BlockData.ofRun M₀ (family.shape n) isorts).toLfp recorded ψ
      types (ℓ ψ) (calls ψ)).Split)
    (rules : ∀ (φ : ConLeche.Name → Nat) (t : Fin b.members.length) (j : Fin b.members[t].ctors.length),
      let F := mutualRecursorEnv E b n
      let M' := mutualRecursorModel m b n _ recorded types ℓ calls split
      let cv := b.members[t].recursor.translate n b.recFormals
      let mI := b.recPrefix+b.members[t].numIndices
      let rl := blockRule b n b.members[t].ctors[j]
      GenIotaLaw F M' φ cv.name cv mI b.recPrefix rl ∧
        RecRuleExtra F M' φ cv.name cv mI b.recPrefix b.members[t].isK rl ∧
        RecRuleFit F M' φ cv mI b.recPrefix rl) :
    ∃ out : EnvModel V (mutualRecursorEnv E b n),
      out.M = mutualRecursorModel m b n _ recorded types ℓ calls split ∧
      AgreeOn E m.M out.M ∧ out.lfpBlocks = m.lfpBlocks ∧ LfpCover out [] := by
  let F := mutualRecursorEnv E b n
  let M' := mutualRecursorModel m b n _ recorded types ℓ calls split
  have agree : AgreeOn E m.M M' := mutualRecursorModel_agree m vacant
  have rcM : ∀ member ∈ b.members, Closed (b.numUniverses+b.large.toNat) member.recursor.type := by
    intro member hm
    obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem hm
    exact rc ⟨k,hk⟩
  have refsM : ∀ member ∈ b.members, (member.recursor.translate n b.recFormals).type.constsResolve E = true := by
    intro member hm
    obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem hm
    exact (family.recursorGraded n m ctors formed rc ⟨k,hk⟩).1
  have lit : ∀ member ∈ b.members, ConLeche.litGuardNames.contains (n.constant member.recursor.index) = false := by
    intro member hm
    have h := (reserved member hm).1
    simp only [ConLeche.reservedRecName,Bool.or_eq_false_iff] at h
    exact h.1.1.1.1.1
  have wf : ConLeche.EnvWF F := family.recordsWF n branches rcM rr m.wf distinct lit refsM
  have ext : EnvExtS E F := mutualRecursorEnv_ext m.wf b n vacant
  have constTy (t : Fin b.members.length) : ConstTy M' (recursiveRecursorInfo b b.members[t] n) :=
    family.recursorConstTy n m recorded ctors formed rc vacant distinct typesAt split t
  -- every equation is denoted at the simultaneous model, before any rule law
  have denoted (φ : ConLeche.Name → Nat) (t : Fin b.members.length) (j : Fin b.members[t].ctors.length) :
      WellDenoted M' φ ConLeche.σ₀ ConLeche.ρ₀ (blockRule b n b.members[t].ctors[j]).rhs :=
    (branches t j).equationDenotedOfConstTy rc
      (rr _ (List.getElem_mem t.isLt) _ (List.getElem_mem j.isLt)) constTy φ
  have ruleLaws : RecRules F M' := by
    apply recRulesS_ext ext m.wf m.laws.rec_ctors agree m.laws.rec_rules
    intro φ k cv mI rP isK rs hf vacantK rl mem
    obtain ⟨t,rfl,same⟩ := mutualRecursorEnv_new hf vacantK
    change ConLeche.ConstantInfo.recInfo cv mI rP isK rs = .recInfo _ _ _ _ _ at same
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := ConLeche.ConstantInfo.recInfo.inj same
    obtain ⟨j,rfl⟩ := ruleAtOrdinal mem
    obtain ⟨iota,extra,fit⟩ := rules φ t j
    apply recRuleLawS_of (Nat.le_add_right ..) _ iota extra fit
    intro us len
    refine ⟨?_,fun _ _ nested => nomatch nested⟩
    have defined : (blockRule b n b.members[t].ctors[j]).rhs.allLevelParamsDefined b.recFormals = true :=
      templateLevels n _ _ (b.recArity ▸ (rr _ (List.getElem_mem t.isLt) _ (List.getElem_mem j.isLt)).2.2)
    exact (WD_instLevels_assign len defined ConLeche.ρ₀).mpr (denoted _ t j)
  have laws : EnvLaws V F M' := mutualRecursorEnv_laws m vacant distinct reserved stored agree ruleLaws
  have recs : ∀ c ∈ mutualRecursorInfos b n, ∃ cv mI rP isK rs, c = .recInfo cv mI rP isK rs := by
    intro c hc
    obtain ⟨member,_,rfl⟩ := List.mem_map.mp hc
    exact ⟨_,_,_,_,_,rfl⟩
  obtain ⟨out,model,blocks⟩ := stagedModel m wf (fun k ci hf => ext.find k ci hf) agree
    (fun k ci hf vacantK => by
      obtain ⟨t,rfl,rfl⟩ := mutualRecursorEnv_new hf vacantK
      exact ⟨⟨_,_,_,_,_,rfl⟩,constTy t⟩)
    laws (fun D hD => LfpOk.transport m.wf agree (fun k ci hf _ => ext.find k ci hf) (m.lfp_ok D hD))
  refine ⟨out,model,model ▸ agree,blocks,?_⟩
  apply consRecords_cover cover _ (by rw [mutualRecursorInfos_names]; exact distinct) recs blocks
  intro c hc
  obtain ⟨member,hm,rfl⟩ := List.mem_map.mp hc
  exact vacant member hm

end Stage

end VLean.Core.Families
