import Proof.Families.MutualEquationDenoted
import Proof.Families.RecursiveRuleSyntax
import Proof.Families.RecursiveRecursorRecord
import ConLeche.Verify.Inductives.BlockWF
import ConLeche.Model.Install
import ConLeche.Model.Inductives.StoredRecs
import Proof.Families.MutualRecursorOrdinary

set_option autoImplicit false

/-! All recursor records of a block, installed at once. Every record is
well formed in the final environment, where each record's equations may
read every recursor of the block; no intermediate environment is claimed
well formed. -/

namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model

/-! ## Several records consed at once -/

/-- Cons the records in order; the last one ends up outermost. -/
def consRecords : ConLeche.Env → List ConLeche.ConstantInfo → ConLeche.Env
  | E, [] => E
  | E, c :: cs => consRecords (E.consC c) cs

theorem consRecords_eq : ∀ (E : ConLeche.Env) (cs : List ConLeche.ConstantInfo),
    consRecords E cs = ⟨cs.reverse ++ E.consts, E.tables⟩
  | ⟨_,_⟩, [] => rfl
  | E, c :: cs => by
    rw [consRecords,consRecords_eq]
    simp

theorem consRecords_tables (E : ConLeche.Env) (cs : List ConLeche.ConstantInfo) :
    (consRecords E cs).tables = E.tables := by
  rw [consRecords_eq]

theorem consRecords_find (E : ConLeche.Env) (cs : List ConLeche.ConstantInfo) (k : ConLeche.Name) :
    (consRecords E cs).find? k = (cs.reverse.find? (·.name == k)).or (E.find? k) := by
  rw [consRecords_eq]
  simp only [ConLeche.Env.find?]
  rw [List.find?_append]

/-- Every name found below is still found. -/
theorem consRecords_isSome {E : ConLeche.Env} {cs : List ConLeche.ConstantInfo} {k : ConLeche.Name}
    (h : (E.find? k).isSome = true) : ((consRecords E cs).find? k).isSome = true := by
  rw [consRecords_find]
  cases cs.reverse.find? (·.name == k) <;> simp [h]

/-- With fresh names, every old lookup is kept. -/
theorem consRecords_old {E : ConLeche.Env} {cs : List ConLeche.ConstantInfo}
    (fresh : ∀ c ∈ cs, E.find? c.name = none) {k : ConLeche.Name} {ci : ConLeche.ConstantInfo}
    (h : E.find? k = some ci) : (consRecords E cs).find? k = some ci := by
  rw [consRecords_find]
  cases hit : cs.reverse.find? (·.name == k) with
  | none => simpa using h
  | some c =>
    have mem := List.mem_reverse.mp (List.mem_of_find?_eq_some hit)
    have same : c.name = k := by simpa using List.find?_some hit
    rw [← same,fresh c mem] at h
    contradiction

private theorem findUnique : ∀ (l : List ConLeche.ConstantInfo) (c : ConLeche.ConstantInfo),
    (l.map (·.name)).Nodup → c ∈ l → l.find? (·.name == c.name) = some c
  | [], _, _, mem => by simp at mem
  | d :: l, c, nodup, mem => by
    rw [List.map_cons,List.nodup_cons] at nodup
    rcases List.mem_cons.mp mem with rfl | inner
    · simp
    · have ne : d.name ≠ c.name := fun eq => nodup.1 (eq ▸ List.mem_map_of_mem inner)
      rw [List.find?_cons_of_neg (by simpa using ne)]
      exact findUnique l c nodup.2 inner

/-- With distinct names, each new record is found at its name. -/
theorem consRecords_new (E : ConLeche.Env) {cs : List ConLeche.ConstantInfo}
    (distinct : (cs.map (·.name)).Nodup) {c : ConLeche.ConstantInfo} (mem : c ∈ cs) :
    (consRecords E cs).find? c.name = some c := by
  rw [consRecords_find,findUnique cs.reverse c (by rw [List.map_reverse]; exact List.pairwise_reverse.mpr (distinct.imp Ne.symm))
    (List.mem_reverse.mpr mem)]
  rfl

/-- A lookup in the final environment is old or one of the new records. -/
theorem consRecords_cases {E : ConLeche.Env} {cs : List ConLeche.ConstantInfo} {k : ConLeche.Name}
    {ci : ConLeche.ConstantInfo} (h : (consRecords E cs).find? k = some ci) :
    E.find? k = some ci ∨ (ci ∈ cs ∧ ci.name = k) := by
  rw [consRecords_find] at h
  cases hit : cs.reverse.find? (·.name == k) with
  | none => rw [hit] at h; exact Or.inl (by simpa using h)
  | some c =>
    rw [hit] at h
    cases h
    exact Or.inr ⟨List.mem_reverse.mp (List.mem_of_find?_eq_some hit),by simpa using List.find?_some hit⟩

/-- With fresh names, the final environment extends the old one. -/
theorem consRecords_ext {E : ConLeche.Env} (wf : ConLeche.EnvWF E) {cs : List ConLeche.ConstantInfo}
    (fresh : ∀ c ∈ cs, E.find? c.name = none) : EnvExtS E (consRecords E cs) where
  find _ _ h := consRecords_old fresh h
  table T := by
    unfold ConLeche.Env.findTable?
    rw [consRecords_tables]
    cases old : E.find? T with
    | some ci => rw [consRecords_old fresh old]
    | none =>
      simp only [Option.isSome_none,Bool.false_eq_true,↓reduceIte]
      split
      · refine List.find?_eq_none.mpr fun t ht he => ?_
        have hs := (wf.tables t ht).1
        rw [show t.structName = T from by simpa using he,old] at hs
        exact nomatch hs
      · rfl

/-- The final environment is well formed once each new record is well
formed in it: a record may refer to every other new record. -/
theorem consRecords_wf {E : ConLeche.Env} (wf : ConLeche.EnvWF E) {cs : List ConLeche.ConstantInfo}
    (records : ∀ c ∈ cs, ConLeche.litShapeOk c = true ∧ ConLeche.ConstWF (consRecords E cs) c ∧
      ConLeche.IndWF c ∧ ConLeche.CtorWF c ∧ ConLeche.RuleWF c) :
    ConLeche.EnvWF (consRecords E cs) := by
  have dom : ∀ k, (E.find? k).isSome = true → ((consRecords E cs).find? k).isSome = true :=
    fun _ h => consRecords_isSome h
  have split (c) (h : c ∈ (consRecords E cs).consts) : c ∈ cs ∨ c ∈ E.consts := by
    rw [consRecords_eq] at h
    rcases List.mem_append.mp h with h | h
    · exact Or.inl (List.mem_reverse.mp h)
    · exact Or.inr h
  refine ⟨fun c h => ?_,fun c h => ?_,fun t h => ?_,fun c h => ?_,fun c h => ?_,fun c h => ?_⟩
  · exact (split c h).elim (fun n => (records c n).2.1) (fun o => ConLeche.ConstWF.mono dom (wf.consts c o))
  · exact (split c h).elim (fun n => (records c n).1) (wf.shapes c)
  · rw [consRecords_tables] at h
    exact ConLeche.TableWF.mono dom (wf.tables t h)
  · exact (split c h).elim (fun n => (records c n).2.2.1) (wf.inds c)
  · exact (split c h).elim (fun n => (records c n).2.2.2.1) (wf.ctors c)
  · exact (split c h).elim (fun n => (records c n).2.2.2.2) (wf.rules c)

/-! ## The mutual recursor records -/

/-- Every member's recursor record, in member order. -/
def mutualRecursorInfos (b : Block) (n : Names) : List ConLeche.ConstantInfo :=
  b.members.map (fun member => recursiveRecursorInfo b member n)

theorem mutualRecursorInfos_names (b : Block) (n : Names) :
    (mutualRecursorInfos b n).map (·.name) = b.members.map (fun m => n.constant m.recursor.index) := by
  simp only [mutualRecursorInfos,List.map_map]
  rfl

private theorem spineParts {E : ConLeche.Env} (head : ConLeche.Expr) (args : List ConLeche.Expr)
    (refs : (head.mkAppN args).constsResolve E = true) :
    head.constsResolve E = true ∧ ∀ x ∈ args, x.constsResolve E = true := by
  induction args generalizing head with
  | nil => exact ⟨refs,by simp⟩
  | cons a args ih =>
    obtain ⟨first,tail⟩ := ih (.app head a) refs
    obtain ⟨fn,arg⟩ := Bool.and_eq_true_iff.mp first
    exact ⟨fn,fun x mem => (List.mem_cons.mp mem).elim (fun eq => eq ▸ arg) (tail x)⟩

/-- Every recursive call's references follow from its checked hypothesis
and the application of its target recursor to the common prefix. -/
theorem MutualCallInfo.references {ann Γ b params prefixVars motives depth}
    (info : MutualCallInfo ann Γ b params prefixVars motives depth)
    (ns : Names) {E : ConLeche.Env}
    (hyp : (term ns id info.hypothesisType).constsResolve E = true)
    (recRefs : (term ns id (apps (recursorHead b info.targetMember) prefixVars)).constsResolve E = true) :
    (term ns id info.call).constsResolve E = true := by
  have pi := reopenBinders (fun _ _ _ _ _ => id) info.hypothesisShape ns id
  have body := pi.resultReferences hyp
  change ((term ns id (apps info.motive info.indices)).constsResolve E &&
    (term ns id (apps info.field info.arguments)).constsResolve E) = true at body
  obtain ⟨indices,field⟩ := Bool.and_eq_true_iff.mp body
  rw [apps,RecursorProof.translateApps] at indices
  have parts := (spineParts _ _ indices).2
  apply (openRuleBinders info.callShape ns).references
  · change ((term ns id (apps (apps (recursorHead b info.targetMember) prefixVars) info.indices)).constsResolve E &&
      (term ns id (apps info.field info.arguments)).constsResolve E) = true
    refine Bool.and_eq_true_iff.mpr ⟨?_,field⟩
    rw [apps,RecursorProof.translateApps]
    exact applicationResolves _ _ recRefs parts
  · exact pi.references hyp

/-- The published equation of constructor `j` of member `i` is a closed
lambda spine whose references resolve wherever member `i`'s recursor
type resolves and every member's recursor is present. -/
theorem MutualBranchReadout.equationSyntax {roles ann Γ b L}
    {family : MutualFamily roles ann Γ b L} {n : Names}
    {i : Fin b.members.length} {j : Fin b.members[i].ctors.length}
    (branch : MutualBranchReadout family n i j) {E : ConLeche.Env}
    (refs : (b.members[i].recursor.translate n b.recFormals).type.constsResolve E = true)
    (targets : ∀ m ∈ b.members, (E.find? (n.constant m.recursor.index)).isSome = true) :
    let rhs := (blockRule b n b.members[i].ctors[j]).rhs
    rhs.constsResolve E = true ∧
      (rhs.stripLams (b.recPrefix + b.members[i].ctors[j].numFields)).isSome = true := by
  intro rhs
  let r := branch.readout
  let cl := family.constructorLayout i j
  let ns := declarationNames n b.recFormals
  have lam := openRuleBinders r.minorShape.equationBody ns
  have length := lam.spine
  rw [List.length_map,List.length_append,r.fieldCount,family.prefixLength] at length
  refine ⟨?_,length⟩
  have inPre : Expr.fvar cl.minorDepth cl.minorType ∈ L.prefixVars := by
    rw [← r.minorShape.localExpr]; exact family.minorMem i j
  have openR := reopenBinders (fun _ _ _ _ _ => id) (family.memberAt i).recursor.typeShape ns id
  simp only [List.append_assoc,List.map_append] at openR
  obtain ⟨_,pre⟩ := openR.first
  have prefixRefs := pre.references refs
  have minorRefs : (term ns id cl.minorType).constsResolve E = true :=
    prefixRefs (term ns id (.fvar cl.minorDepth cl.minorType)) (List.mem_map_of_mem (f := term ns id) inPre)
  have rows := (reopenBinders (fun _ _ _ _ _ => id) r.minorShape.typeShape ns id).references minorRefs
  have fieldRefs : ∀ x ∈ cl.fields.map (term ns id), x.constsResolve E = true := by
    intro x mem
    exact rows _ (by rw [List.map_append]; exact List.mem_append_left _ mem)
  have recRefs (m : Member) (hm : m ∈ b.members) :
      (term ns id (apps (recursorHead b m) L.prefixVars)).constsResolve E = true := by
    rw [apps,RecursorProof.translateApps]
    exact applicationResolves _ _ (targets m hm) prefixRefs
  have calls : ∀ call ∈ cl.calls, (term ns id call).constsResolve E = true := by
    intro call mem
    rw [← branch.calls] at mem
    obtain ⟨info,inside,rfl⟩ := List.mem_map.mp mem
    apply info.references ns ?_ (recRefs _ (List.mem_of_getElem? info.memberAt))
    have inHyps : info.hypothesis ∈ cl.hyps := by
      rw [← branch.hypotheses]
      exact List.mem_map_of_mem (f := MutualCallInfo.hypothesis) inside
    exact rows (term ns id info.hypothesis)
      (List.mem_map_of_mem (f := term ns id) (List.mem_append_right _ inHyps))
  apply lam.references
  · rw [apps,RecursorProof.translateApps]
    apply applicationResolves _ _ ?_ (fun _ h => by obtain ⟨call,mem,rfl⟩ := List.mem_map.mp h; exact calls call mem)
    rw [apps,RecursorProof.translateApps]
    exact applicationResolves _ _ (by rw [r.minorShape.localExpr]; exact minorRefs) fieldRefs
  · rw [List.map_append]
    intro x mem
    exact (List.mem_append.mp mem).elim (prefixRefs x) (fieldRefs x)

/-- The environment holding every member's recursor record at once. -/
def mutualRecursorEnv (E : ConLeche.Env) (b : Block) (n : Names) : ConLeche.Env :=
  consRecords E (mutualRecursorInfos b n)

/-- Each member's record is found at its recursor's name. -/
theorem mutualRecursorEnv_find (E : ConLeche.Env) (b : Block) (n : Names)
    (distinct : (b.members.map (fun m => n.constant m.recursor.index)).Nodup)
    (t : Fin b.members.length) :
    (mutualRecursorEnv E b n).find? (n.constant b.members[t].recursor.index) =
      some (recursiveRecursorInfo b b.members[t] n) :=
  consRecords_new E (by rw [← mutualRecursorInfos_names] at distinct; exact distinct)
    (List.mem_map_of_mem (f := fun member => recursiveRecursorInfo b member n) (List.getElem_mem t.isLt))

theorem mutualRecursorEnv_present (E : ConLeche.Env) (b : Block) (n : Names)
    (distinct : (b.members.map (fun m => n.constant m.recursor.index)).Nodup) :
    ∀ m ∈ b.members, ((mutualRecursorEnv E b n).find? (n.constant m.recursor.index)).isSome = true := by
  intro m hm
  obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem hm
  have found := mutualRecursorEnv_find E b n distinct ⟨k,hk⟩
  simp only [Fin.getElem_fin] at found
  rw [found]
  rfl

/-- A lookup missing below is one member's recursor record. -/
theorem mutualRecursorEnv_new {E : ConLeche.Env} {b : Block} {n : Names} {k : ConLeche.Name}
    {ci : ConLeche.ConstantInfo} (h : (mutualRecursorEnv E b n).find? k = some ci) (vacant : E.find? k = none) :
    ∃ t : Fin b.members.length, k = n.constant b.members[t].recursor.index ∧
      ci = recursiveRecursorInfo b b.members[t] n := by
  rcases consRecords_cases h with old | ⟨mem,name⟩
  · rw [vacant] at old; contradiction
  · obtain ⟨m,hm,rfl⟩ := List.mem_map.mp mem
    obtain ⟨t,ht,rfl⟩ := List.getElem_of_mem hm
    exact ⟨⟨t,ht⟩,name.symm,rfl⟩

/-- With vacant recursor names the records extend the environment. -/
theorem mutualRecursorEnv_ext {E : ConLeche.Env} (wf : ConLeche.EnvWF E) (b : Block) (n : Names)
    (vacant : ∀ m ∈ b.members, E.find? (n.constant m.recursor.index) = none) :
    EnvExtS E (mutualRecursorEnv E b n) := by
  apply consRecords_ext wf
  intro c hc
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hc
  exact vacant m hm

/-- Every member's recursor record is well formed in the environment
holding all of them. Each equation reads the recursors of its calls'
targets from that same environment. -/
theorem MutualFamily.recordsWF {roles ann Γ b L} (family : MutualFamily roles ann Γ b L) (n : Names)
    (branches : ∀ (i : Fin b.members.length) (j : Fin b.members[i].ctors.length), MutualBranchReadout family n i j)
    (rc : ∀ m ∈ b.members, Closed (b.numUniverses+b.large.toNat) m.recursor.type)
    (rr : ∀ m ∈ b.members, ∀ c ∈ m.ctors, Closed (b.numUniverses+b.large.toNat) c.rhs)
    {E : ConLeche.Env} (wf : ConLeche.EnvWF E)
    (distinct : (b.members.map (fun m => n.constant m.recursor.index)).Nodup)
    (lit : ∀ m ∈ b.members, ConLeche.litGuardNames.contains (n.constant m.recursor.index) = false)
    (refs : ∀ m ∈ b.members, (m.recursor.translate n b.recFormals).type.constsResolve E = true) :
    ConLeche.EnvWF (mutualRecursorEnv E b n) := by
  have dom : ∀ k, (E.find? k).isSome = true → ((mutualRecursorEnv E b n).find? k).isSome = true :=
    fun _ h => consRecords_isSome h
  apply consRecords_wf wf
  intro c hc
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hc
  obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem hm
  let i : Fin b.members.length := ⟨k,hk⟩
  have syntaxOf (j : Fin b.members[i].ctors.length) :=
    (branches i j).equationSyntax (ConLeche.Expr.constsResolve_of_find dom (refs _ hm))
      (mutualRecursorEnv_present E b n distinct)
  refine ⟨ConLeche.litShapeOk_of_not_lit (lit _ hm),?_,.of_not_ind (fun _ _ h => nomatch h),
    .of_not_ctor (fun _ _ _ _ h => nomatch h),?_⟩
  · have t := termBounds (n := n) (rc _ hm)
    refine ⟨t.1,t.2.1,ConLeche.Expr.constsResolve_of_find dom (refs _ hm),t.2.2,(fun _ _ _ d => nomatch d),?_⟩
    intro cv major pre isK rs same rule mem
    change ConLeche.ConstantInfo.recInfo _ _ _ _ _ = .recInfo cv major pre isK rs at same
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := ConLeche.ConstantInfo.recInfo.inj same
    obtain ⟨j,rfl⟩ := ruleAtOrdinal mem
    have bound := termBounds (n := n) (rr _ hm _ (List.getElem_mem (l := b.members[i].ctors) j.isLt))
    exact ⟨bound.1,bound.2.1,(syntaxOf j).1,bound.2.2,fun _ _ nested => nomatch nested⟩
  · intro cv major pre isK rs same rule mem
    change ConLeche.ConstantInfo.recInfo _ _ _ _ _ = .recInfo cv major pre isK rs at same
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := ConLeche.ConstantInfo.recInfo.inj same
    obtain ⟨j,rfl⟩ := ruleAtOrdinal mem
    exact ⟨Nat.le_add_right ..,(syntaxOf j).2⟩

/-- Every law but the fired iota contract holds after all the records at
once, in any model agreeing with the old one on the old environment
(`GenRows.laws` at `genRecM`, whose agreement is `agreeOn_recConsM`). -/
theorem mutualRecursorEnv_laws {V : Type _} [ConLeche.SetTheory V] {E : ConLeche.Env} (m : EnvModel V E)
    {b : Block} {n : Names}
    (vacant : ∀ member ∈ b.members, E.find? (n.constant member.recursor.index) = none)
    (distinct : (b.members.map (fun m => n.constant m.recursor.index)).Nodup)
    (ordinary : ∀ member ∈ b.members,
      ConLeche.reservedBasisNames.contains (n.constant member.recursor.index) = false ∧
      ConLeche.litGuardNames.contains (n.constant member.recursor.index) = false ∧
      ConLeche.natOpName (n.constant member.recursor.index) = false)
    (stored : ∀ member ∈ b.members, ∀ c ∈ member.ctors,
      ∃ cv nP nF T, E.find? (n.constant c.index) = some (.ctorInfo cv nP nF T))
    {M' : ConLeche.Name → List Nat → V} (agree : ConLeche.Sem.AgreeOn E m.M M')
    (rules : RecRules (mutualRecursorEnv E b n) M') :
    EnvLaws V (mutualRecursorEnv E b n) M' := by
  rw [mutualRecursorEnv,consRecords_eq] at rules ⊢
  refine envLawsS_recsConsOrdinary m.wf (m.laws.agree m.wf agree) ⟨?_,?_,?_,?_⟩ rules
  · intro c hc
    obtain ⟨member,hm,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hc)
    exact vacant member hm
  · rw [List.map_reverse,mutualRecursorInfos_names]
    exact List.pairwise_reverse.mpr (distinct.imp Ne.symm)
  · intro c hc
    obtain ⟨member,hm,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hc)
    refine ⟨_,_,_,_,_,rfl,?_⟩
    intro r hr
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hr
    exact stored member hm c hc
  · intro c hc
    obtain ⟨member,hm,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hc)
    exact ordinary member hm

end VLean.Core.Families
