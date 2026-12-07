import Proof.TermAdmission.PublicPointModel
import Proof.TermAdmission.PublicIotaBridge
import Proof.Families.DirectRecursiveSyntax

set_option autoImplicit false
namespace VLean.TermAdmission
open Core Core.Admission Core.Families CoreSoundness PublicRename
open ConLeche.SetTheory ConLeche.Model

private theorem formerEntry {b : Block} {m : Member} {i : Nat} (hit : b.members[i]? = some m) :
    (⟨m.former,.former i,b.numUniverses⟩ : Entry) ∈ b.entries :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr
    ⟨(m,i),List.mk_mem_zipIdx_iff_getElem?.mpr hit,rfl⟩))

private theorem ctorEntry {b : Block} {m : Member} {c : Constructor} {i j : Nat}
    (mem : b.members[i]? = some m) (hit : m.ctors[j]? = some c) :
    (⟨c.toConstant,.ctor i j,b.numUniverses⟩ : Entry) ∈ b.entries :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨(m,i),List.mk_mem_zipIdx_iff_getElem?.mpr mem,List.mem_map.mpr
      ⟨(c,j),List.mk_mem_zipIdx_iff_getElem?.mpr hit,rfl⟩⟩))

private theorem recEntry {b : Block} {m : Member} {i : Nat} (hit : b.members[i]? = some m) :
    (⟨m.recursor,.recursor i,b.numUniverses+b.large.toNat⟩ : Entry) ∈ b.entries :=
  List.mem_append_right _ (List.mem_map.mpr ⟨(m,i),List.mk_mem_zipIdx_iff_getElem?.mpr hit,rfl⟩)

private theorem familyBoundsOfStep {roles ann before b after}
    (step : FamilyStep roles ann before b after) :
    (∀ e ∈ b.entries, Closed e.universes e.constant.type) ∧
    ∀ m ∈ b.members, ∀ c ∈ m.ctors, Closed (b.numUniverses+b.large.toNat) c.rhs := by
  cases step with
  | nonrecursive m h _ _ _ ty rhs | recursive m h _ _ _ ty rhs =>
    refine ⟨ty,fun m' hm => ?_⟩
    rw [h.single,List.mem_singleton] at hm
    simpa only [hm] using rhs
  | «mutual» _ _ _ _ _ ty rhs => exact ⟨ty,rhs⟩
  | empty m h _ _ _ ty =>
    refine ⟨ty,fun m' hm c hc => ?_⟩
    rw [h.single,List.mem_singleton] at hm
    simp [hm,h.noConstructors] at hc
  | direct m h _ _ _ ty | directRecursive m h _ _ _ ty =>
    refine ⟨ty,fun m' hm => ?_⟩
    rw [h.single,List.mem_singleton] at hm
    subst m'
    exact h.closedRules (ty _ (recEntry (i := 0) (by simp [h.single])))

private theorem familyBounds {ds Γ b} (h : Admits ds Γ) (seen : Declaration.family b ∈ ds) :
    (∀ e ∈ b.entries, Closed e.universes e.constant.type) ∧
    ∀ m ∈ b.members, ∀ c ∈ m.ctors, Closed (b.numUniverses+b.large.toNat) c.rhs := by
  induction h with
  | empty => contradiction
  | point _ _ _ ih | quotient _ _ _ ih =>
    exact ih ((List.mem_cons.mp seen).resolve_left (by intro eq; cases eq))
  | family _ _ _ _ step ih =>
    rcases List.mem_cons.mp seen with eq | earlier
    · obtain rfl := Declaration.family.inj eq
      exact familyBoundsOfStep step
    · exact ih earlier
  | nested _ _ _ _ _ _ ih =>
    exact ih ((List.mem_cons.mp seen).resolve_left (by intro eq; cases eq))

private theorem familyEntryName {ds Γ b} (h : Admits ds Γ) (n : Names)
    (seen : Declaration.family b ∈ ds) {e : Entry} (inside : e ∈ b.entries) :
    internalName ds n e.constant.name = n.constant e.constant.index :=
  internalNameAt h n (List.mem_flatMap.mpr
    ⟨.family b,seen,List.mem_map_of_mem (f := fun x : Entry => (x.constant.index,x.constant.name)) inside⟩)

private theorem inputFamilyTerm_rename {ds Γ} (h : Admits ds Γ) (n : Names)
    (arity : Nat) (qs : List ConLeche.Name) (len : qs.length = arity) (e : Expr) :
    renameExpr (internalName ds n) (renameParams (universeNames arity) qs)
      (term (declarationNames (inputNames ds) (universeNames arity)) id e) =
    term (declarationNames n qs) id e := by
  have within (t : Expr) : References (fun _ => True) t := by
    induction t <;> simp_all [References]
  exact renameTranslatedTerm
    (a := declarationNames (inputNames ds) (universeNames arity)) (b := declarationNames n qs)
    (P := fun _ => True) (fun i _ => internalName_inputName h n i)
    (renameLevelParamAt _ _ _ _ len) id (within e)

private theorem inputFamilyValue_rename {ds Γ b} (h : Admits ds Γ) (n : Names)
    (seen : Declaration.family b ∈ ds) {e : Entry} (inside : e ∈ b.entries)
    (cv : ConLeche.ConstantVal) (key : cv.name = n.constant e.constant.index)
    (len : cv.levelParams.length = e.universes)
    (ty : cv.type = term (declarationNames n cv.levelParams) id e.constant.type) :
    renameConstantVal (internalName ds n) (renameParams (universeNames e.universes) cv.levelParams)
      (inputValue (inputNames ds) e.constant.name e.universes e.constant.type) = cv := by
  have ps := renameParams_map (universeNames_nodup e.universes)
    ((universeNames_length e.universes).trans len.symm)
  simp only [renameConstantVal,inputValue,familyEntryName h n seen inside,ps,
    inputFamilyTerm_rename h n _ _ len,← key,← ty]

/-- Semantic readings of stored equations for a block, at the model used
for the public result. Its former and constructor clauses need only typing. -/
def FamilyIotaReads {V : Type _} [ConLeche.SetTheory V] {E : ConLeche.Env}
    (m : EnvModel V E) (n : Names) (b : Block) : Prop :=
  ∀ member ∈ b.members, ∀ cv k pre major rules,
    E.find? (n.constant member.recursor.index) = some (.recInfo cv major pre k rules) →
    ∀ i rl, rules[i]? = some rl → PublicIotaBridge.IotaRead m.M E.find? cv major pre i rl

private theorem modelOfFamilyType (V : Type _) [ConLeche.SetTheory V] {ds Γ n a base}
    (s : HistoryModel V ds Γ n a base) (h : Admits ds Γ) (unprotected : NestedUnprotected ds) {b : Block}
    (seen : Declaration.family b ∈ ds) {e : Entry} (inside : e ∈ b.entries)
    {ci : ConLeche.ConstantInfo} (hit : s.env.find? (n.constant e.constant.index) = some ci)
    (len : ci.toConstantVal.levelParams.length = e.universes) (nd : ci.toConstantVal.levelParams.Nodup)
    (ty : ci.toConstantVal.type = term (declarationNames n ci.toConstantVal.levelParams) id e.constant.type)
    (vs : List Nat) (arity : vs.length = e.universes) :
    let cv := inputValue (inputNames ds) e.constant.name e.universes e.constant.type
    let M := publicValuation V ds n s.model.normalize.M
    M cv.name vs ∈ˢ ConLeche.Expr.eval M (ConLeche.Level.assign cv.levelParams vs)
      ConLeche.σ₀ ConLeche.ρ₀ cv.type := by
  let ps := universeNames e.universes
  let cv := ci.toConstantVal
  let M := publicValuation V ds n s.model.normalize.M
  let f := internalName ds n
  let u := renameParams ps cv.levelParams
  have eq : ps.length = cv.levelParams.length := (universeNames_length _).trans len.symm
  have read (k : ConLeche.Name) (hk : k ∈ ps) :
      ConLeche.Level.assign cv.levelParams vs (u k) = ConLeche.Level.assign ps vs k := by
    have unchanged := assign_map u ps vs
      (fun p hp q hq same => renameParams_injective (universeNames_nodup _) nd eq hp hq same) k hk
    rwa [renameParams_map (universeNames_nodup _) eq] at unchanged
  have hs := (familyBounds h seen).1 e inside
  have writes : (term (declarationNames (inputNames ds) ps) id e.constant.type).allLevelParamsDefined ps = true :=
    termLevelsDefined _ _ _ (by simpa only [ps,universeNames_length] using hs.2.2)
  have semantic := PublicRename.Expr.eval_rename u (pinnedLiterals h n unprotected s.interprets.1)
    (readsAs_comp f s.model.normalize.M) _ _ ps read ConLeche.σ₀ _ ConLeche.ρ₀ writes
  change M e.constant.name vs ∈ˢ ConLeche.Expr.eval M (ConLeche.Level.assign ps vs)
    ConLeche.σ₀ ConLeche.ρ₀ (term (declarationNames (inputNames ds) ps) id e.constant.type)
  change s.model.normalize.M (f e.constant.name) vs ∈ˢ ConLeche.Expr.eval
    (fun key => s.model.normalize.M (f key)) (ConLeche.Level.assign ps vs)
    ConLeche.σ₀ ConLeche.ρ₀ (term (declarationNames (inputNames ds) ps) id e.constant.type)
  rw [← semantic]
  change s.model.normalize.M (f e.constant.name) vs ∈ˢ ConLeche.Expr.eval s.model.normalize.M
    (ConLeche.Level.assign cv.levelParams vs) ConLeche.σ₀ ConLeche.ρ₀
    (renameExpr f u (term (declarationNames (inputNames ds) ps) id e.constant.type))
  dsimp only [f,u,ps,cv]
  rw [familyEntryName h n seen inside,inputFamilyTerm_rename h n _ _ len,← ty]
  exact (s.model.normalize.const_ty _ _ hit vs (arity.trans len.symm)).2

private def familyRule (names : Names) (qs : List ConLeche.Name) (c : Constructor) :
    ConLeche.RecRule :=
  ⟨names.constant c.index,c.numFields,.plain,term (declarationNames names qs) id c.rhs⟩

private theorem unfired_eq_fields (rules : List ConLeche.RecRule) :
    rules.map ConLeche.RecRule.unfired =
      (rules.map (fun r => (r.ctor,r.nfields,r.rhs))).map (fun (n,k,r) => ⟨n,k,.plain,r⟩) := by
  simp only [List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro r _
  cases r
  rfl

private theorem modelOfFamilyRec (V : Type _) [ConLeche.SetTheory V] {ds Γ n a base}
    (s : HistoryModel V ds Γ n a base) (h : Admits ds Γ) (unprotected : NestedUnprotected ds) {b : Block}
    (seen : Declaration.family b ∈ ds) (read : FamilyIotaReads s.model.normalize n b)
    {m : Member} (hm : m ∈ b.members) :
    let arity := b.numUniverses + b.large.toNat
    let cv := inputValue (inputNames ds) m.recursor.name arity m.recursor.type
    let rules := m.ctors.map fun c => ⟨c.name,c.numFields,.plain,
      term (declarationNames (inputNames ds) cv.levelParams) id c.rhs⟩
    ConLeche.ModelOf (publicValuation V ds n s.model.normalize.M)
      (.recInfo cv (b.recPrefix+m.numIndices) b.recPrefix m.isK rules) := by
  obtain ⟨i,hi⟩ := List.getElem?_of_mem hm
  let e : Entry := ⟨m.recursor,.recursor i,b.numUniverses + b.large.toNat⟩
  have he : e ∈ b.entries := recEntry hi
  obtain ⟨ci,hit,nd,len,ty,-,shape⟩ := s.interprets.2.2.1 b seen e he
  cases ci <;> try contradiction
  case recInfo stored major pre k rs =>
    obtain ⟨member,atMember,preEq,majorIndex,isk,fields⟩ := shape
    have same := Option.some.inj (hi.symm.trans atMember)
    subst member
    subst pre major k
    let arity := b.numUniverses + b.large.toNat
    let cv := inputValue (inputNames ds) m.recursor.name arity m.recursor.type
    let ps := universeNames arity
    let qs := stored.levelParams
    let rules : List ConLeche.RecRule := m.ctors.map fun c => ⟨c.name,c.numFields,.plain,
      term (declarationNames (inputNames ds) cv.levelParams) id c.rhs⟩
    let f := internalName ds n
    let u := renameParams ps qs
    let wide := b.recPrefix + m.numIndices
    have key : stored.name = n.constant e.constant.index := ConLeche.Env.find?_name hit
    have cvEq := inputFamilyValue_rename h n seen he stored key len ty
    have ruleEq : rules.map (renameRecRule f u) = m.ctors.map (familyRule n qs) := by
      simp only [rules,List.map_map,Function.comp_def]
      apply List.map_congr_left
      intro c hc
      obtain ⟨j,hj⟩ := List.getElem?_of_mem hc
      have inside := ctorEntry hi hj
      change ConLeche.RecRule.mk (f c.name) c.numFields .plain
        (renameExpr f u (term (declarationNames (inputNames ds) ps) id c.rhs)) = familyRule n qs c
      have nameC : f c.name = n.constant c.index := familyEntryName h n seen inside
      have rhsC : renameExpr f u (term (declarationNames (inputNames ds) ps) id c.rhs) =
          term (declarationNames n qs) id c.rhs := inputFamilyTerm_rename h n arity qs len c.rhs
      rw [nameC,rhsC]
      rfl
    let record : ConLeche.ConstantInfo := .recInfo cv wide b.recPrefix m.isK rules
    have limits := familyBounds h seen
    have defined : LevelsDefined record := by
      refine ⟨termLevelsDefined _ _ _ (by simpa only [cv,inputValue,universeNames_length] using (limits.1 e he).2.2),?_⟩
      intro r hr
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hr
      apply termLevelsDefined
      simpa only [cv,inputValue,universeNames_length] using (limits.2 m hm c hc).2.2
    have align : ps.length = qs.length := (universeNames_length _).trans len.symm
    have inj : ParamsInj u record := by
      intro p hp q hq same
      exact renameParams_injective (universeNames_nodup arity) nd align hp hq same
    have eqPin : f ConLeche.eqName = ConLeche.eqName := internalNameProtected h n unprotected s.interprets.1 (by decide)
    apply (modelOf_rename u eqPin (pinnedLiterals h n unprotected s.interprets.1)
      (readsAs_comp f s.model.normalize.M) record defined inj).1
    change ConLeche.ModelOf s.model.normalize.M
      (.recInfo (renameConstantVal f u cv) wide b.recPrefix m.isK (rules.map (renameRecRule f u)))
    have cvEq' : renameConstantVal f u cv = stored := cvEq
    rw [cvEq',ruleEq]
    have storedAs : ConLeche.StoredAs (.recInfo stored wide b.recPrefix m.isK rs)
        (.recInfo stored wide b.recPrefix m.isK (m.ctors.map (familyRule n qs))) := by
      refine ⟨rfl,by intros; contradiction,?_,by intros; contradiction⟩
      intro cv' major' pre' k' rules' ciEq
      cases ciEq
      refine ⟨_,_,rfl,?_⟩
      rw [unfired_eq_fields rs,fields,List.map_map,List.map_map]
      rfl
    have atKey : s.env.find? stored.name = some (.recInfo stored wide b.recPrefix m.isK rs) :=
      key.symm ▸ hit
    apply PublicIotaBridge.modelOf_rec_of_storedAs s.model.normalize
      (ConLeche.eqReads_of_offBase s.model.normalize s.model.normalize_offBase)
      (c := .recInfo stored wide b.recPrefix m.isK (m.ctors.map (familyRule n qs))) atKey storedAs rfl
    intro k' rs' hall j r hr
    cases hall
    exact read m hm stored m.isK b.recPrefix wide rs hit j r hr

/-- All public records of an admitted block hold given semantic readings
of the stored recursor rules. Types and record alignment come from admission
and the stored family invariant. -/
theorem HistoryModel.modelOfPublicFamily (V : Type _) [ConLeche.SetTheory V] {ds Γ n a base}
    (s : HistoryModel V ds Γ n a base) (h : Admits ds Γ) (unprotected : NestedUnprotected ds) {b : Block}
    (seen : Declaration.family b ∈ ds) (read : FamilyIotaReads s.model.normalize n b)
    {ci : ConLeche.ConstantInfo} (output : ci ∈ (inputFamily (inputNames ds) b).constants) :
    ConLeche.ModelOf (publicValuation V ds n s.model.normalize.M) ci := by
  simp only [inputFamily,ConLeche.Declaration.constants,List.mem_append] at output
  rcases output with ((former | ctor) | recursor)
  · obtain ⟨m,hm,rfl⟩ := List.mem_map.mp former
    obtain ⟨i,hi⟩ := List.getElem?_of_mem hm
    have he := formerEntry hi
    obtain ⟨c,hit,nd,len,ty,_⟩ := s.interprets.2.2.1 b seen _ he
    intro vs hv
    exact ⟨modelOfFamilyType V s h unprotected seen he hit len nd ty vs
      (by simpa only [ConLeche.ConstantInfo.toConstantVal,inputValue,universeNames_length] using hv), trivial⟩
  · obtain ⟨m,hm,mapped⟩ := List.mem_flatMap.mp ctor
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp mapped
    obtain ⟨i,hi⟩ := List.getElem?_of_mem hm
    obtain ⟨j,hj⟩ := List.getElem?_of_mem hc
    have he := ctorEntry hi hj
    obtain ⟨c',hit,nd,len,ty,_⟩ := s.interprets.2.2.1 b seen _ he
    intro vs hv
    exact ⟨modelOfFamilyType V s h unprotected seen he hit len nd ty vs
      (by simpa only [ConLeche.ConstantInfo.toConstantVal,inputValue,universeNames_length] using hv), trivial⟩
  · obtain ⟨m,hm,rfl⟩ := List.mem_map.mp recursor
    exact modelOfFamilyRec V s h unprotected seen read hm

end VLean.TermAdmission
