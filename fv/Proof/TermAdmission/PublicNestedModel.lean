import Proof.Families.NestedRelaxedBounds
import Proof.TermAdmission.PublicHistoryModel

/-!
The public records of a nested block, as emitted by `inputNested`, hold in the renamed,
normalized model. As for a family block (`PublicFamilyModel`), the new facts are proved from
the checked stored entries (`StoredNested`) and from the semantic readings of the stored
recursor rules (`NestedIotaReads`); neither is part of `HistoryModel` or `Interprets`.

* Formers, constructors and recursors of the original block are stored under their internal
  names, with the exact input type.
* Every recursor of `p.recursors`, original or auxiliary, is stored with the nested prefix
  `p.recPrefix`, no `K`, and one rule per public rule record. A rule names the constructor
  `n.constant row.ctor`; for an auxiliary this is the earlier source constructor it reuses.
* The names of the entries of a nested block are history entries, so `internalNameAt` applies;
  a rule's constructor key is an arbitrary index, handled by `internalName_inputName`.
-/

set_option autoImplicit false
namespace VLean.TermAdmission
open Core Core.Admission Core.Families CoreSoundness PublicRename
open ConLeche.SetTheory ConLeche.Model ConLeche.Sem

/-! ## The stored invariant and the semantic reading -/

/-- The checked stored entries of a nested block. Original formers and constructors have the
shape of a family block's; every recursor of `p.recursors` is stored at the nested prefix, and
each rule names its constructor by the history index recorded in the rule. -/
structure StoredNested (n : Names) (E : ConLeche.Env) (p : Nested.PublicBlock) : Prop where
  formers : ∀ (i : Nat) m, p.original.members[i]? = some m →
    ∃ cv caps, E.find? (n.constant m.former.index) = some (.indInfo cv caps) ∧
      cv.levelParams.Nodup ∧ cv.levelParams.length = p.original.numUniverses ∧
      cv.type = term (declarationNames n cv.levelParams) id m.former.type ∧
      cv.levelParams = familyFormals p.original.numUniverses ∧
      caps.all = p.original.members.map (fun x => n.constant x.former.index) ∧
      caps.nparams = p.original.numParams ∧ caps.ctors = m.ctors.map (fun x => n.constant x.index)
  constructors : ∀ (i j : Nat) m c, p.original.members[i]? = some m → m.ctors[j]? = some c →
    ∃ cv np nf parent, E.find? (n.constant c.index) = some (.ctorInfo cv np nf parent) ∧
      cv.levelParams.Nodup ∧ cv.levelParams.length = p.original.numUniverses ∧
      cv.type = term (declarationNames n cv.levelParams) id c.type ∧
      cv.levelParams = familyFormals p.original.numUniverses ∧
      np = p.original.numParams ∧ nf = c.numFields ∧ parent = n.constant m.former.index
  recursors : ∀ r ∈ p.recursors,
    ∃ cv major pre k rs, E.find? (n.constant r.constant.index) = some (.recInfo cv major pre k rs) ∧
      cv.levelParams.Nodup ∧
      cv.levelParams.length = p.original.numUniverses + p.original.large.toNat ∧
      cv.type = term (declarationNames n cv.levelParams) id r.constant.type ∧
      pre = p.recPrefix ∧ major = pre + r.numIndices ∧ k = false ∧
      rs.map (fun x => (x.ctor, x.nfields, x.rhs)) = r.rules.map (fun row =>
        (n.constant row.ctor, row.numFields, term (declarationNames n cv.levelParams) id row.rhs))

/-- Semantic readings of the stored equations of every recursor of a nested block, original
and auxiliary, at the model used for the public result. -/
def NestedIotaReads {V : Type _} [ConLeche.SetTheory V] {E : ConLeche.Env}
    (m : EnvModel V E) (n : Names) (p : Nested.PublicBlock) : Prop :=
  ∀ r ∈ p.recursors, ∀ cv k pre major rules,
    E.find? (n.constant r.constant.index) = some (.recInfo cv major pre k rules) →
    ∀ i rl, rules[i]? = some rl → PublicIotaBridge.IotaRead m.M E.find? cv major pre i rl

theorem StoredNested.keep {n : Names} {E F : ConLeche.Env} {p : Nested.PublicBlock}
    (s : StoredNested n E p) (keep : Keeps E F) : StoredNested n F p where
  formers i m hm := by
    obtain ⟨cv,caps,hit,rest⟩ := s.formers i m hm
    exact ⟨cv,caps,keep _ _ hit,rest⟩
  constructors i j m c hm hc := by
    obtain ⟨cv,np,nf,parent,hit,rest⟩ := s.constructors i j m c hm hc
    exact ⟨cv,np,nf,parent,keep _ _ hit,rest⟩
  recursors r hr := by
    obtain ⟨cv,major,pre,k,rs,hit,rest⟩ := s.recursors r hr
    exact ⟨cv,major,pre,k,rs,keep _ _ hit,rest⟩

/-- Reading an already modeled nested block's equations is stable as later declarations
extend the environment and preserve its interpretation. -/
theorem NestedIotaReads.extend {V : Type _} [ConLeche.SetTheory V]
    {E F : ConLeche.Env} {m : EnvModel V E} {m' : EnvModel V F} {n : Names} {p : Nested.PublicBlock}
    (read : NestedIotaReads m n p) (stored : StoredNested n E p)
    (keep : Keeps E F) (agree : AgreeOn E m.M m'.M) :
    NestedIotaReads m' n p := by
  intro r hr cv k pre major rules found i rule active
  obtain ⟨cv0,major0,pre0,k0,rs0,atOld,_⟩ := stored.recursors r hr
  have hit := keep _ _ atOld
  have oldEq := Option.some.inj (hit.symm.trans found)
  cases oldEq
  exact PublicIotaBridge.IotaRead.extend
    (read r hr _ _ _ _ _ atOld i rule active) keep agree m.wf atOld (List.mem_of_getElem? active)

theorem NestedIotaReads.extendNormalized {V : Type _} [ConLeche.SetTheory V]
    {E F : ConLeche.Env} {m : EnvModel V E} {m' : EnvModel V F} {n : Names} {p : Nested.PublicBlock}
    (read : NestedIotaReads m.normalize n p) (stored : StoredNested n E p)
    (keep : Keeps E F) (agree : AgreeOn E m.M m'.M) :
    NestedIotaReads m'.normalize n p := by
  apply read.extend stored keep
  intro key present
  obtain ⟨ci,loc⟩ := Option.isSome_iff_exists.mp present
  have next := Option.isSome_iff_exists.mpr ⟨ci,keep _ _ loc⟩
  exact (m.normalize_agree key present).symm.trans
    ((agree key present).trans (m'.normalize_agree key next))

/-! ## Names, bounds and the renaming of input terms -/

private theorem nestedFormerMem {p : Nested.PublicBlock} {m : Member} {i : Nat}
    (hit : p.original.members[i]? = some m) : m.former ∈ p.constants :=
  List.mem_append_left _ (List.mem_map.mpr ⟨⟨m.former,.former i,p.original.numUniverses⟩,
    List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr
      ⟨(m,i),List.mk_mem_zipIdx_iff_getElem?.mpr hit,rfl⟩)),rfl⟩)

private theorem nestedCtorMem {p : Nested.PublicBlock} {m : Member} {c : Constructor} {i j : Nat}
    (mem : p.original.members[i]? = some m) (hit : m.ctors[j]? = some c) :
    c.toConstant ∈ p.constants :=
  List.mem_append_left _ (List.mem_map.mpr ⟨⟨c.toConstant,.ctor i j,p.original.numUniverses⟩,
    List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨(m,i),List.mk_mem_zipIdx_iff_getElem?.mpr mem,List.mem_map.mpr
        ⟨(c,j),List.mk_mem_zipIdx_iff_getElem?.mpr hit,rfl⟩⟩)),rfl⟩)

private theorem nestedRecursorMem {p : Nested.PublicBlock} {r : Nested.RecursorRecord}
    (hr : r ∈ p.recursors) : r.constant ∈ p.constants := by
  unfold Nested.PublicBlock.recursors at hr
  rcases List.mem_append.mp hr with original | auxiliary
  · obtain ⟨m,hm,rfl⟩ := List.mem_map.mp original
    obtain ⟨i,hi⟩ := List.getElem?_of_mem hm
    exact List.mem_append_left _ (List.mem_map.mpr ⟨⟨m.recursor,.recursor i,
      p.original.numUniverses+p.original.large.toNat⟩,
      List.mem_append_right _ (List.mem_map.mpr
        ⟨(m,i),List.mk_mem_zipIdx_iff_getElem?.mpr hi,rfl⟩),rfl⟩)
  · exact List.mem_append_right _ (List.mem_map_of_mem auxiliary)

private theorem nestedConstantName {ds Γ} (h : Admits ds Γ) (n : Names) {p : Nested.PublicBlock}
    (seen : Declaration.nested p ∈ ds) {c : Constant} (inside : c ∈ p.constants) :
    internalName ds n c.name = n.constant c.index :=
  internalNameAt h n (List.mem_flatMap.mpr
    ⟨.nested p,seen,List.mem_map_of_mem (f := fun x : Constant => (x.index,x.name)) inside⟩)

/-- The public syntax bounds of the stored types and rules of an admitted nested block. -/
private theorem nestedBounds {ds Γ p} (h : Admits ds Γ) (seen : Declaration.nested p ∈ ds) :
    (∀ m ∈ p.original.members, exprLpb m.former.type ≤ p.original.numUniverses) ∧
    (∀ k ∈ p.original.constructors, exprLpb k.constant.type ≤ p.original.numUniverses) ∧
    (∀ r ∈ p.recursors, exprLpb r.constant.type ≤ p.original.numUniverses + p.original.large.toNat ∧
      ∀ item ∈ r.rules, exprLpb item.rhs ≤ p.original.numUniverses + p.original.large.toNat) := by
  induction h with
  | empty => contradiction
  | point _ _ _ ih | quotient _ _ _ ih =>
    exact ih ((List.mem_cons.mp seen).resolve_left (by intro eq; cases eq))
  | family _ _ _ _ _ ih =>
    exact ih ((List.mem_cons.mp seen).resolve_left (by intro eq; cases eq))
  | nested _ _ _ step ih =>
    rcases List.mem_cons.mp seen with eq | earlier
    · obtain rfl := Declaration.nested.inj eq
      exact ⟨fun m hm => (FamilySoundness.NestedRelaxedBounds.formerSyntax step hm).2.2,
        fun k hk => (FamilySoundness.NestedRelaxedBounds.constructorSyntax step hk).2.2,
        fun r hr => ⟨(FamilySoundness.NestedRelaxedBounds.recursorSyntax step hr).1.2.2,
          fun item hi => ((FamilySoundness.NestedRelaxedBounds.recursorSyntax step hr).2 item hi).2.2⟩⟩
    · exact ih earlier

private theorem nestedTerm_rename {ds Γ} (h : Admits ds Γ) (n : Names)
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

private theorem nestedValue_rename {ds Γ} (h : Admits ds Γ) (n : Names)
    {idx : Nat} {name : ConLeche.Name} {arity : Nat} {ty : Expr}
    (cv : ConLeche.ConstantVal) (key : cv.name = n.constant idx)
    (named : internalName ds n name = n.constant idx)
    (len : cv.levelParams.length = arity)
    (tyEq : cv.type = term (declarationNames n cv.levelParams) id ty) :
    renameConstantVal (internalName ds n) (renameParams (universeNames arity) cv.levelParams)
      (inputValue (inputNames ds) name arity ty) = cv := by
  have ps := renameParams_map (universeNames_nodup arity)
    ((universeNames_length arity).trans len.symm)
  simp only [renameConstantVal,inputValue,named,ps,nestedTerm_rename h n _ _ len,← key,← tyEq]

/-- The type of a stored entry is a member of its public denotation. -/
private theorem nestedTypeMember (V : Type _) [ConLeche.SetTheory V] {ds Γ n a base}
    (s : HistoryModel V ds Γ n a base) (h : Admits ds Γ) (unprotected : NestedUnprotected ds)
    {idx : Nat} {name : ConLeche.Name} {arity : Nat} {ty : Expr}
    (named : internalName ds n name = n.constant idx) (bound : exprLpb ty ≤ arity)
    {ci : ConLeche.ConstantInfo} (hit : s.env.find? (n.constant idx) = some ci)
    (len : ci.toConstantVal.levelParams.length = arity) (nd : ci.toConstantVal.levelParams.Nodup)
    (tyEq : ci.toConstantVal.type = term (declarationNames n ci.toConstantVal.levelParams) id ty)
    (vs : List Nat) (hv : vs.length = arity) :
    let cv := inputValue (inputNames ds) name arity ty
    let M := publicValuation V ds n s.model.normalize.M
    M cv.name vs ∈ˢ ConLeche.Expr.eval M (ConLeche.Level.assign cv.levelParams vs)
      ConLeche.σ₀ ConLeche.ρ₀ cv.type := by
  let ps := universeNames arity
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
  have writes : (term (declarationNames (inputNames ds) ps) id ty).allLevelParamsDefined ps = true :=
    termLevelsDefined _ _ _ (by simpa only [ps,universeNames_length] using bound)
  have semantic := PublicRename.Expr.eval_rename u (pinnedLiterals h n unprotected s.interprets.1)
    (readsAs_comp f s.model.normalize.M) _ _ ps read ConLeche.σ₀ _ ConLeche.ρ₀ writes
  change M name vs ∈ˢ ConLeche.Expr.eval M (ConLeche.Level.assign ps vs)
    ConLeche.σ₀ ConLeche.ρ₀ (term (declarationNames (inputNames ds) ps) id ty)
  change s.model.normalize.M (f name) vs ∈ˢ ConLeche.Expr.eval
    (fun key => s.model.normalize.M (f key)) (ConLeche.Level.assign ps vs)
    ConLeche.σ₀ ConLeche.ρ₀ (term (declarationNames (inputNames ds) ps) id ty)
  rw [← semantic]
  change s.model.normalize.M (f name) vs ∈ˢ ConLeche.Expr.eval s.model.normalize.M
    (ConLeche.Level.assign cv.levelParams vs) ConLeche.σ₀ ConLeche.ρ₀
    (renameExpr f u (term (declarationNames (inputNames ds) ps) id ty))
  dsimp only [f,u,ps,cv]
  rw [named,nestedTerm_rename h n _ _ len,← tyEq]
  exact (s.model.normalize.const_ty _ _ hit vs (hv.trans len.symm)).2

/-! ## One record at a time -/

private def nestedRule (names : Names) (qs : List ConLeche.Name) (row : Nested.RuleRecord) :
    ConLeche.RecRule :=
  ⟨names.constant row.ctor,row.numFields,.plain,term (declarationNames names qs) id row.rhs⟩

private theorem nestedUnfired_eq_fields (rules : List ConLeche.RecRule) :
    rules.map ConLeche.RecRule.unfired =
      (rules.map (fun r => (r.ctor,r.nfields,r.rhs))).map (fun (n,k,r) => ⟨n,k,.plain,r⟩) := by
  simp only [List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro r _
  cases r
  rfl

/-- A former of a nested block holds in the public model. -/
theorem HistoryModel.modelOfNestedFormer (V : Type _) [ConLeche.SetTheory V] {ds Γ n a base}
    (s : HistoryModel V ds Γ n a base) (h : Admits ds Γ) (unprotected : NestedUnprotected ds)
    {p : Nested.PublicBlock} (seen : Declaration.nested p ∈ ds)
    (stored : StoredNested n s.env p) {i : Nat} {m : Member} (hi : p.original.members[i]? = some m)
    (caps : ConLeche.IndCaps) :
    ConLeche.ModelOf (publicValuation V ds n s.model.normalize.M)
      (.indInfo (inputValue (inputNames ds) m.former.name p.original.numUniverses m.former.type) caps) := by
  obtain ⟨cv,_,hit,nd,len,ty,_⟩ := stored.formers i m hi
  intro vs hv
  exact ⟨nestedTypeMember V s h unprotected (nestedConstantName h n seen (nestedFormerMem hi))
    ((nestedBounds h seen).1 m (List.mem_of_getElem? hi)) hit len nd ty vs
    (by simpa only [ConLeche.ConstantInfo.toConstantVal,inputValue,universeNames_length] using hv),
    trivial⟩


/-- A constructor of a nested block holds in the public model. -/
theorem HistoryModel.modelOfNestedConstructor (V : Type _) [ConLeche.SetTheory V] {ds Γ n a base}
    (s : HistoryModel V ds Γ n a base) (h : Admits ds Γ) (unprotected : NestedUnprotected ds)
    {p : Nested.PublicBlock} (seen : Declaration.nested p ∈ ds)
    (stored : StoredNested n s.env p) {i j : Nat} {m : Member} {c : Constructor}
    (hi : p.original.members[i]? = some m) (hj : m.ctors[j]? = some c) (np nf : Nat) (parent : ConLeche.Name) :
    ConLeche.ModelOf (publicValuation V ds n s.model.normalize.M)
      (.ctorInfo (inputValue (inputNames ds) c.name p.original.numUniverses c.type) np nf parent) := by
  obtain ⟨cv,_,_,_,hit,nd,len,ty,_⟩ := stored.constructors i j m c hi hj
  have ctors : (⟨c.toConstant,.ctor i j,p.original.numUniverses⟩ : Entry) ∈ p.original.constructors :=
    List.mem_flatMap.mpr
      ⟨(m,i),List.mk_mem_zipIdx_iff_getElem?.mpr hi,List.mem_map.mpr
        ⟨(c,j),List.mk_mem_zipIdx_iff_getElem?.mpr hj,rfl⟩⟩
  intro vs hv
  exact ⟨nestedTypeMember V s h unprotected (nestedConstantName h n seen (nestedCtorMem hi hj))
    ((nestedBounds h seen).2.1 _ ctors) hit len nd ty vs
    (by simpa only [ConLeche.ConstantInfo.toConstantVal,inputValue,universeNames_length] using hv),
    trivial⟩

/-- A recursor of a nested block, original or auxiliary, holds in the public model once its
stored equations are read semantically. -/
theorem HistoryModel.modelOfNestedRecursor (V : Type _) [ConLeche.SetTheory V] {ds Γ n a base}
    (s : HistoryModel V ds Γ n a base) (h : Admits ds Γ) (unprotected : NestedUnprotected ds)
    {p : Nested.PublicBlock} (seen : Declaration.nested p ∈ ds)
    (stored : StoredNested n s.env p) (read : NestedIotaReads s.model.normalize n p)
    {r : Nested.RecursorRecord} (hr : r ∈ p.recursors) :
    let arity := p.original.numUniverses + p.original.large.toNat
    let cv := inputValue (inputNames ds) r.constant.name arity r.constant.type
    let rules := r.rules.map fun row => ⟨(inputNames ds).constant row.ctor,row.numFields,.plain,
      term (declarationNames (inputNames ds) cv.levelParams) id row.rhs⟩
    ConLeche.ModelOf (publicValuation V ds n s.model.normalize.M)
      (.recInfo cv (p.recPrefix + r.numIndices) p.recPrefix false rules) := by
  obtain ⟨cvs,major,pre,k,rs,hit,nd,len,ty,preEq,majorEq,kEq,fields⟩ := stored.recursors r hr
  subst preEq majorEq kEq
  let arity := p.original.numUniverses + p.original.large.toNat
  let cv := inputValue (inputNames ds) r.constant.name arity r.constant.type
  let ps := universeNames arity
  let qs := cvs.levelParams
  let rules : List ConLeche.RecRule := r.rules.map fun row => ⟨(inputNames ds).constant row.ctor,row.numFields,.plain,
    term (declarationNames (inputNames ds) cv.levelParams) id row.rhs⟩
  let f := internalName ds n
  let u := renameParams ps qs
  let wide := p.recPrefix + r.numIndices
  have key : cvs.name = n.constant r.constant.index := ConLeche.Env.find?_name hit
  have named := nestedConstantName h n seen (nestedRecursorMem hr)
  have cvEq := nestedValue_rename h n cvs key named len ty
  have ruleEq : rules.map (renameRecRule f u) = r.rules.map (nestedRule n qs) := by
    simp only [rules,List.map_map,Function.comp_def]
    apply List.map_congr_left
    intro row _
    change ConLeche.RecRule.mk (f ((inputNames ds).constant row.ctor)) row.numFields .plain
      (renameExpr f u (term (declarationNames (inputNames ds) ps) id row.rhs)) = nestedRule n qs row
    have nameC : f ((inputNames ds).constant row.ctor) = n.constant row.ctor :=
      internalName_inputName h n row.ctor
    have rhsC : renameExpr f u (term (declarationNames (inputNames ds) ps) id row.rhs) =
        term (declarationNames n qs) id row.rhs := nestedTerm_rename h n arity qs len row.rhs
    rw [nameC,rhsC]
    rfl
  let record : ConLeche.ConstantInfo := .recInfo cv wide p.recPrefix false rules
  have limits := nestedBounds h seen
  have defined : LevelsDefined record := by
    refine ⟨termLevelsDefined _ _ _ (by
      simpa only [cv,inputValue,universeNames_length] using (limits.2.2 r hr).1),?_⟩
    intro rl hrl
    obtain ⟨row,hrow,rfl⟩ := List.mem_map.mp hrl
    apply termLevelsDefined
    simpa only [cv,inputValue,universeNames_length] using (limits.2.2 r hr).2 row hrow
  have align : ps.length = qs.length := (universeNames_length _).trans len.symm
  have inj : ParamsInj u record := by
    intro q hq q' hq' same
    exact renameParams_injective (universeNames_nodup arity) nd align hq hq' same
  have eqPin : f ConLeche.eqName = ConLeche.eqName :=
    internalNameProtected h n unprotected s.interprets.1 (by decide)
  apply (modelOf_rename u eqPin (pinnedLiterals h n unprotected s.interprets.1)
    (readsAs_comp f s.model.normalize.M) record defined inj).1
  change ConLeche.ModelOf s.model.normalize.M
    (.recInfo (renameConstantVal f u cv) wide p.recPrefix false (rules.map (renameRecRule f u)))
  have cvEq' : renameConstantVal f u cv = cvs := cvEq
  rw [cvEq',ruleEq]
  have storedAs : ConLeche.StoredAs (.recInfo cvs wide p.recPrefix false rs)
      (.recInfo cvs wide p.recPrefix false (r.rules.map (nestedRule n qs))) := by
    refine ⟨rfl,by intros; contradiction,?_,by intros; contradiction⟩
    intro cv' major' pre' k' rules' ciEq
    cases ciEq
    refine ⟨_,_,rfl,?_⟩
    rw [nestedUnfired_eq_fields rs,fields,List.map_map,List.map_map]
    rfl
  have atKey : s.env.find? cvs.name = some (.recInfo cvs wide p.recPrefix false rs) :=
    key.symm ▸ hit
  apply PublicIotaBridge.modelOf_rec_of_storedAs s.model.normalize
    (ConLeche.eqReads_of_offBase s.model.normalize s.model.normalize_offBase)
    (c := .recInfo cvs wide p.recPrefix false (r.rules.map (nestedRule n qs))) atKey storedAs rfl
  intro k' rs' hall j rl hrl
  cases hall
  exact read r hr cvs false p.recPrefix wide rs hit j rl hrl

/-- All public records of an admitted nested block hold, given its stored entries and the
semantic readings of its stored recursor rules. -/
theorem HistoryModel.modelOfPublicNested (V : Type _) [ConLeche.SetTheory V] {ds Γ n a base}
    (s : HistoryModel V ds Γ n a base) (h : Admits ds Γ) (unprotected : NestedUnprotected ds)
    {p : Nested.PublicBlock} (seen : Declaration.nested p ∈ ds)
    (stored : StoredNested n s.env p) (read : NestedIotaReads s.model.normalize n p)
    {ci : ConLeche.ConstantInfo} (output : ci ∈ (inputNested (inputNames ds) p).constants) :
    ConLeche.ModelOf (publicValuation V ds n s.model.normalize.M) ci := by
  simp only [inputNested,ConLeche.Declaration.constants,List.mem_append] at output
  rcases output with ((former | ctor) | recursor)
  · obtain ⟨m,hm,rfl⟩ := List.mem_map.mp former
    obtain ⟨i,hi⟩ := List.getElem?_of_mem hm
    exact s.modelOfNestedFormer V h unprotected seen stored hi _
  · obtain ⟨m,hm,mapped⟩ := List.mem_flatMap.mp ctor
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp mapped
    obtain ⟨i,hi⟩ := List.getElem?_of_mem hm
    obtain ⟨j,hj⟩ := List.getElem?_of_mem hc
    exact s.modelOfNestedConstructor V h unprotected seen stored hi hj _ _ _
  · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp recursor
    exact s.modelOfNestedRecursor V h unprotected seen stored read hr

/-- The public records of a modeled history with nested blocks. Compared with
`HistoryModel.toPublic`, the nested blocks supply their stored entries and recursor
readings in place of the exclusion of nested steps. -/
theorem HistoryModel.toPublicNested (V : Type _) [ConLeche.SetTheory V] {ds Γ n a base}
    (s : HistoryModel V ds Γ n a base) (h : Admits ds Γ) (unprotected : NestedUnprotected ds)
    (read : ∀ b, Declaration.family b ∈ ds → FamilyIotaReads s.model.normalize n b)
    (stored : ∀ p, Declaration.nested p ∈ ds → StoredNested n s.env p)
    (readNested : ∀ p, Declaration.nested p ∈ ds → NestedIotaReads s.model.normalize n p) :
    ConLeche.IsModel V (publicValuation V ds n s.model.normalize.M)
      (· ∈ ConLeche.constantsOf (translate ds)) := by
  intro ci record
  obtain ⟨d,out,contains⟩ := List.mem_flatMap.mp record
  obtain ⟨src,mem,rfl⟩ := List.mem_map.mp out
  have seen := List.mem_reverse.mp mem
  cases src with
  | point p => exact s.modelOfPublicPoint V h unprotected seen contains
  | quotient q => exact s.modelOfPublicQuotient V h unprotected seen contains
  | family b => exact s.modelOfPublicFamily V h unprotected seen (read _ seen) contains
  | nested p => exact s.modelOfPublicNested V h unprotected seen (stored p seen) (readNested p seen) contains

/-- Stored nested records and their rule readings are carried separately
from the proof-internal invariant used by the already covered arms. -/
def HistoryModel.NestedReady {V : Type _} [ConLeche.SetTheory V] {ds Γ n a base}
    (s : HistoryModel V ds Γ n a base) : Prop :=
  ∀ p, Declaration.nested p ∈ ds → StoredNested n s.env p ∧ NestedIotaReads s.model.normalize n p

theorem HistoryModel.NestedReady.cons {V : Type _} [ConLeche.SetTheory V] {ds Γ n a a' base}
    {s : HistoryModel V ds Γ n a base} (ready : s.NestedReady)
    {d : Declaration} {after : Families.Context} {s' : HistoryModel V (d::ds) after n a' base}
    (keep : Keeps s.env s'.env) (agree : ConLeche.Sem.AgreeOn s.env s.model.M s'.model.M)
    (current : ∀ p, Declaration.nested p = d →
      StoredNested n s'.env p ∧ NestedIotaReads s'.model.normalize n p) : s'.NestedReady := by
  intro p mem
  rcases List.mem_cons.mp mem with now | prior
  · exact current p now
  · obtain ⟨stored,read⟩ := ready p prior
    exact ⟨stored.keep keep,read.extendNormalized stored keep agree⟩

end VLean.TermAdmission
