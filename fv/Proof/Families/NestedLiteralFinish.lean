import ConLeche.Kernel.CheckDecl
import ConLeche.Verify.Inductives.IotaRead

/-!
The final public guards are finite syntax and lookup checks: projection
body scopes and the parts of each iota equation read through the minor
and through the constructor. They require no inference or conversion
oracle. These proof-side certificates do not assume declaration acceptance.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedLiteralFinish
open ConLeche

structure ProjectionLiteral (env : Env) (t : ProjTable) : Prop where
  bodies : t.bodies.size = t.numFields
  scopes : t.bodies.all (fun b => !b.hasFvar && b.allLevelParamsDefined t.levelParams &&
    b.constsResolve env && b.looseBVarsBounded (t.numParams+1)) = true
  former : (env.find? t.structName).isSome = true
  fresh : (env.findTable? t.structName).isNone = true

theorem projection_of_literal {env : Env} {t : ProjTable} (h : ProjectionLiteral env t) :
    checkStructProjTable (m := CheckM) t env = .ok () := by
  have scopes : t.bodies.size = t.numFields ∧ t.bodies.all (fun b => !b.hasFvar &&
      b.allLevelParamsDefined t.levelParams && b.constsResolve env &&
      b.looseBVarsBounded (t.numParams+1)) = true := ⟨h.bodies,h.scopes⟩
  unfold checkStructProjTable
  rw [ite_eq_left scopes]
  simp [h.former,h.fresh,pure,Except.pure]

theorem tables_of_literal {env : Env} : ∀ Q : List ProjTable,
    (∀ t ∈ Q, ProjectionLiteral env t) → checkBlockTables (m := CheckM) env Q = .ok ()
  | [], _ => rfl
  | t :: Q, h => by
    have head := projection_of_literal (h t (List.mem_cons_self ..))
    have tail := tables_of_literal Q (fun t ht => h t (List.mem_cons_of_mem _ ht))
    simp [checkBlockTables,head,tail,bind,Except.bind,pure,Except.pure]

structure RulePartsLiteral (find? : Name → Option ConstantInfo) (cv : ConstantVal)
    (major pre i : Nat) (rl : RecRule) : Prop where
  parts : ∃ cvj np nf parent minor ctor,
    iotaPartsOf cv major pre i rl = some minor ∧
    find? rl.ctor = some (.ctorInfo cvj np nf parent) ∧
    iotaPartsAt cvj np major pre rl = some ctor ∧
    iotaPartsRel find? cvj np cv rl minor ctor = true

theorem ruleReads_of_literal {find? : Name → Option ConstantInfo} {cv : ConstantVal}
    {major pre i : Nat} {rl : RecRule} (h : RulePartsLiteral find? cv major pre i rl) :
    ruleReadsB find? cv major pre i rl = true := by
  obtain ⟨cvj,np,nf,parent,minor,ctor,hminor,hfind,hctor,hsame⟩ := h.parts
  simp [ruleReadsB,hminor,hfind,hctor,hsame]

private theorem forM_ok {α : Type} (f : α → CheckM Unit) : ∀ xs : List α,
    (∀ x ∈ xs, f x = .ok ()) → xs.forM f = .ok ()
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.forM]
    rw [h x (List.mem_cons_self ..)]
    change xs.forM f = .ok ()
    exact forM_ok f xs (fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem recReads_of_literal {find? : Name → Option ConstantInfo} {cv : ConstantVal}
    {major pre : Nat} {k : Bool} (rs : List RecRule)
    (parts : ∀ i rl, rs[i]? = some rl → RulePartsLiteral find? cv major pre i rl) :
    recReadsOk find? (.recInfo cv major pre k rs) = .ok () := by
  unfold recReadsOk
  apply forM_ok
  intro item mem
  obtain ⟨rl,i⟩ := item
  have hit := List.mk_mem_zipIdx_iff_getElem?.mp mem
  have read := ruleReads_of_literal (parts i rl hit)
  simp [read,pure,Except.pure]

theorem blockReads_of_literal {find? : Name → Option ConstantInfo} {p : BlockShape}
    (parts : ∀ rc ∈ p.recs, ∀ i rl, rc.rules[i]? = some rl →
      RulePartsLiteral find? rc.cvR rc.mI rc.rP i {rl with fire := recFire p rc}) :
    blockReadsOk find? p = .ok () := by
  unfold blockReadsOk
  have all : ∀ (recs : List RecShape),
      (∀ rc ∈ recs, ∀ i rl, rc.rules[i]? = some rl →
        RulePartsLiteral find? rc.cvR rc.mI rc.rP i {rl with fire := recFire p rc}) →
      (blockRecs p recs).forM (recReadsOk find?) = .ok () := by
    intro recs
    induction recs with
    | nil => intro _; rfl
    | cons rc recs ih =>
      intro h
      have head := recReads_of_literal (find? := find?) (cv := rc.cvR) (major := rc.mI)
        (pre := rc.rP) (k := rc.isK) (rc.rules.map fun rl => {rl with fire := recFire p rc})
        (by
          intro i rl hit
          obtain ⟨before,hbefore,rfl⟩ := Option.map_eq_some_iff.mp (by simpa only [List.getElem?_map] using hit)
          exact h rc (List.mem_cons_self ..) i before hbefore)
      have tail := ih (fun rc hr => h rc (List.mem_cons_of_mem _ hr))
      change ((.recInfo rc.cvR rc.mI rc.rP rc.isK
        (rc.rules.map fun rl => {rl with fire := recFire p rc}) :: blockRecs p recs).forM
          (recReadsOk find?)) = .ok ()
      simp only [List.forM]
      rw [head]
      change (blockRecs p recs).forM (recReadsOk find?) = .ok ()
      exact tail
  exact all p.recs parts

theorem declaration_of_block {env out : Env} {block : List ConstantInfo} {np : Nat}
    {p : BlockShape} (params : indParamsOk np block = true) (read : readBlock np block = .ok p)
    (installed : checkBlock (pureOps .verified) env block p = .ok out)
    (parts : ∀ rc ∈ p.recs, ∀ i rl, rc.rules[i]? = some rl →
      RulePartsLiteral out.find? rc.cvR rc.mI rc.rP i {rl with fire := recFire p rc})
    (names : basisNamesOk (.indDecl block np) = true) :
    checkDecl .verified (pureOps .verified) [] env (.indDecl block np) = .ok out := by
  have reads := blockReads_of_literal parts
  simp [checkDecl,checkDeclKind,params,read,installed,reads,names,bind,Except.bind,pure,Except.pure]

end VLean.FamilySoundness.NestedLiteralFinish
