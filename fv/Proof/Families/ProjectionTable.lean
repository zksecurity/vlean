import ConLeche.Verify.Inductives.DirectGen
import ConLeche.Verify.EnvWF
import ConLeche.Kernel.Install

set_option autoImplicit false

namespace VLean.AdmissionSoundness
open ConLeche

-- Scope at a binder depth, factored per node for capture-avoiding substitution.
private def inScope (env : Env) (ps : List Name) (k : Nat) : ConLeche.Expr → Prop
  | .bvar i => i < k
  | .fvar .. => False
  | .sort u => u.allParamsDefined ps = true
  | .const n us => (env.find? n).isSome = true ∧ us.all (·.allParamsDefined ps) = true
  | .lit l => (ConLeche.Expr.lit l).constsResolve env = true
  | .app f a => inScope env ps k f ∧ inScope env ps k a
  | .lam t b | .forallE t b => inScope env ps k t ∧ inScope env ps (k+1) b
  | .letE t v b => inScope env ps k t ∧ inScope env ps k v ∧ inScope env ps (k+1) b
  | .proj n _ e => (env.find? n).isSome = true ∧ inScope env ps k e

private theorem scoped_iff (env : Env) (ps : List Name) (k : Nat) (e : ConLeche.Expr) :
    inScope env ps k e ↔ e.hasFvar = false ∧ e.allLevelParamsDefined ps = true ∧
      e.constsResolve env = true ∧ e.looseBVarsBounded k = true := by
  induction e generalizing k <;> simp only [inScope, *, ConLeche.Expr.hasFvar, ConLeche.Expr.allLevelParamsDefined,
    ConLeche.Expr.constsResolve, ConLeche.Expr.looseBVarsBounded, Bool.and_eq_true, Bool.or_eq_false_iff,
    decide_eq_true_eq] <;> grind

private theorem scopedLift {env : Env} {ps : List Name} (e : ConLeche.Expr) (k cut amount : Nat)
    (h : inScope env ps k e) : inScope env ps (k+amount) (e.liftLooseBVars amount cut) := by
  induction e generalizing k cut <;> simp only [inScope, ConLeche.Expr.liftLooseBVars] at *
  case bvar => split <;> simp only [inScope] <;> omega
  all_goals first | assumption | contradiction | solve | grind

private theorem scopedInst {env : Env} {ps : List Name} {xs : List ConLeche.Expr} {n : Nat}
    (vals : ∀ a ∈ xs, inScope env ps n a) (e : ConLeche.Expr) (d : Nat)
    (h : inScope env ps (xs.length+d) e) : inScope env ps (n+d) (e.instantiateLift xs d) := by
  induction e generalizing d <;> simp only [ConLeche.Expr.instantiateLift, inScope] at *
  case bvar j =>
    split
    · simp only [inScope]; omega
    · split
      · exact scopedLift _ n 0 d (vals _ (List.getElem_mem ..))
      · omega
  all_goals first | assumption | contradiction | solve | grind

private theorem stripScoped {env : Env} {ps : List Name} (n d : Nat) {e tail : ConLeche.Expr} {xs : List ConLeche.Expr}
    (h : e.stripPis n = some (xs,tail)) (wf : inScope env ps d e) :
    ∀ i dom, xs[i]? = some dom → inScope env ps (d+i) dom := by
  induction n generalizing e xs d with
  | zero =>
    simp only [ConLeche.Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]; simp
  | succ n ih =>
    cases e <;> simp [ConLeche.Expr.stripPis, Option.map_eq_some_iff] at h
    obtain ⟨ys,y,hrest,rfl,rfl⟩ := h
    intro i dom hi
    cases i with
    | zero => obtain rfl := Option.some.inj hi; simpa using wf.1
    | succ i =>
      have := ih (d+1) (by assumption) wf.2 i dom hi
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using this

-- The raw constructor type supplies all four scoping checks on the computed
-- table bodies. Only the constructor's references and its parent must resolve.
theorem projectionTableWF {env : Env} {ps : List Name} {parent ctor : Name} {np nf : Nat}
    {cty : ConLeche.Expr} {bs : Array ConLeche.Expr} (hit : structProjBodies parent np nf cty = some bs)
    (stored : (env.find? parent).isSome = true) (closed : cty.hasFvar = false)
    (levels : cty.allLevelParamsDefined ps = true) (reads : cty.constsResolve env = true)
    (bound : cty.looseBVarsBounded 0 = true) :
    TableWF env ⟨parent,ps,np,ctor,nf,bs⟩ := by
  have ⟨size,spec⟩ := structProjBodies_spec hit
  refine ⟨stored,size,?_⟩
  intro i body hi
  change bs[i]? = some body at hi
  obtain ⟨ilt,he⟩ := Array.getElem?_eq_some_iff.mp hi
  have ⟨ds,rest,dom,peel,get,sub⟩ := spec i (size ▸ ilt)
  have wf := stripScoped _ 0 peel ((scoped_iff env ps 0 cty).mpr ⟨closed,levels,reads,bound⟩) _ _ get
  let xs := (structProjPs np ++ (List.range i).map (structProjArgP parent)).reverse
  have hlen : xs.length = np+i := by simp [xs,structProjPs,Nat.add_comm]
  have vals : ∀ x ∈ xs, inScope env ps (np+1) x := by
    intro x hx
    have mem := List.mem_reverse.mp hx
    rcases List.mem_append.mp mem with hp | hf
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp hp
      simp only [inScope]; omega
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp hf
      exact ⟨stored,Nat.zero_lt_succ _⟩
  have sc := scopedInst vals dom 0 (by simpa [hlen] using wf)
  have be : bs.getD i default = body := by simp [Array.getD,ilt,he]
  rw [← be,sub]
  exact (scoped_iff ..).mp sc

theorem checkProjectionTable {env : Env} {t : ProjTable} (wf : TableWF env t)
    (fresh : env.findTable? t.structName = none) :
    checkStructProjTable (m := CheckM) t env = .ok () := by
  obtain ⟨parent,size,body⟩ := wf
  have ok : t.bodies.all (fun e => !e.hasFvar && e.allLevelParamsDefined t.levelParams &&
      e.constsResolve env && e.looseBVarsBounded (t.numParams+1)) = true := by
    apply Array.all_eq_true.mpr
    intro i hi
    have := body i _ (Array.getElem?_eq_getElem hi)
    simp_all
  simp [checkStructProjTable, size, parent, fresh, pure, Except.pure,
    bind, Except.bind]
  simpa only [← size] using ok

theorem pushedProjection {env : Env} {t : ProjTable} (stored : (env.find? t.structName).isSome)
    (i : Nat) :
    (env.pushDelta [] [t]).findProj? t.structName i =
      if i < t.numFields then some (t.entry i) else none := by
  simp [Env.findProj?,Env.findTable?,Env.pushDelta,stored]

end VLean.AdmissionSoundness
