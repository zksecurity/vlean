import Proof.CoreSoundness.RowViews
import Proof.CoreSoundness.BaseInduction
import Proof.CoreSoundness.Claims
import Proof.CoreSoundness.RuleObservations

set_option autoImplicit false
namespace VLean.CoreSoundness
open VLean.Core VLean.Core.StructureRows
open VLean.Core.Recursive (IotaData)

def FieldView (ds : ProjectionRows.Declarations) (c i : Nat) (major out : Expr) : Prop :=
  ∃ (k np nf q recFlag : Nat) (us : List Level) (args : List Expr),
    ds.ctorData k np nf q ∧ i < nf ∧
    -- added: a one-constructor family has constructor ordinal zero.
    ds.ctorOf k c 0 ∧ Spine major (.const k us) args ∧
    Get args (np + i) out ∧
    -- added: known restriction for indexed single-constructor families, which lack the indexed table law.
    ds.indData c np 0 1 recFlag ∧
    -- added: a constructor at the projected family type is saturated.
    args.length = np + nf ∧
    -- added: an admitted constructor shares its family's universe arity.
    us.length = ds.universeCount c

theorem fieldView {ds : ProjectionRows.Declarations} {c i : Nat} {e t : Expr} :
    CheckedField ds c i e t ↔ FieldView ds c i e t := by
  constructor
  · rintro ⟨k,p,f,j,q,us,args,cd,lt,co,sp,g,rfl,⟨flag,ind⟩,len,ar⟩
    exact ⟨k,p,f,q,flag,us,args,cd,lt,co,sp,g,ind,len,ar⟩
  · rintro ⟨k,p,f,q,flag,us,args,cd,lt,co,sp,g,ind,len,ar⟩
    exact ⟨k,p,f,0,q,us,args,cd,lt,co,sp,g,rfl,⟨flag,ind⟩,len,ar⟩

inductive ProjectionReduction (s : Environment) (ds : ProjectionRows.Declarations) : ProjectionRows.ReductionKind → Expr → Expr → Prop where
  | red_proj (c i : Nat) (x major out : Expr) (step : x = major ∨ Red s x major)
      (row : CheckedField ds c i major out) (closed : closedPair (.proj c i x) out) :
      ProjectionReduction s ds .field (.proj c i x) out
  | red_proj_string (c i : Nat) (x expanded major out : Expr) (str : String)
      (literal : x = .strLit str ∨ Red s x (.strLit str)) (expand : StringExpansion s str expanded)
      (step : expanded = major ∨ Red s expanded major) (row : CheckedField ds c i major out)
      (closed : closedPair (.proj c i x) out) : ProjectionReduction s ds .string (.proj c i x) out


inductive ProjectionTyping (s : Environment) (ds : ProjectionRows.Declarations) : Bool → Expr → Expr → Prop where
  | check_proj (c i : Nat) (x out : Expr) (row : ProjectionType s ds (Check s) (Infer s) (Red s) c i x out)
      (closed : closedPair (.proj c i x) out) : ProjectionTyping s ds true (.proj c i x) out
  | infer_proj (c i : Nat) (x out : Expr) (row : ProjectionType s ds (Infer s) (Infer s) (Red s) c i x out)
      (closed : closedPair (.proj c i x) out) : ProjectionTyping s ds false (.proj c i x) out


inductive IotaReduction (s : Environment) (ds : RecursorRows.Declarations) : Expr → Expr → Prop where
  | red_iota (e out : Expr) (w : RecursorRows.Row) (pre : RecursorRows.Prefix s ds e w)
      (step : w.major = w.reduced ∨ Red s w.major w.reduced) (pub : RecursorRows.Public s ds w)
      (succ : s.natOpClass w.ctorSlot = 15 → ∃ n, w.major = .natLit n)
      (ctor : RecursorRows.CtorSpine w) (fire : RecursorRows.Fire ds w out)
      -- added: certify the recursor telescope, constructor arity and positive family.
      (data : IotaData s ds w) (closed : closedPair e out) : IotaReduction s ds e out
  | red_iota_succ (e out safe : Expr) (w : RecursorRows.Row) (pre : RecursorRows.Prefix s ds e w)
      (step : w.major = w.reduced ∨ Red s w.major w.reduced) (pub : RecursorRows.Public s ds w)
      (succ : s.natOpClass w.ctorSlot = 15) (safety : NatSafe s w.reduced safe)
      (ctor : RecursorRows.CtorSpine w) (fire : RecursorRows.Fire ds w out)
      -- added: certify the recursor telescope, constructor arity and positive family.
      (data : IotaData s ds w) (closed : closedPair e out) : IotaReduction s ds e out
  | red_iota_string (e out expanded : Expr) (str : String) (w : RecursorRows.Row)
      (pre : RecursorRows.Prefix s ds e w) (literal : w.major = .strLit str ∨ Red s w.major (.strLit str))
      (expansion : StringExpansion s str expanded) (step : expanded = w.reduced ∨ Red s expanded w.reduced)
      (pub : RecursorRows.Public s ds w) (ctor : RecursorRows.CtorSpine w) (fire : RecursorRows.Fire ds w out)
      -- added: certify the recursor telescope, constructor arity and positive family.
      (data : IotaData s ds w) (closed : closedPair e out) : IotaReduction s ds e out


inductive StructureEquality (env : Environment) (ds : ProjectionRows.Declarations) : StructureRows.EqualityKind → Expr → Expr → Bool → Prop where
  -- rule.rs Rule::equality("struct"), rule/structure.rs Rule::structure_equality
  | defeq_struct (a b ta tb family : Expr) (ind k : Nat) (us : List Level) (params fields : List Expr)
      (strict mode : Bool) (head : DeltaFree env a) (constructor : Constructor ds b ind k us params fields)
      (leftType : Infer env a ta) (rightType : Infer env b tb) (types : ta ≠ tb → DefEq env ta tb strict)
      (projections : EtaFields (DefEq env) ind a false fields) (leftNormal : Normal env a 2) (rightNormal : Normal env b 2)
      -- added: expose the inferred type of the non-constructor side.
      (reduceType : ta = family ∨ Red env ta family)
      -- added: match its family, levels and parameters against the constructor spine.
      (familyHead : Spine family (.const ind us) params)
      -- added: check the family slot's universe arity.
      (arity : us.length = ds.universeCount ind)
      (output : DefEqOutput a b strict mode) : StructureEquality env ds .struct a b mode
  -- rule.rs Rule::equality("unit"), delta_free, defeq_optional, defeq_conclusion
  | defeq_unit (a b ty family other : Expr) (ind k q : Nat) (us : List Level) (params : List Expr)
      (strict mode : Bool) (leftHead : DeltaFree env a) (rightHead : DeltaFree env b)
      (arity : ds.universeCount ind = us.length) (head : Spine family (.const ind us) params)
      (ctor : ds.ctorOf k ind 0) (leftType : Infer env a ty) (step : ty = family ∨ Red env ty family)
      (decl : ds.indData ind params.length 0 1 0) (ctorData : ds.ctorData k params.length 0 q)
      (rightType : Infer env b other) (types : family ≠ other → DefEq env family other strict)
      (leftNormal : Normal env a 2) (rightNormal : Normal env b 2)
      -- added: a lambda at a Pi type needs full typing for unit comparison.
      (typedLambda : b.isLam = true → other.isPi = true → Check env b other)
      (output : DefEqOutput a b strict mode) : StructureEquality env ds .unit a b mode


inductive LiftReduction (source : Environment) : Expr → Expr → Prop where
  | red_quot_lift (w : QuotientRows.Row) (u v : Level) (e out : Expr)
      (recHead : QuotientRows.Head source w.elim w.recProvider .lift)
      (ctorHead : QuotientRows.Head source w.ctor w.ctorProvider .mk)
      (arity : w.first = [u])
      (levels : w.first = w.ctorLevels ∨ LevelEqArray w.first w.ctorLevels)
      (params : QuotientRows.Parameters (DefEq source) w)
      (fire : QuotientRows.Fire (Red source) w (w.first ++ [v]) 5 e out)
      -- added: certify positivity, or check the representative against the eliminator's carrier.
      (representative : Pos u ∨ ∃ a t, Get w.prefix 0 a ∧ Check source w.x t ∧
        (t ≠ a → DefEq source t a true))
      (closed : closedPair e out) : LiftReduction source e out


inductive IotaKReduction (s : Environment) (ds : RecursorRows.Declarations) : Expr → Expr → Prop where
  | red_iota_k (e out : Expr) (w : RecursorRows.Row) (pre : RecursorRows.Prefix s ds e w)
      (pub : RecursorRows.Public s ds w) (ctor : RecursorRows.CtorSpine w)
      (recK : ds.recK w.recSlot (w.ctorPrefix ++ w.fields).length w.provider) (first : w.item = 0)
      (ty family : Expr) (c : Nat) (is : List Expr) (type : Infer s w.major ty)
      (step : ty = family ∨ Red s ty family) (eq : w.major ≠ w.reduced → DefEq s w.major w.reduced true)
      (ind : ds.isInd c = true) (ord : ds.ctorOf w.ctorSlot c 0)
      (head : Spine family (.const c w.ctorLevels) ((w.ctorPrefix ++ w.fields) ++ is))
      (indices : is.length = w.indices.length) (noFields : w.fields.length = 0)
      (fire : RecursorRows.Fire ds w out)
      -- added: the constructor prefix contains exactly its parameters.
      (q : Nat) (data : ds.ctorData w.ctorSlot w.ctorPrefix.length w.fields.length q)
      -- added: the stored recursor type has binders through the major position.
      (rt rest : Expr) (decl : s.constType w.recSlot w.levels.length rt w.provider)
      (tele : PiTail rt (w.prefix.length + w.indices.length + 1) rest)
      -- added: certify that the inferred type of the original major inhabits Prop.
      (sort : Expr) (inferProp : Infer s ty sort) (prop : ∃ l, (sort = .sort l ∨ Red s sort (.sort l)) ∧ l.isZero = true)
      (closed : closedPair e out) : IotaKReduction s ds e out


inductive EtaFabrication (s : Environment) (ds : ProjectionRows.Declarations) : Expr → Expr → Prop where
  | eta_major (a b ty family : Expr) (ind k : Nat) (us : List Level) (params fields : List Expr)
      (constructor : StructureRows.Constructor ds b ind k us params fields)
      (head : Spine family (.const ind us) params) (type : Infer s a ty) (step : ty = family ∨ Red s ty family)
      (projections : StructureRows.EtaFields (DefEq s) ind a true fields)
      (data : StructureRows.EtaData (Infer s) (Red s) family)
      -- added: the fabricated constructor uses the universe arity of the structure family.
      (arity : us.length = ds.universeCount ind) : EtaFabrication s ds a b

inductive IotaEtaReduction (s : Environment) (ds : RecursorRows.Declarations) : Expr → Expr → Prop where
  | red_iota_eta (e out eta : Expr) (w : RecursorRows.Row) (pre : RecursorRows.Prefix s ds e w)
      (step : w.major = eta ∨ Red s w.major eta) (expansion : EtaFabrication s ds.toDeclarations eta w.reduced)
      (neutral : Stuck s eta true) (pub : RecursorRows.Public s ds w) (ctor : RecursorRows.CtorSpine w)
      (fire : RecursorRows.Fire ds w out)
      -- added: use the same recursor telescope, constructor arity and positive-family checks as red_iota.
      (data : IotaData s ds w) (closed : closedPair e out) : IotaEtaReduction s ds e out


end VLean.CoreSoundness
