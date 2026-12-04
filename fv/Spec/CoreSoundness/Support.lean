import Spec.CoreSoundness.LevelEvaluation
import Spec.Rules.StructureRows
import Spec.Rules.RecursorRows

set_option autoImplicit false
namespace VLean.CoreSoundness
open VLean.Core

-- Consequences of individual level, substitution, telescope, eta and RHS-construction buses.
structure SupportClaims (source : Environment) (names : Names) (env : ConLeche.Env)
    (V : Type _) [ConLeche.SetTheory V] (m : ConLeche.Model.EnvModel V env)
    (φ : ConLeche.Name → Nat) (r : Reindexing) : Prop where
  zero : ∀ (u : Level), Core.Zero u → (level names u).eval φ = 0
  positive : ∀ u, Pos u → 0 < (level names u).eval φ
  parameters : ∀ us start, LevelParams us start →
    us = (List.range us.length).map (fun i => Level.param (start + i))
  leq : ∀ (u v : Level)
    (h : Leq u v), (level names u).eval φ ≤ (level names v).eval φ
  plain : ∀ (params : List ConLeche.Name)
    (us : List Level) (distinct : params.Nodup) (arity : us.length = params.length)
    (e out : Expr) (h : LInst e us out),
    term names r.index out =
      (term (declarationNames names params) id e).instantiateLevelParams params (us.map (level names))
  cursor : ∀ (infer red : Expr → Expr → Prop)
    (c np : Nat) (x t : Expr) (prop : Bool) (args : List Expr) (out : Expr)
    (h : ProjectionRows.Cursor infer red c x np prop t args out),
    ConLeche.piResidual (term names r.index t) (args.map (term names r.index)) = some (term names r.index out)
  result : ∀ (infer red : Expr → Expr → Prop)
    (c np : Nat) (x family t out : Expr) (args : List Expr)
    (h : ProjectionRows.Result infer red c x family t args np out),
    ∃ b, ConLeche.piResidual (term names r.index t) (args.map (term names r.index)) =
      some (.forallE (term names r.index out) b)
  exactFields : ∀ (eq : Expr → Expr → Bool → Prop)
    (c : Nat) (a : Expr) (fields : List Expr) (h : StructureRows.EtaFields eq c a true fields),
    fields.map (term names r.index) = ConLeche.etaProjs (names.constant c) (term names r.index a) fields.length
  fieldValues : ∀ (c : Nat) (a : Expr) (exactFields : Bool) (fields : List Expr)
    (h : StructureRows.EtaFields (DefEq source) c a exactFields fields)
    (subject : Scoped r.available a) (fieldScope : ∀ f ∈ fields, Scoped r.available f),
    ConLeche.Model.Rules.DefEqListSem m.M φ r.depth (fields.map (term names r.index))
      (ConLeche.etaProjs (names.constant c) (term names r.index a) fields.length)
  etaMajor : ∀ (ds : ProjectionRows.Declarations)
    (eq : Expr → Expr → Bool → Prop) (infer red : Expr → Expr → Prop) (a b : Expr)
    (h : StructureRows.EtaMajor ds eq infer red a b),
    ∃ (c k : Nat) (us : List Level) (params : List Expr) (nf : Nat), ds.ctorOf k c 0 ∧
      ds.indData c params.length 0 1 0 ∧ (∃ q, ds.ctorData k params.length nf q) ∧
      term names r.index b = ConLeche.Expr.mkAppN (.const (names.constant k) (us.map (level names)))
        (params.map (term names r.index) ++ ConLeche.etaProjs (names.constant c) (term names r.index a) nf)
  fire : ∀ (ds : RecursorRows.Declarations) (w : RecursorRows.Row) (out : Expr)
    (params : List ConLeche.Name) (distinct : params.Nodup) (arity : w.levels.length = params.length)
    (h : RecursorRows.Fire ds w out),
    atAssignment φ (term names r.index out) =
      atAssignment φ (ConLeche.Expr.mkAppN
        ((term (declarationNames names params) id w.rhs).instantiateLevelParams params
          (w.levels.map (level names)))
        ((w.prefix ++ w.fields ++ w.tail).map (term names r.index)))

end VLean.CoreSoundness
