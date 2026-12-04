import Spec.CoreSoundness.Recursor
import Spec.CoreSoundness.Structure

set_option autoImplicit false
namespace VLean.CoreSoundness
open VLean.Core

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
