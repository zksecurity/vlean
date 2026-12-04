import Proof.CoreSoundness.RecursiveIota

set_option autoImplicit false
namespace VLean.CoreSoundness.Recursive
open VLean.Core ConLeche.Model
open VLean.Core.Recursive (Fact Derivation)
variable {V : Type _} [ConLeche.SetTheory V] {env : ConLeche.Env} {s : Environment}
variable {n : Names} {φ : ConLeche.Name → Nat} {m : EnvModel V env}
variable {inputs : Fact → Prop} {ds : RecursorRows.Declarations}

theorem restrictEta {a b : Expr} (h : EtaStep ds.toDeclarations inputs a b) :
    (Core.Recursive.buses ds inputs).etaMajor a b := by
  cases h
  apply StructureRows.EtaMajor.eta_major <;> assumption

theorem restrictIota {a b : Expr} (h : IotaStep s ds inputs a b) :
    RecursorRows.Reduction s ds (Core.Recursive.buses ds inputs) a b := by
  cases h
  case red_iota => apply RecursorRows.Reduction.red_iota <;> assumption
  case red_iota_succ => apply RecursorRows.Reduction.red_iota_succ <;> assumption
  case red_iota_string => apply RecursorRows.Reduction.red_iota_string <;> assumption
  case red_iota_eta => apply RecursorRows.Reduction.red_iota_eta <;> first | assumption | (apply restrictEta; assumption)
  case red_iota_k d pre pub ctor k first ty family c is it step eq ind ord head ni nil fire q cd rt tail recTy tele sort ip hp cl =>
    exact .red_iota_k _ _ d pre pub ctor ⟨k,first,ty,family,c,is,it,step,eq,ind,ord,head,ni⟩ nil fire cl

theorem fullRestriction {f : Fact} (h : Full s ds f) : Core.Recursive.Full s ds f := by
  induction h with
  | step inputs row premises ih =>
    apply Derivation.step inputs _ ih
    cases row with
    | core row => exact .core (restrictRow row)
    | iota row => exact .iota (restrictIota row)

theorem fullSound (m : EnvModel V env) (ag : EnvironmentAgreement s n env)
    (pa : ProjectionAgreement ds.toDeclarations n env) (ba : ProjectionBodiesAgree ds.toDeclarations n env)
    (st : StructureAgreement ds.toDeclarations n env)
    (ra : RecursorAgreement s ds n env) (da : RecursorDomainAgreement s ds n env) (ka : RecursorKAgreement s ds n env)
    {f : Fact} (proof : Full s ds f) : Motive m n φ f := by
  induction proof with
  | step inputs row premises ih =>
    cases row with
    | core row => exact soundRow m ag pa ba st row ih
    | iota row => exact iotaValue m ag ra da ka pa st (fun h => ih _ h) row

theorem fullClaims (m : EnvModel V env) (ag : EnvironmentAgreement s n env)
    (pa : ProjectionAgreement ds.toDeclarations n env) (ba : ProjectionBodiesAgree ds.toDeclarations n env)
    (st : StructureAgreement ds.toDeclarations n env)
    (ra : RecursorAgreement s ds n env) (da : RecursorDomainAgreement s ds n env) (ka : RecursorKAgreement s ds n env) (r : Reindexing) :
    FullClaims V s ds n env m φ r := by
  let w : World := ⟨r.available,r.index,r.depth,r.below,r.ordered⟩
  exact ⟨fun _ _ h => (fullSound m ag pa ba st ra da ka h).value w,
    fun _ _ _ h => fullSound m ag pa ba st ra da ka h w, fun _ _ h sc => ((fullSound m ag pa ba st ra da ka h).2 w sc).1,
    fun _ _ h sc => ((fullSound m ag pa ba st ra da ka h).2 w sc).1⟩

end VLean.CoreSoundness.Recursive
