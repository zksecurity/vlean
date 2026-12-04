import Proof.CoreSoundness.RecursorGuard
import Proof.CoreSoundness.RecursiveQuotient

set_option autoImplicit false
namespace VLean.CoreSoundness.Recursive
open VLean.Core ConLeche.Model
open VLean.Core.Recursive (Fact Derivation)
variable {V : Type _} [ConLeche.SetTheory V] {env : ConLeche.Env} {s : Environment}
variable {n : Names} {φ : ConLeche.Name → Nat} {m : EnvModel V env}
variable {inputs : Fact → Prop} {ds : RecursorRows.Declarations}

theorem restrictEta {a b : Expr} (h : EtaExpansionRow ds.toDeclarations inputs a b) :
    (Core.Recursive.buses ds inputs).etaMajor a b := by
  cases h
  apply StructureRows.EtaMajorWith.eta_major <;> first | assumption | trivial

theorem singletonArity (us : List Level) : (∃ u, us = [u]) ↔ us.length = 1 := by
  cases us with
  | nil => simp
  | cons u us => cases us <;> simp

theorem restrictIota {a b : Expr} {k : IotaKind} (h : IotaStep s ds inputs k a b) :
    RecursorRows.ReductionAt s ds (Core.Recursive.buses ds inputs) k a b := by
  cases h
  case red_iota => apply RecursorRows.ReductionWith.red_iota <;> first | assumption | trivial
  case red_iota_succ => apply RecursorRows.ReductionWith.red_iota_succ <;> first | assumption | trivial
  case red_iota_string => apply RecursorRows.ReductionWith.red_iota_string <;> first | assumption | trivial
  case red_iota_eta => apply RecursorRows.ReductionWith.red_iota_eta <;> first | assumption | (apply restrictEta; assumption) | trivial
  case red_iota_k => apply RecursorRows.ReductionWith.red_iota_k <;> first | assumption | trivial

theorem fullRestriction {f : Fact} (h : Full s ds f) : Core.Recursive.Full s ds f := by
  induction h with
  | step inputs row premises ih =>
    apply Derivation.step inputs _ ih
    cases row with
    | core row => exact .core (restrictRow row)
    | guard row => exact .guard row
    | ind row => exact .ind row
    | lift row =>
      cases row with
      | red_quot_lift w u v e t re mk ar lv ps fire rep closed =>
        exact .lift (.red_quot_lift w u v _ _ re mk ar lv ps fire trivial closed)
    | iota row => exact .iota (restrictIota row)

theorem fullSound (m : EnvModel V env) (ag : EnvironmentAgreement s n env)
    (pa : ProjectionAgreement ds.toDeclarations n env) (ba : ProjectionBodiesAgree ds.toDeclarations n env)
    (st : StructureAgreement ds.toDeclarations n env)
    (ra : RecursorAgreement s ds n env) (da : RecursorDomainAgreement s ds n env) (ka : RecursorKAgreement s ds n env)
    (ql : QuotientLiftAgreement s n) (qi : QuotientIndAgreement s n)
    {f : Fact} (proof : Full s ds f) : Motive m n φ f := by
  induction proof with
  | step inputs row premises ih =>
    cases row with
    | guard row =>
      obtain ⟨_,_,_,⟨cl,_,_,_,_,_,_,sp,_⟩⟩ := RecursorProof.exposes row
      exact fun r _ => neutral n r (spineAgreement n r _ _ _ sp).1 rfl cl
    | core row => exact soundRow m ag pa ba st row ih
    | lift row =>
      cases row with
      | red_quot_lift w u v e t re mk ar lv ps fire rep cl =>
        obtain ⟨sc,fix⟩ := quotientShape n (fun _ _ h => (ih (.red _ _) h).scope) fire
        exact ⟨sc,fun h => (fix h).elim,fun wld => liftValue m ag ql wld φ (fun h => ih _ h)
          (.red_quot_lift w u v _ _ re mk ar lv ps fire rep cl)⟩
    | ind row =>
      cases row with
      | red_quot_ind w e t re mk ar lv ps fire cl =>
        obtain ⟨sc,fix⟩ := quotientShape n (fun _ _ h => (ih (.red _ _) h).scope) fire
        exact ⟨sc,fun h => (fix h).elim,fun wld => indValue m φ ag qi wld (fun h => ih _ h)
          (.red_quot_ind w _ _ re mk ar lv ps fire cl)⟩
    | iota row => exact iotaValue m ag ra da ka pa st (fun h => ih _ h) row

theorem fullClaims (m : EnvModel V env) (ag : EnvironmentAgreement s n env)
    (pa : ProjectionAgreement ds.toDeclarations n env) (ba : ProjectionBodiesAgree ds.toDeclarations n env)
    (st : StructureAgreement ds.toDeclarations n env)
    (ra : RecursorAgreement s ds n env) (da : RecursorDomainAgreement s ds n env) (ka : RecursorKAgreement s ds n env)
    (ql : QuotientLiftAgreement s n) (qi : QuotientIndAgreement s n) (r : Reindexing) :
    FullClaims V s ds n env m φ r := by
  let w : World := ⟨r.available,r.index,r.depth,r.below,r.ordered⟩
  exact ⟨fun _ _ h => (fullSound m ag pa ba st ra da ka ql qi h).value w,
    fun _ _ _ h => fullSound m ag pa ba st ra da ka ql qi h w, fun _ _ h sc => ((fullSound m ag pa ba st ra da ka ql qi h).2 w sc).1,
    fun _ _ h sc => ((fullSound m ag pa ba st ra da ka ql qi h).2 w sc).1⟩

end VLean.CoreSoundness.Recursive
