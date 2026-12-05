import ConLeche.Model.Install

set_option autoImplicit false
namespace VLean.TermAdmission
open ConLeche.Model ConLeche.Sem

/-- Values at names absent from the earlier environment can be selected
before publishing their declarations. Existing records and laws persist. -/
noncomputable def revalueModel {V : Type _} [ConLeche.SetTheory V] {E : ConLeche.Env}
    (m : EnvModel V E) (M : ConLeche.Name → List Nat → V) (agree : AgreeOn E m.M M) : EnvModel V E :=
  m.agree agree (m.laws.agree m.wf agree) (fun D atBlock =>
    LfpOk.transport m.wf agree (fun _ _ found _ => found) (m.lfp_ok D atBlock))

end VLean.TermAdmission
