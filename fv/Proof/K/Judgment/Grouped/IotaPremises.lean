import Proof.K.Judgment.Iota.Premises

/-! Eta expansion and ordinary recursor reduction use the same ranked
certificate and declaration tables. -/

set_option autoImplicit false
namespace VLean.K.Judgment.Iota
open Swirl Core Core.Families Expressions

theorem ReadsFiring.mono {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
    {traces : List (Option Trace)} {events : List Event} {d : Decoders} {Γ : Context}
    {limit smaller : Nat} (h : ReadsFiring key params pvs traces events d Γ limit)
    (le : smaller ≤ limit) : ReadsFiring key params pvs traces events d Γ smaller where
  formerPositive sent :=
    ⟨(h.formerPositive sent).1, fun within => (h.formerPositive sent).2 (within.trans le)⟩
  certificate sent slot :=
    ⟨(h.certificate sent slot).1, fun within => (h.certificate sent slot).2 (within.trans le)⟩

end VLean.K.Judgment.Iota
