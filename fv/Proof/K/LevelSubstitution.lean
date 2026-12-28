import Proof.K.LevelSubstitution.Arrays

/-! The simplifying substitution requested by the constant typing rules.
The remaining semantic inputs are simplifying max and imax at actual
unit requests on buses 113 and 114. -/

set_option autoImplicit false
namespace VLean.K.LevelSubstitution
open Swirl Expressions

theorem readsLInstS {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
    {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event} {d : Decoders}
    (store : Judgment.Application.Store key params pvs heights traces events (Arrays.withLevels d traces))
    (inventory : checkInventory key = true)
    (maxReads : ReadsLMaxS traces events) (imaxReads : ReadsLIMaxS traces events) :
    Judgment.Constants.ReadsLInstS (Arrays.withLevels d traces) traces events := by
  simp only [checkInventory, Bool.and_eq_true] at inventory
  obtain ⟨⟨⟨⟨expr, level⟩, array⟩, get⟩, levelStore⟩ := inventory
  have ls : ReadsLInstLS (Arrays.withLevels d traces) events :=
    readsLInstLS store.batch level levelStore store.arrays get maxReads imaxReads
  have asArray : ReadsLInstAS (Arrays.withLevels d traces) events :=
    readsLInstAS store.batch array store.arrays ls
  intro src us dst sent
  exact readsLInstS_of_operators store expr ls asArray sent

end VLean.K.LevelSubstitution
