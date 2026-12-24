import Proof.K.LevelMax.IMax
import Proof.K.Judgment.Binders.Stores

/-! The simplifying `max` and `imax` of K denote LMaxS and LIMaxS on the
levels read from the level store.

`Judgment.Binders.ReadsLIMaxS` is the premise of the binder rules on the unit
requests of bus 114. In a checked batch every such request is answered by a
live row of one of the six `limax` members of AIR 228 (`group-level-combine`).
Its `pos` member requests LMaxS on bus 113, which the eight `lmax` members of
the same AIR provide. Those request LOffset on bus 112, provided by AIRs 105
and 106, and LLt on bus 140, provided by the first seven members of AIR 229
(`group-level-normal`). Every operand is read through a unit request of its
record on the level bus, which `Levels.read` denotes.

`Provider` matches a bus against its listed providers: every weight-one
register on the bus has a bit count, every other register is the provider of
a listed member, and every constraint, request and range split used by the
proofs is present in the AIR of its member. `Records` reads level records by
kind. `Offset`, `Order`, `Max` and `IMax` derive the four Core relations, one
case per rule row. `LevelMax/Check.lean` runs the guards on the candidate
circuit. Level normalization (LNorm) is not used by these rows. -/

set_option autoImplicit false
namespace VLean.K.LevelMax
open Swirl Stores Expressions

/-- The providers of LOffset (bus 112), LLt (bus 140), LMaxS (bus 113) and
LIMaxS (bus 114) are the listed rows, with every site the proofs use. -/
def checkInventory (key : OracleCircuit) : Bool :=
  checkOffset key && checkOrder key && checkMax key && checkIMax key

#guard Generated.candidateCircuit.any LevelMax.checkInventory

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}

/-- Every unit LMaxS request of a checked batch is an LMaxS derivation of the
levels that a decoder with the level reader of the store assigns to it. -/
theorem readsLMaxS (batch : Batch key params pvs heights traces events)
    (level : Levels.checkAir key = true) (inventory : LevelMax.checkInventory key = true)
    {d : Decoders} (readLevel : d.readLevel = Levels.read traces) {u v result : F}
    (sent : ((113, [u, v, result]), (1 : F)) ∈ events) :
    Core.LMaxS (d.readLevel u) (d.readLevel v) (d.readLevel result) := by
  simp only [LevelMax.checkInventory, Bool.and_eq_true] at inventory
  obtain ⟨⟨⟨offset, order⟩, max⟩, _⟩ := inventory
  rw [readLevel]
  exact max_of_request batch level offset order max sent

/-- Every unit LIMaxS request of a checked batch is an LIMaxS derivation of
the levels that a decoder with the level reader of the store assigns to it. -/
theorem readsLIMaxS (batch : Batch key params pvs heights traces events)
    (level : Levels.checkAir key = true) (inventory : LevelMax.checkInventory key = true)
    {d : Decoders} (readLevel : d.readLevel = Levels.read traces) :
    Judgment.Binders.ReadsLIMaxS d events := by
  simp only [LevelMax.checkInventory, Bool.and_eq_true] at inventory
  obtain ⟨⟨⟨offset, order⟩, max⟩, imax⟩ := inventory
  intro u v result sent
  rw [readLevel]
  exact imax_of_request batch level offset order max imax sent

/-- The decoders of the batch judgment proof read levels from the store:
`Judgment.decoder d refs traces` is `Arrays.withLevels` of a decoder. -/
theorem readsLIMaxS_withLevels (batch : Batch key params pvs heights traces events)
    (level : Levels.checkAir key = true) (inventory : LevelMax.checkInventory key = true)
    (d : Decoders) : Judgment.Binders.ReadsLIMaxS (Arrays.withLevels d traces) events :=
  readsLIMaxS batch level inventory rfl

end VLean.K.LevelMax
