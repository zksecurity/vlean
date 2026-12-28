import Proof.K.Judgment.NatLogic.Logic
import Proof.K.Judgment.NatLogic.Shift

/-! `NatLogic.readsLogic` and `NatLogic.readsShift` establish the two
corresponding fields of `Arithmetic.Reads` for the supplied store and
its decoder. Both use the checked K evaluation and production row layouts,
the literal inventory, and the precise unit NatDigit fact `ReadsDigit`.
Neither reads the NatAdd or NatWords bus. -/
