import Proof.K.OpenExpr
import Proof.K.Expressions.Digest
import Proof.K.Expressions.Constructor
import Proof.K.Expressions.Reading
import Proof.K.Judgment.Meaning

/-! Term interpretation of an open expression digest. These rows only
delegate closed leaves, declaration addresses and level arrays. All other
operands are obtained by induction on the live open-expression rows. -/

set_option autoImplicit false
namespace VLean.K.OpenExpr
open Swirl J0 Expressions

structure ExternalReads (d : Decoders) (refs : References) (log : Log)
    (traces : List (Option Trace)) (events : List Event) : Prop where
  closed : ∀ {i digest}, ((29, i :: digest), (1 : F)) ∈ events →
    Reads log refs digest (readExpr d traces i)
  address : ∀ {i digest}, ((28, i :: digest), (1 : F)) ∈ events → refs.slot digest = d.slot i
  levels : ∀ {i digest}, ((31, i :: digest), (1 : F)) ∈ events → refs.levels digest = d.readLevels i

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {log : Log} {d : Decoders} {refs : References}

theorem Meaning.reads {i bound : F} {digest : Digest}
    (meaning : Meaning log events i bound digest)
    (batch : Batch key params pvs heights traces events)
    (checked : Expressions.checkInventory key = true)
    (agrees : d.Agrees traces events) (good : ¬Bad log)
    (external : ExternalReads d refs log traces events) :
    Reads log refs digest (readExpr d traces i) := by
  induction meaning with
  | @node k r output facts equation _ _ _ _ ih =>
    by_cases closed : k.closed = true
    · have noPlan : k.hashPlan = none := by
        fin_cases k <;> first | rfl | contradiction
      simp only [HashEquation, noPlan] at equation
      rw [equation]
      exact external.closed (facts.closed closed).2
    have message := facts.expr
    change ((3, [cell r.cur 1, cell r.cur 2, cell r.cur 3, cell r.cur 4, cell r.cur 5,
      cell r.cur 6, cell r.cur 7, cell r.cur 8, cell r.cur 9]), (1 : F)) ∈ events at message
    obtain ⟨a, read, tag, x, y, z⟩ := batch.unit_constructor checked agrees message
    have kind : (cell a 9).val = k.val := by
      rw [tag, facts.kind]
      exact Nat.mod_eq_of_lt (by omega)
    rw [read]
    simp only [construct, kind, x, y, z]
    fin_cases k <;> try exact (closed rfl).elim
    · exact Reads.fvar good (s := cell r.cur 3) equation (ih ⟨4,13⟩ (by decide))
    · have addr := external.address (facts.owner rfl).2.1
      have ls := external.levels (facts.levels rfl)
      rw [← addr, ← ls]
      exact Reads.const good equation
    · exact Reads.app good equation (ih ⟨3,13⟩ (by decide)) (ih ⟨4,24⟩ (by decide))
    · exact Reads.lam good equation (ih ⟨3,13⟩ (by decide)) (ih ⟨4,24⟩ (by decide))
    · exact Reads.pi good equation (ih ⟨3,13⟩ (by decide)) (ih ⟨4,24⟩ (by decide))
    · exact Reads.letE good equation (ih ⟨3,13⟩ (by decide)) (ih ⟨4,24⟩ (by decide))
        (ih ⟨5,35⟩ (by decide))
    · have addr := external.address (facts.owner rfl).2.1
      rw [← addr]
      exact Reads.proj good (s := cell r.cur 4) equation (ih ⟨5,46⟩ (by decide))

theorem readsOperands (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) (exprChecked : Expressions.checkInventory key = true)
    (hashChecked : checkHashInventory key = true) (ownersChecked : checkOwnerInventory key = true)
    (seeds : Seeds params log) (compress : UnitCompressLogged log events)
    (agrees : d.Agrees traces events) (good : ¬Bad log)
    (external : ExternalReads d refs log traces events) :
    Judgment.ReadsOperands (d.reading traces) (readDigest log refs) events := by
  intro id bound digest sent
  have m := meaning_of_request batch checked exprChecked hashChecked ownersChecked seeds compress sent
  exact (m.reads batch exprChecked agrees good external).eq

end VLean.K.OpenExpr
