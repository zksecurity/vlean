import Proof.K.Family.Relative.Reads
import Proof.K.Family.Relative.Rows

/-! Every request on bus 136 reads the term that the batch has at the index.

The induction follows the order of the term store: each child has a smaller
index. A term with its closed digest is read by the provider of bus 29. -/

set_option autoImplicit false
namespace VLean.K.Family.Relative
open Swirl J0 Expressions ExportCore
open RuleFields (Reference)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event} {log : Log}
  {arena : Nat → Vector F 8} {slots : Digest → Nat}

/-- What a reference at the rank `q` means in one batch. It is the number of the
slot that the reference names, where `slots` assigns a number to each address. -/
def Refers (slots : Digest → Nat) (traces : List (Option Trace)) (events : List Event) (log : Log) (q : F)
    (ref : Digest) (n : Nat) : Prop :=
  ∃ id, Reference traces events log q id ref ∧ n = slots (Address.read traces id)

private theorem code_leaf {k : ClosedExpr.Kind} (h : k.code ∈ ([0, 2, 9, 10] : List F)) :
    k = .bvar ∨ k = .sort ∨ k = .literal := by
  cases k <;> first | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr rfl) | exact absurd h (by decide)

/-- A variable, a sort or a literal has its closed digest. -/
theorem leaf_reads (batch : Batch key params pvs heights traces events) (inv : Judgment.Inventory key)
    (replay : SetupReplay arena params log) (good : ¬Bad log) (compress : UnitCompressLogged log events)
    (slot : Digest → Nat → Prop) {id tag : F} {tail : List F} {d : Digest}
    (record : ((3, id :: tag :: tail), (1 : F)) ∈ events) (low : tag ∈ ([0, 2, 9, 10] : List F))
    (sent : ((29, id :: d), (1 : F)) ∈ events) :
    Reads log slot d (readExpr (Judgment.decoder key params events slots traces) traces id) := by
  let decoders := Judgment.decoder key params events slots traces
  have store := Judgment.storeFacts_of_batch inv batch replay compress good slots
  obtain ⟨k, a, trace, pv, j, out, p⟩ := ClosedExpr.provider_of_request batch inv.closedRows sent
  let r := frameAt trace pv j
  have own := p.expr inv.closedRows
  have same := Nested.Publication.record_agree batch (by decide) record own
  have tagEq : tag = cell r.cur 2 := (List.cons.inj same).1
  by_cases literal : k = .literal
  · subst literal
    obtain ⟨st, pos, found, commit, tags⟩ :=
      p.literal_store batch inv.closedRows inv.commitments inv.expressions
    have auth := Literals.literalAuthentication batch inv.literals inv.expressions inv.commitments compress good
      decoders (Judgment.references log slots) p found commit
    rw [(batch.interpret_row inv.expressions store.agrees found).1]
    rcases tags with nat | str
    · obtain ⟨⟨_, _, opening⟩, value⟩ := auth.1 nat
      have eq : construct decoders (readExpr decoders traces) id (frameAt st #[] pos).cur =
          .natLit (Literals.natReference log d) := by
        simp only [construct, nat, show (9 : F).val = 9 from rfl, Core.Primitive.Literal.expr]
        exact congrArg VLean.Expr.natLit value.symm
      exact eq ▸ .natLit opening
    · obtain ⟨⟨_, _, opening⟩, value⟩ := auth.2 str
      have eq : construct decoders (readExpr decoders traces) id (frameAt st #[] pos).cur =
          .strLit (Literals.stringReference log d) := by
        simp only [construct, str, show (10 : F).val = 10 from rfl]
        exact congrArg VLean.Expr.strLit value.symm
      exact eq ▸ .strLit opening
  · have code := p.code inv.closedRows literal
    change ((3, [id, cell r.cur 2, cell r.cur 3, cell r.cur 4, cell r.cur 5, cell r.cur 6, cell r.cur 7,
      cell r.cur 8, cell r.cur 9]), (1 : F)) ∈ events at own
    obtain ⟨row, ctor, tagAt, x, _, _⟩ := batch.unit_constructor inv.expressions store.agrees own
    have kind := congrArg Fin.val (tagAt.trans code)
    have seeds := ClosedExpr.seeds_of_replay replay
    rw [ctor]
    rcases code_leaf (k := k) (by rw [← code, ← show tag = cell (frameAt trace pv j).cur 2 from tagEq]; exact low)
      with rfl | rfl | rfl
    · change (cell row 9).val = 0 at kind
      simp only [construct, kind, x]
      exact .bvar (p.hash inv.closedHashes rfl seeds compress)
    · change (cell row 9).val = 2 at kind
      have references := LevelHash.referenceAgreement (decoders := decoders)
        (refs := Judgment.references log slots) batch inv.levelHashes inv.levels rfl
        (LevelHash.arrayStore_of_batch batch inv.levels inv.arrays) replay good compress store.external.address
      have level : LevelHash.readLevel log (rowDigest r 10) = decoders.readLevel (cell r.cur 3) := by
        have asked := p.input inv.closedRows (s := ⟨30, 3, 10⟩) List.mem_cons_self
        change ((30, cell r.cur 3 :: L.cols r.cur 10 8), (1 : F)) ∈ events at asked
        rw [Nested.Publication.cols_digest] at asked
        exact references.level asked
      simp only [construct, kind, x]
      rw [← level]
      exact .sort (p.hash inv.closedHashes rfl seeds compress)
    · exact (literal rfl).elim

/-- The digest that a request on bus 136 has at the rank `q` opens to the term
that the batch reads at the index. -/
theorem reads_of_request (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) (inv : Judgment.Inventory key)
    (replay : SetupReplay arena params log) (good : ¬Bad log) (compress : UnitCompressLogged log events)
    (slots : Digest → Nat) {q id : F} {d : Digest} (sent : ((136, q :: id :: d), (1 : F)) ∈ events) :
    Reads log (Refers slots traces events log q) d
      (readExpr (Judgment.decoder key params events slots traces) traces id) := by
  have store := Judgment.storeFacts_of_batch inv batch replay compress good slots
  induction rank : id.val using Nat.strong_induction_on generalizing id d with
  | ind n ih =>
  obtain ⟨tag, x, y, z, tail, record, form⟩ := form_of_request batch checked inv.addresses replay compress sent
  have descent {kind : OpenExpr.Kind} {col : Nat} := ClosedExpr.record_descent batch inv.expressions record
    (shape := kind) (col := col)
  obtain ⟨row, ctor, tagAt, hx, hy, hz⟩ : ∃ a : Array F,
      readExpr (Judgment.decoder key params events slots traces) traces id =
        construct (Judgment.decoder key params events slots traces)
          (readExpr (Judgment.decoder key params events slots traces) traces) id a ∧
      cell a 9 = tag ∧ cell a 10 = x ∧ cell a 11 = y ∧ cell a 12 = z := by
    obtain ⟨_, _, _, found⟩ := batch.lookupExpr record
    have eq := fields_eq found
    simp only [List.cons.injEq] at eq
    obtain ⟨ht, hx, hy, hz, _⟩ := eq
    exact ⟨_, (batch.interpret_row inv.expressions store.agrees found).1, ht.symm, hx.symm, hy.symm, hz.symm⟩
  have kind := congrArg Fin.val tagAt
  cases form with
  | leaf low closed => exact leaf_reads batch inv replay good compress _ record low closed
  | const ref levels opened =>
    change (cell row 9).val = 3 at kind
    rw [ctor]
    simp only [construct, kind, hx, hy]
    rw [← store.external.levels levels]
    exact .const opened ⟨_, ref, rfl⟩
  | binary high left right opened =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at high
    rw [ctor]
    rcases high with rfl | rfl | rfl
    · change (cell row 9).val = 4 at kind
      simp only [construct, kind, hx, hy]
      exact .app opened
        (ih _ (rank ▸ (descent (kind := 4) (col := 3) (by decide) (by decide)).1 rfl) left rfl)
        (ih _ (rank ▸ (descent (kind := 4) (col := 4) (by decide) (by decide)).2.1 rfl) right rfl)
    · change (cell row 9).val = 5 at kind
      simp only [construct, kind, hx, hy]
      exact .lam opened
        (ih _ (rank ▸ (descent (kind := 5) (col := 3) (by decide) (by decide)).1 rfl) left rfl)
        (ih _ (rank ▸ (descent (kind := 5) (col := 4) (by decide) (by decide)).2.1 rfl) right rfl)
    · change (cell row 9).val = 6 at kind
      simp only [construct, kind, hx, hy]
      exact .pi opened
        (ih _ (rank ▸ (descent (kind := 6) (col := 3) (by decide) (by decide)).1 rfl) left rfl)
        (ih _ (rank ▸ (descent (kind := 6) (col := 4) (by decide) (by decide)).2.1 rfl) right rfl)
  | letE type value body opened =>
    change (cell row 9).val = 7 at kind
    rw [ctor]
    simp only [construct, kind, hx, hy, hz]
    exact .letE opened
      (ih _ (rank ▸ (descent (kind := 7) (col := 3) (by decide) (by decide)).1 rfl) type rfl)
      (ih _ (rank ▸ (descent (kind := 7) (col := 4) (by decide) (by decide)).2.1 rfl) value rfl)
      (ih _ (rank ▸ (descent (kind := 7) (col := 5) (by decide) (by decide)).2.2 rfl) body rfl)
  | proj ref target opened =>
    change (cell row 9).val = 8 at kind
    rw [ctor]
    simp only [construct, kind, hx, hy, hz]
    exact .proj opened ⟨_, ref, rfl⟩
      (ih _ (rank ▸ (descent (kind := 8) (col := 5) (by decide) (by decide)).2.2 rfl) target rfl)

end VLean.K.Family.Relative
