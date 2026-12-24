import Proof.K.ClosedExpr.Hash
import Proof.K.ClosedExpr.Literal
import Proof.K.OpenExpr.Descent

/-! Interpret production unit ExprHash requests in the shared expression
reader. Recursion follows the strict expression-store index ordering. -/

set_option autoImplicit false
namespace VLean.K.ClosedExpr
open Swirl J0 Expressions
open ExportCore (rowDigest SetupReplay)
open private store_descent from Proof.K.OpenExpr.Descent

structure ReferenceAgreement (events : List Event) (decoders : Decoders) (refs : References) :
    Prop where
  slot : ∀ {id digest}, ((28, id :: digest), (1 : F)) ∈ events →
    refs.slot digest = decoders.slot id
  level : ∀ {id digest}, ((30, id :: digest), (1 : F)) ∈ events →
    refs.level digest = decoders.readLevel id
  levels : ∀ {id digest}, ((31, id :: digest), (1 : F)) ∈ events →
    refs.levels digest = decoders.readLevels id

private theorem child_columns {k : Kind} :
    ∀ s ∈ k.inputs, s.bus = 29 →
      s.idCol ∈ (OpenExpr.Kind.children ⟨k.code.val, by cases k <;> decide⟩).map
        OpenExpr.ChildSite.idCol ∧ s.idCol ∈ [3, 4, 5] := by
  cases k <;> simp [Kind.inputs] <;> decide

theorem ProviderRow.child_descent {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
    {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
    {k : Kind} {a : Air} {trace : Trace} {pv : Array F} {j : Nat} {out : List Event}
    {id : F} {digest : Digest} {s : Input}
    (provider : ProviderRow key params pvs traces events k a trace pv j out id digest)
    (batch : Expressions.Batch key params pvs heights traces events)
    (checked : checkInventory key = true) (exprChecked : Expressions.checkInventory key = true)
    (mem : s ∈ k.inputs) (bus : s.bus = 29) :
    (s.id (frameAt trace pv j)).val < id.val := by
  let r := frameAt trace pv j
  have structural : k ≠ .literal := by
    rintro rfl
    have eq := List.mem_singleton.mp mem
    rw [eq] at bus
    contradiction
  obtain ⟨_, storeTrace, pos, found⟩ := batch.lookupExpr (provider.expr checked)
  let storeRow := (frameAt storeTrace #[] pos).cur
  have fields := Expressions.fields_eq found
  change [cell r.cur 2, cell r.cur 3, cell r.cur 4, cell r.cur 5,
      cell r.cur 6, cell r.cur 7, cell r.cur 8, cell r.cur 9] =
    [cell storeRow 9, cell storeRow 10, cell storeRow 11, cell storeRow 12,
      cell storeRow 13, cell storeRow 14, cell storeRow 15, cell storeRow 16] at fields
  simp only [List.cons.injEq, and_true] at fields
  obtain ⟨tag, x, y, z, _⟩ := fields
  obtain ⟨memChild, col⟩ := child_columns s mem bus
  have code := tag.symm.trans (provider.code checked structural)
  have ofCode : ofNat k.code.val = k.code := by cases k <;> rfl
  have desc := store_descent batch exprChecked found (code.trans ofCode.symm) memChild
  change (cell r.cur s.idCol).val < _
  simp only [List.mem_cons, List.not_mem_nil, or_false] at col
  rcases col with eq | eq | eq
  · rw [eq, x]
    exact (by rw [eq] at desc; exact desc)
  · rw [eq, y]
    exact (by rw [eq] at desc; exact desc)
  · rw [eq, z]
    exact (by rw [eq] at desc; exact desc)

private theorem literal_reads {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
    {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
    {a : Air} {trace : Trace} {pv : Array F} {j : Nat} {out : List Event}
    {id : F} {digest : Digest} {decoders : Decoders} {refs : References} {log : Log}
    (provider : ProviderRow key params pvs traces events .literal a trace pv j out id digest)
    (batch : Expressions.Batch key params pvs heights traces events)
    (checked : checkInventory key = true) (commitChecked : checkCommitInventory key = true)
    (exprChecked : Expressions.checkInventory key = true) (agrees : decoders.Agrees traces events)
    (good : ¬ Bad log) (auth : LiteralAuthentication key params pvs traces events log decoders refs) :
    Reads log refs digest (readExpr decoders traces id) := by
  obtain ⟨storeTrace, pos, found, commit, tag⟩ :=
    provider.literal_store batch checked commitChecked exprChecked
  have authenticated := auth provider found commit
  have ctor := (batch.interpret_row exprChecked agrees found).1
  rw [ctor]
  rcases tag with nat | str
  · obtain ⟨⟨tail, rest, opening⟩, value⟩ := authenticated.1 nat
    simpa only [construct, nat, show (9 : F).val = 9 from rfl, Core.Primitive.Literal.expr, value] using
      (Reads.natLit (refs := refs) good opening)
  · obtain ⟨⟨tail, rest, opening⟩, value⟩ := authenticated.2 str
    simpa only [construct, str, show (10 : F).val = 10 from rfl, value] using
      (Reads.strLit (refs := refs) good opening)

private theorem structural_reads {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
    {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
    {k : Kind} {a : Air} {trace : Trace} {pv : Array F} {j : Nat} {out : List Event}
    {id : F} {digest : Digest} {decoders : Decoders} {refs : References} {log : Log}
    (provider : ProviderRow key params pvs traces events k a trace pv j out id digest)
    (batch : Expressions.Batch key params pvs heights traces events)
    (checked : checkInventory key = true) (hashChecked : checkHashInventory key = true)
    (exprChecked : Expressions.checkInventory key = true) (agrees : decoders.Agrees traces events)
    (good : ¬ Bad log) (seeds : Seeds params log) (compress : UnitCompressLogged log events)
    (references : ReferenceAgreement events decoders refs) (structural : k ≠ .literal)
    (children : ∀ s ∈ k.inputs, s.bus = 29 →
      let r := frameAt trace pv j
      Reads log refs (s.digest r) (readExpr decoders traces (s.id r))) :
    Reads log refs digest (readExpr decoders traces id) := by
  let r := frameAt trace pv j
  let x := cell r.cur 3
  let y := cell r.cur 4
  let z := cell r.cur 5
  let dₓ := rowDigest r 10
  let dᵧ := rowDigest r 18
  let read := readExpr decoders traces
  have sent := provider.expr checked
  change ((3, [id, cell r.cur 2, x, y, z, cell r.cur 6, cell r.cur 7, cell r.cur 8, cell r.cur 9]),
    (1 : F)) ∈ events at sent
  obtain ⟨storeRow, ctor, tag, hx, hy, hz⟩ := batch.unit_constructor exprChecked agrees sent
  have htag := congrArg Fin.val (tag.trans (provider.code checked structural))
  change Reads log refs digest (read id)
  rw [show read id = construct decoders read id storeRow from ctor]
  have hashed {p : HashPlan} (plan : k.hashPlan = some p) :=
    provider.hash hashChecked plan seeds compress
  have request {s : Input} (mem : s ∈ k.inputs) := provider.input checked mem
  cases k
  case bvar =>
    change (cell storeRow 9).val = 0 at htag
    simp only [construct, htag, hx]
    exact Reads.bvar good (hashed rfl)
  case sort =>
    change (cell storeRow 9).val = 2 at htag
    simp only [construct, htag, hx]
    have eq : refs.level dₓ = decoders.readLevel x := references.level
      (request (s := ⟨30, 3, 10⟩) List.mem_cons_self)
    rw [← eq]
    exact Reads.sort good (hashed rfl)
  case const =>
    change (cell storeRow 9).val = 3 at htag
    simp only [construct, htag, hx, hy]
    have addr : refs.slot dₓ = decoders.slot x := references.slot
      (request (s := ⟨28, 3, 10⟩) (by simp [Kind.inputs]))
    have levels : refs.levels dᵧ = decoders.readLevels y := references.levels
      (request (s := ⟨31, 4, 18⟩) (by simp [Kind.inputs]))
    rw [← addr, ← levels]
    exact Reads.const good (hashed rfl)
  case app =>
    change (cell storeRow 9).val = 4 at htag
    simp only [construct, htag, hx, hy]
    exact Reads.app good (hashed rfl)
      (children ⟨29, 3, 10⟩ (by simp [Kind.inputs]) rfl)
      (children ⟨29, 4, 18⟩ (by simp [Kind.inputs]) rfl)
  case lam =>
    change (cell storeRow 9).val = 5 at htag
    simp only [construct, htag, hx, hy]
    exact Reads.lam good (hashed rfl)
      (children ⟨29, 3, 10⟩ (by simp [Kind.inputs]) rfl)
      (children ⟨29, 4, 18⟩ (by simp [Kind.inputs]) rfl)
  case pi =>
    change (cell storeRow 9).val = 6 at htag
    simp only [construct, htag, hx, hy]
    exact Reads.pi good (hashed rfl)
      (children ⟨29, 3, 10⟩ (by simp [Kind.inputs]) rfl)
      (children ⟨29, 4, 18⟩ (by simp [Kind.inputs]) rfl)
  case letE =>
    change (cell storeRow 9).val = 7 at htag
    simp only [construct, htag, hx, hy, hz]
    exact Reads.letE good (hashed rfl)
      (children ⟨29, 3, 10⟩ (by simp [Kind.inputs]) rfl)
      (children ⟨29, 4, 18⟩ (by simp [Kind.inputs]) rfl)
      (children ⟨29, 5, 26⟩ (by simp [Kind.inputs]) rfl)
  case proj =>
    change (cell storeRow 9).val = 8 at htag
    simp only [construct, htag, hx, hy, hz]
    have addr : refs.slot dₓ = decoders.slot x := references.slot
      (request (s := ⟨28, 3, 10⟩) (by simp [Kind.inputs]))
    rw [← addr]
    exact Reads.proj good (hashed rfl) (children ⟨29, 5, 18⟩ (by simp [Kind.inputs]) rfl)
  case literal => exact (structural rfl).elim

/-- Each unit bus 29 request resolves to a finite opening whose meaning
is the local expression at the requested identifier. -/
theorem reads_of_request {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
    {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
    {arena : Nat → Vector F 8} {log : Log} {decoders : Decoders} {refs : References}
    (batch : Expressions.Batch key params pvs heights traces events)
    (agrees : decoders.Agrees traces events) (setup : SetupReplay arena params log)
    (good : ¬ Bad log) (compress : UnitCompressLogged log events)
    (checked : checkInventory key = true) (hashChecked : checkHashInventory key = true)
    (commitChecked : checkCommitInventory key = true) (exprChecked : Expressions.checkInventory key = true)
    (references : ReferenceAgreement events decoders refs)
    (literal : LiteralAuthentication key params pvs traces events log decoders refs)
    {id : F} {digest : Digest} (sent : UnitRequest events id digest) :
    Reads log refs digest (readExpr decoders traces id) := by
  have seeds := seeds_of_replay setup
  induction rank : id.val using Nat.strong_induction_on generalizing id digest with
  | ind n ih =>
    obtain ⟨k, _, trace, pv, j, _, provider⟩ := provider_of_request batch checked sent
    by_cases kind : k = .literal
    · subst k
      exact literal_reads provider batch checked commitChecked exprChecked agrees good literal
    · apply structural_reads provider batch checked hashChecked exprChecked agrees good seeds compress
        references kind
      intro s mem bus
      have child := provider.input checked mem
      rw [bus] at child
      have descent := provider.child_descent batch checked exprChecked mem bus
      exact ih _ (rank ▸ descent) child rfl

end VLean.K.ClosedExpr
