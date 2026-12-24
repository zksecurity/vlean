import Proof.K.Nested.SealMembers.Clauses
import Proof.K.Nested.SealMembers.Header

/-! Interpretation of the member and constructor checks of the nested public
certificate, `np-seal-member` to `np-seal-ctorokall-next`
(`docs/nested-public/seal.md`, contract §1.18).

In a checked production K batch, the requests that close the two loops and the
recursion flag give nine clauses of `RelaxedCertificate`: `formerTelescopes`,
`recursiveFlag`, `ctorHeads`, `originalMajors`, `formersTyped`, `formersSort`,
`opened`, `indices` and `ctors`.

| bus | relation | theorem |
| --- | --- | --- |
| 403 | `NpMemOk` | `npMemOk_of_request` |
| 404 | `NpMemIdx` | `npMemIdx_of_request` |
| 405 | `NpCtorOk` | `npCtorOk_of_request` |
| 406 | `NpRecFlag` | `npRecFlag_of_request`, `recursiveFlag_of_requests` |
| 414 | `NpMemOkAll` | `npMemOkAll_of_request` |
| 415 | `NpCtorOkAll` | `npCtorOkAll_of_request` |

These premises remain, all about other families:

* `FieldReads`: the field sorts that `np-seal-ctor` requests (bus 293,
  `NpFields`), which the walk family provides.
* `EntryReads`: the entries of the header. `entryReads_of_header` derives them
  from the header row, for a witness with the sort and the parameters of that row.
* `Closed`: the requests of `np-seal-ok-members` and `np-seal-ok-ctors`. -/

set_option autoImplicit false
namespace VLean.K.Nested.SealMembers
open Swirl J0 Expressions Core Core.Families Core.Families.Nested Core.Families.Nested.PublicCheck
open CoreSoundness (level)
open Shift (readTerms)
open Typing (levelNames Request Typed BatchFacts BlockScope)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {b first : F} {p : PublicBlock} {w : RelaxedWitness}
  {before : Context} {groups : List SourceGroup} {src : Sources before groups} {roles : Roles}

/-- The conclusions of the six buses at one certificate key. -/
structure Reads (events : List Event) (b first : F) (roles : Roles) (src : Sources before groups)
    (p : PublicBlock) (w : RelaxedWitness) : Prop where
  member : ∀ {t}, Request events 403 [b, first, t] → ∃ m, p.original.members[t.val]? = some m ∧
    MemberOk before.1 (beforeBundle src p) (formerBundle roles src p) p w m
  index : ∀ {t n}, Request events 404 [b, first, t, n] → ∀ m, p.original.members[t.val]? = some m →
    IndexPrefix before.1 (formerBundle roles src p) p m n.val
  ctor : ∀ {t j}, Request events 405 [b, first, t, j] →
    ∃ m x, p.original.members[t.val]? = some m ∧ m.ctors[j.val]? = some x ∧
      CtorOk before.1 (formerBundle roles src p) p w m x
  flag : ∀ {t j acc}, Request events 406 [b, first, t, j, acc] →
    acc = Occur.bit (mentionsFrom p t.val j.val)
  members : ∀ {n}, Request events 414 [b, first, n] → ∀ s : F, s.val < n.val →
    Request events 403 [b, first, s]
  ctors : ∀ {t j}, Request events 415 [b, first, t, j] → CtorLoop events b first p t j
  closed : Closed events b first → MemberClauses roles src p w

/-- All six interpretations at one certificate key. -/
theorem reads_of_setting (set : Setting key params pvs heights traces events d b first p w)
    (typed₀ : Typed events d traces b first 0 before.1 p.original.large (beforeBundle src p))
    (typed₁ : Typed events d traces b first 1 before.1 p.original.large (formerBundle roles src p))
    (fields : FieldReads events d traces b first before.1 p.original.large (formerBundle roles src p)) :
    Reads events b first roles src p w where
  member := npMemOk_of_request set typed₀ typed₁
  index := npMemIdx_of_request set typed₁
  ctor := npCtorOk_of_request set typed₁ fields
  flag := npRecFlag_of_request set
  members := npMemOkAll_of_request set
  ctors := npCtorOkAll_of_request set
  closed := memberClauses_of_requests set typed₀ typed₁ fields

/-- The layouts that the batch theorems read. `SealMembers/Check.lean`
evaluates them on the candidate key. -/
structure Inventories (key : OracleCircuit) : Prop where
  judgment : Judgment.Inventory key
  typing : Typing.Checks key
  norm : Normal.checkInventory key = true
  external : Normal.checkExternal key = true
  members : checkInventory key = true
  helpers : HelperChecks key
  indMember : Occur.checkIndMember key = true
  header : HeaderChecks key

variable {refs : References} {log : Log} {arena : Nat → Vector F 8}

/-- **The member and constructor interpretations on a checked production
batch.** The typing judgments come from the typing providers of the same batch. -/
theorem reads_of_batch (inv : Inventories key) (batch : Batch key params pvs heights traces events)
    (replay : ExportCore.SetupReplay arena params log) (compress : UnitCompressLogged log events)
    (good : ¬Bad log) (store : Judgment.StoreFacts d refs log traces events)
    (facts : BatchFacts key params pvs traces events d refs log b first src p w)
    (scope : BlockScope before p) (source : View.SourceObservations before d events)
    (injective : Function.Injective d.slot) (entries : EntryReads events d traces b first p w)
    (fields : FieldReads events d traces b first before.1 p.original.large (formerBundle roles src p)) :
    Reads events b first roles src p w := by
  have set := Typing.setting_of_batch inv.judgment inv.typing batch store
  have normal := Typing.normalized_of_batch (roles := roles) inv.judgment inv.typing inv.norm inv.external
    batch replay compress good store facts scope source
  have typed := Typing.typed_stages inv.judgment inv.typing batch replay compress good store facts scope
    (fun s _ => normal.bundle s)
  exact reads_of_setting
    ⟨set.store, inv.members, inv.helpers,
      Occur.indMemberReads_of_inventory set.store inv.indMember injective, facts.tables, entries, scope.bounds⟩
    typed.atBefore typed.atFormer fields

/-- The nine clauses on a checked production batch. -/
theorem memberClauses_of_batch (inv : Inventories key)
    (batch : Batch key params pvs heights traces events)
    (replay : ExportCore.SetupReplay arena params log) (compress : UnitCompressLogged log events)
    (good : ¬Bad log) (store : Judgment.StoreFacts d refs log traces events)
    (facts : BatchFacts key params pvs traces events d refs log b first src p w)
    (scope : BlockScope before p) (source : View.SourceObservations before d events)
    (injective : Function.Injective d.slot) (entries : EntryReads events d traces b first p w)
    (fields : FieldReads events d traces b first before.1 p.original.large (formerBundle roles src p))
    (closed : Closed events b first) : MemberClauses roles src p w :=
  (reads_of_batch inv batch replay compress good store facts scope source injective entries fields).closed
    closed

/-- **The nine clauses at the public block of a header row.** The entries come
from the same row. Of the three premises above, `FieldReads` and `Closed` remain. -/
theorem memberClauses_of_header (inv : Inventories key)
    (batch : Batch key params pvs heights traces events)
    (replay : ExportCore.SetupReplay arena params log) (compress : UnitCompressLogged log events)
    (good : ¬Bad log) (store : Judgment.StoreFacts d refs log traces events)
    {j : Nat} {r : Frame} {T : Header.Tables}
    (row : Header.Row key params pvs traces events Header.hdr j r)
    (tables : Header.Recovers key params pvs traces events r T)
    (names : Nat → ConLeche.Name) (isK : Nat → Bool)
    (block : p = T.publicBlock d traces r names isK)
    (sort : w.sort = level (levelNames p.original.large) (d.readLevel (cell r.cur 195)))
    (parameters : w.params = readTerms (levelNames p.original.large) d traces (cell r.cur 139))
    (facts : BatchFacts key params pvs traces events d refs log (cell r.cur 56) (cell r.cur 80) src p w)
    (scope : BlockScope before p) (source : View.SourceObservations before d events)
    (injective : Function.Injective d.slot)
    (fields : FieldReads events d traces (cell r.cur 56) (cell r.cur 80) before.1 p.original.large
      (formerBundle roles src p))
    (closed : Closed events (cell r.cur 56) (cell r.cur 80)) : MemberClauses roles src p w := by
  refine memberClauses_of_batch inv batch replay compress good store facts scope source injective ?_ fields
    closed
  subst block
  exact entryReads_of_header (Typing.setting_of_batch inv.judgment inv.typing batch store) inv.typing
    inv.header row tables names isK sort parameters

end VLean.K.Nested.SealMembers
