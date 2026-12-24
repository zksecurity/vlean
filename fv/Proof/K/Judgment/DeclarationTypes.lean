import Proof.K.Judgment.Constants
import Proof.K.Slot.ImportValue
import Proof.K.Judgment.Delta
import Proof.K.Slot.RecChain

/-! Interpretation of ConstType in a batch context. Earlier entries
refer to terms by digest, while local rules refer to store indices and
can make a member's type available before its family finishes. -/

set_option autoImplicit false
namespace VLean.K.Judgment
open Swirl Core.Families J0 Expressions

structure DeclarationInventory (key : OracleCircuit) : Prop where
  values : Slot.checkImportValue key = true
  types : Slot.checkTypes key = true
  owner : Slot.checkOwner key = true
  sources : Slot.checkSources key = true
  spans : Spans.checkInventory key = true
  bindings : Slot.checkImportTypes key = true
  interfaces : Slot.Interface.checkInventory key = true
  quotients : Slot.Interface.checkQuotients key = true
  chains : Slot.RecChain.checkInventory key = true

/-- An import is available at rank zero. Judgments, types and values
are read in the same context and with the same digest readers. -/
structure EntryMeaning (Γ : Context) (refs : References) (log : Log) (e : Entry) : Prop where
  judgment : Hash log 73 [] e.info → Meaning Γ (readDigest log refs) log e
  type : ∀ {arity digest}, Slot.TypeOpening log e.info arity digest →
    Γ.1.constType (refs.slot e.address) arity.val (readDigest log refs digest) 0
  value : ∀ {arity ty digest}, Slot.ValueOpening log e.info arity ty digest →
    Γ.1.constValue (refs.slot e.address) (readDigest log refs digest) 0

/-- Obligation only for locally admitted declarations. The induction
hypothesis stops at the rank of the type, which may be earlier than
the enclosing block's last rank. -/
def LocalTypes (key : OracleCircuit) (params : Array F) (pvs : List (Array F))
    (traces : List (Option Trace)) (events : List Event) (d : Decoders) (Γ : Context)
    (log : Log) (limit : Nat) (selected : Nat → Prop := fun _ => True) : Prop :=
  ∀ {id arity ty rank kind value hasValue ax last : F} {tail : List F}
    {route : ExportCore.Route} {a : Air} {r : Frame} {out : List Event},
    selected route.air →
    ((24, [id, arity, ty, rank]), (1 : F)) ∈ events →
    ((7, id :: kind :: arity :: ty :: value :: hasValue :: ax :: last :: tail), (1 : F)) ∈ events →
    rank ≠ 0 → rank.val < limit → rank.val ≤ last.val → last.val < 2 ^ 28 →
    Slot.Available events id kind ty last rank →
    Slot.SourceRow key params events 26 id [last] route a r out →
    Address.read traces id = (route.entry params r).address →
    Entry.Opens log (route.output.read params r) (route.entry params r) →
    Point.Below key params pvs traces events (d.reading traces) Γ rank.val →
    Γ.1.constType (d.slot id) arity.val (readExpr d traces ty) rank.val

theorem readsConstType_of_local
    {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
    {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
    {d : Decoders} {refs : References} {arena : Nat → Vector F 8} {log : Log} {Γ : Context}
    {limit : Nat} (inv : DeclarationInventory key)
    (batch : Batch key params pvs heights traces events)
    (replay : ExportCore.SetupReplay arena params log) (compress : UnitCompressLogged log events)
    (good : ¬Bad log) (imports : ImportsBacked log (EntryMeaning Γ refs log) events)
    (external : OpenExpr.ExternalReads d refs log traces events)
    (slots : d.slot = refs.slot ∘ Address.read traces)
    (locals : LocalTypes key params pvs traces events d Γ log limit) :
    Constants.ReadsConstType key params pvs traces events d Γ limit := by
  intro id arity ty rank trace j fields req _ provider lt below
  by_cases zero : rank = 0
  · subst rank
    have chain : Slot.Interface.RecChain log events := Slot.RecChain.recChain batch inv.chains compress
    obtain ⟨entry, digest, valid, addr, opened, read⟩ :=
      Slot.type_of_import batch inv.bindings inv.interfaces inv.quotients replay compress
        good imports chain external provider
    rw [slots, Function.comp_apply, addr, ← read]
    exact valid.type opened
  have record := Slot.type_of_provider batch inv.types provider
  obtain ⟨_, _, _, _, _, _, _, _, _, _, sent, position, le, bound, source, address, opened⟩ :=
    record.local_source zero batch inv.owner inv.sources inv.spans replay compress
  exact locals trivial req sent zero lt le bound position source address opened below

/-- The same prior entry binds both the definition's type and its value.
The two store indices need not be shared across batches. -/
theorem readsConstValue_of_local
    {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
    {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
    {d : Decoders} {refs : References} {arena : Nat → Vector F 8} {log : Log} {Γ : Context}
    {limit : Nat} (inv : DeclarationInventory key)
    (batch : Batch key params pvs heights traces events)
    (replay : ExportCore.SetupReplay arena params log) (compress : UnitCompressLogged log events)
    (good : ¬Bad log) (imports : ImportsBacked log (EntryMeaning Γ refs log) events)
    (external : OpenExpr.ExternalReads d refs log traces events)
    (slots : d.slot = refs.slot ∘ Address.read traces)
    (locals : Delta.LocalValues key params pvs traces events d Γ limit) :
    Delta.ReadsConstValue key params pvs traces events d Γ limit := by
  refine ⟨locals, ?_⟩
  intro id value trace j fields a r out _ _ provider
  obtain ⟨entry, arity, ty, digest, valid, addr, opened, read⟩ :=
    Slot.value_of_import batch inv.values replay compress good imports external provider
  rw [slots, Function.comp_apply, ← addr, ← read]
  exact valid.value opened

end VLean.K.Judgment
