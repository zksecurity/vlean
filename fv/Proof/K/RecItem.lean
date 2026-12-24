import Proof.K.RecItem.Local
import Proof.K.Judgment.Iota.Premises

/-! Interpretation of bus 82 from checked rule producers and the logged
rule opening. The declaration-table agreement is stated at the level
of indexed rule digests and their decoded contents. -/

set_option autoImplicit false
namespace VLean.K.RecItem
open Swirl J0 Expressions ExportCore GroupedExport Core.Families
local notation "c" => Swirl.Expr.cur

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {log : Log} {d : Decoders} {refs : References} {Γ : Context}
  {arena : Nat → Vector F 8} {valid : Entry → Prop}

section Routing

variable {recursor index : F} {digest : Digest}

private theorem from_import_row (batch : Batch key params pvs heights traces events)
    (guard : checkChain key = true) (replay : SetupReplay arena params log)
    (compress : UnitCompressLogged log events) (good : ¬Bad log)
    (imports : ImportsBacked log valid events)
    {a : Air} {r : Frame} {out : List Event} (checked : checkImportProvider a = true)
    (accepted : row a params r = some out) (included : ∀ e ∈ out, e ∈ events)
    (nonzero : total params r importProvider.count ≠ 0)
    (msg : importProvider.message.map (total params r) = recursor :: index :: digest) :
    Imported log valid (Address.read traces recursor) index.val digest := by
  simp only [checkImportProvider, Bool.and_eq_true, List.contains_iff_mem] at checked
  obtain ⟨⟨layout, provider⟩, mask⟩ := checked
  have z := (row_total accepted).1 _ mask
  have liveMore : total params r Slot.RecChain.more ≠ 0 := by
    intro off
    simp only [importMask, total] at z
    simp only [Slot.RecChain.more, total] at off
    have nonzeroMult : cell r.cur 48 ≠ 0 := by
      intro ez
      apply nonzero
      change -cell r.cur 48 = 0
      rw [ez]
      rfl
    have inactive := ((babyBear_mul_eq_zero _ _).mp z).resolve_right nonzeroMult
    grind
  obtain ⟨_, pred, live, prior, call⟩ := chainRow batch compress layout accepted included liveMore
  simp only [importProvider, List.cons_append, List.nil_append, List.map_cons,
    List.cons.injEq, total, Limbs.exprs, List.map_map, Function.comp_def] at msg
  obtain ⟨rs, item, digestEq⟩ := msg
  change rowDigest r 32 = digest at digestEq
  have source : ((40, [cell r.cur 1, cell r.cur 2] ++ rowDigest r 5 ++ rowDigest r 13),
      (-1 : F)) ∈ events := by
    simpa only [emit, Slot.RecChain.provider, List.map_append, List.map_cons, List.map_nil,
      total, Limbs.exprs, rowDigest, List.map_map, Function.comp_def, live] using
      included _ (L.row_emit accepted provider)
  rw [rs, item] at prior
  rw [rs] at source
  rw [digestEq] at call
  exact imported_of_link batch guard replay compress good imports (by simp [rowDigest])
    (item ▸ pred) prior call source

/-- All six local provider registers bind the digest to their own
field count, constructor address, and expression index. The seventh
register has the rule at the requested position of a backed import. -/
theorem source_of_request (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) (replay : SetupReplay arena params log)
    (compress : UnitCompressLogged log events) (functional : Functional log) (good : ¬Bad log)
    (imports : ImportsBacked log valid events)
    (sent : ((82, recursor :: index :: digest), (1 : F)) ∈ events) :
    LocalItem key params traces events log recursor index digest ∨
    Imported log valid (Address.read traces recursor) index.val digest := by
  obtain ⟨_, balanced, boundaryBus⟩ := batch.balance
  have bound := Generated.event_bound (Generated.decodeCheckedKernel_iff.mp batch.decoded).1
    batch.evaluation
  obtain ⟨m, hm, nz, no⟩ := Stores.match_local balanced bound boundaryBus (by decide) sent
  obtain ⟨_, a, t, pv, j, out, it, airAt, traceAt, pvAt, hj, accepted, reg, eq⟩ :=
    Stores.event_origin batch.evaluation hm
  obtain ⟨out', accepted', included⟩ := Range.evaluated_row batch.evaluation airAt traceAt pvAt hj
  cases Option.some.inj (accepted'.symm.trans accepted)
  let r := frameAt t pv j
  have member := List.mem_of_getElem? airAt
  obtain ⟨⟨itemCheck, chainCheck⟩, arrayCheck⟩ :=
    (show (checkItems key = true ∧ checkChain key = true) ∧ Arrays.checkInventory key = true from by
      simpa only [checkInventory, Bool.and_eq_true] using checked)
  have inv := List.all_eq_true.mp (List.all_eq_true.mp itemCheck a member)
    it reg
  have bus : it.bus = 82 := congrArg (fun e : Event => e.1.1) eq
  have mass : total params r it.count = m := congrArg Prod.snd eq
  have msg : it.message.map (total params r) = recursor :: index :: digest :=
    congrArg (fun e : Event => e.1.2) eq
  have nonzero : total params r it.count ≠ 0 := fun z => nz (mass.symm.trans z)
  simp only [bus, bne_self_eq_false, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq] at inv
  rcases inv with (bit | ⟨⟨_, rfl⟩, imported⟩) | localRow
  · have active := Range.requestCountBit_sound bit (row_total accepted).1
    rw [mass] at active
    exact (active.elim nz no).elim
  · exact .inr (from_import_row batch chainCheck replay compress good
      imports imported accepted included nonzero msg)
  · obtain ⟨p, listed, fit⟩ := List.any_eq_true.mp localRow
    simp only [Bool.and_eq_true, beq_iff_eq] at fit
    obtain ⟨⟨⟨air, rfl⟩, mask⟩, layout⟩ := fit
    have live : cell r.cur p.gate = 1 := liveWhen_sound mask accepted nonzero
    simp only [LocalPlan.provider, List.cons_append, List.nil_append, List.map_cons,
      List.cons.injEq, total, Limbs.exprs, List.map_map, Function.comp_def] at msg
    obtain ⟨rs, pos, dg⟩ := msg
    change rowDigest r p.digest = digest at dg
    obtain ⟨prior, link⟩ := step_of_row (by
      have test := layout
      simp only [LocalPlan.check, Bool.and_eq_true] at test
      exact test.1.1.1.2) accepted included live compress
    have slot := p.recursor_slot layout accepted included live
    have owner := p.chain_owner layout accepted included live
    have chainIndex := p.chain_position batch arrayCheck
      layout accepted included live
    rw [rs] at slot owner
    rw [pos] at chainIndex
    rw [dg] at link
    exact .inl ⟨p, a, r, out, listed, member, air, accepted, included, live, layout, rs, pos, dg,
      slot, prior, owner, chainIndex, link, fun next other => functional _ other _ link rfl rfl⟩

/-- The selected local row opens exactly the requested field count,
constructor slot and term, even if the request uses different store
indices for the same address or expression. -/
theorem LocalRow.binds_operands (batch : Batch key params pvs heights traces events)
    (replay : SetupReplay arena params log) (compress : UnitCompressLogged log events)
    (good : ¬Bad log) (external : OpenExpr.ExternalReads d refs log traces events)
    (slots : d.slot = refs.slot ∘ Address.read traces)
    {p : LocalPlan} {a : Air} {r : Frame} {out : List Event}
    (row : LocalRow key params traces events log recursor index digest p a r out)
    {count ctor rhs : F} {address hash : Digest}
    (opening : Opens log count address hash digest)
    (owner : ((28, ctor :: address), (1 : F)) ∈ events)
    (body : ((29, rhs :: hash), (1 : F)) ∈ events) :
    Opens log (total params r p.count) (rowDigest r p.address) (rowDigest r p.hash) digest ∧
    refs.slot (rowDigest r p.address) = d.slot (cell r.cur p.ctor) ∧
    Reads log refs (rowDigest r p.hash) (readExpr d traces (cell r.cur p.rhs)) ∧
    count = total params r p.count ∧ d.slot ctor = d.slot (cell r.cur p.ctor) ∧
    readExpr d traces rhs = readExpr d traces (cell r.cur p.rhs) := by
  have provider := p.opens replay compress row.checked row.accepted row.included row.live
  obtain ⟨ctorRead, rhsRead⟩ :=
    p.reads batch external slots row.plan row.checked row.accepted row.included row.live
  rw [row.digestEq] at provider
  obtain ⟨countEq, rfl, rfl⟩ := opening.unique good provider
  exact ⟨provider, ctorRead, rhsRead, countEq, (external.address owner).symm.trans ctorRead,
    (external.closed body).unique rhsRead⟩

end Routing

/-- The outstanding agreement between the admitted context and its
published rule tables. The local case is indexed by the recursor slot on
the checked publishing row. The import case is indexed by the authenticated
entry address. Both use the same logged opening and reference interpretation. -/
structure TableAgreement (key : OracleCircuit) (params : Array F) (traces : List (Option Trace))
    (events : List Event) (log : Log) (refs : References) (valid : Entry → Prop) (Γ : Context) :
    Prop where
  localRule : ∀ {recursor index : F} {digest : Digest} {count : F} {address hash : Digest}
      {rhs : VLean.Expr},
    LocalItem key params traces events log recursor index digest →
    Opens log count address hash digest → Reads log refs hash rhs →
    Γ.2.recItem (refs.slot (Address.read traces recursor)) index.val count.val (refs.slot address) rhs
  importRule : ∀ {recAddress : Digest} {index : Nat} {digest : Digest}
      {count : F} {address hash : Digest} {rhs : VLean.Expr},
    Imported log valid recAddress index digest →
    Opens log count address hash digest → Reads log refs hash rhs →
    Γ.2.recItem (refs.slot recAddress) index count.val (refs.slot address) rhs

/-- The original field of Judgment.Iota.ReadsRules, with no change to
the requests it accepts or the Core judgment it returns. -/
theorem readsRecItem (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) (replay : SetupReplay arena params log)
    (compress : UnitCompressLogged log events) (functional : Functional log) (good : ¬Bad log)
    (imports : ImportsBacked log valid events)
    (external : OpenExpr.ExternalReads d refs log traces events)
    (slots : d.slot = refs.slot ∘ Address.read traces)
    (tables : TableAgreement key params traces events log refs valid Γ) :
    ∀ {recursor item count ctor rhs : F} {address hash first second digest : J0.Digest},
      address.length = 8 → hash.length = 8 → first.length = 8 → second.length = 8 →
      digest.length = 8 →
      ((28, ctor :: address), (1 : F)) ∈ events →
      ((29, rhs :: hash), (1 : F)) ∈ events →
      ((2, List.replicate 8 0 ++ (71 :: count :: List.replicate 6 0) ++ first), (1 : F)) ∈ events →
      ((2, first ++ address ++ List.zipWith (· - ·) second first), (1 : F)) ∈ events →
      ((2, second ++ hash ++ List.zipWith (· - ·) digest second), (1 : F)) ∈ events →
      ((82, recursor :: item :: digest), (1 : F)) ∈ events →
      Γ.2.recItem (d.slot recursor) item.val count.val (d.slot ctor) (readExpr d traces rhs) := by
  intro recursor item count ctor rhs address hash first second digest ha hh hf hs hd
    owner body initial addOwner addBody itemRequest
  have opening := opens_of_requests compress ha hh hf hs hd initial addOwner addBody
  have recEq : d.slot recursor = refs.slot (Address.read traces recursor) := congrFun slots recursor
  rw [recEq]
  rcases source_of_request batch checked replay compress functional good imports itemRequest with
    localRule | imported
  · obtain ⟨p, a, r, out, row⟩ := localRule
    obtain ⟨provider, ctorRead, rhsRead, countEq, ctorEq, rhsEq⟩ :=
      row.binds_operands batch replay compress good external slots opening owner body
    rw [countEq, ctorEq, rhsEq, ← ctorRead]
    exact tables.localRule ⟨p, a, r, out, row⟩ provider rhsRead
  · rw [← external.address owner]
    exact tables.importRule imported opening (external.closed body)

end VLean.K.RecItem
