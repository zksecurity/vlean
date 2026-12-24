import Proof.K.Judgment.DeclarationTypes
import Proof.K.ExportCore.Static

/-! Interpretation of exported judgments. The expression cases use
the judgment derivations in the exporting batch. A level comparison
has a distinct fact header. None of the five carries a declaration type. -/

set_option autoImplicit false
namespace VLean.K.Judgment
open Swirl J0 Expressions ExportCore Core.Families
open private staticLayout from Proof.K.ExportCore.Static
attribute [local irreducible] SetupData.literals SetupData.steps SetupData.roots

variable {key : OracleCircuit} {a : Air} {params : Array F} {r : Frame}
  {events out : List Event} {log : Log} {arena : Nat → Vector F 8}
  {route : Route} {bus : Nat} {index : F} {core : Digest}

theorem fact_header (replay : SetupReplay arena params log) :
    Hash log 73 [] (paramDigest params 304) := by
  obtain ⟨size, z, fact, _, _, h0, _, _, _, _, _, _, root, _⟩ := staticLayout
  have hf := replay.step _ _ _ h0
  rw [size, replay.literal _ _ z, replay.literal _ _ fact] at hf
  rw [show 304 = 16 * 19 by rfl, root_digest replay root]
  exact .step hf .done

theorem fact_has_no_type {info ty : Digest} {arity : F}
    (good : ¬Bad log) (infoHeader : Hash log 73 [] info) :
    ¬Slot.TypeOpening log info arity ty := by
  rintro ⟨tag, fields, payload, opened, index⟩
  have eq := (blocks_of_absorb good opened).symm.trans (blocks_of_absorb good infoHeader)
  have tail : payload = [] := (List.cons.inj eq).2
  simp [tail] at index

private def levelRoute : Route :=
  ⟨45, 19, 120, 1, 87, 0, .chain 14 (.row 55) (.params 304) (.params 352) 63⟩

private def initial : Interaction :=
  ⟨2, List.replicate 8 (.lit 0) ++
    [.lit 90, .lit 5, .cur 9, .cur 10, .lit 0, .lit 0, .lit 0, .lit 0] ++
    (Limbs.row 31).exprs, .cur 0, 1⟩

private def levelCalls : List Interaction :=
  [initial, levelRoute.rowStep 31 (.row 15), levelRoute.rowStep 39 (.row 23),
    levelRoute.seedStep 256 (.row 47) 55]

def checkLevelFact (key : OracleCircuit) : Bool :=
  key.circuit.airs.all fun a =>
    a.id != 45 || levelCalls.all fun it => decide (it ∈ a.interactions)

private def levelHeader (r : Frame) : Digest :=
  [90, 5, cell r.cur 9, cell r.cur 10, 0, 0, 0, 0]

private theorem initial_logged
    (compress : UnitCompressLogged log events) (live : cell r.cur 0 = 1)
    (sent : emit params r initial ∈ events) :
    (⟨zero, levelHeader r, rowDigest r 31⟩ : Call) ∈ log := by
  have event : ((2, zero ++ levelHeader r ++ rowDigest r 31), (1 : F)) ∈ events := by
    simpa only [emit, initial, List.map_append, List.map_replicate, List.map_cons,
      List.map_nil, total, zero, levelHeader, live, Limbs.exprs, rowDigest, List.map_map,
      Function.comp_def] using sent
  have call := compress _ _ _ (by decide) (by rfl) (by simp [rowDigest]) event
  have eq : List.zipWith (· + ·) (rowDigest r 31) zero = rowDigest r 31 := by
    apply List.ext_getElem (by simp [rowDigest, zero])
    intro i _ _
    simp only [zero, List.getElem_zipWith, List.getElem_replicate, Fin.add_zero]
  rwa [eq] at call

theorem level_not_expression (inventory : checkLevelFact key = true)
    (member : a ∈ key.circuit.airs)
    (provider : ProviderRow route a params r out events bus index core)
    (selected : route.air = 45) (setup : Setup params log)
    (compress : UnitCompressLogged log events) (good : ¬Bad log)
    {kind : Nat} {x y : Digest} :
    ¬Opens log kind x y (route.entry params r).address := by
  have listed : route ∈ routes.filter (fun t => t.air == 45) :=
    List.mem_filter.mpr ⟨provider.listed, by simpa using selected⟩
  change route ∈ [levelRoute] at listed
  obtain rfl := List.mem_singleton.mp listed
  have calls := List.all_eq_true.mp inventory a member
  simp only [provider.airId.trans selected, bne_self_eq_false, Bool.false_or] at calls
  have send (i : Interaction) (hi : i ∈ levelCalls) : emit params r i ∈ events :=
    provider.included _ (L.row_emit provider.accepted
      (of_decide_eq_true (List.all_eq_true.mp calls i hi)))
  have first := initial_logged compress provider.live (send _ (by simp [levelCalls]))
  have left := logged_rowStep 31 (.row 15) compress provider.live (send _ (by simp [levelCalls]))
  have right := logged_rowStep 39 (.row 23) compress provider.live (send _ (by simp [levelCalls]))
  have addr := logged_seedStep 256 (.row 47) 55 setup.address.negative compress provider.live
    (send _ (by simp [levelCalls]))
  simp only [read_row] at left right addr
  have fact : Absorb log zero [levelHeader r, rowDigest r 15, rowDigest r 23] (rowDigest r 47) :=
    .step first (.step left (.step right .done))
  have address : Hash log 57 [rowDigest r 47] (levelRoute.entry params r).address := by
    change Hash log 57 _ ((Limbs.row 55).read params r)
    rw [read_row]
    exact .step setup.address.start (.step addr .done)
  rintro ⟨hk, digest, path, opened⟩
  have eq := (List.cons.inj (Hash.unique good address opened).2).1
  subst digest
  have headerEq := (List.cons.inj
    ((blocks_of_absorb good fact).symm.trans (blocks_of_absorb good path))).1
  have bad : (5 : F) = ofNat kind := (List.cons.inj (List.cons.inj headerEq).2).1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl <;> exact absurd bad (by decide)

theorem entryMeaning_of_fact {Γ : Context} {refs : References}
    (keys : KeyChecks key) (checked : checkBoundary key = true)
    (levels : checkLevelFact key = true) (member : a ∈ key.circuit.airs)
    (provider : ProviderRow route a params r out events bus index core)
    (selected : route.air ∈ [37,39,41,43,45])
    (replay : SetupReplay arena params log) (compress : UnitCompressLogged log events)
    (good : ¬Bad log)
    (derived : ∀ e, Exported log events e → Meaning Γ (readDigest log refs) log e) :
    EntryMeaning Γ refs log (route.entry params r) := by
  have setup := Setup.of_replay replay
  have info : (route.entry params r).info = paramDigest params 304 := by
    have listed : route ∈ routes.filter (fun t => decide (t.air ∈ [37,39,41,43,45])) :=
      List.mem_filter.mpr ⟨provider.listed, decide_eq_true selected⟩
    change route ∈ [_,_,_,_,_] at listed
    simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl | rfl | rfl <;> exact read_params params r 304
  constructor
  · by_cases eq : route.air = 45
    · exact fun opened => (level_not_expression levels member provider eq setup compress good opened).elim
    have expr : route.air ∈ [37,39,41,43] := by simp at selected ⊢; tauto
    exact derived _ (export_of_provider keys checked member provider expr setup compress)
  · intro arity digest opened
    rw [info] at opened
    exact (fact_has_no_type good (fact_header replay) opened).elim
  · intro arity ty digest opened
    rw [info] at opened
    exact (fact_has_no_type good (fact_header replay) opened.typeOpening).elim

/-- A JudgmentExport request authenticates the same entry and facts
that rank-zero imports in later batches use. -/
theorem backed_of_judgment_export {Γ : Context} {refs : References}
    {heights : List (Option Nat)} {traces : List (Option Trace)} {pvs : List (Array F)}
    (keys : KeyChecks key) (checked : checkBoundary key = true)
    (levels : checkLevelFact key = true) (inventory : ExportCore.checkInventory key = true)
    (batch : Batch key params pvs heights traces events)
    (replay : SetupReplay arena params log) (compress : UnitCompressLogged log events)
    (good : ¬Bad log)
    (derived : ∀ e, Exported log events e → Meaning Γ (readDigest log refs) log e)
    (sent : ((120, index :: core), (1 : F)) ∈ events) :
    Backed log (EntryMeaning Γ refs log) core := by
  obtain ⟨_, balance, boundary⟩ := batch.balance
  obtain ⟨route, a, r, out, member, provider⟩ :=
    provider_of_request batch.decoded inventory batch.evaluation balance boundary (.inr rfl) sent
  obtain ⟨_, _, _, eq⟩ := provider.received
  have kind : route.bus = 120 := congrArg (fun e : Event => e.1.1) eq
  have all : routes.all (fun r => r.bus != 120 || decide (r.air ∈ [37,39,41,43,45])) = true :=
    by decide
  have selected := List.all_eq_true.mp all route provider.listed
  simp only [kind, bne_self_eq_false, Bool.false_or, decide_eq_true_eq] at selected
  exact ⟨_, provider.core_hash (Setup.of_replay replay).core compress,
    entryMeaning_of_fact keys checked levels member provider selected replay compress good derived⟩

end VLean.K.Judgment
