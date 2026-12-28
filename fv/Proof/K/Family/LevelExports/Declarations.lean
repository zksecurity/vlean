import Proof.K.Family.Fields.Import
import Proof.K.Point.Quotient.Export
import Proof.K.BlockExport

/-! The declaration providers of bus 45 supply no universe comparison,
docs/rules.md §9.6. A comparison fact has the information digest with tag 73
and an address with tag 57 over a digest with tag 90.

* The point AIRs 201 to 204 and the quotient AIR 211 hash another interface:
  tags 64 to 67 on the row, and tag 72 in setup.
* The grouped AIRs 212, 213, 214 and 242 hash an address with tag 54. -/

set_option autoImplicit false
namespace VLean.K.Family.LevelExports
open Swirl J0 Expressions ExportCore
open Fields (LevelFact LevelMeaning)
open private entry_info setup_info from Proof.K.Point.Quotient.Export

variable {key : OracleCircuit} {params : Array F} {a : Air} {r : Frame} {route : Route}
  {events out : List Event} {log : Log} {arena : Nat → Vector F 8}
  {bus : Nat} {index : F} {core : Digest}

/-- Every provider of bus 45 is a point, a quotient part or a block member. -/
theorem declaration_cases (listed : route ∈ routes) (declaration : route.bus = 45) :
    route.air ∈ [201, 202, 203, 204] ∨ route.air = 211 ∨ route.air ∈ [212, 213, 214, 242] := by
  have inv : routes.all (fun t => decide (t.bus = 45 →
      t.air ∈ [201, 202, 203, 204] ∨ t.air = 211 ∨ t.air ∈ [212, 213, 214, 242])) = true := by
    decide
  exact of_decide_eq_true (List.all_eq_true.mp inv route listed) declaration

/-- The interface of a point declaration is not the one of a fact. -/
theorem point_not_fact (points : Point.checkInventory key = true) (member : a ∈ key.circuit.airs)
    (provider : ProviderRow route a params r out events bus index core)
    (compress : UnitCompressLogged log events) (good : ¬Bad log)
    (point : route.air ∈ [201, 202, 203, 204]) : ¬Hash log 73 [] (route.entry params r).info := by
  obtain ⟨tag, arity, payload, code, opened⟩ :=
    Point.info_opening points member provider point compress
  intro fact
  have same : tag = 73 :=
    (List.cons.inj (List.cons.inj
      ((blocks_of_absorb good opened).symm.trans (blocks_of_absorb good fact))).1).1
  rw [code] at same
  simp only [List.mem_cons, List.not_mem_nil, or_false] at point
  rcases point with eq | eq | eq | eq <;> rw [eq] at same <;> exact absurd same (by decide)

/-- The interface of a quotient part is not the one of a fact. -/
theorem quotient_not_fact (listed : route ∈ routes) (replay : SetupReplay arena params log)
    (good : ¬Bad log) (quotient : route.air = 211) :
    ¬Hash log 73 [] (route.entry params r).info := by
  obtain ⟨i, rfl⟩ := Point.Quotient.route_cases listed quotient
  obtain ⟨_, opened⟩ := setup_info replay i
  rw [entry_info]
  intro fact
  have same : (72 : F) = 73 :=
    (List.cons.inj (List.cons.inj
      ((blocks_of_absorb good opened).symm.trans (blocks_of_absorb good fact))).1).1
  exact absurd same (by decide)

/-- The address of a block member is not the one of a comparison. -/
theorem member_not_level (addresses : checkBlockAddresses key = true)
    (member : a ∈ key.circuit.airs)
    (provider : ProviderRow route a params r out events bus index core)
    (replay : SetupReplay arena params log) (compress : UnitCompressLogged log events)
    (good : ¬Bad log) (grouped : route.air ∈ [212, 213, 214, 242]) {ku kv : F} {x y : Digest} :
    ¬LevelFact log ku kv x y (route.entry params r).address := by
  obtain ⟨head, payload, tag, opened⟩ :=
    provider.block_address_opening addresses member grouped replay compress
  rintro ⟨fact, _, address⟩
  obtain rfl : head = header 57 := (List.cons.inj
    ((blocks_of_absorb good opened).symm.trans (blocks_of_absorb good address))).1
  exact absurd (Option.some.inj tag) (by decide)

/-- No provider of bus 45 authenticates a comparison fact, at any offsets. -/
theorem declaration_not_level (points : Point.checkInventory key = true)
    (addresses : checkBlockAddresses key = true) (member : a ∈ key.circuit.airs)
    (provider : ProviderRow route a params r out events bus index core)
    (replay : SetupReplay arena params log) (compress : UnitCompressLogged log events)
    (good : ¬Bad log) (declaration : route.bus = 45) {ku kv : F} {x y : Digest} :
    ¬(Hash log 73 [] (route.entry params r).info ∧
      LevelFact log ku kv x y (route.entry params r).address) := by
  rintro ⟨info, level⟩
  rcases declaration_cases provider.listed declaration with point | quotient | grouped
  · exact point_not_fact points member provider compress good point info
  · exact quotient_not_fact provider.listed replay good quotient info
  · exact member_not_level addresses member provider replay compress good grouped level

/-- An ExportCore request authenticates an entry whose comparison facts hold,
because its provider is a declaration. -/
theorem levelMeaning_of_declaration {pvs : List (Array F)} {heights : List (Option Nat)}
    {traces : List (Option Trace)} (points : Point.checkInventory key = true)
    (addresses : checkBlockAddresses key = true) (cores : ExportCore.checkInventory key = true)
    (batch : Batch key params pvs heights traces events)
    (replay : SetupReplay arena params log) (compress : UnitCompressLogged log events)
    (good : ¬Bad log) (sent : ((45, index :: core), (1 : F)) ∈ events) :
    Backed log (LevelMeaning log) core := by
  obtain ⟨_, balance, boundary⟩ := batch.balance
  obtain ⟨route, a, r, out, member, provider⟩ := provider_of_request batch.decoded cores
    batch.evaluation balance boundary (.inl rfl) sent
  obtain ⟨_, _, _, same⟩ := provider.received
  have declaration : route.bus = 45 := congrArg (fun e : Event => e.1.1) same
  exact ⟨_, provider.core_hash (.of_replay layout_checked replay) compress,
    fun info _ _ level => (declaration_not_level points addresses member provider replay compress
      good declaration ⟨info, level⟩).elim⟩

end VLean.K.Family.LevelExports
