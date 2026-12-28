import Proof.EndToEnd.Selection.Transfer

/-! A judgment import can use implicit pins paid for by its producer.
Recording both histories at each export lets the producer replay its rows
under the consumer's choice of retained declarations. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Selection
open Swirl Core.Admission TermAdmission
open Core.Families (Context)
open K.History K.Judgment

def Ready (ids : Assignment) (log : J0.Log) (prior start : List Declaration)
    (core : J0.Digest) : Prop :=
  ∀ {ds Γ}, List.IsSuffix prior ds → Admitted ids log ds Γ →
    ∀ {kept Δ}, List.IsSuffix start kept → Admitted ids log kept Δ →
    ∀ {allow}, Allows ids Δ allow → ∀ {Ω}, Agrees Γ Ω →
      K.Backed log (EntryMeaning (masked Ω allow) (references log ids.slot) log) core

def Inputs (ids : Assignment) (log : J0.Log) (prior start : List Declaration)
    (events : List Event) : Prop :=
  ∀ {ds Γ}, List.IsSuffix prior ds → Admitted ids log ds Γ →
    ∀ {kept Δ}, List.IsSuffix start kept → Admitted ids log kept Δ →
    ∀ {allow}, Allows ids Δ allow → ∀ {Ω}, Agrees Γ Ω →
      K.ImportsBacked log (EntryMeaning (masked Ω allow) (references log ids.slot) log) events

variable {key : OracleCircuit} {params : Array F} {log : J0.Log} {ids : Assignment}
  {ds kept more start : List Declaration} {Γ Δ Ω : Context} {b : Batch key params log}
  {core : J0.Digest} {events : List Event}

theorem Ready.extend (h : Ready ids log ds kept core) (first : List.IsSuffix ds more)
    (second : List.IsSuffix kept start) : Ready ids log more start core :=
  fun {_ _} a ok {_ _} b small => h (first.trans a) ok (second.trans b) small

theorem Inputs.extend (h : Inputs ids log ds kept events) (first : List.IsSuffix ds more)
    (second : List.IsSuffix kept start) : Inputs ids log more start events :=
  fun {_ _} a ok {_ _} b small => h (first.trans a) ok (second.trans b) small

open private declaration_tag from Proof.K.History.Addresses

theorem ready_declaration {a : Air} {r : Frame} {out : List Event} {bus : Nat} {index : F}
    {route : K.ExportCore.Route} (env : SelectionSetup key params log ids)
    (member : a ∈ key.circuit.airs)
    (provider : K.ExportCore.ProviderRow route a params r out b.events bus index core)
    (decl : route.air ∉ [37,39,41,43,45]) (served : Serves ids log ds core) :
    Ready ids log ds kept core := by
  intro later Ξ inc ok more Θ _ _ allow _ target ag
  obtain ⟨_,replay⟩ := env.setup.replay
  have opened := provider.core_hash (.of_replay K.ExportCore.layout_checked replay) b.logged
  have entry := (served inc ok ag).read env.setup.good opened
  refine ⟨_,opened,?_,entry.type,entry.value⟩
  intro _ k x y h
  obtain ⟨_,_,_,addr⟩ := h
  have eq : K.Slot.Kind.tag log (route.entry params r).address = 57 := by
    rw [K.Slot.Kind.tag,K.Expressions.blocks_of_absorb env.setup.good addr]
    rfl
  have allowed := declaration_tag env.layout env.setup member provider.active b.logged decl
  rw [eq] at allowed
  exact absurd allowed (by decide)

theorem agree_after_temporary {arity : Nat → Nat} (ag : Agrees Γ Ω) :
    Agrees (temporary Γ ids params log arity) Ω := by
  have back := temporary.backward (Γ := Γ) (ids := ids) (params := params) (log := log) (arity := arity)
  constructor
  · exact fun i h => (ag.kind i h).trans (back.kind i h)
  · exact fun i h => (ag.natOpClass i h).trans (back.natOpClass i h)
  · exact fun i h => (ag.eliminator i h).trans (back.eliminator i h)
  · exact fun i h => (ag.eagerReduce i h).trans (back.eagerReduce i h)
  · exact fun i h => (ag.natAddress i h).trans (back.natAddress i h)
  · exact fun i h => (ag.natCtorAddress i h).trans (back.natCtorAddress i h)
  · exact fun i h => (ag.boolCtorAddress i h).trans (back.boolCtorAddress i h)
  · exact fun i h => (ag.stringAddress i h).trans (back.stringAddress i h)
  · exact fun i h => (ag.quotAddress i h).trans (back.quotAddress i h)
  · exact fun i h => (ag.slotType i h).trans (back.slotType i h)
  · exact fun i h => (ag.slotPrivate i h).trans (back.slotPrivate i h)
  · exact fun i h => (ag.universeCount i h).trans (back.universeCount i h)
  · exact fun i h => (ag.isInd i h).trans (back.isInd i h)
  · exact fun e h => (ag.exprPrivate e h).trans (back.exprPrivate e h)
  · exact ag.constType
  · exact ag.constValue
  · exact fun i n m r h f => ag.recData i n m r h (f h)
  · exact fun k i j hk hi f => ag.ctorOf k i j hk hi (f (.inl hk))
  · exact fun i n m a f h given => ag.indData i n m a f h (given h)
  · exact fun i n m r h f => ag.ctorData i n m r h (f h)
  · exact fun i n r h f => ag.recK i n r h (f h)
  · exact fun i j n k t hi hk f => ag.recItem i j n k t hi hk (f hi)

end VLean.EndToEnd.Selection
