import Proof.K.Nested.Publication.Binding
import Proof.K.Slot.CtorPositions

/-! A nested header and its recovered tables fix the block root.
The ordered slot records supply the names, and the block-relative
type readings supply the other half of each committed record. -/
set_option autoImplicit false
namespace VLean.K.Nested.Publication
open Swirl J0 Expressions
open Slot.CtorPositions (absorb_functional)
open Header (Tables MemData CtorData)

def BlockHashes (events : List Event) : Prop :=
  ∀ {b id : F} {x y : Digest}, ((55, b :: id :: x), (1 : F)) ∈ events →
    ((55, b :: id :: y), (1 : F)) ∈ events → x = y

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event} {log : Log}
  {r : Frame} {T : Tables} {b : F}
  (batch : Batch key params pvs heights traces events) (typed : BlockHashes events)
  (functional : Functional log)

include batch typed in
theorem Commits.same {kind slot type : F} {e e' : Commit}
    (left : Commits events b kind slot type e) (right : Commits events b kind slot type e') :
    e.blocks = e'.blocks := by
  obtain ⟨_, _, _, _, _, _, request⟩ := left.record
  obtain ⟨_, _, _, _, _, _, request'⟩ := right.record
  have eq := record_agree batch (by decide) request request'
  simp only [List.cons.injEq, true_and] at eq
  have names := congrArg (List.take 8) eq.2.2.2.2.2
  rw [List.take_append_of_le_length (by rw [left.nameWidth]),
    List.take_append_of_le_length (by rw [right.nameWidth]), ← left.nameWidth,
    List.take_length, left.nameWidth, ← right.nameWidth, List.take_length] at names
  rw [Commit.blocks, Commit.blocks, names, typed left.relative right.relative]

include batch typed in
private theorem ctors_same {xs : List CtorData} {es es' : List Commit}
    (left : List.Forall₂ (fun (x : CtorData) => Commits events b 5 x.slot x.type) xs es)
    (right : List.Forall₂ (fun (x : CtorData) => Commits events b 5 x.slot x.type) xs es') :
    es.flatMap Commit.blocks = es'.flatMap Commit.blocks := by
  induction left generalizing es' with
  | nil => cases right; rfl
  | cons h _ ih =>
    cases right with
    | cons h' rest =>
      rw [List.flatMap_cons, List.flatMap_cons, h.same batch typed h', ih rest]

include batch typed functional in
theorem MemberOpens.same {x : MemData} {s s' : Digest × F}
    (left : MemberOpens log events b x s) (right : MemberOpens log events b x s') :
    s.1 = s'.1 := by
  obtain ⟨_, _, h, hs, chain, _⟩ := left
  obtain ⟨_, _, h', hs', chain', _⟩ := right
  rw [List.flatMap_cons, h.same batch typed h', ctors_same batch typed hs hs',
    ← List.flatMap_cons] at chain
  exact absorb_functional functional chain chain'

include batch typed functional in
private theorem members_same {xs : List MemData} {es es' : List (Digest × F)}
    (left : List.Forall₂ (MemberOpens log events b) xs es)
    (right : List.Forall₂ (MemberOpens log events b) xs es') :
    es.map Prod.fst = es'.map Prod.fst := by
  induction left generalizing es' with
  | nil => cases right; rfl
  | cons h _ ih =>
    cases right with
    | cons h' rest =>
      rw [List.map_cons, List.map_cons, h.same batch typed functional h', ih rest]

include batch typed functional in
theorem RootOpens.same {x y : Digest} {a a' : F}
    (left : RootOpens log events r T x a) (right : RootOpens log events r T y a') : x = y := by
  obtain ⟨_, hs, chain, _⟩ := left
  obtain ⟨_, hs', chain', _⟩ := right
  rw [members_same batch typed functional hs hs'] at chain
  exact absorb_functional functional chain chain'

end VLean.K.Nested.Publication
