import Proof.K.Nested.Publication.Root

/-! A block root determines the committed records. If the log has no collision
and no zero output, two tables with the same block root have one common list
of member and constructor records, with the same names and type digests at the
same indices. The two tables can come from different batches. -/

set_option autoImplicit false
namespace VLean.K.Nested.Publication
open Swirl J0 Expressions
open Header (Tables MemData CtorData)

/-- The name and the type digest of one constant. -/
abbrev Pair := Digest × Digest

def Commit.pair (e : Commit) : Pair := (e.name, e.type)

/-- The slot has this name, and its type has this digest inside the block. -/
def Records (events : List Event) (b kind slot type : F) (p : Pair) : Prop :=
  ∃ e, Commits events b kind slot type e ∧ e.pair = p

/-- The committed records of a member and of its constructors in order. -/
def MemberRecords (events : List Event) (b : F) (x : MemData) (p : Pair × List Pair) : Prop :=
  Records events b 4 x.slot x.type p.1 ∧
    List.Forall₂ (fun (y : CtorData) => Records events b 5 y.slot y.type) x.ctors p.2

private theorem pairs_eq : ∀ {es es' : List Commit}, es.flatMap Commit.blocks = es'.flatMap Commit.blocks →
    es.map Commit.pair = es'.map Commit.pair
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [Commit.blocks] at h
  | _ :: _, [], h => by simp [Commit.blocks] at h
  | e :: es, e' :: es', h => by
    simp only [List.flatMap_cons, Commit.blocks, List.cons_append, List.nil_append, List.cons.injEq] at h
    obtain ⟨name, type, rest⟩ := h
    simp only [List.map_cons, Commit.pair, name, type, List.cons.injEq, true_and]
    exact pairs_eq rest

private theorem records_of_commits {events : List Event} {b : F} {ys : List CtorData} {es : List Commit}
    (h : List.Forall₂ (fun (y : CtorData) => Commits events b 5 y.slot y.type) ys es) :
    List.Forall₂ (fun (y : CtorData) => Records events b 5 y.slot y.type) ys (es.map Commit.pair) := by
  induction h with
  | nil => exact .nil
  | cons head _ ih => exact .cons ⟨_, head, rfl⟩ ih

variable {log : Log} {events events' : List Event}

/-- One digest is the state of one ordered list of records. -/
theorem MemberOpens.binds (good : ¬Bad log) {b b' : F} {x x' : MemData} {s s' : Digest × F}
    (left : MemberOpens log events b x s) (right : MemberOpens log events' b' x' s') (same : s.1 = s'.1) :
    ∃ p, MemberRecords events b x p ∧ MemberRecords events' b' x' p := by
  obtain ⟨e, es, own, ctors, chain, _⟩ := left
  obtain ⟨e', es', own', ctors', chain', _⟩ := right
  rw [same] at chain
  have blocks := (blocks_of_absorb good chain).symm.trans (blocks_of_absorb good chain')
  have eq := pairs_eq (List.cons.inj blocks).2
  simp only [List.map_cons, List.cons.injEq] at eq
  refine ⟨(e.pair, es.map Commit.pair), ⟨⟨e, own, rfl⟩, records_of_commits ctors⟩, ⟨e', own', eq.1.symm⟩, ?_⟩
  rw [eq.2]
  exact records_of_commits ctors'

private theorem members_bind (good : ¬Bad log) {b b' : F} {xs xs' : List MemData} {ss ss' : List (Digest × F)}
    (left : List.Forall₂ (MemberOpens log events b) xs ss)
    (right : List.Forall₂ (MemberOpens log events' b') xs' ss') (same : ss.map Prod.fst = ss'.map Prod.fst) :
    ∃ ps, List.Forall₂ (MemberRecords events b) xs ps ∧ List.Forall₂ (MemberRecords events' b') xs' ps := by
  induction left generalizing xs' ss' with
  | nil =>
    cases right with
    | nil => exact ⟨[], .nil, .nil⟩
    | cons _ _ => simp at same
  | cons head _ ih =>
    cases right with
    | nil => simp at same
    | cons head' tail' =>
      simp only [List.map_cons, List.cons.injEq] at same
      obtain ⟨p, mine, other⟩ := head.binds good head' same.1
      obtain ⟨ps, mines, others⟩ := ih tail' same.2
      exact ⟨p :: ps, .cons mine mines, .cons other others⟩

/-- Tables with the same block root have the same universe count, the same
number of parameters and the same ordered records. -/
theorem RootOpens.binds (good : ¬Bad log) {r r' : Frame} {T T' : Tables} {root : Digest} {axioms axioms' : F}
    (left : RootOpens log events r T root axioms) (right : RootOpens log events' r' T' root axioms') :
    cell r.cur 136 = cell r'.cur 136 ∧ cell r.cur 121 = cell r'.cur 121 ∧
    ∃ ps, List.Forall₂ (MemberRecords events (cell r.cur 56)) T.members ps ∧
      List.Forall₂ (MemberRecords events' (cell r'.cur 56)) T'.members ps := by
  obtain ⟨states, members, chain, _⟩ := left
  obtain ⟨states', members', chain', _⟩ := right
  have blocks := (blocks_of_absorb good chain).symm.trans (blocks_of_absorb good chain')
  obtain ⟨head, tail⟩ := List.cons.inj blocks
  simp only [List.cons.injEq, and_true, true_and] at head
  exact ⟨head.1, head.2.1, members_bind good members members' tail⟩

end VLean.K.Nested.Publication
