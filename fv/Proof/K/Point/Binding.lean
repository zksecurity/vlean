import Proof.K.Point.Addresses

/-! Binding of ordinary declaration fields across batches. All indices
here refer to a single assignment of slots to addresses. The local
expression IDs, slot IDs, and row ranks may change. -/

set_option autoImplicit false
namespace VLean.K.Point
open Swirl J0 Expressions ExportCore Core.Admission
open private preimages_eq from Proof.K.Point.Opening
open private requested from Proof.K.Point.Export

def tag : PointValue → F
  | .axiomDecl => 48
  | .definition _ => 49
  | .theoremDecl _ => 50
  | .opaqueDecl _ => 51

/-- An opaque body is committed even though it cannot be unfolded.
Two proofs of the same theorem can have the same address. -/
def bodies : PointValue → List VLean.Expr
  | .definition e | .opaqueDecl e => [e]
  | .axiomDecl | .theoremDecl _ => []

structure Binding (log : Log) (refs : References) (address : Digest)
    (p : Core.Admission.Point) : Prop where
  index : p.index = refs.slot address
  fields : ∃ arity label ty tail,
    Absorb log zero (addressHeader (tag p.value) arity :: label :: ty :: tail) address ∧
    p.universes = arity.val ∧ p.type = readDigest log refs ty ∧
    bodies p.value = tail.map (readDigest log refs)

variable {log : Log} {refs : References} {address : Digest}
  {p q : Core.Admission.Point}

private theorem values {v w : PointValue} (same : tag v = tag w)
    (body : bodies v = bodies w) : v.kind = w.kind ∧ v.published? = w.published? := by
  cases v <;> cases w <;>
    first | exact ⟨rfl, rfl⟩ | (simp only [tag] at same; exfalso; revert same; decide) |
    exact ⟨rfl, congrArg some (List.cons.inj body).1⟩

theorem Binding.agree (good : ¬Bad log) (left : Binding log refs address p)
    (right : Binding log refs address q) :
    p.index = q.index ∧ p.universes = q.universes ∧ p.type = q.type ∧
    p.value.kind = q.value.kind ∧ p.value.published? = q.value.published? ∧
    bodies p.value = bodies q.value := by
  obtain ⟨_, _, _, _, a, u, t, b⟩ := left.fields
  obtain ⟨_, _, _, _, a', u', t', b'⟩ := right.fields
  have same := preimages_eq good a a'
  simp only [addressHeader, List.cons.injEq] at same
  obtain ⟨⟨htag, _, _, _, _, rfl, _⟩, _, rfl, rfl⟩ := same
  have eq := b.trans b'.symm
  have facts := values htag eq
  exact ⟨left.index.trans right.index.symm, u.trans u'.symm, t.trans t'.symm,
    facts.1, facts.2, eq⟩

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {route : Route} {a : Air} {r : Frame} {out : List Event} {slot : Digest → Nat}

set_option maxRecDepth 4096 in
theorem binding_of_row (checks : Checks key) (batch : Batch key params pvs heights traces events)
    (terms : checkTermReads key = true) (addresses : checkAddresses key = true)
    (compress : UnitCompressLogged log events)
    (store : Judgment.StoreFacts (Judgment.decoder key params events slot traces)
      (Judgment.references log slot) log traces events)
    (member : a ∈ key.circuit.airs) (h : ActiveRow route a params r out events)
    (point : route.air ∈ [201,202,203,204]) (name : ConLeche.Name) :
    Binding log (Judgment.references log slot) (route.entry params r).address
      (((Judgment.decoder key params events slot traces).reading traces).point route.air r name) := by
  refine ⟨point_index member h point checks batch name, ?_⟩
  have opening := address_opening member h point addresses compress
  have read := requested member h point terms
  have ty := (store.external.closed (read (typeCol route.air) (digestCol route.air)
    (by unfold termReads; split <;> exact List.mem_cons_self))).eq
  have body (present : route.air = 202 ∨ route.air = 204) :=
    (store.external.closed (read 34 121 (by unfold termReads; rw [ite_eq_left present]; simp))).eq
  refine ⟨cell r.cur (arityCol route.air), digest r (if route.air = 201 then 29 else 38),
    digest r (digestCol route.air), if route.air = 202 ∨ route.air = 204 then [digest r 121] else [],
    ?_, ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at point
    rcases point with ax | defn | thm | opaqueRow
    · rw [ax] at opening ⊢
      exact opening
    · rw [defn] at opening ⊢
      exact opening
    · rw [thm] at opening ⊢
      exact opening
    · rw [opaqueRow] at opening ⊢
      exact opening
  · simp only [Reading.point, Reading.axiomPoint, Reading.definitionPoint, Reading.theoremDecl,
      arityCol]
    split <;> first | rfl | split <;> rfl
  · rw [ty]
    simp only [Reading.point, Reading.axiomPoint, Reading.definitionPoint, Reading.theoremDecl,
      typeCol]
    split <;> first | rfl | split <;> rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at point
    rcases point with ax | defn | thm | opaqueRow
    · simp [ax, Reading.point, Reading.axiomPoint, bodies]
    · have eq := body (.inl defn)
      simp [defn, Reading.point, Reading.definitionPoint, bodies, eq]
      rfl
    · simp [thm, Reading.point, Reading.theoremDecl, bodies]
    · have eq := body (.inr opaqueRow)
      simp [opaqueRow, Reading.point, Reading.definitionPoint, bodies, eq]
      rfl

end VLean.K.Point
