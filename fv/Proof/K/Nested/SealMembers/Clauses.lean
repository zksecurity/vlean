import Proof.K.Nested.SealMembers.Loop
import Proof.K.Nested.Recursor.Loop

/-! The clauses of the relaxed certificate that the closed member and
constructor loops and the recursion flag establish. -/

set_option autoImplicit false
namespace VLean.K.Nested.SealMembers
open Swirl Expressions Core Core.Families Core.Families.Nested Core.Families.Nested.PublicCheck
open Typing (Request Typed)
open Recursor (index_cast)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {b first : F} {p : PublicBlock} {w : RelaxedWitness}

/-- Nine clauses of `RelaxedCertificate`, word for word. `of_certificate` checks
that they are the certificate's own. -/
structure MemberClauses {before : Context} {groups : List SourceGroup} (roles : Roles)
    (src : Sources before groups) (p : PublicBlock) (w : RelaxedWitness) : Prop where
  formerTelescopes : ∀ m ∈ p.original.members, ∃ ds u,
    fieldPiSpine m.former.type = (ds, .sort u) ∧ ds.length = p.original.numParams + m.numIndices
  recursiveFlag : p.original.recursive = syntacticRecursive p.original
  ctorHeads : ∀ m ∈ p.original.members, ∀ k ∈ m.ctors, ∃ body args,
    PiTail k.type (p.original.numParams + k.numFields) body ∧
    Spine body (.const m.former.index (universes p.original.numUniverses 0)) args
  originalMajors : ∀ m ∈ p.original.members, ∃ dom body args,
    PiTail m.recursor.type (p.recPrefix + m.numIndices) (.pi dom body) ∧
    Spine dom (.const m.former.index (universes p.original.numUniverses p.original.large.toNat)) args ∧
    args.take p.original.numParams = leadingParams p.original.numParams (p.recPrefix + m.numIndices)
  formersTyped : ∀ m ∈ (shape p w.sort).members, ∃ u,
    (beforeBundle src p).infer before.1 0 m.cvT.type (.sort u)
  formersSort : ∀ m ∈ (shape p w.sort).members, ∃ ds,
    m.cvT.type.stripPis ((shape p w.sort).nP + m.nIdx) = some (ds, .sort w.sort)
  opened : ∀ m ∈ (shape p w.sort).members, ∃ body,
    ConLeche.openPisAtFvars (shape p w.sort).nP m.cvT.type 0 = some (w.params, body)
  indices : ∀ m ∈ (shape p w.sort).members, ∃ tfvs trest,
    ConLeche.openPisAtFvars ((shape p w.sort).nP + m.nIdx) m.cvT.type 0 = some (tfvs, trest) ∧
    ∀ (k : Nat) fv, (tfvs.drop (shape p w.sort).nP)[k]? = some fv →
      ∃ u, (formerBundle roles src p).infer before.1 ((shape p w.sort).nP + k) fv.fvarTypeD (.sort u)
  ctors : ∀ m ∈ (shape p w.sort).members, ∀ c ∈ m.ctors,
    CtorCertAt before.1 (formerBundle roles src p) (shape p w.sort) m c.1 c.2

theorem MemberClauses.of_certificate {before after : Context} {groups : List SourceGroup}
    {roles : Roles} {annotations : Nat → Option Nat} {src : Sources before groups} {p : PublicBlock}
    {w : RelaxedWitness} (h : RelaxedCertificate roles annotations groups before p src w after) :
    MemberClauses roles src p w :=
  ⟨h.formerTelescopes, h.recursiveFlag, h.ctorHeads, h.originalMajors, h.formersTyped, h.formersSort,
    h.opened, h.indices, h.ctors⟩

variable {before : Context} {groups : List SourceGroup} {src : Sources before groups} {roles : Roles}

/-- The `parameters` clause follows from `opened` for a nonempty block. -/
theorem MemberClauses.parameters (clauses : MemberClauses roles src p w)
    (originals : p.original.members ≠ []) : w.params.length = (shape p w.sort).nP := by
  obtain ⟨m, mem⟩ := List.exists_mem_of_ne_nil _ originals
  obtain ⟨_, opened⟩ := clauses.opened _ (List.mem_map_of_mem mem)
  exact open_length opened

/-- A read of the scalar header with `nm` members and the recursion flag `rec`. -/
def HeaderAt (events : List Event) (b first nm rec : F) : Prop :=
  ∃ q nu np l nr na ns nc nmin nrt nt rp sort isProp : F, Request events 222
    [b, first, q, nu, np, l, nm, nr, na, ns, nc, nmin, nrt, nt, rp, sort, isProp, rec]

/-- The requests of `np-seal-ok-members` (bus 414) and `np-seal-ok-ctors`
(buses 415 and 406). Each row makes them next to its own header read. -/
structure Closed (events : List Event) (b first : F) : Prop where
  members : ∃ nm rec, HeaderAt events b first nm rec ∧ Request events 414 [b, first, nm]
  ctors : ∃ nm rec, HeaderAt events b first nm rec ∧ Request events 415 [b, first, nm, 0] ∧
    Request events 406 [b, first, 0, 0, rec]

/-- **The closed loops establish nine clauses of the relaxed certificate.** -/
theorem memberClauses_of_requests (set : Setting key params pvs heights traces events d b first p w)
    (typed₀ : Typed events d traces b first 0 before.1 p.original.large (beforeBundle src p))
    (typed₁ : Typed events d traces b first 1 before.1 p.original.large (formerBundle roles src p))
    (fields : FieldReads events d traces b first before.1 p.original.large (formerBundle roles src p))
    (closed : Closed events b first) : MemberClauses roles src p w := by
  obtain ⟨nm, _, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, header⟩, members⟩ := closed.members
  obtain ⟨nm', _, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, header'⟩, ctors, flag⟩ := closed.ctors
  obtain ⟨count, _⟩ := set.entries.header header
  obtain ⟨count', _⟩ := set.entries.header header'
  have small : p.original.members.length < 2013265921 := by rw [count]; exact nm.isLt
  have member {m : Member} (mem : m ∈ p.original.members) :
      MemberOk before.1 (beforeBundle src p) (formerBundle roles src p) p w m := by
    obtain ⟨t, inside, value⟩ := List.getElem_of_mem mem
    obtain ⟨t, rfl⟩ := index_cast inside small
    obtain ⟨m', hit, ok⟩ := npMemOk_of_request set typed₀ typed₁
      (npMemOkAll_of_request set members t (count ▸ inside))
    cases Option.some.inj (hit.symm.trans (List.getElem?_eq_some_iff.mpr ⟨inside, value⟩))
    exact ok
  have ctor {m : Member} (mem : m ∈ p.original.members) {x : Constructor} (among : x ∈ m.ctors) :
      CtorOk before.1 (formerBundle roles src p) p w m x := by
    obtain ⟨t, inside, value⟩ := List.getElem_of_mem mem
    obtain ⟨t, rfl⟩ := index_cast inside small
    have hit := List.getElem?_eq_some_iff.mpr ⟨inside, value⟩
    obtain ⟨m₁, hit₁, narrow, checked⟩ := (npCtorOkAll_of_request set ctors).1 t (count' ▸ inside)
    cases Option.some.inj (hit₁.symm.trans hit)
    obtain ⟨j, within, entry⟩ := List.getElem_of_mem among
    obtain ⟨j, rfl⟩ := index_cast within narrow
    obtain ⟨m₂, x', hit₂, hitCtor, ok⟩ := npCtorOk_of_request set typed₁ fields (checked j within)
    cases Option.some.inj (hit₂.symm.trans hit)
    cases Option.some.inj (hitCtor.symm.trans (List.getElem?_eq_some_iff.mpr ⟨within, entry⟩))
    exact ok
  have shaped {P : ConLeche.MemberShape → Prop}
      (all : ∀ m ∈ p.original.members, P (Tables.memberShape p m)) :
      ∀ m ∈ (shape p w.sort).members, P m := by
    rw [Tables.shape_members]
    intro _ mem
    obtain ⟨m, among, rfl⟩ := List.mem_map.mp mem
    exact all m among
  exact {
    formerTelescopes := fun _ mem => (member mem).telescope
    recursiveFlag := recursiveFlag_of_requests set header' flag
    ctorHeads := fun _ mem _ among => (ctor mem among).head
    originalMajors := fun _ mem => (member mem).major
    formersTyped := shaped fun _ mem => (member mem).typed
    formersSort := shaped fun _ mem => (member mem).sort
    opened := shaped fun _ mem => (member mem).opened
    indices := shaped fun _ mem => (member mem).indices
    ctors := shaped fun m mem c among => by
      obtain ⟨x, listed, rfl⟩ := List.mem_map.mp among
      exact (ctor mem listed).cert }

end VLean.K.Nested.SealMembers
