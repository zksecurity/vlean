import Proof.K.History.Closure.Closing
import Proof.Families.RelaxedPrefixReferences
import Proof.TermAdmission.OwnershipBase

/-! Every type published by a nested step mentions only the constants typed
after the step. The certificate infers each type in a fixed source view, and
each constant of such a view is typed at the matching stage. The references
of the stored equations are `RelaxedPrefixReferences.relaxedRecItemKept`. -/

set_option autoImplicit false
namespace VLean.K.History.Closure
open VLean.Core VLean.Core.Families VLean.Core.Families.Nested VLean.Core.Families.Nested.PublicCheck
open VLean.Core.Families.RelaxedPrefixReferences VLean.CoreSoundness.Locality VLean.TermAdmission
open VLean.FamilySoundness.NestedPublicSourceCertificate

variable {roles : Roles} {ann : Nat → Option Nat} {groups : List SourceGroup} {before after : Context}
  {p : PublicBlock} {src : Sources before groups} {w : RelaxedWitness}

/-- A term inferred in a view mentions only the constants typed at the view's stage. -/
theorem inferredKept {K : Nat → Prop} {source : Environment} {bundle : StageBundle} {ps : List ConLeche.Name}
    {d : Nat} {e : Expr} {ty : ConLeche.Expr}
    (typed : bundle.infer source d (encode ps e) ty) (view : Lookup bundle.stage bundle.view)
    (sub : ∀ i, HasType bundle.stage i → K i) (closed : e.fvb = 0) : Kept K e :=
  kept_of_encode (Q := fun c => (bundle.view.find? c).isSome = true)
    (fun i hit => by
      obtain ⟨ci,found⟩ := Option.isSome_iff_exists.mp hit
      exact sub i (view i ci found)) ps e closed (inferAt_refs typed)

theorem priorPublished (i : Nat) (typed : HasType before i) : HasType (p.published before roles) i :=
  nestedType.mpr (.inl typed)

theorem stagePublished {es : List Entry} (inside : ∀ e ∈ es, e ∈ p.original.entries) (i : Nat)
    (typed : HasType (withTypes before p.original roles es) i) : HasType (p.published before roles) i := by
  obtain ⟨u,t,q,old | ⟨e,mem,rfl,_,_⟩⟩ := typed
  · exact priorPublished i ⟨u,t,q,old⟩
  · exact nestedType.mpr (.inr ⟨e.constant,List.mem_append_left _ (List.mem_map_of_mem (inside e mem)),rfl⟩)

theorem nestedFormerKept (cert : RelaxedCertificate roles ann groups before p src w after)
    {m : Member} (mem : m ∈ p.original.members) (closed : m.former.type.fvb = 0) :
    Kept (HasType (p.published before roles)) m.former.type := by
  obtain ⟨u,typed⟩ := cert.formersTyped _ (List.mem_map_of_mem mem)
  exact inferredKept typed (lookup_sources src) priorPublished closed

theorem nestedCtorKept (cert : RelaxedCertificate roles ann groups before p src w after)
    {m : Member} (mem : m ∈ p.original.members) {c : Constructor} (hc : c ∈ m.ctors)
    (closed : c.type.fvb = 0) : Kept (HasType (p.published before roles)) c.type := by
  obtain ⟨u,typed⟩ := (cert.ctors _ (List.mem_map_of_mem mem) _ (List.mem_map_of_mem hc)).typed
  exact inferredKept typed (lookup_formerView roles src p)
    (stagePublished fun e he => List.mem_append_left _ (List.mem_append_left _ he)) closed

theorem nestedRecursorKept (cert : RelaxedCertificate roles ann groups before p src w after)
    {r : RecursorRecord} (mem : r ∈ p.recursors) :
    Kept (HasType (p.published before roles)) r.constant.type := by
  obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨u,typed⟩ := cert.streamTyped _
    (List.mem_map_of_mem (List.mk_mem_zipIdx_iff_getElem?.mpr hit))
  exact inferredKept typed (lookup_ctorView roles src p)
    (stagePublished fun e he => List.mem_append_left _ he) (cert.bounds.2 r mem).1.2.1

/-- Every declared type of a nested block mentions only constants typed after the step. -/
theorem nestedConstantKept (cert : RelaxedCertificate roles ann groups before p src w after)
    {c : Constant} (mem : c ∈ p.constants) : Kept (HasType (p.published before roles)) c.type := by
  rcases List.mem_append.mp mem with original | auxiliary
  · obtain ⟨e,he,rfl⟩ := List.mem_map.mp original
    rcases List.mem_append.mp he with old | recursor
    · have closed : e.constant.type.fvb = 0 := (cert.bounds.1 e old).2.1
      rcases List.mem_append.mp old with former | ctor
      · obtain ⟨⟨m,i⟩,hit,rfl⟩ := List.mem_map.mp former
        exact nestedFormerKept cert (List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp hit)) closed
      · obtain ⟨⟨m,i⟩,hit,row⟩ := List.mem_flatMap.mp ctor
        obtain ⟨⟨c,j⟩,hj,rfl⟩ := List.mem_map.mp row
        exact nestedCtorKept cert (List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp hit))
          (List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp hj)) closed
    · obtain ⟨⟨m,i⟩,hit,rfl⟩ := List.mem_map.mp recursor
      exact nestedRecursorKept cert (r := ⟨m.recursor,_,_⟩) (List.mem_append_left _
        (List.mem_map_of_mem (List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp hit))))
  · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp auxiliary
    exact nestedRecursorKept cert (List.mem_append_right _ hr)

end VLean.K.History.Closure
