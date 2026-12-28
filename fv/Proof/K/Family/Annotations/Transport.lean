import Proof.K.Family.DirectBatch.Annotations

/-! The family rules read the annotation map only through `Strips`, at the head
constants of opened domains. The type checks of the block keep these constants
inside the context before the block and the block's own entries. Two maps that
agree on these slots therefore give the same relations.

A former telescope and a recursive field may expose their binders by reduction,
which reads the values and the equations of the context. So the context must
be closed under its own references. Every admitted history is
(`closed_of_admits`). -/

set_option autoImplicit false
namespace VLean.K.Family.Annotations
open Core Core.Families
open CoreSoundness Locality
open TermAdmission (HasType OwnersTyped)
open History.Closure (Receives formerEntry formerClosed ctorClosed)

/-- The slots at which two annotation maps agree. -/
abbrev Same (ann ann' : Nat → Option Nat) (s : Nat) : Prop := ann s = ann' s

variable {ann ann' : Nat → Option Nat} {roles : Roles} {Γ : Context} {b : Block} {m : Member}

/-! ### Telescopes -/

/-- A telescope reads the annotations of its actual domains only. -/
theorem opens_congr {raw : Bool} {shared : Nat} {t z : Expr} {xs ds : List Expr}
    (h : Opens ann Γ raw shared t xs ds z) (kept : ∀ A ∈ ds, Kept (Same ann ann') A) :
    Opens ann' Γ raw shared t xs ds z := by
  induction h with
  | nil t closed => exact .nil t closed
  | pi head strip cv typed fresh scope closed inst _ ih =>
    exact .pi head (fun zero => DirectBatch.strips_congr (strip zero) (kept _ List.mem_cons_self))
      cv typed fresh scope closed inst (ih fun A mem => kept A (List.mem_cons_of_mem _ mem))

/-- A telescope over a term with agreeing constants, after shared parameters
with agreeing constants. -/
theorem opens_transport (closed : Locality.Closed Γ.1 Γ.2 (Same ann ann')) {raw : Bool} {shared : Nat}
    {t z : Expr} {xs ds : List Expr} (h : Opens ann Γ raw shared t xs ds z) (subject : Kept (Same ann ann') t)
    (previous : ∀ x ∈ xs.take shared, Kept (Same ann ann') x) :
    Opens ann' Γ raw shared t xs ds z ∧ (∀ x ∈ xs, Kept (Same ann ann') x) ∧
      ∀ A ∈ ds, Kept (Same ann ann') A := by
  obtain ⟨vars, domains, _⟩ := h.references closed subject previous
  exact ⟨opens_congr h domains, vars, domains⟩

/-! ### The staged context -/

/-- The context with the types of the block's formers is closed in every slice
that contains the typed slots before the block and the block's entries. -/
theorem formers_closed {K : Nat → Prop} (closed : Locality.Closed Γ.1 Γ.2 (HasType Γ)) (own : OwnersTyped Γ)
    (h : Receives K Γ b) (types : ∀ m ∈ b.members, Kept K m.former.type) :
    Locality.Closed (withTypes Γ b roles b.formers).1 (withTypes Γ b roles b.formers).2 K := by
  have lift : ∀ {t}, Kept (HasType Γ) t → Kept K t := fun kept => History.Closure.keptMono h.prior kept
  have formers : ∀ e ∈ b.formers, K e.constant.index ∧ Kept K e.constant.type := by
    intro e mem
    refine ⟨h.entries e (List.mem_append_left _ (List.mem_append_left _ mem)), ?_⟩
    obtain ⟨⟨m, i⟩, inside, rfl⟩ := List.mem_map.mp mem
    exact types m (List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp inside))
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rintro c n t q _ (old | ⟨e, mem, _, _, rfl⟩)
    · exact lift (closed.type c n t q (own.constType _ _ _ _ old) old)
    · exact (formers e mem).2
  · intro c v q _ hit
    exact lift (closed.value c v q (own.constValue _ _ _ hit) hit)
  · rintro c n t q _ (old | ⟨e, mem, rfl, _, _⟩)
    · exact h.prior c (own.constType _ _ _ _ old)
    · exact (formers e mem).1
  · intro k c j hit
    obtain ⟨ctor, former⟩ := own.ctorOf _ _ _ hit
    exact ⟨fun _ => h.prior c former, fun _ => h.prior k ctor⟩
  · intro r j nf k body _ hit
    exact lift (closed.rhs r j nf k body (own.recItem _ _ _ _ _ hit).1 hit)

/-- The fixed columns of a block change neither the publications of the
context nor their owners. -/
theorem columns_closed (closed : Locality.Closed Γ.1 Γ.2 (HasType Γ)) :
    Locality.Closed (withColumns Γ b roles).1 (withColumns Γ b roles).2 (HasType (withColumns Γ b roles)) :=
  ⟨⟨closed.type, closed.value, fun _ _ _ _ _ hit => ⟨_, _, _, hit⟩⟩, closed.family, closed.rhs⟩

theorem columns_owned (own : OwnersTyped Γ) : OwnersTyped (withColumns Γ b roles) := by
  constructor
  · exact own.constType
  · exact own.constValue
  · exact own.recData
  · exact own.ctorOf
  · exact own.indData
  · exact own.ctorData
  · exact own.recK
  · exact own.recItem

/-- The same slots receive the block after its fixed columns. -/
theorem columns_receives {K : Nat → Prop} (h : Receives K Γ b) : Receives K (withColumns Γ b roles) b :=
  ⟨h.prior, h.entries⟩

/-- The type of a former, checked before the block. -/
theorem former_kept {K : Nat → Prop} (h : Receives K Γ b) {t : Expr} (formed : ∃ u, HasSort Γ t u)
    (closed : t.fvb = 0) : Kept K t := by
  obtain ⟨_, _, check, _⟩ := formed
  exact closedCheckKept h.prior check closed

/-- The type of a constructor, checked with the types of the formers. -/
theorem ctor_kept {K : Nat → Prop} (h : Receives K Γ b) {t : Expr}
    (formed : ∃ u, HasSort (withTypes Γ b roles b.formers) t u) (closed : t.fvb = 0) : Kept K t := by
  obtain ⟨_, _, check, _⟩ := formed
  refine closedCheckKept ?_ check closed
  rintro i ⟨u, t, q, old | ⟨e, mem, rfl, _, _⟩⟩
  · exact h.prior i ⟨u, t, q, old⟩
  · exact h.entries e (List.mem_append_left _ (List.mem_append_left _ mem))

/-! ### One member without recursion -/

theorem indexedFormer_congr (closed : Locality.Closed Γ.1 Γ.2 (Same ann ann'))
    {params indices paramDomains indexDomains : List Expr} {shifted terminal : Expr} {result level : Level}
    (type : Kept (Same ann ann') m.former.type)
    (h : IndexedFormerOpening ann Γ b m params indices paramDomains indexDomains shifted terminal result level) :
    IndexedFormerOpening ann' Γ b m params indices paramDomains indexDomains shifted terminal result level ∧
      ∀ x ∈ params, Kept (Same ann ann') x := by
  obtain ⟨opens, vars, _⟩ := opens_transport closed h.telescope (plainKept h.shift type) (by simp)
  exact ⟨{ h with telescope := opens }, fun x mem => vars x (List.mem_append_left _ mem)⟩

theorem indexedConstructor_congr {ΓR : Context} (closed : Locality.Closed Γ.1 Γ.2 (Same ann ann'))
    {c : Constructor} {params prefixVars : List Expr} {motive minor : Expr} {level : Level} {erasable : Bool}
    (type : Kept (Same ann ann') c.type) (shared : ∀ x ∈ params, Kept (Same ann ann') x)
    (h : IndexedConstructor ann Γ ΓR b m c params prefixVars motive minor level erasable) :
    IndexedConstructor ann' Γ ΓR b m c params prefixVars motive minor level erasable := by
  obtain ⟨shifted, fields, paramDomains, domains, resultIndices, depth, minorType, sorts,
    opening, formed, minorShape, equation⟩ := h.shape
  obtain ⟨opens, _⟩ := opens_transport closed opening.telescope (plainKept opening.shift type)
    (by simpa only [List.take_append_length] using shared)
  exact ⟨h.formed, shifted, fields, paramDomains, domains, resultIndices, depth, minorType, sorts,
    { opening with telescope := opens }, formed, minorShape, equation⟩

/-- **The nonrecursive rule** depends on the annotations of the slots typed
before the block and of the block's entries only. -/
theorem indexed_congr (closed : Locality.Closed Γ.1 Γ.2 (HasType Γ)) (own : OwnersTyped Γ)
    (agree : Receives (Same ann ann') Γ b)
    (types : ∀ e ∈ b.entries, Families.Closed e.universes e.constant.type)
    (h : IndexedMember roles ann Γ b m) : IndexedMember roles ann' Γ b m := by
  have mem : m ∈ b.members := h.single ▸ List.mem_singleton_self m
  have former := former_kept agree h.formed (formerClosed types mem)
  have stage := formers_closed (roles := roles) closed own agree
    (by rw [h.single]; intro x hx; exact List.mem_singleton.mp hx ▸ former)
  obtain ⟨result, level, params, indices, paramDomains, indexDomains, minors, motiveDepth, majorDepth,
    shifted, terminal, motiveType, erasure, opening, elimination, minorCount, flagCount, rows, recursor⟩ := h.shape
  obtain ⟨opening, shared⟩ := indexedFormer_congr stage former opening
  refine { h with shape := ⟨result, level, params, indices, paramDomains, indexDomains, minors, motiveDepth,
    majorDepth, shifted, terminal, motiveType, erasure, opening, elimination, minorCount, flagCount,
    fun i c x flag hc hx hf => ?_, recursor⟩ }
  have row := rows i c x flag hc hx hf
  exact indexedConstructor_congr stage
    (ctor_kept agree row.formed (ctorClosed types mem (List.mem_of_getElem? hc))) shared row

/-! ### One recursive member -/

theorem recursiveView_congr (closed : Locality.Closed Γ.1 Γ.2 (Same ann ann')) {params args domains : List Expr}
    {depth : Nat} {domain terminal cursor : Expr} (kept : Kept (Same ann ann') domain)
    (h : RecursiveFieldView ann Γ b m params depth domain terminal args domains cursor) :
    RecursiveFieldView ann' Γ b m params depth domain terminal args domains cursor :=
  { h with opens := (opens_transport closed h.opens kept (by simp)).1 }

theorem recursiveFields_congr (closed : Locality.Closed Γ.1 Γ.2 (Same ann ann'))
    {params fields domains hyps calls walked recs : List Expr} {depth : Nat} {motive recApplied : Expr} {flag : Bool}
    (h : RecursiveFields ann Γ b m params depth motive recApplied fields domains hyps calls walked recs flag)
    (kept : ∀ A ∈ domains, Kept (Same ann ann') A) :
    RecursiveFields ann' Γ b m params depth motive recApplied fields domains hyps calls walked recs flag := by
  induction h with
  | nil => exact .nil
  | plain _ _ _ _ _ _ _ _ _ _ absent ih =>
    exact .plain _ _ _ _ _ _ _ _ _ (ih fun A mem => kept A (List.mem_append_left _ mem)) absent
  | erased _ _ _ _ _ _ _ _ _ _ _ _ _ _ view absent ih =>
    exact .erased _ _ _ _ _ _ _ _ _ _ _ _ _ (ih fun A mem => kept A (List.mem_append_left _ mem))
      (recursiveView_congr closed (kept _ (List.mem_append_right _ (List.mem_singleton_self _))) view) absent
  | recursive _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ view target result hyp recur ih =>
    exact .recursive _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (ih fun A mem => kept A (List.mem_append_left _ mem))
      (recursiveView_congr closed (kept _ (List.mem_append_right _ (List.mem_singleton_self _))) view)
      target result hyp recur

theorem recursiveConstructor_congr {ΓR : Context} (closed : Locality.Closed Γ.1 Γ.2 (Same ann ann'))
    {c : Constructor} {params prefixVars : List Expr} {motive minor : Expr} {level : Level}
    {erasable recursive : Bool}
    (type : Kept (Same ann ann') c.type) (shared : ∀ x ∈ params, Kept (Same ann ann') x)
    (h : RecursiveConstructor ann Γ ΓR b m c params prefixVars motive minor level erasable recursive) :
    RecursiveConstructor ann' Γ ΓR b m c params prefixVars motive minor level erasable recursive := by
  obtain ⟨shifted, fields, paramDomains, domains, resultIndices, hyps, calls, walked, recs, depth, minorType,
    sorts, opening, formed, fold, separation, minorShape, equation⟩ := h.shape
  obtain ⟨opens, _, kept⟩ := opens_transport closed opening.telescope (plainKept opening.shift type)
    (by simpa only [List.take_append_length] using shared)
  exact ⟨h.formed, shifted, fields, paramDomains, domains, resultIndices, hyps, calls, walked, recs, depth,
    minorType, sorts, { opening with telescope := opens }, formed,
    recursiveFields_congr closed fold fun A mem => kept A (List.mem_append_right _ mem),
    separation, minorShape, equation⟩

/-- **The recursive rule** depends on the annotations of the same slots only. -/
theorem recursive_congr (closed : Locality.Closed Γ.1 Γ.2 (HasType Γ)) (own : OwnersTyped Γ)
    (agree : Receives (Same ann ann') Γ b)
    (types : ∀ e ∈ b.entries, Families.Closed e.universes e.constant.type)
    (h : RecursiveMember roles ann Γ b m) : RecursiveMember roles ann' Γ b m := by
  have mem : m ∈ b.members := h.single ▸ List.mem_singleton_self m
  have former := former_kept agree h.formed (formerClosed types mem)
  have stage := formers_closed (roles := roles) closed own agree
    (by rw [h.single]; intro x hx; exact List.mem_singleton.mp hx ▸ former)
  obtain ⟨result, level, params, indices, paramDomains, indexDomains, minors, motiveDepth, majorDepth,
    shifted, terminal, motiveType, erasure, recursion, opening, elimination, minorCount, flagCount, recCount,
    any, rows, recursor⟩ := h.shape
  obtain ⟨opening, shared⟩ := indexedFormer_congr stage former opening
  refine { h with shape := ⟨result, level, params, indices, paramDomains, indexDomains, minors, motiveDepth,
    majorDepth, shifted, terminal, motiveType, erasure, recursion, opening, elimination, minorCount, flagCount,
    recCount, any, fun i c x flag rec hc hx hf hr => ?_, recursor⟩ }
  have row := rows i c x flag rec hc hx hf hr
  exact recursiveConstructor_congr stage
    (ctor_kept agree row.formed (ctorClosed types mem (List.mem_of_getElem? hc))) shared row

/-! ### Mutual blocks -/

theorem mutualView_congr (closed : Locality.Closed Γ.1 Γ.2 (Same ann ann')) {params args domains : List Expr}
    {depth : Nat} {domain terminal cursor : Expr} (kept : Kept (Same ann ann') domain)
    (h : MutualFieldView ann Γ b params depth domain terminal args domains cursor) :
    MutualFieldView ann' Γ b params depth domain terminal args domains cursor :=
  { h with opens := (opens_transport closed h.opens kept (by simp)).1 }

theorem mutualFields_congr (closed : Locality.Closed Γ.1 Γ.2 (Same ann ann'))
    {params pre motives fields domains hyps calls walked recs : List Expr} {depth : Nat} {flag : Bool}
    (h : MutualFields ann Γ b params pre motives depth fields domains hyps calls walked recs flag)
    (kept : ∀ A ∈ domains, Kept (Same ann ann') A) :
    MutualFields ann' Γ b params pre motives depth fields domains hyps calls walked recs flag := by
  induction h with
  | nil => exact .nil
  | plain _ _ _ _ _ _ _ _ _ _ absent ih =>
    exact .plain _ _ _ _ _ _ _ _ _ (ih fun A mem => kept A (List.mem_append_left _ mem)) absent
  | erased _ _ _ _ _ _ _ _ _ _ _ _ _ _ view absent ih =>
    exact .erased _ _ _ _ _ _ _ _ _ _ _ _ _ (ih fun A mem => kept A (List.mem_append_left _ mem))
      (mutualView_congr closed (kept _ (List.mem_append_right _ (List.mem_singleton_self _))) view) absent
  | recursive _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ view member motiveAt shape result hyp recur ih =>
    exact .recursive _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (ih fun A mem => kept A (List.mem_append_left _ mem))
      (mutualView_congr closed (kept _ (List.mem_append_right _ (List.mem_singleton_self _))) view)
      member motiveAt shape result hyp recur

theorem mutualConstructor_congr {ΓR : Context} (closed : Locality.Closed Γ.1 Γ.2 (Same ann ann'))
    {L : MutualLayout} {motive : Expr} {c : Constructor} {cl : MutualConstructorLayout}
    (type : Kept (Same ann ann') c.type) (shared : ∀ x ∈ L.params, Kept (Same ann ann') x)
    (h : MutualConstructor ann Γ ΓR b L m motive c cl) : MutualConstructor ann' Γ ΓR b L m motive c cl := by
  obtain ⟨opens, _, kept⟩ := opens_transport closed h.opening.telescope (plainKept h.opening.shift type)
    (by simpa only [List.take_append_length] using shared)
  exact { h with
    opening := { h.opening with telescope := opens }
    fold := mutualFields_congr closed h.fold fun A mem => kept A (List.mem_append_right _ mem) }

/-- The first former opens the parameters that the other telescopes share. -/
theorem mutual_params_kept {L : MutualLayout} (h : MutualFamily roles ann Γ b L)
    (closed : Locality.Closed (withTypes Γ b roles b.formers).1 (withTypes Γ b roles b.formers).2 (Same ann ann'))
    (types : ∀ m ∈ b.members, Kept (Same ann ann') m.former.type) :
    ∀ x ∈ L.params, Kept (Same ann ann') x := by
  have positive : 0 < b.members.length := lt_of_lt_of_le (by decide) h.several
  have checked := (h.members 0 _ _ (List.getElem?_eq_getElem positive)
    (List.getElem?_eq_getElem (h.memberCount ▸ positive))).former
  obtain ⟨_, vars, _⟩ := opens_transport closed checked.telescope
    (plainKept checked.shift (types _ (List.getElem_mem positive))) (by simp)
  exact fun x mem => vars x (List.mem_append_left _ mem)

/-- **The mutual rule** depends on the annotations of the same slots only. The
chosen layout does not change. -/
theorem mutual_congr {L : MutualLayout} (closed : Locality.Closed Γ.1 Γ.2 (HasType Γ)) (own : OwnersTyped Γ)
    (agree : Receives (Same ann ann') Γ b)
    (types : ∀ e ∈ b.entries, Families.Closed e.universes e.constant.type)
    (h : MutualFamily roles ann Γ b L) : MutualFamily roles ann' Γ b L := by
  have formers := fun m (mem : m ∈ b.members) =>
    former_kept agree (h.formed m mem) (formerClosed types mem)
  have stage := formers_closed (roles := roles) closed own agree formers
  have shared := mutual_params_kept h stage formers
  refine { h with members := fun i m ml hm hl => ?_ }
  have mem := List.mem_of_getElem? hm
  have checked := h.members i m ml hm hl
  obtain ⟨opens, _⟩ := opens_transport stage checked.former.telescope
    (plainKept checked.former.shift (formers m mem)) (by
      split
      · simp
      · simpa only [List.take_append_length] using shared)
  exact { checked with
    former := { checked.former with telescope := opens }
    ctors := fun j c cl hc hj =>
      have row := checked.ctors j c cl hc hj
      mutualConstructor_congr stage
        (ctor_kept agree row.formed (ctorClosed types mem (List.mem_of_getElem? hc))) shared row }

/-! ### The family step -/

/-- **Every ordinary family step** depends on the annotations of the slots
typed before the block and of the block's entries only. -/
theorem step_congr {after : Context} (closed : Locality.Closed Γ.1 Γ.2 (HasType Γ)) (own : OwnersTyped Γ)
    (agree : Receives (Same ann ann') Γ b) (h : FamilyStep roles ann Γ b after) :
    FamilyStep roles ann' Γ b after := by
  have closed' := columns_closed (b := b) (roles := roles) closed
  have own' := columns_owned (b := b) (roles := roles) own
  have agree' := columns_receives (roles := roles) agree
  cases h with
  | nonrecursive m family indexNames declNames recName types bodies =>
    exact .nonrecursive m (indexed_congr closed' own' agree' types family) indexNames declNames recName types bodies
  | recursive m family indexNames declNames recName types bodies =>
    exact .recursive m (recursive_congr closed' own' agree' types family) indexNames declNames recName types bodies
  | «mutual» layout family indexNames declNames recNames types bodies =>
    exact .mutual layout (mutual_congr closed' own' agree' types family) indexNames declNames recNames types bodies
  | empty m family indexNames declNames recName types =>
    exact .empty m family indexNames declNames recName types
  | direct m family indexNames declNames recName types =>
    rcases DirectBatch.direct_congr agree'.prior (.inl ⟨family.nonrecursive, family⟩) with ⟨_, moved⟩ | ⟨flag, _⟩
    · exact .direct m moved indexNames declNames recName types
    · exact absurd (family.nonrecursive.symm.trans flag) (by decide)
  | directRecursive m family indexNames declNames recName types =>
    rcases DirectBatch.direct_congr agree'.prior (.inr ⟨family.recursive, family⟩) with ⟨flag, _⟩ | ⟨_, moved⟩
    · exact absurd (family.recursive.symm.trans flag) (by decide)
    · exact .directRecursive m moved indexNames declNames recName types

end VLean.K.Family.Annotations
