import Proof.EndToEnd.Selection.Rank
import Proof.EndToEnd.Selection.Quotient.Identity
import Proof.EndToEnd.Selection.Quotient.Templates
import Proof.K.History.Quotient.Members

/-! A quotient constant of the full history can be added to every selected
history. Its rule reads Eq, and for the later constants also Quot and Quot.mk.
Those declarations are in the full history too, and each of them can be
admitted after any selected declarations. So they are added first when they
are missing. No axiom set is involved, since a selection may retain more
declarations than its bound requires. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Selection
open Swirl hiding total
open Core Core.Families Core.Admission TermAdmission
open Core.Admission.QuotientPackage (Part eqType template memberName)
open K.History K.History.Projection
open K.Point.Quotient (part memberPin)
open K.ExportCore (paramDigest)
open Pins (Named)
open FamilySoundness.NestedRelaxedRoleSlots (blockMatches_decode recNames_of_step)
open ConLeche (eqName quotName quotMkName)

/-! ### The Eq family of a history -/

private def withoutEq (id : Reserved.FamilyIdentity) : Bool :=
  !(id.constructors.map Prod.fst).contains eqName

private theorem no_eq_constructor {n : ConLeche.Name} {id : Reserved.FamilyIdentity}
    (found : Reserved.familyRecord n = some id ∨ Reserved.generatedFamilies.lookup n = some id) :
    withoutEq id = true := by
  rcases found with found | found
  · unfold Reserved.familyRecord at found
    dsimp only at found
    repeat' first | split at found | contradiction
    all_goals obtain rfl := Option.some.inj found.symm; subst_vars; decide
  · have check : Reserved.generatedFamilies.all (fun r => withoutEq r.2) = true := by decide
    obtain ⟨l,r,eq,_⟩ := List.lookup_eq_some_iff.mp found
    exact List.all_eq_true.mp check _ (eq ▸ List.mem_append_right l (.head r))

private theorem eq_former {b : Families.Block} {roles : Roles} {ann : Nat → Option Nat}
    {before after : Context} {h : Reserved.History} (step : FamilyStep roles ann before b after)
    (matched : Reserved.blockMatches h b = true) {e : Entry} (member : e ∈ b.entries)
    (equality : e.constant.name = eqName) :
    ∃ m ∈ b.members, e.constant = m.former := by
  obtain ⟨m,id,only,found,former,size,ctor⟩ := blockMatches_decode matched
  have none := no_eq_constructor found
  simp only [withoutEq, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at none
  obtain ⟨m',mem,entry⟩ := Closure.entryMember member
  obtain rfl : m' = m := by simpa [only] using mem
  rcases entry with former' | recursor | ⟨c,hc,eq⟩
  · exact ⟨m',mem,former'⟩
  · rw [recursor, recNames_of_step step m' mem] at equality
    simp [eqName] at equality
  · obtain ⟨k,get⟩ := List.mem_iff_getElem?.mp hc
    have lt : k < id.constructors.length := by rw [size]; exact (List.getElem?_eq_some_iff.mp get).1
    have name := ctor k c _ get (List.getElem?_eq_getElem lt)
    exact (none (List.mem_map.mpr ⟨_,List.getElem_mem lt,
      name.symm.trans ((congrArg Constant.name eq).symm.trans equality)⟩)).elim

/-- The slot named Eq is the former of the Eq block. -/
theorem family_of_eq {name : Nat → ConLeche.Name} (injective : Function.Injective name)
    {ds : List Declaration} {Γ : Context} (ok : Admits ds Γ)
    (named : ∀ i n, (i,n) ∈ historyEntries ds → name i = n) {i : Nat}
    (listed : (i,eqName) ∈ historyEntries ds) :
    ∃ s : Equality.Slots, s.former = i ∧ .family (Equality.block (s := s)) ∈ ds := by
  have prot : eqName ∈ Reserved.protectedNames := by decide
  induction ok with
  | empty => contradiction
  | @point prior before after d prev _ step ih =>
    rcases List.mem_append.mp listed with now | old
    · cases step with
      | admit _ auth =>
        have same : d.name = eqName := (congrArg Prod.snd (List.mem_singleton.mp now)).symm
        have matched := auth (same ▸ prot)
        have notAuto : d.name ≠ Reserved.autoParamName := by rw [same]; decide
        have plain := ReservedPointMatches.old_of_non_auto notAuto matched
        have record : Reserved.record eqName = none := by decide
        have generated : Reserved.generatedPoints.lookup eqName = none := by decide
        simp [Reserved.pointMatches, Reserved.generatedPointMatches, same, record, generated] at plain
    · obtain ⟨s,eq,mem⟩ := ih (fun j n h => named j n (List.mem_append_right _ h)) old
      exact ⟨s,eq,.tail _ mem⟩
  | @quotient prior before after d prev _ step ih =>
    rcases List.mem_append.mp listed with now | old
    · have ne (p : Part) : eqName ≠ memberName p := by cases p <;> decide
      exact (ne d.part (congrArg Prod.snd (List.mem_singleton.mp now))).elim
    · obtain ⟨s,eq,mem⟩ := ih (fun j n h => named j n (List.mem_append_right _ h)) old
      exact ⟨s,eq,.tail _ mem⟩
  | @family prior before after b prev fresh names auth step ih =>
    rcases List.mem_append.mp listed with now | old
    · obtain ⟨e,mem,eq⟩ := List.mem_map.mp now
      have same : e.constant.name = eqName := congrArg Prod.snd eq
      have index : e.constant.index = i := congrArg Prod.fst eq
      have matched := auth e mem (same ▸ prot)
      obtain ⟨m,hm,former⟩ := eq_former step matched mem same
      obtain ⟨s,slot,whole⟩ := Equality.block_of_step injective
        (fun j n hit => named j n (List.mem_append_right _ (canonicalEntry hit)))
        (fun e he => named _ _ (List.mem_append_left _ (List.mem_map_of_mem he)))
        step hm (former ▸ same) matched
      exact ⟨s,slot.trans ((congrArg Constant.index former).symm.trans index),whole ▸ .head _⟩
    · obtain ⟨s,eq,mem⟩ := ih (fun j n h => named j n (List.mem_append_right _ h)) old
      exact ⟨s,eq,.tail _ mem⟩
  | @nested prior before after p src w prev _ unprotected step ih =>
    rcases List.mem_append.mp listed with now | old
    · obtain ⟨c,mem,eq⟩ := List.mem_map.mp now
      have same : c.name = eqName := congrArg Prod.snd eq
      exact (unprotected c mem (same ▸ prot)).elim
    · obtain ⟨s,eq,mem⟩ := ih (fun j n h => named j n (List.mem_append_right _ h)) old
      exact ⟨s,eq,.tail _ mem⟩

/-- The identity check of the Eq block reads no earlier name. -/
theorem Equality.matched (s : Equality.Slots) (h : Reserved.History) :
    Reserved.blockMatches h (Equality.block (s := s)) = true := by
  unfold Reserved.blockMatches Equality.block Equality.member Equality.constructor
  simp only [Reserved.familyRecord, ↓reduceIte, Option.orElse, Reserved.matchesType, Id.run]
  simp [Reserved.namedTerm, Equality.formerType, Equality.constructorType, eqType, apps]
  simp [CoreSoundness.term]
  rfl

/-! ### Replaying one declaration of the full history -/

variable {params : Array F} {log : J0.Log} {ids : Assignment}
  {ds kept more : List Declaration} {Γ Δ Θ : Context} {d : Declaration} {i : Nat}

/-- A typed slot keeps its owner, except possibly for the proof of a theorem. -/
theorem keeps (selected : Selection ds kept Δ) (full : Admits ds Γ) (mem : d ∈ ds)
    (owns : Owns d i) (typed : HasType Δ i) : ∃ d' ∈ kept, K.Replay d d' :=
  selected.projection.retained full selected.admitted typed mem owns

theorem vacant (selected : Selection ds kept Δ) (full : Admits ds Γ) (mem : d ∈ ds)
    (owns : Owns d i) (absent : ¬HasType Δ i) : ∀ c ∈ d.constants, Fresh Δ c.1 := by
  intro c hc u t q typed
  obtain ⟨d',keptMem,replay⟩ := selected.keeps full mem ⟨c.2,hc⟩ ⟨u,t,q,typed⟩
  exact absent ((typed_iff selected.admitted i).mpr ⟨d',keptMem,(replay.owns i).mp owns⟩)

theorem newNames (selected : Selection ds kept Δ) (full : Admitted ids log ds Γ)
    (mem : d ∈ ds) (fresh : ∀ c ∈ d.constants, Fresh Δ c.1) : NewNames kept d := by
  intro c hc prev hp old ho eq
  have now := full.recorded.named (List.mem_flatMap.mpr ⟨d,mem,hc⟩)
  have listed : (old.1,old.2) ∈ historyEntries kept := List.mem_flatMap.mpr ⟨prev,hp,ho⟩
  have before := full.recorded.named (selected.projection.entries listed)
  have same : c.1 = old.1 := ids.labels (now.trans (eq.trans before.symm))
  obtain ⟨u,t,q,typed⟩ := (typeInHistory selected.admitted old.1).mpr ⟨_,listed⟩
  exact fresh c hc u t q (same ▸ typed)

theorem canonical_at (selected : Selection ds kept Δ) (full : Admitted ids log ds Γ)
    {n : ConLeche.Name} (listed : (i,n) ∈ historyEntries ds) (typed : HasType Δ i)
    (prot : n ∈ Reserved.protectedNames) : canonical kept i = some n := by
  obtain ⟨n',mem⟩ := (typeInHistory selected.admitted i).mp typed
  obtain rfl : n = n' := (full.recorded.named listed).symm.trans
    (full.recorded.named (selected.projection.entries mem))
  exact canonicalProtected selected.admitted
    (K.Family.DirectBatch.nestedUnprotected selected.admitted) mem prot

/-- Retaining a declaration which is not a point leaves the axioms unchanged. -/
theorem add (selected : Selection ds kept Δ) (mem : d ∈ ds)
    (other : ∀ p, d ≠ .point p) (step : Admits (d :: kept) Θ) : Selection ds (d :: kept) Θ where
  projection x hx := by
    rcases List.mem_cons.mp hx with rfl | old
    · exact ⟨_,mem,.same _⟩
    · exact selected.projection x old
  admitted := step
  standard := by
    intro later p prior eq ax
    cases later with
    | nil => exact (other p (List.cons.inj eq).1).elim
    | cons x later => exact selected.standard later p prior (List.cons.inj eq).2 ax

/-- Slot `i` can be typed by retaining more declarations. -/
def Reachable (ds kept : List Declaration) (i : Nat) : Prop :=
  ∃ more Θ, List.IsSuffix kept more ∧ Selection ds more Θ ∧ HasType Θ i

theorem owned (selected : Selection ds kept Δ) (mem : d ∈ kept) (owns : Owns d i) :
    HasType Δ i := (typed_iff selected.admitted i).mpr ⟨d,mem,owns⟩

/-! ### Eq -/

theorem reach_eq (full : Admitted ids log ds Γ) (selected : Selection ds kept Δ)
    (listed : (i,eqName) ∈ historyEntries ds) : Reachable ds kept i := by
  by_cases typed : HasType Δ i
  · exact ⟨_,_,List.suffix_refl _,selected,typed⟩
  obtain ⟨s,rfl,mem⟩ := family_of_eq ids.labels full.reaches
    (fun _ _ h => full.recorded.named h) listed
  have owns : Owns (.family (Equality.block (s := s))) s.former :=
    ⟨eqName,List.mem_map.mpr ⟨_,.head _,rfl⟩⟩
  have fresh := selected.vacant full.reaches mem owns typed
  have added := selected.add mem (by simp) (.family selected.admitted
    (fun e he => fresh _ (List.mem_map_of_mem he)) (selected.newNames full mem fresh)
    (fun _ _ _ => Equality.matched s _) (Equality.admission _ _ _))
  exact ⟨_,_,List.suffix_cons _ _,added,added.owned (.head _) owns⟩

/-- A typed Eq slot publishes the two facts read by the quotient rule. -/
theorem eq_facts (selected : Selection ds kept Δ) (full : Admitted ids log ds Γ)
    (listed : (i,eqName) ∈ historyEntries ds) (typed : HasType Δ i) :
    Δ.2.isInd i = true ∧ Δ.1.constType i 1 eqType 0 := by
  obtain ⟨s,rfl,mem⟩ := family_of_eq ids.labels full.reaches
    (fun _ _ h => full.recorded.named h) listed
  have owns : Owns (.family (Equality.block (s := s))) s.former :=
    ⟨eqName,List.mem_map.mpr ⟨_,.head _,rfl⟩⟩
  obtain ⟨d,kept,replay⟩ := selected.keeps full.reaches mem owns typed
  cases replay
  have facts := placed selected.admitted
  constructor
  · refine (congrArg Total.isInd (facts.total _ kept _ owns)).trans ?_
    simp [total, own, published, withTypes, Equality.block, Equality.member, Block.entries,
      Block.formers]
  · exact (facts.constType _ _ _ _).mpr ⟨_,kept,.inr ⟨_,.head _,rfl,rfl,rfl⟩⟩

/-! ### The quotient constants -/

/-- The declaration at the slot of a quotient name. -/
theorem quotient_named (setup : K.History.Setup params log) (named : Named params ids)
    (full : Admitted ids log ds Γ) (j : Fin 4)
    (listed : (i,memberName (part j)) ∈ historyEntries ds) :
    ∃ q, .quotient q ∈ ds ∧ q.index = i ∧ q.part = part j := by
  obtain rfl : i = ids.slot (paramDigest params (memberPin j)) :=
    ids.labels ((full.recorded.named listed).trans (Quotient.member_name named j).symm)
  exact Quotient.quotient_at setup full j ((typeInHistory full.reaches _).mpr ⟨_,listed⟩)

/-- The names read by the rule of a quotient occur in the full history. -/
theorem quotient_reads (ok : Admits ds Γ) {q : QuotientEntry} (mem : .quotient q ∈ ds) :
    (q.eqIndex,eqName) ∈ historyEntries ds ∧
    (q.part ≠ .former → (q.former,quotName) ∈ historyEntries ds) ∧
    (q.part = .lift ∨ q.part = .ind → (q.ctor,quotMkName) ∈ historyEntries ds) := by
  have weaken {d : Declaration} {xs : List Declaration} {i n} (h : (i,n) ∈ historyEntries xs) :
      (i,n) ∈ historyEntries (d :: xs) := List.mem_append_right _ h
  induction ok with
  | empty => contradiction
  | point _ _ _ ih | family _ _ _ _ _ ih | nested _ _ _ _ ih =>
    obtain ⟨a,b,c⟩ := ih ((List.mem_cons.mp mem).resolve_left (by simp))
    exact ⟨weaken a,fun h => weaken (b h),fun h => weaken (c h)⟩
  | quotient _ _ step ih =>
    rcases List.mem_cons.mp mem with same | old
    · cases same
      cases step with
      | admit _ _ equality _ former ctor _ lift =>
        refine ⟨weaken (canonicalEntry equality),fun h => weaken (canonicalEntry (former h)),?_⟩
        rintro (h | h)
        · exact weaken (canonicalEntry (lift h).1)
        · exact weaken (canonicalEntry (ctor h))
    · obtain ⟨a,b,c⟩ := ih old
      exact ⟨weaken a,fun h => weaken (b h),fun h => weaken (c h)⟩

private theorem former_facts (selected : Selection ds kept Δ) (full : Admitted ids log ds Γ)
    (setup : K.History.Setup params log) (named : Named params ids)
    (listed : (i,quotName) ∈ historyEntries ds) (typed : HasType Δ i) (e f m : Nat) :
    Δ.1.constType i 1 (template e f m .former) 0 := by
  obtain ⟨q,mem,rfl,role⟩ := quotient_named setup named full 0 listed
  obtain ⟨d,kept,replay⟩ := selected.keeps full.reaches mem (owns_quotient.mpr rfl) typed
  cases replay
  refine ((placed selected.admitted).constType _ _ _ _).mpr ⟨_,kept,.inr ?_⟩
  rcases q with ⟨index,p,eq,quot,mk⟩
  cases role
  exact ⟨rfl,rfl,rfl⟩

private theorem ctor_facts (selected : Selection ds kept Δ) (full : Admitted ids log ds Γ)
    (setup : K.History.Setup params log) (named : Named params ids) {f : Nat}
    (former : (f,quotName) ∈ historyEntries ds)
    (listed : (i,quotMkName) ∈ historyEntries ds) (typed : HasType Δ i) (e m : Nat) :
    Δ.1.constType i 1 (template e f m .ctor) 0 ∧ Δ.1.kind i = .quotMkSlot ∧
      Δ.1.slotType i = template e f m .ctor := by
  obtain ⟨q,mem,rfl,role⟩ := quotient_named setup named full 1 listed
  have same : q.former = f := by
    have reads := (quotient_reads full.reaches mem).2.1 (by rw [role]; decide)
    exact ids.labels ((full.recorded.named reads).trans (full.recorded.named former).symm)
  have owns : Owns (.quotient q) q.index := owns_quotient.mpr rfl
  obtain ⟨d,kept,replay⟩ := selected.keeps full.reaches mem owns typed
  cases replay
  have facts := placed selected.admitted
  have slot := facts.total _ kept _ owns
  rcases q with ⟨index,p,eq,quot,mk⟩
  cases role
  cases same
  refine ⟨(facts.constType _ _ _ _).mpr ⟨_,kept,.inr ⟨rfl,rfl,rfl⟩⟩,
    (congrArg Total.kind slot).trans ?_,(congrArg Total.slotType slot).trans ?_⟩
  · simp [total, own, publishQuotient, publish]
  · simp [total, own, publishQuotient, publish]; rfl

/-- One quotient constant is admitted when the slots read by its rule are typed. -/
theorem quotient (selected : Selection ds kept Δ) (full : Admitted ids log ds Γ)
    (setup : K.History.Setup params log) (named : Named params ids) {q : QuotientEntry}
    (mem : .quotient q ∈ ds) (equality : HasType Δ q.eqIndex)
    (former : q.part ≠ .former → HasType Δ q.former)
    (ctor : q.part = .lift ∨ q.part = .ind → HasType Δ q.ctor) (absent : ¬HasType Δ q.index) :
    Selection ds (.quotient q :: kept) (publishQuotient Δ q) := by
  obtain ⟨eqListed,formerListed,ctorListed⟩ := quotient_reads full.reaches mem
  have fresh := selected.vacant full.reaches mem (owns_quotient.mpr rfl) absent
  obtain ⟨inductive_,eqTyped⟩ := selected.eq_facts full eqListed equality
  have made (h : q.part = .lift ∨ q.part = .ind) :=
    ctor_facts selected full setup named (formerListed (by rcases h with h | h <;> rw [h] <;> decide))
      (ctorListed h) (ctor h) q.eqIndex q.ctor
  refine selected.add mem (by simp) (.quotient selected.admitted (selected.newNames full mem fresh)
    (.admit (fresh _ (.head _)) inductive_ (selected.canonical_at full eqListed equality (by decide))
      ⟨_,eqTyped⟩
      (fun h => selected.canonical_at full (formerListed h) (former h) (by decide))
      (fun h => selected.canonical_at full (ctorListed (.inr h)) (ctor (.inr h)) (by decide))
      (Templates.checked (fun _ => ⟨_,eqTyped⟩)
        (fun h => ⟨_,former_facts selected full setup named (formerListed h) (former h) _ _ _⟩)
        (fun h => ⟨_,(made (.inr h)).1⟩))
      (fun h => ?_)))
  obtain ⟨typed,kind,same⟩ := made (.inl h)
  exact ⟨selected.canonical_at full (ctorListed (.inl h)) (ctor (.inl h)) (by decide),kind,
    _,same.symm ▸ typed⟩

private theorem reach_with (full : Admitted ids log ds Γ) (setup : K.History.Setup params log)
    (named : Named params ids) (selected : Selection ds kept Δ) {q : QuotientEntry}
    (mem : .quotient q ∈ ds) (equality : HasType Δ q.eqIndex)
    (former : q.part ≠ .former → HasType Δ q.former)
    (ctor : q.part = .lift ∨ q.part = .ind → HasType Δ q.ctor) : Reachable ds kept q.index := by
  by_cases typed : HasType Δ q.index
  · exact ⟨_,_,List.suffix_refl _,selected,typed⟩
  have added := selected.quotient full setup named mem equality former ctor typed
  exact ⟨_,_,List.suffix_cons _ _,added,added.owned (.head _) (owns_quotient.mpr rfl)⟩

private theorem reach_former (full : Admitted ids log ds Γ) (setup : K.History.Setup params log)
    (named : Named params ids) (selected : Selection ds kept Δ)
    (listed : (i,quotName) ∈ historyEntries ds) : Reachable ds kept i := by
  obtain ⟨q,mem,rfl,role⟩ := quotient_named setup named full 0 listed
  change q.part = .former at role
  obtain ⟨more,Θ,inc,larger,equality⟩ := reach_eq full selected (quotient_reads full.reaches mem).1
  obtain ⟨last,Ξ,inc',largest,typed⟩ := reach_with full setup named larger mem equality
    (fun h => (h role).elim) (fun h => by simp [role] at h)
  exact ⟨last,Ξ,inc.trans inc',largest,typed⟩

private theorem reach_ctor (full : Admitted ids log ds Γ) (setup : K.History.Setup params log)
    (named : Named params ids) (selected : Selection ds kept Δ)
    (listed : (i,quotMkName) ∈ historyEntries ds) : Reachable ds kept i := by
  obtain ⟨q,mem,rfl,role⟩ := quotient_named setup named full 1 listed
  change q.part = .ctor at role
  have reads := quotient_reads full.reaches mem
  obtain ⟨_,_,inc₁,s₁,equality⟩ := reach_eq full selected reads.1
  obtain ⟨_,_,inc₂,s₂,former⟩ := reach_former full setup named s₁ (reads.2.1 (by simp [role]))
  obtain ⟨last,Ξ,inc₃,s₃,typed⟩ := reach_with full setup named s₂ mem
    (typed_extend s₁.admitted s₂.admitted inc₂ equality) (fun _ => former)
    (fun h => by simp [role] at h)
  exact ⟨last,Ξ,(inc₁.trans inc₂).trans inc₃,s₃,typed⟩

/-- Every quotient constant of the full history can be added to a selected
history, together with the constants its rule reads. -/
theorem reach_quotient (full : Admitted ids log ds Γ) (setup : K.History.Setup params log)
    (named : Named params ids) (selected : Selection ds kept Δ) {q : QuotientEntry}
    (mem : .quotient q ∈ ds) : Reachable ds kept q.index := by
  obtain ⟨eqListed,formerListed,ctorListed⟩ := quotient_reads full.reaches mem
  obtain ⟨_,_,inc₁,s₁,equality⟩ := reach_eq full selected eqListed
  by_cases first : q.part = .former
  · obtain ⟨last,Ξ,inc₂,s₂,typed⟩ := reach_with full setup named s₁ mem equality
      (fun h => (h first).elim) (fun h => by simp [first] at h)
    exact ⟨last,Ξ,inc₁.trans inc₂,s₂,typed⟩
  obtain ⟨_,_,inc₂,s₂,former⟩ := reach_former full setup named s₁ (formerListed first)
  have equality₂ := typed_extend s₁.admitted s₂.admitted inc₂ equality
  by_cases late : q.part = .lift ∨ q.part = .ind
  · obtain ⟨_,_,inc₃,s₃,ctor⟩ := reach_ctor full setup named s₂ (ctorListed late)
    obtain ⟨last,Ξ,inc₄,s₄,typed⟩ := reach_with full setup named s₃ mem
      (typed_extend s₂.admitted s₃.admitted inc₃ equality₂)
      (fun _ => typed_extend s₂.admitted s₃.admitted inc₃ former) (fun _ => ctor)
    exact ⟨last,Ξ,((inc₁.trans inc₂).trans inc₃).trans inc₄,s₄,typed⟩
  · obtain ⟨last,Ξ,inc₃,s₃,typed⟩ := reach_with full setup named s₂ mem equality₂
      (fun _ => former) (fun h => (late h).elim)
    exact ⟨last,Ξ,(inc₁.trans inc₂).trans inc₃,s₃,typed⟩

end VLean.EndToEnd.Selection
