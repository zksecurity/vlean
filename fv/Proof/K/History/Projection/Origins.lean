import Proof.K.History.Projection.Steps

/-! Every fact of an admitted context comes from one declaration of its
history, and each slot belongs to a unique declaration. -/

set_option autoImplicit false
namespace VLean.K.History.Projection
open VLean.Core VLean.Core.Families VLean.Core.Admission VLean.TermAdmission

/-- The context `Γ` consists of the facts of the declarations in `ds`. -/
structure Placed (ds : List Declaration) (Γ : Context) : Prop where
  total : ∀ d ∈ ds, ∀ i, Owns d i → total Γ i = total (own d) i
  blank : ∀ i, Fresh Γ i → Projection.total Γ i = Projection.total empty i
  exprPrivate : ∀ e, Γ.2.exprPrivate e = false
  constType : ∀ c n t q, Γ.1.constType c n t q ↔ ∃ d ∈ ds, (own d).1.constType c n t q
  constValue : ∀ c v q, Γ.1.constValue c v q ↔ ∃ d ∈ ds, (own d).1.constValue c v q
  recData : ∀ c np ni q, Γ.1.recData c np ni q ↔ ∃ d ∈ ds, (own d).1.recData c np ni q
  ctorOf : ∀ k c j, Γ.2.ctorOf k c j ↔ ∃ d ∈ ds, (own d).2.ctorOf k c j
  indData : ∀ c np ni nc rf, Γ.2.indData c np ni nc rf ↔ ∃ d ∈ ds, (own d).2.indData c np ni nc rf
  ctorData : ∀ k np nf q, Γ.2.ctorData k np nf q ↔ ∃ d ∈ ds, (own d).2.ctorData k np nf q
  recK : ∀ r n q, Γ.2.recK r n q ↔ ∃ d ∈ ds, (own d).2.recK r n q
  recItem : ∀ r j nf k body, Γ.2.recItem r j nf k body ↔ ∃ d ∈ ds, (own d).2.recItem r j nf k body

theorem Placed.empty : Placed [] Admission.empty := by
  constructor <;> intros <;> simp_all [Admission.empty,RecursorRows.emptyDeclarations]

variable {prior ds : List Declaration} {before after Γ : Context} {d : Declaration}

theorem Placed.add (old : Placed prior before) (adds : Adds before d after)
    (fresh : ∀ i, Owns d i → Fresh before i) : Placed (d :: prior) after where
  total := by
    intro x mem i owns
    rcases List.mem_cons.mp mem with rfl | earlier
    · exact adds.inside i owns (old.blank i (fresh i owns))
    · have away : ¬Owns d i := by
        intro new
        obtain ⟨n,t,q,typed⟩ := ((own_scoped x).typed i).mpr owns
        exact fresh i new n t q ((old.constType i n t q).mpr ⟨x,earlier,typed⟩)
      exact (adds.outside i away).trans (old.total x earlier i owns)
  blank := by
    intro i vacant
    have away : ¬Owns d i := by
      intro new
      obtain ⟨n,t,q,typed⟩ := ((own_scoped d).typed i).mpr new
      exact vacant n t q ((adds.constType i n t q).mpr (.inr typed))
    exact (adds.outside i away).trans
      (old.blank i fun n t q typed => vacant n t q ((adds.constType i n t q).mpr (.inl typed)))
  exprPrivate e := (adds.exprPrivate e).trans (old.exprPrivate e)
  constType c n t q := by simp [adds.constType,old.constType,or_comm]
  constValue c v q := by simp [adds.constValue,old.constValue,or_comm]
  recData c np ni q := by simp [adds.recData,old.recData,or_comm]
  ctorOf k c j := by simp [adds.ctorOf,old.ctorOf,or_comm]
  indData c np ni nc rf := by simp [adds.indData,old.indData,or_comm]
  ctorData k np nf q := by simp [adds.ctorData,old.ctorData,or_comm]
  recK r n q := by simp [adds.recK,old.recK,or_comm]
  recItem r j nf k body := by simp [adds.recItem,old.recItem,or_comm]

theorem placed (ok : Admits ds Γ) : Placed ds Γ := by
  induction ok with
  | empty => exact .empty
  | @point _ _ _ d _ _ step ih =>
    cases step with
    | admit fresh => exact ih.add (adds_point d) fun i owns => owns_point.mp owns ▸ fresh
  | @quotient _ _ _ d _ _ step ih =>
    cases step with
    | admit fresh => exact ih.add (adds_quotient d) fun i owns => owns_quotient.mp owns ▸ fresh
  | family _ fresh _ authentic step ih =>
    rw [familyResult step]
    refine ih.add (adds_family fun e mem => roles_agree authentic mem) fun i owns => ?_
    obtain ⟨e,mem,rfl⟩ := owns_family.mp owns
    exact fresh e mem
  | @nested _ _ _ p _ _ _ _ unprotected step ih =>
    rw [step.publication]
    refine ih.add (adds_nested fun e mem => roles_agree (fun e mem bad => ?_) mem) fun i owns => ?_
    · exact (unprotected e.constant (List.mem_append_left _ (List.mem_map_of_mem mem)) bad).elim
    · obtain ⟨c,mem,rfl⟩ := owns_nested.mp owns
      exact nestedFresh step mem

theorem typed_iff (ok : Admits ds Γ) (i : Nat) : HasType Γ i ↔ ∃ d ∈ ds, Owns d i := by
  rw [typeInHistory ok]
  simp only [historyEntries,List.mem_flatMap,Owns]
  grind

/-- A slot is introduced by only one declaration of an admitted history. -/
theorem owner_unique (ok : Admits ds Γ) {i : Nat} {a b : Declaration} (ha : a ∈ ds) (hb : b ∈ ds)
    (oa : Owns a i) (ob : Owns b i) : a = b := by
  have distinct := indicesDistinct ok
  clear ok
  induction ds with
  | nil => contradiction
  | cons d ds ih =>
    simp only [historyEntries,List.flatMap_cons,List.map_append,List.nodup_append] at distinct
    have apart {x : Declaration} (mem : x ∈ ds) (new : Owns d i) (old : Owns x i) : False := by
      obtain ⟨n,hn⟩ := new
      obtain ⟨m,hm⟩ := old
      exact distinct.2.2 i (List.mem_map.mpr ⟨_,hn,rfl⟩) i
        (List.mem_map.mpr ⟨_,List.mem_flatMap.mpr ⟨x,mem,hm⟩,rfl⟩) rfl
    rcases List.mem_cons.mp ha with eqa | olda <;> rcases List.mem_cons.mp hb with eqb | oldb
    · exact eqa.trans eqb.symm
    · exact (apart oldb (eqa ▸ oa) ob).elim
    · exact (apart olda (eqb ▸ ob) oa).elim
    · exact ih olda oldb distinct.2.1

end VLean.K.History.Projection
