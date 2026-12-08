import Proof.Families.NestedSourceView
import Proof.Families.NestedSourceEnv
import Proof.Families.NestedPublicLookups
import Proof.TermAdmission.Ownership
import Proof.TermAdmission.HistoryNames
import Proof.TermAdmission.Semantics
import Proof.TermAdmission.PublicNestedModel
import Spec.Rules.Families.NestedSources

/-!
# The finite source table against the history

A `Sources before groups` table is read as raw slot data. This module shows, for tables whose groups
are groups of the earlier history:

* `SourceView`: every record is a published raw type (the table's own validity);
* `ConstructorsResolve`: every family record's constructors are table records (completeness and
  distinct slots);
* `FamilyLookups r`: under a constant map sending the positional name of each slot to the history's
  name, the table's family and constructor records correspond to the stored records, on the
  fields the positivity walk consumes. The constructors' field counts agree because the public
  context carries one `ctorData` per slot: that function is proved here from the history.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedSourcesBridge
open VLean.Core VLean.Core.Admission VLean.Core.Families VLean.Core.Families.Nested
  VLean.Core.Families.Nested.PublicCheck VLean.TermAdmission VLean.CoreSoundness
open VLean.FamilySoundness.NestedSourceEnv

/-! ## The public constructor data of a reachable context -/

theorem nodup_map_inj {α β : Type} (f : α → β) :
    ∀ {l : List α}, (l.map f).Nodup → ∀ {x y : α}, x ∈ l → y ∈ l → f x = f y → x = y
  | [], _, _, _, hx, _, _ => nomatch hx
  | a :: l, nd, x, y, hx, hy, h => by
    simp only [List.map_cons, List.nodup_cons] at nd
    rcases List.mem_cons.mp hx with rfl | hx'
    · rcases List.mem_cons.mp hy with rfl | hy'
      · rfl
      · exact absurd (h ▸ List.mem_map_of_mem hy') nd.1
    · rcases List.mem_cons.mp hy with rfl | hy'
      · exact absurd (h ▸ List.mem_map_of_mem hx') nd.1
      · exact nodup_map_inj f nd.2 hx' hy' h

/-- The block's entries have distinct indices, so a constructor is determined by its index. -/
theorem block_ctor_unique {b : Block} (hnd : (b.entries.map (·.constant.index)).Nodup)
    {m m' : Member} (hm : m ∈ b.members) (hm' : m' ∈ b.members) {d d' : Constructor}
    (hd : d ∈ m.ctors) (hd' : d' ∈ m'.ctors) (h : d.index = d'.index) : d = d' := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hd
  obtain ⟨i', hi'⟩ := List.mem_iff_getElem?.mp hm'
  obtain ⟨j', hj'⟩ := List.mem_iff_getElem?.mp hd'
  have e1 := ctor_entry hi hj
  have e2 := ctor_entry hi' hj'
  have := nodup_map_inj _ hnd e1 e2 h
  simp only [Entry.mk.injEq] at this
  obtain ⟨hc, hp, -⟩ := this
  simp only [Position.ctor.injEq] at hp
  obtain ⟨rfl, rfl⟩ := hp
  rw [hi] at hi'
  obtain rfl := Option.some.inj hi'
  rw [hj] at hj'
  exact Option.some.inj hj'

theorem family_entries_nodup {roles ann before b after} (step : FamilyStep roles ann before b after) :
    (b.entries.map (·.constant.index)).Nodup := by
  cases step <;> assumption

theorem nested_entries_nodup {roles ann c p shadow layout aux after}
    (step : Certificate roles ann c p shadow layout aux after) :
    (p.original.entries.map (·.constant.index)).Nodup := by
  have ids : ((p.original.entries.map (·.constant.index) ++ p.auxiliary.map (·.constant.index)) ++
      c.hidden).Nodup := by simpa only [List.append_assoc] using step.fresh.1
  exact (List.nodup_append.mp (List.nodup_append.mp ids).1).1

/-- What a reachable context says about constructor data. -/
def CtorOK (xs : List Declaration) (Γ : Context) : Prop :=
  (∀ k np nf q np' nf' q', Γ.2.ctorData k np nf q → Γ.2.ctorData k np' nf' q' →
    np = np' ∧ nf = nf') ∧
  (∀ b, Declaration.family b ∈ xs → ∀ m ∈ b.members, ∀ d ∈ m.ctors, ∀ q,
    Γ.2.ctorData d.index b.numParams d.numFields q) ∧
  (∀ p : PublicBlock, Declaration.nested p ∈ xs → ∀ m ∈ p.original.members, ∀ d ∈ m.ctors, ∀ q,
    Γ.2.ctorData d.index p.original.numParams d.numFields q)

/-- A block published on top of an earlier context. -/
theorem ctorOK_block {xs : List Declaration} {Γ Γ' : Context} (b : Block)
    (old : CtorOK xs Γ) (owners : OwnersTyped Γ)
    (fresh : ∀ e ∈ b.entries, Fresh Γ e.constant.index)
    (nodup : (b.entries.map (·.constant.index)).Nodup)
    (hC : ∀ k np nf q, Γ'.2.ctorData k np nf q ↔ Γ.2.ctorData k np nf q ∨
      ∃ m ∈ b.members, ∃ d ∈ m.ctors, d.index = k ∧ np = b.numParams ∧ nf = d.numFields) :
    (∀ k np nf q np' nf' q', Γ'.2.ctorData k np nf q → Γ'.2.ctorData k np' nf' q' →
      np = np' ∧ nf = nf') ∧
    (∀ m ∈ b.members, ∀ d ∈ m.ctors, ∀ q, Γ'.2.ctorData d.index b.numParams d.numFields q) ∧
    (∀ k np nf q, Γ.2.ctorData k np nf q → Γ'.2.ctorData k np nf q) := by
  have newFresh {m : Member} (hm : m ∈ b.members) {d : Constructor} (hd : d ∈ m.ctors) :
      Fresh Γ d.index := by
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hd
    exact fresh _ (ctor_entry hi hj)
  refine ⟨?_, fun m hm d hd q => (hC _ _ _ _).mpr (.inr ⟨m, hm, d, hd, rfl, rfl, rfl⟩),
    fun k np nf q h => (hC _ _ _ _).mpr (.inl h)⟩
  intro k np nf q np' nf' q' h1 h2
  rcases (hC _ _ _ _).mp h1 with o1 | ⟨m, hm, d, hd, hk, hnp, hnf⟩ <;>
    rcases (hC _ _ _ _).mp h2 with o2 | ⟨m', hm', d', hd', hk', hnp', hnf'⟩
  · exact old.1 _ _ _ _ _ _ _ o1 o2
  · obtain ⟨u, t, q0, ty⟩ := owners.ctorData _ _ _ _ o1
    exact (newFresh hm' hd' u t q0 (hk' ▸ ty)).elim
  · obtain ⟨u, t, q0, ty⟩ := owners.ctorData _ _ _ _ o2
    exact (newFresh hm hd u t q0 (hk ▸ ty)).elim
  · have := block_ctor_unique nodup hm hm' hd hd' (hk.trans hk'.symm)
    subst this
    exact ⟨hnp.trans hnp'.symm, hnf.trans hnf'.symm⟩

/-- Constructor data persists and is functional along an admitted history. -/
theorem ctorOK_of_admits {xs : List Declaration} {Γ : Context} (h : Admits xs Γ) : CtorOK xs Γ := by
  induction h with
  | empty =>
    refine ⟨?_, ?_, ?_⟩
    · intro k np nf q np' nf' q' h; exact nomatch h
    · intro b hb; exact nomatch hb
    · intro p hp; exact nomatch hp
  | point prev names step ih =>
    cases step
    refine ⟨ih.1, fun b hb => ih.2.1 b (by simpa using hb), fun p hp => ih.2.2 p (by simpa using hp)⟩
  | @quotient prior before after d prev names step ih =>
    cases step
    rcases d with ⟨i, k, e, q, ctor⟩
    cases k <;> exact ⟨ih.1, fun b hb => ih.2.1 b (by simpa using hb),
      fun p hp => ih.2.2 p (by simpa using hp)⟩
  | @family prior before after b prev fresh names auth step ih =>
    have own := (owned prev).1
    have hres := familyResult step
    subst hres
    obtain ⟨hf, hb, hold⟩ := ctorOK_block (Γ' := published (Reserved.roles (canonical prior)) before b) b ih
      own fresh (family_entries_nodup step) (fun k np nf q => Iff.rfl)
    refine ⟨hf, ?_, ?_⟩
    · intro b' hb' m hm d hd q
      rcases List.mem_cons.mp hb' with he | hb'
      · cases he; exact hb m hm d hd q
      · exact hold _ _ _ _ (ih.2.1 b' hb' m hm d hd q)
    · intro p hp m hm d hd q
      rcases List.mem_cons.mp hp with he | hp
      · exact nomatch he
      · exact hold _ _ _ _ (ih.2.2 p hp m hm d hd q)
  | @nested prior after p c shadow layout aux prev sources names priv auth step ih =>
    have own := (owned prev).1
    have hres := step.publication
    subst hres
    obtain ⟨hf, hb, hold⟩ := ctorOK_block (Γ' := p.published (markPrivate c.before c.hidden)
      (Reserved.roles (canonical prior))) p.original ih own
      (fun e he => (step.fresh.2 _ (by simp only [List.mem_append]; exact .inl (.inl
        (List.mem_map_of_mem he)))).2)
      (nested_entries_nodup step) (fun k np nf q => Iff.rfl)
    refine ⟨hf, ?_, ?_⟩
    · intro b' hb' m hm d hd q
      rcases List.mem_cons.mp hb' with he | hb'
      · exact nomatch he
      · exact hold _ _ _ _ (ih.2.1 b' hb' m hm d hd q)
    · intro p' hp m hm d hd q
      rcases List.mem_cons.mp hp with he | hp
      · cases he; exact hb m hm d hd q
      · exact hold _ _ _ _ (ih.2.2 p' hp m hm d hd q)

end VLean.FamilySoundness.NestedSourcesBridge

