import Proof.K.Point.Binding
import Proof.TermAdmission.HistoryNames

/-! Sharing declarations between checked batches. We index an admission
history by the addresses of its entries. A request at an old index can
then reuse the prior fields. A genuinely new index gets a fresh name
from a common injective naming function. -/

set_option autoImplicit false
namespace VLean.K.Point
open Swirl J0 Expressions Core Core.Families Core.Admission TermAdmission
open private preimages_eq from Proof.K.Point.Opening

/-- Block members and quotient constants have disjoint address tags. -/
def PackageAddress (log : Log) (address : Digest) : Prop :=
  ∃ h tail, h.head? ∈ [some (54 : F), some 56] ∧ Absorb log zero (h :: tail) address

/-- Each slot in the history carries an address opening of the right
kind. The assignment of names may reserve names needed by the consumer
and rename auxiliary entries. -/
structure Recorded (log : Log) (refs : References) (name : Nat → ConLeche.Name)
    (ds : List Declaration) : Prop where
  named : ∀ {i n}, (i, n) ∈ historyEntries ds → name i = n
  origin : ∀ {i n}, (i, n) ∈ historyEntries ds → ∃ address, i = refs.slot address ∧
    ((∃ p, Declaration.point p ∈ ds ∧ p.index = i ∧ Binding log refs address p) ∨
      PackageAddress log address)

variable {log : Log} {refs : References} {name : Nat → ConLeche.Name}
    {prior : List Declaration} {p : Core.Admission.Point} {Γ : Context} {address : Digest}

theorem Binding.point_only (binding : Binding log refs address p) (good : ¬Bad log) :
    ¬PackageAddress log address := by
  rintro ⟨h, tail, package, opened⟩
  obtain ⟨_, _, _, _, point, _⟩ := binding.fields
  have eq := (List.cons.inj (preimages_eq good opened point)).1
  rw [eq] at package
  have exclusion : ∀ v, some (tag v) ∉ [some (54 : F), some 56] := by
    intro v
    cases v <;> simp only [tag] <;> decide
  exact exclusion _ package

theorem Recorded.empty : Recorded log refs name [] :=
  ⟨by simp [historyEntries], by simp [historyEntries]⟩

theorem Recorded.point (h : Recorded log refs name prior)
    (binding : Binding log refs address p) (label : name p.index = p.name) :
    Recorded log refs name (.point p :: prior) := by
  constructor
  · intro i n mem
    simp only [historyEntries, List.flatMap_cons, Declaration.constants, List.singleton_append,
      List.mem_cons, Prod.mk.injEq] at mem
    rcases mem with ⟨rfl, rfl⟩ | past
    · exact label
    · exact h.named past
  · intro i n mem
    simp only [historyEntries, List.flatMap_cons, Declaration.constants, List.singleton_append,
      List.mem_cons, Prod.mk.injEq] at mem
    rcases mem with ⟨rfl, rfl⟩ | past
    · exact ⟨address, binding.index, .inl ⟨p, List.mem_cons_self, rfl, binding⟩⟩
    obtain ⟨d, index, proof⟩ := h.origin past
    refine ⟨d, index, proof.imp_left ?_⟩
    rintro ⟨q, decl, same, b⟩
    exact ⟨q, List.mem_cons_of_mem _ decl, same, b⟩

theorem Recorded.newNames (h : Recorded log refs name prior)
    (history : Admits prior Γ) (inj : Function.Injective name)
    (label : name p.index = p.name) (fresh : Fresh Γ p.index) :
    NewNames prior (.point p) := by
  intro c hc d hd old ho eq
  have mem : (old.1, old.2) ∈ historyEntries prior := List.mem_flatMap.mpr ⟨d, hd, ho⟩
  obtain rfl := List.mem_singleton.mp hc
  have same := inj (label.trans (eq.trans (h.named mem).symm))
  rw [← same] at mem
  obtain ⟨arity, ty, rank, has⟩ := (typeInHistory history p.index).mpr ⟨_, mem⟩
  exact fresh arity ty rank has

theorem Recorded.reuse (h : Recorded log refs name prior)
    (history : Admits prior Γ) (distinct : Function.Injective refs.slot)
    (good : ¬Bad log) (binding : Binding log refs address p)
    (old : ¬Fresh Γ p.index) :
    ∃ q, Declaration.point q ∈ prior ∧ Binding log refs address q ∧
      q.index = p.index ∧ q.universes = p.universes ∧ q.type = p.type ∧
      q.value.kind = p.value.kind ∧ q.value.published? = p.value.published? ∧
      bodies q.value = bodies p.value := by
  have used : HasType Γ p.index := by
    by_contra absent
    exact old fun n t k has => absent ⟨n, t, k, has⟩
  obtain ⟨_, mem⟩ := (typeInHistory history p.index).mp used
  obtain ⟨other, atSlot, evidence⟩ := h.origin mem
  have eq := distinct (atSlot.symm.trans binding.index)
  subst other
  obtain ⟨q, earlier, _, bound⟩ := evidence.resolve_right (binding.point_only good)
  exact ⟨q, earlier, bound, bound.agree good binding⟩

end VLean.K.Point
