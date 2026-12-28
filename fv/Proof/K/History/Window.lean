import Proof.K.Nested.Formation.SourceRanks
import Proof.K.Nested.Formation.Window
import Proof.K.History.Origins
import Proof.K.History.NestedReader

/-! Limit the finite source view to slot records available at the start of
a certificate, together with the constructors of each included family. -/
set_option autoImplicit false
namespace VLean.K.History.Batch

open Swirl J0 Expressions Core.Admission Core.Families Core.Families.Nested
open Core.Families.Nested.PublicCheck Nested Nested.Formation

variable {key : OracleCircuit} {params : Array F} {log : Log} {ids : Assignment}
  {ds : List Declaration} {Γ : Context} {block first : F}
  (b : Batch key params log)

def Visible (ids : Assignment) (first : F) (index : Nat) : Prop :=
  ∃ i, (b.localReader ids).slot i = index ∧ View.EarlierSlot b.events i first.val

theorem requested_of_ranks (ranks : Formation.SourceRanks b.events (b.localReader ids) Γ block first) :
    Requested b.events (b.localReader ids) Γ block first (b.Visible ids first) where
  anySlot := fun sent => ⟨_, rfl, ranks.types sent⟩
  defn := fun sent => ⟨_, rfl, ranks.definitions sent⟩
  former := fun sent => ⟨_, rfl, ranks.formers sent⟩
  ctor := fun sent => ⟨_, rfl, ranks.constructors sent⟩
  installed := fun sent typed => ⟨_, rfl, ranks.selected sent typed⟩

theorem rank_of_visible (injective : Function.Injective (b.localReader ids).slot)
    {i kind u ty v hv ax rank : F} {tail : List F}
    (read : ((7, i :: kind :: u :: ty :: v :: hv :: ax :: rank :: tail), (1 : F)) ∈ b.events)
    (visible : b.Visible ids first ((b.localReader ids).slot i)) : rank.val < first.val := by
  obtain ⟨j, eq, _, _, _, _, _, _, last, _, slot, bound⟩ := visible
  have same := injective eq
  subst j
  have batch := b.evaluated
  obtain ⟨_, balance, ext⟩ := batch.balance
  have agree := Stores.lookup_agree batch.decoded batch.stores batch.evaluation balance ext
    (by decide) read slot
  simp only [List.cons.injEq] at agree
  exact agree.2.2.2.2.2.2.1.symm ▸ bound

/-- Only the constructors added by source completeness can lack a
positive source lookup of their own. -/
def EarlierConstructors (ids : Assignment) (Γ : Context) (first : F) : Prop :=
  ∀ {i kind u ty v hv ax rank tail parent j},
    ((7, i :: kind :: u :: ty :: v :: hv :: ax :: rank :: tail), (1 : F)) ∈ b.events →
    Γ.2.ctorOf ((b.localReader ids).slot i) parent j →
    b.Visible ids first parent → rank.val < first.val

theorem negative_window (layout : Layout key) (setup : Setup params log) (ok : Admitted ids log ds Γ)
    (injective : Function.Injective (b.localReader ids).slot)
    (ctors : b.EarlierConstructors ids Γ first) (src : Sources Γ (sourceGroups ds)) :
    View.NegativeReads (b.localReader ids) b.events Γ first.val
      (Formation.Sources.window src (b.Visible ids first)).entries := by
  apply b.negativeReads layout setup ok
  intro i kind u ty v hv ax rank tail n t q read _ e mem slot
  obtain ⟨old, own | parent⟩ := Formation.Sources.mem_window.mp mem
  · rw [slot] at own
    exact b.rank_of_visible injective read own
  · have valid := src.valid e old
    cases e <;> try contradiction
    have link := valid.2.2.2.2.2.1
    simp only [SourceEntry.index] at slot
    rw [slot] at link
    exact ctors read link parent

end VLean.K.History.Batch
