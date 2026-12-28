import Proof.EndToEnd.Selection.Nested.Names
import Proof.EndToEnd.Selection.Nested.ClassRead

/-! The positional names of the published block and all the stored
expressions of the inspected shape. -/
set_option autoImplicit false
namespace VLean.EndToEnd.Selection.Nested
open Core Core.Families TermAdmission
open Core.Families.Nested (PublicBlock)
open Core.Families.Nested.PublicCheck
open K.History.Closure (formerEntry ctorEntry)

structure BlockFits (Q : ConLeche.Name → Prop) (p : PublicBlock) : Prop where
  names : ∀ c ∈ p.constants, Q (indexNames.constant c.index)
  types : ∀ c ∈ p.constants, ∀ ps, Fits Q (encode ps c.type)
  rules : ∀ r ∈ p.recursors, ∀ k ∈ r.rules, ∀ ps, Fits Q (encode ps k.rhs)

variable {Δ : Context} {p : PublicBlock} {Q : ConLeche.Name → Prop} {u : ConLeche.Level}

theorem block_fits (terms : BlockTerms (HasType Δ) p)
    (types : ∀ c ∈ p.constants, Literal.Safe Δ.1 c.type)
    (rules : ∀ r ∈ p.recursors, ∀ k ∈ r.rules, Literal.Safe Δ.1 k.rhs) :
    BlockFits (AvailableName Δ p) p where
  names c hc := name_slot.mpr (.inr ⟨c,hc,rfl⟩)
  types c hc _ := fits_encode (terms.types c hc) (types c hc)
  rules r hr k hk _ := fits_encode (terms.rules r hr k hk) (rules r hr k hk)

theorem BlockFits.members (h : BlockFits Q p) {m : ConLeche.MemberShape}
    (mem : m ∈ (shape p u).members) :
    Q m.cvT.name ∧ Q m.declared.name ∧ Fits Q m.cvT.type ∧
      ∀ c ∈ m.ctors, Fits Q c.1.type ∧ Q c.1.name := by
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp mem
  have inside {c : Constant} (found : ∃ e ∈ p.original.entries, e.constant = c) : c ∈ p.constants :=
    List.mem_append_left _ (List.mem_map.mpr found)
  have old := inside (formerEntry hs)
  refine ⟨h.names _ old,h.names _ old,h.types _ old _,?_⟩
  intro c hc
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hc
  have ctor := inside (ctorEntry hs hk)
  exact ⟨h.types _ ctor _,h.names _ ctor⟩

theorem BlockFits.recs (h : BlockFits Q p) {rc : ConLeche.RecShape}
    (mem : rc ∈ (shape p u).recs) :
    Q rc.cvR.name ∧ Fits Q rc.cvR.type ∧ ∀ k ∈ rc.rules, Fits Q k.rhs := by
  obtain ⟨⟨r,j⟩,at_,rfl⟩ := List.mem_map.mp mem
  have hr := List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp at_)
  have own := K.History.Reuse.recursor_constant hr
  refine ⟨h.names _ own,h.types _ own _,?_⟩
  intro k hk
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hk
  exact h.rules _ hr _ hc _

theorem BlockFits.formers (h : BlockFits Q p) :
    ∀ cv ∈ (shape p u).formers, Fits Q cv.type ∧ Q cv.name := by
  intro cv hc
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hc
  exact ⟨(h.members hm).2.2.1,(h.members hm).1⟩

theorem BlockFits.ctors (h : BlockFits Q p) :
    ∀ cs ∈ (shape p u).memberCtors, ∀ c ∈ cs, Fits Q c.1.type ∧ Q c.1.name := by
  intro cs hc
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hc
  exact (h.members hm).2.2.2

end VLean.EndToEnd.Selection.Nested
