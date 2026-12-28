import Proof.K.Nested.Formation.Sources

/-! A certificate need only include declarations that are visible at
its start. A selected former carries its entire constructor list, as
required by the fixed source-view specification. -/
set_option autoImplicit false
namespace VLean.K.Nested.Formation

open Swirl Expressions Core Core.Families Core.Families.Nested Core.Families.Nested.PublicCheck

variable {before : Context} {groups : List SourceGroup} {src : Sources before groups}
  {events : List Event} {d : Decoders} {traces : List (Option Trace)} {block first : F}

/-- The slots required by the five kinds of positive lookup. -/
structure Requested (events : List Event) (d : Decoders) (before : Context)
    (block first : F) (visible : Nat → Prop) : Prop where
  anySlot : ∀ {i u ty}, Infer.Unit events 240 [block, first, 0, i, u, ty] → visible (d.slot i)
  defn : ∀ {lvl i u ty v}, Infer.Unit events 243 [block, first, lvl, i, u, ty, v] → visible (d.slot i)
  former : ∀ {lvl i u ty np ni all cs},
    Infer.Unit events 241 [block, first, lvl, i, u, ty, np, ni, all, cs] → visible (d.slot i)
  ctor : ∀ {lvl i u ty np nf parent},
    Infer.Unit events 242 [block, first, lvl, i, u, ty, np, nf, parent] → visible (d.slot i)
  installed : ∀ {i u ty np nf}, Infer.Unit events 245 [block, first, i, u, ty, np, nf] →
    TermAdmission.HasType before (d.slot i) → visible (d.slot i)

namespace Sources
variable {visible : Nat → Prop}

def InWindow (visible : Nat → Prop) (e : SourceEntry) : Prop :=
  visible e.index ∨ match e with
    | .ctor _ m _ _ _ => visible m.former.index
    | _ => False

noncomputable def window (src : Sources before groups) (visible : Nat → Prop) :
    Sources before groups := by
  classical
  refine ⟨src.entries.filter (fun e => decide (InWindow visible e)),
    src.distinct.sublist ((List.filter_sublist).map _), ?_, ?_⟩
  · exact fun _ mem => src.valid _ (List.mem_filter.mp mem).1
  · intro e mem g m eq j c hit
    subst e
    obtain ⟨listed, yes⟩ := List.mem_filter.mp mem
    have old : visible m.former.index := (of_decide_eq_true yes).resolve_right id
    obtain ⟨nf, found⟩ := src.complete _ listed _ _ rfl _ _ hit
    exact ⟨nf, List.mem_filter.mpr ⟨found, decide_eq_true (.inr old)⟩⟩

theorem mem_window {e : SourceEntry} :
    e ∈ (window src visible).entries ↔ e ∈ src.entries ∧ InWindow visible e := by
  simp only [window, List.mem_filter, decide_eq_true_eq]

theorem record_in_window {e : SourceEntry} (old : e.record ∈ src.environment.consts)
    (vis : visible e.index) : e.record ∈ (window src visible).environment.consts := by
  obtain ⟨x, mem, same⟩ := List.mem_map.mp old
  have eq : x.index = e.index := by
    have name := congrArg (fun z : ConLeche.ConstantInfo => z.toConstantVal.name) same
    have each (z : SourceEntry) : z.record.toConstantVal.name = indexNames.constant z.index := by
      cases z <;> rfl
    rw [each, each] at name
    exact (ConLeche.Name.num.inj name).2
  exact List.mem_map.mpr ⟨_, mem_window.mpr ⟨mem, .inl (eq.symm ▸ vis)⟩, same⟩

theorem selected_window (all : SourcesSelected events d traces block first src)
    (ranks : Requested events d before block first visible) :
    SourcesSelected events d traces block first (window src visible) := by
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_, ?_, ?_⟩
  · intro i u ty sent
    obtain ⟨e, mem, index⟩ := all.requests.types.covered sent
    exact ⟨e, mem_window.mpr ⟨mem, .inl (index.symm ▸ ranks.anySlot sent)⟩, index⟩
  · exact fun e mem => all.requests.types.typeUnique e (mem_window.mp mem).1
  · intro lvl i u ty v sent decoded
    exact record_in_window (all.requests.definitions sent decoded) (ranks.defn sent)
  · intro lvl i u ty np ni xs cs sent g m decoded pars indices arr list
    exact record_in_window (all.formers sent g m decoded pars indices arr list)
      (decoded.2.1.symm ▸ ranks.former sent)
  · intro lvl i u ty np nf parent sent g m c j decoded pars family
    exact record_in_window (all.constructors sent g m c j decoded pars family)
      (decoded.2.1.symm ▸ ranks.ctor sent)
  · intro i u ty np nf sent g m c j decoded
    refine mem_window.mpr ⟨all.selected sent g m c j decoded, .inl ?_⟩
    rw [decoded.2.1]
    apply ranks.installed sent
    rw [← decoded.2.1]
    obtain ⟨q, t⟩ := decoded.1.1
    exact ⟨_, _, q, t⟩

end Sources
end VLean.K.Nested.Formation
