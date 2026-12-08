import Spec.Rules.Families.NestedPublicCertificate
import Proof.Families.NestedSourcesBridge

/-!
Source views of the public certificate's type-checking stages. Appending
the encoded block types adds only the corresponding positive type facts;
the record kind used for this finite view is irrelevant to inference.
-/

set_option autoImplicit false
namespace VLean.Core.Families.Nested.PublicCheck
open VLean.Core VLean.CoreSoundness VLean.FamilySoundness.NestedSourceView

theorem sourceView_mono {source target : Environment} {n : Names} {env : ConLeche.Env}
    (h : SourceView source n env)
    (keep : ∀ i u t q, source.constType i u t q → target.constType i u t q) :
    SourceView target n env := by
  intro key ci found
  obtain ⟨i, u, q, t, named, typed, rest⟩ := h key ci found
  exact ⟨i, u, q, t, named, keep i u t q typed, rest⟩

theorem extendView_sourceView {source : Environment} {view : ConLeche.Env}
    (h : SourceView source indexNames view) (ps : List ConLeche.Name)
    (distinct : ps.Nodup) (cs : List Constant)
    (types : ∀ c ∈ cs, ∃ q, source.constType c.index ps.length c.type q)
    (bounds : ∀ c ∈ cs, Syntax ps.length c.type) :
    SourceView source indexNames (extendView view ps cs) := by
  intro key ci found
  have hn := ConLeche.Env.find?_name found
  change (view.consts ++ cs.map (typedEntry ps)).find? (fun x => x.name == key) = some ci at found
  rw [List.find?_append] at found
  cases old : view.consts.find? (fun x => x.name == key) with
  | some oldci =>
    rw [old] at found
    have same : oldci = ci := Option.some.inj found
    subst same
    exact h key oldci old
  | none =>
    rw [old] at found
    have mem : ci ∈ cs.map (typedEntry ps) := List.mem_of_find?_eq_some found
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp mem
    obtain ⟨q, typed⟩ := types c hc
    exact ⟨c.index, ps.length, q, c.type, hn.symm, typed, distinct, rfl, rfl,
      (bounds c hc).2.2, (bounds c hc).2.1⟩

end VLean.Core.Families.Nested.PublicCheck
