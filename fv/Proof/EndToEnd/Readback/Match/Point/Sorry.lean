import Proof.EndToEnd.Readback.Match.Point.Record

/-! The condition on the label `sorryAx` cannot be dropped. An injective
renaming can send that internal label to the name of a permitted axiom, but
the public reader drops an axiom labelled `sorryAx`. No other constant of
the history can take its place, since the labels are distinct. -/

set_option autoImplicit false
namespace VLean.EndToEnd
open Core.Admission TermAdmission TermAdmission.PublicRename CoreSoundness
open ConLeche (Name sorryAxName)

private theorem quot_label (k : ConLeche.QuotKind) (cv : ConLeche.ConstantVal) :
    (ConLeche.quotAt k cv).toConstantVal.name ≠ sorryAxName := by
  have pins : (ConLeche.quotPin k).toConstantVal.name ≠ sorryAxName := by
    cases k <;> decide
  have same : (ConLeche.quotAt k cv).toConstantVal.name =
      (ConLeche.quotPin k).toConstantVal.name := by
    unfold ConLeche.quotAt
    cases ConLeche.quotPin k <;> rfl
  exact same ▸ pins

/-- An axiom record of the public stream under the label `sorryAx` comes
from an ordinary declaration with that label. -/
private theorem sorry_origin {names : Names} {d : Declaration}
    {cv : ConLeche.ConstantVal} (label : cv.name = sorryAxName)
    (has : .axiomInfo cv ∈ (match d with
      | .point p => inputPoint names p
      | .quotient q => inputQuotient names q
      | .family b => inputFamily names b
      | .nested p => inputNested names p).constants) :
    ∃ r, d = .point r ∧ r.name = sorryAxName ∧ r.value ≠ .axiomDecl := by
  have read {k : ConLeche.ConstantInfo} (mem : .axiomInfo cv ∈ [k]) :
      k.toConstantVal.name = sorryAxName :=
    (congrArg (fun k => k.toConstantVal.name) (List.mem_singleton.mp mem)).symm.trans label
  cases d with
  | quotient q => exact (quot_label _ _ (read has)).elim
  | family b => simp [inputFamily, ConLeche.Declaration.constants] at has
  | nested p => simp [inputNested, ConLeche.Declaration.constants] at has
  | point r =>
    refine ⟨r, rfl, ?_⟩
    cases value : r.value <;> simp only [inputPoint, value, ConLeche.Declaration.constants] at has
    case axiomDecl =>
      split at has
      · exact (quot_label _ _ (read has)).elim
      · split at has
        · cases has
        · rename_i off
          exact (off (read has)).elim
    case definition => split at has <;> exact ⟨read has, nofun⟩
    case theoremDecl => exact ⟨read has, nofun⟩
    case opaqueDecl => exact ⟨read has, nofun⟩

theorem sorry_axiom_unmatched {history : List Declaration} {Γ : Core.Families.Context}
    {q : Point} {names : Name → Name} {cv : ConLeche.ConstantVal}
    (run : Admits history Γ) (mem : Declaration.point q ∈ history) (kind : q.value = .axiomDecl)
    (name : q.name = sorryAxName) (injective : Function.Injective names)
    (label : names q.name = cv.name) :
    ¬∃ src ∈ ConLeche.constantsOf (translate history),
      ConstantMatch names src (.axiomInfo cv) := by
  rintro ⟨src, has, same⟩
  have record := same.record
  obtain ⟨sv, rfl⟩ : ∃ sv, src = .axiomInfo sv := by
    cases src <;> first | exact ⟨_, rfl⟩ | cases record
  have srcName : sv.name = sorryAxName := by
    have h : names sv.name = cv.name := congrArg (fun k => k.toConstantVal.name) record
    exact (injective (h.trans label.symm)).trans name
  obtain ⟨_, stream, inside⟩ := List.mem_flatMap.mp has
  obtain ⟨d, member, rfl⟩ := List.mem_map.mp stream
  obtain ⟨r, rfl, rName, other⟩ := sorry_origin srcName inside
  have distinct := namesDistinct run
  rw [historyEntries, List.map_flatMap] at distinct
  have symm : Std.Symm (Function.onFun List.Disjoint
      (fun d : Declaration => d.constants.map Prod.snd)) := ⟨fun _ _ h => List.Disjoint.symm h⟩
  by_cases eq : r = q
  · exact other (eq ▸ kind)
  · have apart := (List.nodup_flatMap.mp distinct).2.forall (List.mem_reverse.mp member) mem
      (fun h => eq (Declaration.point.inj h))
    exact apart (a := sorryAxName) (List.mem_singleton.mpr rName.symm)
      (List.mem_singleton.mpr name.symm)

end VLean.EndToEnd
