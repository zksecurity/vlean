import Proof.TermAdmission.HistoryNames

set_option autoImplicit false
namespace VLean.TermAdmission
open Core Core.Admission Core.Families Core.Families.Nested

private theorem formerNameEntry {p : PublicBlock} {m : Member} (mem : m ∈ p.original.members) :
    (m.former.index,m.former.name) ∈ (Declaration.nested p).constants := by
  obtain ⟨i,hit⟩ := List.getElem?_of_mem mem
  have entry : (⟨m.former,.former i,p.original.numUniverses⟩ : Entry) ∈ p.original.entries :=
    List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.mpr ⟨(m,i),List.mk_mem_zipIdx_iff_getElem?.mpr hit,rfl⟩))
  exact List.mem_map_of_mem (List.mem_append_left _ (List.mem_map_of_mem entry))

private theorem recursorNameEntry {p : PublicBlock} {m : Member} (mem : m ∈ p.original.members) :
    (m.recursor.index,m.recursor.name) ∈ (Declaration.nested p).constants := by
  obtain ⟨i,hit⟩ := List.getElem?_of_mem mem
  have entry : (⟨m.recursor,.recursor i,p.original.numUniverses+p.original.large.toNat⟩ : Entry) ∈
      p.original.entries :=
    List.mem_append_right _ (List.mem_map.mpr ⟨(m,i),List.mk_mem_zipIdx_iff_getElem?.mpr hit,rfl⟩)
  exact List.mem_map_of_mem (List.mem_append_left _ (List.mem_map_of_mem entry))

/-- Every original recursor uses the internal former's generated name. -/
theorem historyNamesOriginalRec {xs Γ p roles ann c shadow layout aux after}
    (h : Admits xs Γ) (seen : Declaration.nested p ∈ xs)
    (step : Certificate roles ann c p shadow layout aux after) (extra : List ConLeche.Name)
    {m : Member} (mem : m ∈ p.original.members) :
    (historyNames xs extra).constant m.recursor.index =
      ((historyNames xs extra).constant m.former.index).str "rec" := by
  rw [historyNamesNested h seen (recursorNameEntry mem) extra,
    historyNamesNested h seen (formerNameEntry mem) extra,(step.originalNames m mem).1]
  rfl

/-- An auxiliary uses the first original former's internal name and its
position in the auxiliary list, not the name of the outside major. -/
theorem historyNamesAuxRec {xs Γ p roles ann c shadow layout aux after}
    (h : Admits xs Γ) (seen : Declaration.nested p ∈ xs)
    (step : Certificate roles ann c p shadow layout aux after) (extra : List ConLeche.Name)
    {i : Nat} {r : RecursorRecord} {first : Member}
    (auxAt : p.auxiliary[i]? = some r) (firstAt : p.original.members.head? = some first) :
    (historyNames xs extra).constant r.constant.index =
      ((historyNames xs extra).constant first.former.index).str ("rec_" ++ toString (i+1)) := by
  have here : (r.constant.index,r.constant.name) ∈ (Declaration.nested p).constants :=
    List.mem_map_of_mem (List.mem_append_right _ (List.mem_map_of_mem (List.mem_of_getElem? auxAt)))
  have firstMem := List.mem_of_getElem? (List.head?_eq_getElem?.symm.trans firstAt)
  rw [historyNamesNested h seen here extra,
    historyNamesNested h seen (formerNameEntry firstMem) extra,step.auxNames i r first auxAt firstAt]
  rfl

end VLean.TermAdmission
