import Proof.K.Nested.Formation.GeneratorTables
import Proof.K.Nested.RootWalk.View

/-! Discharge the generator's remaining class reads using the same decoded
declarations, the checked class computation and the motive position array. -/

set_option autoImplicit false
namespace VLean.K.Nested.Formation
open Swirl J0 Expressions Core Core.Families Core.Families.Nested Core.Families.Nested.PublicCheck

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {block first : F} {before : Context} {groups : List SourceGroup} {roles : Roles}
  {src : Sources before groups} {p : PublicBlock} {w : RelaxedWitness} {r : Frame} {j : Nat}
  {H : Header.Tables} {T : HeaderRest.Tables} {rows : Classes.ClassRows} {slotClass : Nat → Nat}

theorem classes_of_request (results : Classes.Results events d traces block first roles src p w rows slotClass)
    (data : ClassData events d traces block first src p w rows slotClass)
    (sent : Typing.Request events 349 [block, first]) : Classes.ClassesMeaning roles src p w w.classes := by
  rw [data.recorded]
  exact (results.done sent).1

theorem motive_positions (slots : List ConLeche.ClassSlot) (n : Nat) :
    Classes.motivePositions slots n = Generator.motives slots n := by
  unfold Classes.motivePositions Generator.motives
  apply List.filter_congr
  intro i _
  rcases slots[i]? with _ | ⟨_ | _⟩ <;> rfl

theorem generatorClassReads (set : Compare.Setting key params pvs heights traces events d)
    (checked : Classes.checkInventory key = true)
    (tables : GeneratorTables events d traces block first (input src p w))
    (data : ClassData events d traces block first src p w rows slotClass)
    (results : Classes.Results events d traces block first roles src p w rows slotClass)
    {roots : Digest → SourceGroup} {ctors : Nat → List Constant}
    (views : Tables.ViewInputs key params pvs traces events d block first src p w roots ctors)
    (included : RootWalk.MaterializedCtors events d traces block first src) :
    Generator.ClassReads events d traces block first (input src p w) := by
  have same := Typing.withLevels_eq set.readLevel set.readLevels
  refine tables.classReads ?_ ?_ (fun sent => majors (classes_of_request results data sent)) ?_
  · intro slot arity ty np nIdx all cs sent
    obtain ⟨caps, found, _, bound⟩ := data.source.ind sent
    rw [Substitution.readTerm, same]
    exact ⟨_, caps, found, rfl, rfl, bound⟩
  · intro slot arity ty np nf parent sent
    have decoded := (View.viewCtor_of_request set.store views.checked views.history views.source
      views.data views.owner sent).2
    have found := View.sourceCtor_lookup (src := src) decoded (included sent)
    obtain ⟨_, _, _, _, ⟨valid, _, arityEq, typeEq⟩, _⟩ := decoded
    rw [Substitution.readTerm, same]
    exact ⟨_, found, rfl, rfl, arityEq ▸ typeEq ▸ valid.2.1.2.2⟩
  · intro s mp sent
    rw [Generator.readA, Shift.readTerms, same, Classes.motive_array set.store checked data.header sent,
      List.map_map, motive_positions]
    rfl

end VLean.K.Nested.Formation
