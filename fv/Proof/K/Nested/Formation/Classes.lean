import Proof.K.Nested.Classes
import Proof.K.Nested.Generator.Gen
import Proof.K.Nested.ConstructorNames
import Proof.K.Nested.Typing.Normalized

/-! The classes read by the generator are exactly the literal majors
of the checked class keys. In particular the generator's request on
bus 349 can be answered without assuming any generator equation. -/

set_option autoImplicit false
namespace VLean.K.Nested.Formation
open Swirl J0 Expressions Core Core.Families Core.Families.Nested Core.Families.Nested.PublicCheck
open private mapM_of_getElem from Proof.K.Nested.Generator.Gen

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {refs : References} {log : Log} {arena : Nat → Vector F 8} {block first : F}
  {before : Context} {groups : List SourceGroup} {src : Sources before groups}
  {p : PublicBlock} {w : RelaxedWitness} {roles : Roles}

theorem major_of_literal {fe : ConLeche.FEnv} {P : ConLeche.BlockShape}
    {xs : List ConLeche.Expr} {k : ConLeche.ClassKey} {M : ConLeche.TargetMajor}
    (h : MajorLiteral fe P xs k M) : pubMajor fe P xs k = some M := by
  cases h with
  | member I us args t m member atMember levels parameters =>
    simp [pubMajor, member, atMember, levels, parameters]
  | outside I us args np ctors cv caps ty s missing notQuot constructors arity scope nested
      stored literal inst sort _ =>
    have idx : pubOutsideIdx fe I us (args.take np) = some ty.piBinders.1.length := by
      have pair : ty.piBinders = (ty.piBinders.1, .sort s) := by rw [← sort]
      simp only [pubOutsideIdx, pubOutsideFormer, stored, literal, Bool.false_eq_true, ite_false,
        bind, Option.bind, inst, pure]
      generalize ty.piBinders = result at pair ⊢
      rw [pair]
    simp [pubMajor, missing, notQuot, constructors, idx]
    exact ⟨by simpa using arity, by simpa using scope, by simpa using nested⟩

theorem majors (classes : Classes.ClassesMeaning roles src p w w.classes) :
    pubMajors (ConLeche.mkFEnv src.environment) (shape p w.sort) w.params w.read = some w.classes := by
  unfold pubMajors
  refine mapM_of_getElem classes.classCount.symm fun i key atKey => ?_
  have hi := (List.getElem?_eq_some_iff.mp atKey).1
  have inside := classes.classCount ▸ hi
  have atClass := List.getElem?_eq_getElem (l := w.classes) (i := i) inside
  refine ⟨_, atClass, ?_⟩
  have literal := (classes.classes i key _ atKey atClass).1
  have scope := classes.classScopes key (List.mem_of_getElem? atKey)
  have read : ConLeche.classKeyOf (m := Except ConLeche.CheckError) (shape p w.sort).nP
      w.params key = .ok (ConLeche.classKeyCanon w.params key) := by
    simp [ConLeche.classKeyOf, scope, pure, Except.pure]
  rw [read]
  exact major_of_literal literal

/-- The non-judgment data that the class rows read. The inference
requests themselves are discharged at the former stage. -/
structure ClassData (events : List Event) (d : Decoders) (traces : List (Option Trace))
    (block first : F) (src : Sources before groups) (p : PublicBlock) (w : RelaxedWitness)
    (rows : Classes.ClassRows) (slotClass : Nat → Nat) : Prop where
  header : Classes.HeaderReads events d traces block first p w rows slotClass
  source : Classes.SourceReads events d traces block first src.environment
  members : Classes.BlockArray d traces block p
  recorded : w.classes = rows.majors p.original.large src.environment (shape p w.sort) w.params
  opened : ∃ former body, ConLeche.openPisAtFvars (shape p w.sort).nP former 0 = some (w.params, body)

theorem classResults (set : Compare.Setting key params pvs heights traces events d)
    (checks : Typing.Checks key) (facts : Typing.ViewFacts key params pvs traces events d block first src p w)
    (scope : Typing.BlockScope before p)
    (normal : Typing.Normalized events d traces block first roles src p w)
    (checked : Classes.checkInventory key = true) (helpers : Classes.HelperChecks key)
    (tests : Occur.SlotTests params events d)
    {rows : Classes.ClassRows} {slotClass : Nat → Nat}
    (data : ClassData events d traces block first src p w rows slotClass) :
    Classes.Results events d traces block first roles src p w rows slotClass := by
  have same := Typing.withLevels_eq set.readLevel set.readLevels
  have infer := Typing.infer_of_normalized set checks facts scope normal 1 (by decide)
  obtain ⟨_, _, opened⟩ := data.opened
  have read : Classes.Reads events d traces block first roles src p w rows slotClass :=
    ⟨same.symm ▸ data.header, same.symm ▸ data.source, infer, same.symm ▸ data.members⟩
  rw [← same]
  exact Classes.results_of_store (d := d) (same.symm ▸ set.store) checked helpers tests
    (Classes.openers_of_opened opened) roles src read

end VLean.K.Nested.Formation
