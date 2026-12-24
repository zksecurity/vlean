import Proof.K.History.Locality
import Proof.CoreLocality.Examples

/-
The agreement is satisfiable by targets that differ from the source at every
observation of a slot outside the retained set.
-/
set_option autoImplicit false
namespace VLean.K.History.Locality
open VLean.Core
open VLean.CoreSoundness.Locality (Closed ImplicitPin Kept)

-- The source on retained slots and an arbitrary environment elsewhere.
def splice (s o : Environment) (keep : Nat → Prop) [DecidablePred keep] : Environment where
  kind c := if keep c then s.kind c else o.kind c
  natOpClass c := if keep c then s.natOpClass c else o.natOpClass c
  eliminator c := if keep c then s.eliminator c else o.eliminator c
  eagerReduce c := if keep c then s.eagerReduce c else o.eagerReduce c
  natAddress c := if keep c then s.natAddress c else o.natAddress c
  natCtorAddress c := if keep c then s.natCtorAddress c else o.natCtorAddress c
  boolCtorAddress c := if keep c then s.boolCtorAddress c else o.boolCtorAddress c
  stringAddress c := if keep c then s.stringAddress c else o.stringAddress c
  quotAddress c := if keep c then s.quotAddress c else o.quotAddress c
  slotType c := if keep c then s.slotType c else o.slotType c
  slotPrivate c := if keep c then s.slotPrivate c else o.slotPrivate c
  constType c n t p := if keep c then s.constType c n t p else o.constType c n t p
  constValue c v p := if keep c then s.constValue c v p else o.constValue c v p
  recData c np ni p := if keep c then s.recData c np ni p else o.recData c np ni p

def spliceTables (ds od : RecursorRows.Declarations) (keep : Nat → Prop) [DecidablePred keep] :
    RecursorRows.Declarations where
  universeCount c := if keep c then ds.universeCount c else od.universeCount c
  isInd c := if keep c then ds.isInd c else od.isInd c
  exprPrivate := ds.exprPrivate
  ctorOf k c j := if keep k ∧ keep c then ds.ctorOf k c j else od.ctorOf k c j
  indData c np ni nc rf := if keep c then ds.indData c np ni nc rf else od.indData c np ni nc rf
  ctorData k np nf q := if keep k then ds.ctorData k np nf q else od.ctorData k np nf q
  recK r n p := if keep r then ds.recK r n p else od.recK r n p
  recItem r j nf k rhs := if keep r ∧ keep k then ds.recItem r j nf k rhs else od.recItem r j nf k rhs

theorem Agreement.splice (s o : Environment) (ds od : RecursorRows.Declarations)
    (keep : Nat → Prop) [DecidablePred keep] :
    Agreement s ds (splice s o keep) (spliceTables ds od keep) keep := by
  constructor <;> intros <;> simp_all [Locality.splice,spliceTables]

private def before : Environment := { Examples.env with
  kind := fun c => if c = 2 then .definition else .axiomSlot
  constType := fun c n t p => c ≤ 2 ∧ n = 0 ∧ t = .sort .zero ∧ p = c + 1
  constValue := fun c v p => c = 2 ∧ v = .const 0 [] ∧ p = 3 }

private def other : Environment := { Examples.env with
  kind := fun _ => .recursorSlot
  natOpClass := fun _ => 15
  eliminator := fun _ => true
  slotPrivate := fun _ => true
  natAddress := fun _ => true
  constType := fun _ _ _ _ => False
  constValue := fun _ _ _ => False }

private def otherTables : RecursorRows.Declarations :=
  { RecursorRows.emptyDeclarations with universeCount := fun _ => 7, isInd := fun _ => true }

-- Slot 1 changes its kind, class, eliminator flag, privacy, address, arity and
-- inductive flag and loses its type. The unfolding of slot 2 still replays.
theorem changedSlot :
    ∃ (s t : Environment) (ds dt : RecursorRows.Declarations) (keep : Nat → Prop),
      ¬keep 1 ∧ Closed s ds keep ∧ Agreement s ds t dt keep ∧
      t.kind 1 ≠ s.kind 1 ∧ t.natOpClass 1 ≠ s.natOpClass 1 ∧ t.eliminator 1 ≠ s.eliminator 1 ∧
      t.slotPrivate 1 ≠ s.slotPrivate 1 ∧ t.natAddress 1 ≠ s.natAddress 1 ∧
      dt.universeCount 1 ≠ ds.universeCount 1 ∧ dt.isInd 1 ≠ ds.isInd 1 ∧
      (∃ n e p, s.constType 1 n e p) ∧ (∀ n e p, ¬t.constType 1 n e p) ∧
      Core.Red s ds (.const 2 []) (.const 0 []) ∧ Core.Red t dt (.const 2 []) (.const 0 []) := by
  let keep := fun c : Nat => c ≠ 1
  have closed : Closed before RecursorRows.emptyDeclarations keep := by
    constructor
    · constructor
      · rintro _ _ _ _ _ ⟨_,_,rfl,_⟩; trivial
      · rintro _ _ _ _ ⟨_,rfl,_⟩; change (0 : Nat) ≠ 1; decide
      · intro c n t p pin _
        simp [ImplicitPin,before,Examples.env] at pin
    · intro _ _ _ h; exact h.elim
    · intro _ _ _ _ _ _ h; exact h.elim
  have agree := Agreement.splice before other RecursorRows.emptyDeclarations otherTables keep
  have red : Core.Red before RecursorRows.emptyDeclarations (.const 2 []) (.const 0 []) :=
    .step (fun _ => False) (.core (.base (.red_delta 2 0 3 [] (.const 0 []) _ _ rfl rfl rfl
      ⟨rfl,rfl,rfl⟩ ⟨by decide,rfl,rfl,rfl⟩ (.linsts_skip _ _ rfl rfl) ⟨rfl,rfl⟩))) (fun _ h => h.elim)
  exact ⟨before,splice before other keep,_,spliceTables _ otherTables keep,keep,by decide,closed,agree,
    by simp [splice,before,other,keep],by simp [splice,before,other,keep,Examples.env],
    by simp [splice,before,other,keep,Examples.env],by simp [splice,before,other,keep,Examples.env],
    by simp [splice,before,other,keep,Examples.env],by simp [spliceTables,otherTables,keep,RecursorRows.emptyDeclarations],
    by simp [spliceTables,otherTables,keep,RecursorRows.emptyDeclarations],
    ⟨0,_,2,by decide,rfl,rfl,rfl⟩,by simp [splice,other,keep],red,
    (replayChecked closed agree red (by change (2 : Nat) ≠ 1; decide)).2⟩

end VLean.K.History.Locality
