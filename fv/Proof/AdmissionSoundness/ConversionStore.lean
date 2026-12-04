import Spec.AdmissionExamples.Inputs
import Spec.AdmissionSoundness.Dependencies

set_option autoImplicit false
set_option maxRecDepth 8192
namespace VLean.AdmissionSoundness.Conversion
open VLean.Core VLean.CoreSoundness VLean.AdmissionRules VLean.AdmissionRules.Examples

def slots : List Cell := [5,4,3,2,1,0]

def ids : Table → List Cell
  | .slot => slots
  | .level => [0,1,2,3,4]
  | .expr => [0,1,2,3,4,5,6,7,8]
  | .exprArray => []
  | .levelArray => [0,1]
  | .axiomSet => [0,1,2,3]

def lvl (id : Cell) : Level := match id.val with
  | 0 => .zero | 1 => .succ .zero | 2 => .param 0 | 3 => .succ (.param 0) | _ => .succ (.succ (.param 0))

def expr (id : Cell) : Expr := match id.val with
  | 5 => .const 0 [.zero] | 6 => .const 1 [] | 7 => .const 2 [] | 8 => .const 3 [] | _ => .sort (lvl id)

private def declarations : List (Cell × Cell × Cell × Cell × Cell × Cell × Cell) :=
  [(1,1,3,2,1,0,2),(0,0,5,0,0,1,4),(1,0,5,6,1,1,6),
   (0,0,7,0,0,3,8),(2,0,6,8,1,3,10),(3,0,6,8,1,3,10)]

private def defaultSlot : SlotRow := ⟨.axiomDecl .anonymous 0 (.leaf (.sort .zero)),0,0,0,0,0⟩

private def slotList : List SlotRow := declarations.foldl (fun prior (k,u,t,v,h,ax,r) =>
  let ref := fun n => (prior[n]?.getD defaultSlot).address
  let ty := Value.ofTerm ref (expr t)
  let val := Value.ofTerm ref (expr v)
  let name := exampleName (prior.length + 10)
  let decl := match k.val with
    | 0 => Declaration.axiomDecl name u ty
    | 1 => .definition name u ty val
    | 2 => .theoremDecl name u ty
    | _ => .opaqueDecl name u ty val
  prior ++ [⟨decl,t,v,h,ax,r⟩]) []

def slot (i : Cell) : SlotRow := slotList[i.val]?.getD defaultSlot

def members (i : Cell) : List Value := match i.val with
  | 1 => [(slot 1).address] | 2 => [(slot 3).address]
  | 3 => [(slot 1).address,(slot 3).address] | _ => []

def exprRow (id : Cell) : ExprRow :=
  let bound := Fin.ofNat _ (exprLpb (expr id))
  match id.val with
  | 5 => ⟨3,0,1,0,0,0,bound,0⟩ | 6 => ⟨3,1,0,0,0,0,bound,1⟩
  | 7 => ⟨3,2,0,0,0,0,bound,1⟩ | 8 => ⟨3,3,0,0,0,0,bound,3⟩
  | _ => ⟨2,id,0,0,0,0,bound,0⟩

def store : Store := { exampleStore with
  stored := fun t i => i ∈ ids t
  term := expr
  decodeLevel := lvl
  expr := exprRow
  slot := slot
  level := fun i => match i.val with
    | 0 => ⟨0,0,0,0,1,0⟩ | 1 => ⟨2,0,0,0,0,1⟩ | 2 => ⟨1,0,0,1,0,0⟩
    | 3 => ⟨2,2,0,1,0,1⟩ | _ => ⟨2,3,0,1,0,1⟩
  axiomSet := fun i => ⟨Fin.ofNat _ (members i).length,1,members i⟩
  earlierInner := fun a b => ∃ i e, i ∈ ids .expr ∧ e ∈ ids .expr ∧ expr i = a ∧ expr e = b ∧ Lt28 i e }

def info (i : Cell) : Value :=
  let c := slot i
  let t := store.termValue c.ty
  match c.kind.val with
  | 0 => Value.record .infoAxiom [c.u] [t]
  | 1 => Value.record .infoDef [c.u] [t,store.termValue c.value]
  | 2 => Value.record .infoThm [c.u] [t]
  | _ => Value.record .infoOpaque [c.u] [.name c.name,t]

def core (i : Cell) := Value.record .core [] [(slot i).address,info i,Value.axioms (members (slot i).axioms)]

def available : Fact → Prop
  | .check e t r => (e,t,r) ∈ ([(2,3,1),(3,4,1),(5,1,3),(6,5,5),(7,5,7),(8,7,9)] : List (Cell × Cell × Cell))
  | .red e t r => (e,t,r) ∈ ([(5,0,3),(7,6,7)] : List (Cell × Cell × Cell))
  | .defEq e t mode r => (e,t,mode,r) = (7,6,0,8)
  | .admissionSpan a b c d => a = 0 ∧ b = 0 ∧ c = d ∧ c ∈ [2,4,6,8,10]
  | .axiomSingleton i a => (i,a) ∈ ([(1,(slot 1).address),(2,(slot 3).address)] : List (Cell × Value))
  | .axiomUnion out a b c => (out,a,b,c) ∈ ([(0,0,0,0),(1,0,1,0),(1,1,0,0),(1,1,1,0),
      (3,1,2,0),(3,1,3,0),(3,3,0,0),(3,3,1,0),(3,3,3,0)] : List (Cell × Cell × Cell × Cell))
  | .exprPrivate e p => e ∈ ids .expr ∧ p = 0
  | .slotPrivate i p => i ∈ slots ∧ p = (if store.privateSlot i then 1 else 0)
  | .admitted i r => i ∈ slots ∧ (slot i).rank = r
  | .constType i u t r => i ∈ slots ∧ u = (slot i).u ∧ t = (slot i).ty ∧ r = (slot i).rank
  | .constValue i v r => i ∈ slots ∧ (slot i).kind = 1 ∧ v = (slot i).value ∧ r = (slot i).rank
  | .exportCore i h => i ∈ slots ∧ h = core i
  | .address i h => i ∈ slots ∧ h = (slot i).address
  | _ => False

def inputs : Inputs store where
  available := available
  check := Checked.Check (source store slots) RecursorRows.emptyDeclarations
  infer := Checked.Infer (source store slots) RecursorRows.emptyDeclarations
  red := Checked.Red (source store slots) RecursorRows.emptyDeclarations
  defEq := Checked.DefEq (source store slots) RecursorRows.emptyDeclarations

def buses : StoreBuses where
  imported _ := False
  exportOccurrence _ := False
  nameDepth _ := 1
  macroScoped _ := false
  namePrefix depth scope h := depth = 1 ∧ scope = 0 ∧ ∃ i ∈ slots, h = (slot i).name

end VLean.AdmissionSoundness.Conversion
