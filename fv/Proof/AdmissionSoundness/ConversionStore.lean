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

def slot (id : Cell) : SlotRow :=
  let make := fun kind u ty value hasValue ax rank =>
    (⟨kind,u,ty,value,hasValue,ax,rank,label (id+10),label (id+10)⟩ : SlotRow)
  match id.val with
  | 0 => make 1 1 3 2 1 0 2       -- d.{u} : Sort (u+1) := Sort u
  | 1 => make 0 0 5 0 0 1 4       -- axiom P : d.{0}
  | 2 => make 1 0 5 6 1 1 6       -- alias : d.{0} := P
  | 3 => make 0 0 7 0 0 3 8       -- axiom q : alias
  | 4 => make 2 0 6 8 1 3 10      -- theorem h : P := q
  | _ => make 3 0 6 8 1 3 10      -- opaque o : P := q

def setDigest (i : Cell) := if i = 0 then label 0 else label (200 + i)

def members (d : Digest) : List Digest :=
  if d = label 201 then [label 11] else if d = label 202 then [label 13]
  else if d = label 203 then [label 11,label 13] else []

def member (d x : Digest) : Prop := x ∈ members d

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
  axiomSet := fun i => ⟨if i = 0 then 0 else if i = 3 then 2 else 1,1,setDigest i⟩
  compress := fun a b => if a = label 0 then
    (if b = #v[80,1,0,0,0,0,0,0] then label 21 else if b = #v[80,2,0,0,0,0,0,0] then label 22 else label 0)
    else if a = label 21 then (if b = label 11 then label 201 else label 202)
    else if a = label 22 then label 23 else label 203
  tagged := fun tag _ payload => match tag with
    | .addrAxiom | .addrDef | .addrThm | .addrOpaque | .core => payload.headD (label 0)
    | _ => label 0
  earlierInner := fun a b => ∃ i e, i ∈ ids .expr ∧ e ∈ ids .expr ∧ expr i = a ∧ expr e = b ∧ Lt28 i e }

def support : Fact → Cell
  | .check e _ _ => if e = 8 then 3 else if e = 6 ∨ e = 7 then 1 else 0
  | .red e _ _ => if e = 7 then 1 else 0
  | .defEq .. => 1
  | _ => 0

def available : Fact → Prop
  | .check e t r => (e,t,r) ∈ ([(2,3,1),(3,4,1),(5,1,3),(6,5,5),(7,5,7),(8,7,9)] : List (Cell × Cell × Cell))
  | .red e t r => (e,t,r) ∈ ([(5,0,3),(7,6,7)] : List (Cell × Cell × Cell))
  | .defEq e t mode r => (e,t,mode,r) = (7,6,0,8)
  | .admissionSpan a b c d => a = 0 ∧ b = 0 ∧ c = d ∧ c ∈ [2,4,6,8,10]
  | .exprHash e h => e ∈ ids .expr ∧ h = label (40 + e)
  | .axiomSingleton i a => (i,a) ∈ ([(1,label 11),(2,label 13)] : List (Cell × Digest))
  | .axiomUnion out a b c => (out,a,b,c) ∈ ([(0,0,0,0),(1,0,1,0),(1,1,0,0),(1,1,1,0),
      (3,1,2,0),(3,1,3,0),(3,3,0,0),(3,3,1,0),(3,3,3,0)] : List (Cell × Cell × Cell × Cell))
  | .exprPrivate e p => e ∈ ids .expr ∧ p = 0
  | .slotPrivate i p => i ∈ slots ∧ p = 0
  | .admitted i r => i ∈ slots ∧ (slot i).rank = r
  | .constType i u t r => i ∈ slots ∧ u = (slot i).u ∧ t = (slot i).ty ∧ r = (slot i).rank
  | .constValue i v r => i ∈ slots ∧ (slot i).kind = 1 ∧ v = (slot i).value ∧ r = (slot i).rank
  | .address i h | .exportCore i h => i ∈ slots ∧ h = (slot i).address
  | _ => False

def inputs : Inputs store where
  available := available
  check := CoreSoundness.Check (source store slots)
  infer := CoreSoundness.Infer (source store slots)
  red := Red (source store slots)
  defEq := CoreSoundness.DefEq (source store slots)

def buses : StoreBuses where
  axiomPrefix i n a h := (i,n,a,h) ∈ ([(1,1,label 11,label 201),(2,1,label 13,label 202),
    (3,1,label 11,label 23),(3,2,label 13,label 203)] : List (Cell × Cell × Digest × Digest))
  imported _ := False
  exportOccurrence _ := False
  nameDepth _ := 1
  macroScoped _ := false
  namePrefix depth scope h := depth = 1 ∧ scope = 0 ∧ ∃ i ∈ slots, h = (slot i).name

end VLean.AdmissionSoundness.Conversion
