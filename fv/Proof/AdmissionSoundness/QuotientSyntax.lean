import Proof.AdmissionSoundness.TemplateTyping
import Spec.AdmissionExamples.Inputs

set_option autoImplicit false
namespace VLean.AdmissionSoundness.QuotientPackage.Example
open VLean.AdmissionRules

-- The children precede their parents. The final nine entries contain Eq, the four
-- package types, and the four sort certificates appearing on their Check reads.
inductive QNode where
  | bound (i : Cell) | sort (u : Cell) | constant (i us : Cell)
  | app (f x : Cell) | pi (d b : Cell)

def nodes : List QNode := [
  .sort 1,.bound 0,.bound 1,.sort 0,.pi 2 3,
  .pi 1 4,.pi 5 0,.constant 1 1,.bound 2,.app 7 8,
  .app 9 2,.pi 2 10,.pi 5 11,.sort 2,.pi 8 2,
  .bound 3,.bound 4,.app 16 2,.app 17 1,.constant 0 2,
  .app 19 16,.app 15 8,.app 20 21,.app 15 2,.app 22 23,
  .pi 18 24,.pi 16 25,.pi 15 26,.app 7 16,.app 28 15,
  .pi 29 15,.pi 27 30,.pi 14 31,.pi 13 32,.pi 5 33,
  .app 7 2,.app 35 1,.pi 36 3,.constant 2 1,.app 38 15,
  .app 39 8,.app 40 1,.app 2 41,.pi 8 42,.app 7 15,
  .app 44 8,.app 8 1,.pi 45 46,.pi 43 47,.pi 37 48,
  .pi 5 49,.pi 0 5,.pi 0 6,.pi 0 12,.pi 0 34,
  .pi 0 50,.sort 6,.sort 8,.sort 13,.sort 0]

def levels : List Level := [
  .zero,
  (.param 0),
  (.param 1),
  (.succ .zero),
  (.max (.param 0) (.succ .zero)),
  (.succ (.param 0)),
  (.max (.max (.param 0) (.succ .zero)) (.succ (.param 0))),
  (.imax (.max (.param 0) (.succ .zero)) (.param 0)),
  (.imax (.succ (.param 0)) (.imax (.max (.param 0) (.succ .zero)) (.param 0))),
  (.succ (.param 1)),
  (.imax (.param 0) (.param 1)),
  (.imax (.succ (.param 1)) (.imax (.param 0) (.param 1))),
  (.imax (.max (.param 0) (.succ .zero)) (.imax (.succ (.param 1)) (.imax (.param 0) (.param 1)))),
  (.imax (.succ (.param 0)) (.imax (.max (.param 0) (.succ .zero)) (.imax (.succ (.param 1)) (.imax (.param 0) (.param 1)))))]

def levelNodes : List (Cell × Cell × Cell) := [
  (0,0,0),
  (1,0,0),
  (1,1,0),
  (2,0,0),
  (3,1,3),
  (2,1,0),
  (3,4,5),
  (4,4,1),
  (4,5,7),
  (2,2,0),
  (4,1,2),
  (4,9,10),
  (4,4,11),
  (4,5,12)]

def universes (a : Cell) : List Level :=
  match a.val with | 1 => [.param 0] | 2 => [.param 1] | _ => []

def terms : Array Expr := nodes.foldl (fun (ts : Array Expr) n => ts.push (match n with
  | .bound i => .bvar i.val
  | .sort u => .sort (levels.getD u.val .zero)
  | .constant c us => .const c.val (universes us)
  | .app f x => .app (ts.getD f.val (.sort .zero)) (ts.getD x.val (.sort .zero))
  | .pi d b => .pi (ts.getD d.val (.sort .zero)) (ts.getD b.val (.sort .zero)))) #[]

def termAt (i : Cell) : Expr := terms.getD i.val (.sort .zero)

def exprRow (i : Cell) : ExprRow :=
  let make := fun kind x y => (⟨kind,x,y,0,Fin.ofNat _ (termAt i).lbr,Fin.ofNat _ (termAt i).fvb,
    Fin.ofNat _ (Core.exprLpb (termAt i)),0⟩ : ExprRow)
  match nodes.getD i.val (.bound 0) with
  | .bound k => make 0 k 0
  | .sort u => make 2 u 0
  | .constant c us => make 3 c us
  | .app f x => make 4 f x
  | .pi a b => make 6 a b

def levelRow (i : Cell) : LevelRow :=
  let l := levels.getD i.val .zero
  let (k,x,y) := levelNodes.getD i.val (0,0,0)
  ⟨k,x,y,Fin.ofNat _ (Core.lpb l),if l.isZero then 1 else 0,if Core.positive l then 1 else 0⟩

def levelArrayRow (i : Cell) : LevelArrayRow :=
  if i = 0 then ⟨0,0,0,0,0⟩ else ⟨1,0,i,1,i⟩

def stored (t : Table) (i : Cell) : Prop :=
  match t with | .expr => i.val < 60 | .level => i.val < 14 | .levelArray => i.val < 3
               | .slot => i.val ≤ 4 | .exprArray => False | .axiomSet => i = 0

def typeBase : Cell := 51
def typeId (i : Cell) : Cell := typeBase + i
def resultId (i : Cell) : Cell := typeId i + 4

end VLean.AdmissionSoundness.QuotientPackage.Example
