import Proof.K.Nested.Tele.Inventory
import Proof.K.Nested.Shift

set_option autoImplicit false
namespace VLean.K.Nested.Tele
open Swirl Expressions
open Judgment.Application (Store)
open Judgment.Normal (Active)
open Judgment.Stuck (ReadsConcat array_nil array_snoc)
open LevelNorm (Member on eq need)
open CoreSoundness (Names term)
open Shift (readTerm readTerms)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {m : Member} {r : Frame}

theorem cons_at (store : Store key params pvs heights traces events d)
    (concat : ReadsConcat d traces events) (live : Active params events m r)
    {nil single head tail out : Nat}
    (nilRead : Apps.arrayRecord m.selector nil ∈ m.reads)
    (nilTag : on m.selector (c (nil+1)) ∈ m.zeros)
    (singleRead : Apps.arrayRecord m.selector single ∈ m.reads)
    (singleTag : eq m.selector (single+1) (k 1) ∈ m.zeros)
    (prior : eq m.selector (single+2) (c nil) ∈ m.zeros)
    (entry : eq m.selector (single+3) (c head) ∈ m.zeros)
    (join : need m.selector 60 [c single, c tail, c out] ∈ m.reads) :
    Arrays.readArray d traces (cell r.cur out) =
      readExpr d traces (cell r.cur head) :: Arrays.readArray d traces (cell r.cur tail) := by
  have empty := array_nil live store nilRead (live.poly nilTag)
  have one := array_snoc live store singleRead (live.column singleTag)
    (live.column prior) (live.column entry)
  have joined := concat (live.request join)
  simpa only [total, one, empty, List.nil_append, List.singleton_append] using joined

theorem cons_terms_at (names : Names) (store : Store key params pvs heights traces events d)
    (concat : ReadsConcat d traces events) (live : Active params events m r)
    {nil single head tail out : Nat}
    (nilRead : Apps.arrayRecord m.selector nil ∈ m.reads)
    (nilTag : on m.selector (c (nil+1)) ∈ m.zeros)
    (singleRead : Apps.arrayRecord m.selector single ∈ m.reads)
    (singleTag : eq m.selector (single+1) (k 1) ∈ m.zeros)
    (prior : eq m.selector (single+2) (c nil) ∈ m.zeros)
    (entry : eq m.selector (single+3) (c head) ∈ m.zeros)
    (join : need m.selector 60 [c single, c tail, c out] ∈ m.reads) :
    readTerms names d traces (cell r.cur out) =
      readTerm names d traces (cell r.cur head) :: readTerms names d traces (cell r.cur tail) := by
  exact congrArg (List.map (term names id))
    (cons_at store concat live nilRead nilTag singleRead singleTag prior entry join)

theorem binder_at (names : Names) (store : Store key params pvs heights traces events d)
    (live : Active params events m r) {start body : Nat} {tag : F}
    (isBinder : tag = 5 ∨ tag = 6)
    (record : Apps.exprRecord m.selector start ∈ m.reads)
    (kind : eq m.selector (start+1) (k tag) ∈ m.zeros)
    (child : eq m.selector (start+3) (c body) ∈ m.zeros) :
    readTerm names d traces (cell r.cur start) =
      (if tag = 5 then ConLeche.Expr.lam else ConLeche.Expr.forallE)
        (readTerm names d traces (cell r.cur (start+2))) (readTerm names d traces (cell r.cur body)) := by
  obtain ⟨row, decoded, ht, hx, hy, _⟩ := Apps.expr_at store live record
  have ht' := live.column kind
  have hy' := live.column child
  rcases isBinder with rfl | rfl <;>
    simp [readTerm, decoded, construct, ht, hx, hy, ht', hy', total, term]

theorem fvar_at (names : Names) (store : Store key params pvs heights traces events d)
    (live : Active params events m r) {start type : Nat} {index : Swirl.Expr}
    (record : Apps.exprRecord m.selector start ∈ m.reads)
    (kind : eq m.selector (start+1) (k 1) ∈ m.zeros)
    (idx : eq m.selector (start+2) index ∈ m.zeros)
    (ty : eq m.selector (start+3) (c type) ∈ m.zeros) :
    readTerm names d traces (cell r.cur start) =
      .fvar (total params r index).val (readTerm names d traces (cell r.cur type)) := by
  obtain ⟨row, decoded, ht, hx, hy, _⟩ := Apps.expr_at store live record
  simp [readTerm, decoded, construct, ht, hx, hy, live.column kind, live.column idx,
    live.column ty, total, term]

end VLean.K.Nested.Tele
