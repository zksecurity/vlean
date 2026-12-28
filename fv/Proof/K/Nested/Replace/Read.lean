import Proof.K.Nested.Replace.Inventory
import ConLeche.Kernel.Inductives.RecCheck

set_option autoImplicit false
namespace VLean.K.Nested.Replace
open Swirl Expressions CoreSoundness
open Judgment.Application (Store)
open Judgment.Normal (Active)
open LevelNorm (Member on eq)
open Shift (readTerm readTerms)
open Apps (exprRecord)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

noncomputable abbrev readLevels (names : Names) (d : Decoders) (us : F) :=
  (d.readLevels us).map (level names)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {r : Frame} {m : Member} {names : Names}

local notation "atC" => cell r.cur

theorem app_at (store : Store key params pvs heights traces events d)
    (live : Active params events m r) {start f x : Nat}
    (mem : exprRecord m.selector start ∈ m.reads)
    (tag : eq m.selector (start+1) (k 4) ∈ m.zeros)
    (fn : eq m.selector (start+2) (c f) ∈ m.zeros)
    (arg : eq m.selector (start+3) (c x) ∈ m.zeros) :
    readTerm names d traces (atC start) =
      .app (readTerm names d traces (atC f)) (readTerm names d traces (atC x)) := by
  obtain ⟨row, value, ht, hx, hy, _⟩ := Apps.expr_at store live mem
  simp [readTerm, value, construct, ht, hx, hy, live.column tag, live.column fn, live.column arg, total, term]

theorem fvar_at (store : Store key params pvs heights traces events d)
    (live : Active params events m r) {start : Nat} {index : Swirl.Expr}
    (mem : exprRecord m.selector start ∈ m.reads)
    (tag : eq m.selector (start+1) (k 1) ∈ m.zeros)
    (field : eq m.selector (start+2) index ∈ m.zeros) :
    readTerm names d traces (atC start) =
      .fvar (total params r index).val (readTerm names d traces (atC (start+3))) := by
  obtain ⟨row, value, ht, hx, hy, _⟩ := Apps.expr_at store live mem
  simp [readTerm, value, construct, ht, hx, hy, live.column tag, live.column field, total, term]

theorem const_at (store : Store key params pvs heights traces events d)
    (live : Active params events m r) {start : Nat}
    (mem : exprRecord m.selector start ∈ m.reads)
    (tag : eq m.selector (start+1) (k 3) ∈ m.zeros) :
    readTerm names d traces (atC start) =
      .const (names.constant (d.slot (atC (start+2)))) (readLevels names d (atC (start+3))) := by
  obtain ⟨row, value, ht, hx, hy, _⟩ := Apps.expr_at store live mem
  simp [readTerm, value, construct, ht, hx, hy, live.column tag, total, term]

theorem reject_of_live (live : Active params events m r)
    {bit : Nat} {value : Swirl.Expr}
    (mem : ∀ p ∈ reject m.selector bit value, p ∈ m.zeros) :
    total params r value ≠ 0 := by
  intro zero
  have clear := live.poly (e := c bit) (mem _ (by simp [reject]))
  have test := live.test (value := value) (bit := bit) (inverse := bit+1)
    (fun p hp => mem p (List.mem_append_left _ hp))
  simp only [total] at clear
  rw [zero, ite_eq_left rfl, clear] at test
  exact (by decide : (0 : F) ≠ 1) test

theorem field_ne_of_reject (live : Active params events m r)
    {col bit : Nat} {tag : F}
    (mem : ∀ p ∈ reject m.selector bit (.add (k (-tag)) (c col)), p ∈ m.zeros) :
    atC col ≠ tag := by
  intro same
  apply reject_of_live live mem
  simp [total, same]

end VLean.K.Nested.Replace
