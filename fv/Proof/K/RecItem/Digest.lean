import Proof.K.OpenExpr.Reading
import Proof.J0.Functional

/-! The three calls of a recursor rule, from the field count to the rule digest. -/

set_option autoImplicit false
namespace VLean.K.RecItem
open Swirl J0 Expressions

def header (count : F) : Digest := 71 :: count :: List.replicate 6 0

def Opens (log : Log) (count : F) (address rhs digest : Digest) : Prop :=
  Absorb log zero [header count, address, rhs] digest

variable {log : Log} {events : List Event} {d : Decoders} {refs : References}
  {traces : List (Option Trace)} {ctor rhs count : F}
  {address hash first second digest : Digest}

theorem logged_output {left right out : Digest} (compress : UnitCompressLogged log events)
    (hl : left.length = 8) (hr : right.length = 8) (ho : out.length = 8)
    (sent : ((2, left ++ right ++ List.zipWith (· - ·) out left), (1 : F)) ∈ events) :
    (⟨left, right, out⟩ : Call) ∈ log := by
  have raw : (List.zipWith (· - ·) out left).length = 8 := by simp [hl, ho]
  have calls := compress _ _ _ hl hr raw sent
  have restored : List.zipWith (· + ·) (List.zipWith (· - ·) out left) left = out := by
    apply List.ext_getElem (by simp [hl, ho])
    intro i _ _
    simp only [List.getElem_zipWith]
    grind
  rwa [restored] at calls

theorem opens_of_requests (compress : UnitCompressLogged log events)
    (ha : address.length = 8) (hh : hash.length = 8) (hf : first.length = 8)
    (hs : second.length = 8) (hd : digest.length = 8)
    (init : ((2, zero ++ header count ++ first), (1 : F)) ∈ events)
    (owner : ((2, first ++ address ++ List.zipWith (· - ·) second first), (1 : F)) ∈ events)
    (body : ((2, second ++ hash ++ List.zipWith (· - ·) digest second), (1 : F)) ∈ events) :
    Opens log count address hash digest := by
  have call := compress _ _ _ (by decide : zero.length = 8)
    (by simp [header]) hf init
  have restored : List.zipWith (· + ·) first zero = first := by
    change List.zipWith (· + ·) first (List.replicate 8 0) = first
    apply List.ext_getElem (by simp [hf])
    intro i _ _
    simp only [List.getElem_zipWith, List.getElem_replicate, Fin.add_zero]
  rw [restored] at call
  exact .step call (.step (logged_output compress hf ha hs owner)
    (.step (logged_output compress hs hh hd body) .done))

theorem Opens.unique (good : ¬Bad log)
    {count' : F} {address' hash' : Digest}
    (l : Opens log count address hash digest) (r : Opens log count' address' hash' digest) :
    count = count' ∧ address = address' ∧ hash = hash' := by
  have eq := (blocks_of_absorb good l).symm.trans (blocks_of_absorb good r)
  simpa only [header, List.cons.injEq, true_and, and_true] using eq

end VLean.K.RecItem
