import Proof.J.Key

set_option autoImplicit false
namespace VLean.J
open Swirl hiding Child
open EndToEnd (Kind Pin)
open J0 (Child Log Roots StockEvent childEvents)

/-- The join's key profile and accumulator roots, in the exported AIR order. -/
def publicValues (pin : Kind → Pin) (d : Depth) (out : Roots) : List (Array F) :=
  [(d.profile pin).toArray, out.values.toArray] ++ List.replicate 43 #[]

/-- The modeled execution uses the recursive verifier's net child events, in
proof-slot order, and its stock lookup requests and compression providers. -/
def Accepted (s : J0.Setup) (log : Log) (pin : Kind → Pin) (d : Depth)
    (a : Child) (b : Option Child) (out : Roots)
    (heights : List (Option Nat)) (witness : List (Option Trace)) (stock : List Event) : Prop :=
  s.Sized ∧ a.Sized ∧ (∀ c ∈ b, c.Sized) ∧ out.Sized ∧
  stock.length ≤ Generated.recursiveCircuit.stockLimit ∧ (∀ e ∈ stock, StockEvent log e) ∧
  Sat Generated.recursiveCircuit.circuit s.params (publicValues pin d out) heights witness
    (childEvents a b ++ stock)

end VLean.J
