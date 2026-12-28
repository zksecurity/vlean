import Proof.L.Generated
import Proof.L.Batch
import Proof.J0.Ports

set_option autoImplicit false
namespace VLean.L
open Swirl

structure Setup where
  accumulator : J0.Setup
  coreHeader : J0.Digest
  leafHeader : J0.Digest
  exportNodeHeader : J0.Digest
  exportEmpty : J0.Digest

def Setup.params (s : Setup) : Array F :=
  (s.accumulator.node ++ s.accumulator.empty ++ s.coreHeader ++ s.leafHeader ++
    s.exportNodeHeader ++ s.exportEmpty).toArray

def Setup.Sized (s : Setup) : Prop :=
  s.accumulator.Sized ∧ s.coreHeader.length = 8 ∧ s.leafHeader.length = 8 ∧
    s.exportNodeHeader.length = 8 ∧ s.exportEmpty.length = 8

def Setup.Logged (s : Setup) (log : J0.Log) : Prop :=
  s.accumulator.Logged log ∧
    ⟨J0.zero, J0.header 81, s.coreHeader⟩ ∈ log ∧
    ⟨J0.zero, J0.header 82, s.leafHeader⟩ ∈ log ∧
    ⟨J0.zero, J0.header 85, s.exportNodeHeader⟩ ∈ log ∧
    ⟨J0.zero, J0.header 86, s.exportEmpty⟩ ∈ log

structure Pins where
  kernelCache : Vector F 8
  kernelPre : Vector F 8

def Pins.profile (p : Pins) : List F :=
  [0] ++ p.kernelCache.toList ++ p.kernelPre.toList ++ List.replicate 49 0

def publicValues (p : Pins) (out : J0.Roots) : List (Array F) :=
  [p.profile.toArray, out.values.toArray] ++ List.replicate 45 #[]

/-- K has no cached mains. Its only public values are AIR 2 and AIR 3. -/
def kernelChild (airCount : Nat) (imports exports preHash : Vector F 8) : Child :=
  ⟨[#[], #[], imports.toArray, exports.toArray] ++ List.replicate (airCount - 4) #[],
    none, preHash⟩

def childEvents (imports exports preHash : Vector F 8) : List Event :=
  J0.pvEvents 0 2 imports.toList ++ J0.pvEvents 0 3 exports.toList ++
    [((36, 0 :: preHash.toList), 1)]

theorem kernelChild_events (airCount : Nat) (imports exports preHash : Vector F 8) :
    Generated.recursiveCircuit.childEvents 0 (kernelChild airCount imports exports preHash) =
      some (childEvents imports exports preHash) := by
  have emptyTail : ∀ (n start : Nat),
      ((List.replicate n (#[] : Array F)).zipIdx start).flatMap
        (fun x => x.1.toList.zipIdx.map fun y =>
          ((15, [ofNat 0, ofNat x.2, ofNat y.2, y.1]), (1 : F))) = [] := by
    intro n
    induction n with
    | zero => intro start; rfl
    | succ n ih =>
      intro start
      simp only [List.replicate_succ, List.zipIdx_cons, List.flatMap_cons,
        List.zipIdx_nil, List.map_nil, List.nil_append]
      exact ih _
  simp [RecursiveCircuit.childEvents, RecursiveCircuit.pvEvents, Generated.recursiveCircuit,
    Generated.pvBus, Generated.preHashBus, kernelChild, childEvents, J0.pvEvents,
    List.zipIdx_cons]
  rw [emptyTail (airCount - 4) 4]
  rfl

theorem childEvents_length (imports exports preHash : Vector F 8) :
    (childEvents imports exports preHash).length = 17 := by
  simp [childEvents, J0.pvEvents]

/-- The modeled boundary uses exactly the verifier's unit requests and logged
compression-provider messages with arbitrary signed multiplicities. -/
def Accepted (s : Setup) (log : J0.Log) (p : Pins)
    (imports exports preHash : Vector F 8) (out : J0.Roots)
    (heights : List (Option Nat)) (witness : List (Option Trace)) (stock : List Event) : Prop :=
  s.Sized ∧ out.Sized ∧
    stock.length ≤ Generated.recursiveCircuit.stockLimit ∧
    (∀ e ∈ stock, J0.StockEvent log e) ∧
    Sat Generated.recursiveCircuit.circuit s.params (publicValues p out) heights witness
      (childEvents imports exports preHash ++ stock)

end VLean.L
