/- Compare the native classifier with the public part of end-to-end verification.
The trace metadata must describe precisely the single cache represented by Export. -/
import Lean.Data.Json
import Proof.J.Generated

set_option autoImplicit false
open VLean VLean.EndToEnd

private structure Sample where
  values : List (Array Nat)
  caches : List (List (Array Nat))
  key : Nat
  deriving Lean.FromJson

private structure Samples where
  before : Array Nat
  after : Array Nat
  cases : Array Sample
  deriving Lean.FromJson

private def digest (a : Array Nat) : Option Digest := do
  guard (a.all (· < 2013265921))
  if h : a.size = 8 then some ⟨a.map Swirl.ofNat, by simpa⟩ else none

private def selectKey (roots : Roots) (s : Sample) : Option Nat := do
  let values := s.values.map (·.map Swirl.ofNat)
  let profile :: vs :: rest := values | none
  guard (vs == roots.values && rest.all Array.isEmpty)
  let some [cache] := s.caches[3]? | none
  let cache ← digest cache
  let setup : Setup := ⟨J.Generated.concretePin, fun _ => #[]⟩
  let fits (key : Kind) (c : Swirl.RecursiveCircuit) : Bool :=
    c.circuit.matchesPublicValues values &&
    s.caches.length == c.circuit.shapes.length &&
    s.caches.zipIdx.all (fun (cs, i) => cs.length == (c.circuit.shapes[i]?.map
      (·.cachedWidths.length)).getD 0) &&
    rootProfile setup ⟨.checked key, some cache, values⟩ profile
  match fits .J0 J0.Encoding.recursiveCircuit, fits .J J.Generated.recursiveCircuit with
  | true, false => some 1
  | false, true => some 2
  | false, false => none
  | true, true => some 3

def main : IO Unit := do
  let input ← (← IO.getStdin).readToEnd
  let samples : Samples ← IO.ofExcept (Lean.Json.parse input >>= Lean.fromJson?)
  let some before := digest samples.before | throw <| IO.userError "Malformed before digest"
  let some after := digest samples.after | throw <| IO.userError "Malformed after digest"
  unless samples.cases.size == 300 &&
      (samples.cases.filter (·.key != 0)).map (·.key) == #[1, 2, 2] do
    throw <| IO.userError "Unexpected native root sample inventory"
  for s in samples.cases, i in [:samples.cases.size] do
    unless (selectKey ⟨before, after⟩ s).getD 0 == s.key do
      throw <| IO.userError s!"Root sample {i} disagrees with Rust"
  IO.println s!"Matched {samples.cases.size} native root layouts, profiles, roots and caches"
