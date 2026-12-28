import Proof.K.Load.Airs.Part1
import Proof.K.Load.Airs.Part2
import Proof.K.Load.Airs.Part3
import Proof.K.Load.Airs.Part4
import Proof.K.Load.Airs.Part5
import Proof.K.Load.Airs.Part6
import Proof.K.Load.Airs.Part7
import Proof.K.Load.Airs.Part8
import Proof.K.Load.Airs.Part9
import Proof.K.Load.Airs.Part10
import Proof.K.Load.Airs.Part11
import Proof.K.Load.Airs.Part12
import Proof.K.Load.Airs.Part13
import Proof.K.Load.Airs.Part14
import Proof.K.Compression.Counts

/-! The production key as an explicit term, and the proof that the production
loader returns it. -/

set_option autoImplicit false
namespace VLean.K.Load
open Swirl

/-- The strings `cs` decode to `airs`, the first at index `i`. -/
inductive Decodes (slots : Nat → Array SetupSlot) : Nat → List (Array String) → List Air → Prop
  | nil (i : Nat) : Decodes slots i [] []
  | cons {i : Nat} {c : Array String} {cs : List (Array String)} {a : Air} {airs : List Air}
      (first : decodeAir c (slots i) = some a) (index : Nat.beq a.id i = true)
      (rest : Decodes slots (Nat.succ i) cs airs) : Decodes slots i (c :: cs) (a :: airs)

private def airStep (data : Array (Array String)) (slots : Nat → Array SetupSlot) (i : Nat)
    (out : Array Air) : Option (ForInStep (Array Air)) := do
  let chunks ← data[i]?
  let air ← decodeAir chunks (slots i)
  guard (air.id == i)
  return .yield (out.push air)

theorem Decodes.decodeAirs {data : Array (Array String)} {slots : Nat → Array SetupSlot}
    {cs : List (Array String)} {airs : List Air} (all : Decodes slots 0 cs airs)
    (strings : data.toList = cs) : decodeAirs data slots = some airs := by
  have main : ∀ {i cs airs}, Decodes slots i cs airs → ∀ out : Array Air, data.toList.drop i = cs →
      forIn (List.range' i cs.length) out (airStep data slots) = some (out ++ airs) := by
    intro i cs airs all
    induction all with
    | nil i => intro out _; simp
    | @cons i c cs a airs first index _ ih =>
      intro out eq
      have here : data[i]? = some c := by
        have := congrArg (·[0]?) eq
        simpa using this
      have next : data.toList.drop (i + 1) = cs := by
        rw [← List.drop_drop, eq]; rfl
      have id : a.id = i := Nat.eq_of_beq_eq_true index
      rw [List.length_cons, List.range'_succ, List.forIn_cons]
      have step : airStep data slots i out = some (.yield (out.push a)) := by
        simp [airStep, here, first, id, guard]
      rw [step]
      simp only [Option.bind_eq_bind, Option.bind_some]
      refine (ih (out.push a) next).trans ?_
      simp
  have loop := main all #[] (by simpa using strings)
  have size : data.size = cs.length := by rw [← strings]; simp
  unfold K.decodeAirs
  change (forIn [:data.size] #[] (airStep data slots) >>= _) = _
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_one_sub_one, Nat.div_one]
  rw [size, loop]
  simp

namespace Certify
open Lean Meta Elab Command

/-- Define the list of all certified AIRs and prove that the exported strings
decode to it. -/
elab "assemble_airs " n:num : command => liftCoreM do
  let n := n.getNat
  let listT (t : Lean.Expr) := mkApp (mkConst ``List [0]) t
  let ids := (List.range n).map fun i => `VLean.K.Loaded ++ Lean.Name.mkSimple s!"a{i}"
  let airT := mkConst ``Swirl.Air
  let arrT := mkApp (mkConst ``Array [0]) (mkConst ``String)
  let slots := mkConst ``Generated.candidateSlots
  let mut airs := mkApp (mkConst ``List.nil [0]) airT
  let mut strings := mkApp (mkConst ``List.nil [0]) arrT
  let mut proof := mkApp2 (mkConst ``Decodes.nil) slots (mkRawNatLit n)
  let mut i := n
  for id in ids.reverse do
    i := i - 1
    let some info := (← getEnv).find? (id ++ `decoded) | throwError "missing {id}"
    -- the statement is `decodeAir chunks slots = some air`
    let chunks := info.type.appFn!.appArg!.appFn!.appArg!
    let air := mkConst (id ++ `air)
    proof := mkAppN (mkConst ``Decodes.cons) #[slots, mkRawNatLit i, chunks, strings, air, airs,
      mkConst (id ++ `decoded), mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``true), proof]
    airs := mkApp3 (mkConst ``List.cons [0]) airT air airs
    strings := mkApp3 (mkConst ``List.cons [0]) arrT chunks strings
  let name := `VLean.K.Loaded.airs
  addDecl (.defnDecl { name, levelParams := [], type := listT airT, value := airs, hints := .abbrev, safety := .safe })
  let data := mkConst ``Generated.encodedAirs
  let same := mkApp2 (mkConst ``Eq.refl [1]) (listT arrT) strings
  let type := mkApp3 (mkConst ``Eq [1]) (mkApp (mkConst ``Option [0]) (listT airT))
    (mkApp2 (mkConst ``K.decodeAirs) data slots)
    (mkApp2 (mkConst ``some [0]) (listT airT) (mkConst name))
  let value := mkAppN (mkConst ``Decodes.decodeAirs) #[data, slots, strings, mkConst name, proof, same]
  addDecl (.thmDecl { name := `VLean.K.Loaded.airs_decoded, levelParams := [], type, value })

end Certify

set_option maxRecDepth 100000 in
assemble_airs 255

end VLean.K.Load

namespace VLean.K.Loaded
open Swirl Generated

/-- The production key with its AIRs written out. -/
noncomputable def key : OracleCircuit where
  circuit := ⟨shapes, airs, 4, 24, 2048, limits⟩
  compressBus := compressBus
  stockLimit := 16777216

theorem decodeCircuit_eq : decodeCircuit candidateSlots = some key := by
  have h : (airs.length == providerAir) = true := by decide +kernel
  unfold decodeCircuit
  change (decodeAirs encodedAirs candidateSlots >>= _) = _
  rw [airs_decoded]
  simp only [Option.bind_eq_bind, Option.bind_some, h, guard, ite_true]
  rfl

end VLean.K.Loaded
