import Proof.K.LevelNorm.Rank
import Proof.K.LevelNorm.Routing

/-! What a unit request states on each bus that the level normalization rows
read, and the checks under which the batch is read. -/

set_option autoImplicit false
namespace VLean.K.LevelNorm
open Swirl Expressions Core

/-- Unit facts of the LOffset bus. -/
def Offsets (traces : List (Option Trace)) (events : List Event) : Prop :=
  ∀ {l b n : F}, ((112, [l, b, n]), (1 : F)) ∈ events →
    LOffset (Levels.read traces l) (Levels.read traces b) n.val

/-- Unit facts of the LMaxS bus. -/
def Maxes (traces : List (Option Trace)) (events : List Event) : Prop :=
  ∀ {a b out : F}, ((113, [a, b, out]), (1 : F)) ∈ events →
    LMaxS (Levels.read traces a) (Levels.read traces b) (Levels.read traces out)

/-- Unit facts of the LIMaxS bus. -/
def IMaxes (traces : List (Option Trace)) (events : List Event) : Prop :=
  ∀ {a b out : F}, ((114, [a, b, out]), (1 : F)) ∈ events →
    LIMaxS (Levels.read traces a) (Levels.read traces b) (Levels.read traces out)

/-- Unit facts of the LLt bus. -/
def Orders (traces : List (Option Trace)) (events : List Event) : Prop :=
  ∀ {a b : F}, ((140, [a, b]), (1 : F)) ∈ events →
    LLt (Levels.read traces a) (Levels.read traces b)

/-- Unit facts of the LFlat bus. -/
def Flats (traces : List (Option Trace)) (events : List Event) : Prop :=
  ∀ {m t : F}, ((141, [m, t]), (1 : F)) ∈ events →
    LFlat (Levels.read traces m) (Levels.read traces t)

/-- Unit facts of the LDomN bus. -/
def Dominations (traces : List (Option Trace)) (events : List Event) : Prop :=
  ∀ {m args : F}, ((146, [m, args]), (1 : F)) ∈ events →
    LDomN (Levels.read traces m) (Arrays.readLevels traces args)

/-- An evaluated batch of a key that passes the level store, level array
store, level array lookup and level rule checks. -/
structure Checked (key : OracleCircuit) (params : Array F) (pvs : List (Array F))
    (heights : List (Option Nat)) (traces : List (Option Trace)) (events : List Event) : Prop where
  batch : Batch key params pvs heights traces events
  levels : Levels.checkAir key = true
  arrays : Arrays.checkInventory key = true
  get : Arrays.checkGet key = true
  inventory : checkInventory key = true

theorem val_add {a b : F} (ha : a.val < 2 ^ 28) (hb : b.val < 2 ^ 28) :
    (a + b).val = a.val + b.val := by
  rw [Fin.val_add, Nat.mod_eq_of_lt (by omega : a.val + b.val < 2013265921)]

end VLean.K.LevelNorm
