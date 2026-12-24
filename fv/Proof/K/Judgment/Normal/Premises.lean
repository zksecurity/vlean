import Proof.K.Judgment.Normal.Routing
import Proof.K.Judgment.Conversion.Premises
import Proof.K.Spine

/-! Interpretation of the unit records used by the Normal providers. -/

set_option autoImplicit false
namespace VLean.K.Judgment.Normal
open Swirl Core Core.Families Expressions
open Application (Store ExprRequest)
open LevelNorm (Member on need eq)
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

/-- Slot observations needed by the Normal providers. Each field is about
the slot actually requested on bus 7. -/
structure ReadsSlots (env : Environment) (d : Decoders) (events : List Event) : Prop where
  recursor : ∀ {i kind tail}, ((7, i :: kind :: tail), (1 : F)) ∈ events →
    kind = 6 → env.kind (d.slot i) = .recursorSlot
  lift : ∀ {i kind tail}, ((7, i :: kind :: tail), (1 : F)) ∈ events →
    kind = 9 → env.kind (d.slot i) = .quotLiftSlot
  ind : ∀ {i kind tail}, ((7, i :: kind :: tail), (1 : F)) ∈ events →
    kind = 10 → env.kind (d.slot i) = .quotIndSlot
  ctor : ∀ {i kind tail}, ((7, i :: kind :: tail), (1 : F)) ∈ events →
    env.kind (d.slot i) = .ctorSlot → kind = 5

def ReadsPublic (env : Environment) (d : Decoders) (events : List Event) : Prop :=
  ∀ {i : F}, ((127, [i, 0]), (1 : F)) ∈ events → env.slotPrivate (d.slot i) = false

/-- RecData's final cell is the rank of the record used by the rule. -/
def ReadsRecData (env : Environment) (d : Decoders) (events : List Event) : Prop :=
  ∀ {i nparams indices rank : F}, ((81, [i, nparams, indices, rank]), (1 : F)) ∈ events →
    rank.val < 2 ^ 28 ∧ env.recData (d.slot i) nparams.val indices.val rank.val

/-- Ranked Stuck requests supplied by the Stuck arm of judgment induction. -/
def StuckBelow (d : Point.Reading) (Γ : Context) (events : List Event) (limit : Nat) : Prop :=
  ∀ {i rank : F} {neutral : Bool}, rank.val < limit →
    ((148, [i, if neutral then 1 else 0, rank]), (1 : F)) ∈ events →
    Recursive.Stuck (Recursive.Full Γ.1 Γ.2) (d.expr i) neutral

def Below (d : Point.Reading) (Γ : Context) (events : List Event) (limit : Nat) : Prop :=
  ∀ {i stage rank : F}, rank.val < limit → ((155, [i, stage, rank]), (1 : F)) ∈ events →
    Recursive.Normal (Recursive.Full Γ.1 Γ.2) (d.expr i) stage.val

theorem Below.mono {d : Point.Reading} {Γ : Context} {events : List Event} {n m : Nat}
    (h : Below d Γ events n) (le : m ≤ n) : Below d Γ events m :=
  fun lt sent => h (lt.trans_le le) sent

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {r : Frame} {m : LevelNorm.Member}

theorem Active.mode (h : Active params events m r) {stage : Nat}
    (mem : modePoly m.selector stage ∈ m.zeros) :
    (cell r.cur stage).val = 1 ∨ (cell r.cur stage).val = 2 := by
  have z := h.poly (e := .mul (.add (k (-1)) (c stage)) (.add (k (-2)) (c stage))) mem
  simp only [total] at z
  rcases (babyBear_mul_eq_zero _ _).mp z with one | two
  · have eq : cell r.cur stage = 1 := by grind
    exact .inl (congrArg Fin.val eq)
  · have eq : cell r.cur stage = 2 := by grind
    exact .inr (congrArg Fin.val eq)

theorem Active.spine (h : Active params events m r) (reads : Spine.ReadsSpine d traces events)
    {e head args : Nat} (mem : need m.selector 15 [c e, c head, c args] ∈ m.reads) :
    Core.Spine (readExpr d traces (cell r.cur e)) (readExpr d traces (cell r.cur head))
      (Arrays.readArray d traces (cell r.cur args)) :=
  reads (h.request mem)

theorem Active.arrayLength (h : Active params events m r)
    (store : Store key params pvs heights traces events d) {start : Nat}
    (mem : Normal.record m.selector 5 start 7 ∈ m.reads) :
    (Arrays.readArray d traces (cell r.cur start)).length = (cell r.cur (start+4)).val ∧
      (cell r.cur (start+4)).val < 2 ^ 28 := by
  have sent : ((5, [cell r.cur start, cell r.cur (start+1), cell r.cur (start+2), cell r.cur (start+3),
    cell r.cur (start+4), cell r.cur (start+5), cell r.cur (start+6)]), (1 : F)) ∈ events :=
    h.record mem
  obtain ⟨len, bound, _⟩ :=
    Arrays.expression_array store.batch store.expressions store.arrays store.agrees sent
  exact ⟨len, bound⟩

theorem const_read (store : Store key params pvs heights traces events d)
    {start : Nat} (sent : ExprRequest events r start) (tag : cell r.cur (start+1) = 3) :
    readExpr d traces (cell r.cur start) =
      .const (d.slot (cell r.cur (start+2))) (d.readLevels (cell r.cur (start+3))) := by
  obtain ⟨row, same, kind, slot, us⟩ := store.read_ctor sent.fields
  simpa [construct, kind, slot, us, tag] using same

theorem proj_read (store : Store key params pvs heights traces events d)
    {start : Nat} (sent : ExprRequest events r start) (tag : cell r.cur (start+1) = 8) :
    readExpr d traces (cell r.cur start) =
      .proj (d.slot (cell r.cur (start+2))) (cell r.cur (start+3)).val
        (readExpr d traces (cell r.cur (start+4))) := by
  obtain ⟨row, same, kind, slot, index, term⟩ :=
    store.batch.unit_constructor store.expressions store.agrees sent.fields
  simpa [construct, kind, slot, index, term, tag] using same

theorem add_val {x y : F} (hx : x.val < 2 ^ 28) (hy : y.val < 2 ^ 28) :
    (x + y).val = x.val + y.val := by
  rw [Fin.val_add, Nat.mod_eq_of_lt (by omega)]

end VLean.K.Judgment.Normal
