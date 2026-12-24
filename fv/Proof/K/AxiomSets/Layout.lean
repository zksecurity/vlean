import Proof.K.LevelMax.Provider
import Proof.K.ExportCore
import Proof.K.SetupLogged

/-! The three AXSET AIRs exported from `crates/vlean-circuit/src/axiom.rs`.
Use the store (34), prefix (35) and singleton (39) buses of the decoded key. -/

set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] VLean.K.setupParams
namespace VLean.K.AxiomSets

open Swirl LevelMax ExportCore

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

def minus (a b : Swirl.Expr) : Swirl.Expr := a +ₑ b *ₑ k (-1)
def predExpr (a : Swirl.Expr) : Swirl.Expr := k (-1) +ₑ a

def words (start : Nat) : List Swirl.Expr := (Limbs.row start).exprs

def equalWords (gate : Swirl.Expr) (start : Nat) (rhs : Nat → Swirl.Expr) : List Swirl.Expr :=
  (List.range 8).map (fun i => gate *ₑ (c (start + i) -ₑ rhs i))

def zeroTest (gate x : Swirl.Expr) (indicator inverse : Nat) : List Swirl.Expr :=
  [gate *ₑ (x *ₑ c indicator), gate *ₑ (x *ₑ c inverse -ₑ minus (k 1) (c indicator))]

def setRead (id len opened digest : Nat) : Interaction :=
  ⟨34, c id :: c len :: c opened :: words digest, c 0, 1⟩

def storePrefix : Interaction :=
  ⟨35, c 1 :: c 7 :: words 26 ++ words 34, c 25, 1⟩

def store : Member :=
  ⟨16, false, 0, 42, (setRead 1 7 10 11).message,
    [c 0 *ₑ (c 10 *ₑ predExpr (c 10)), c 0 *ₑ c 10 -ₑ c 19] ++
    zeroTest (c 0) (c 1) 20 21 ++ [c 0 *ₑ c 20 -ₑ c 22] ++
    equalWords (c 22) 11 (fun i => .param (352 + 2 * i)) ++
    [minus (c 0) (c 19) *ₑ c 7] ++ zeroTest (c 19) (c 7) 23 24 ++
    [c 19 *ₑ minus (k 1) (c 23) -ₑ c 25] ++
    equalWords (minus (c 19) (c 25)) 11 (fun i => .param (352 + 2 * i)) ++
    equalWords (c 25) 11 (fun i => c (34 + i)),
    [storePrefix], [⟨c 0, c 1, 3, 4⟩, ⟨c 0, c 7, 8, 9⟩]⟩

def previousPrefix : Interaction :=
  ⟨35, c 1 :: predExpr (c 2) :: words 48 ++ words 56, minus (c 0) (c 47), 1⟩

def prefixHeader : Interaction :=
  ⟨2, List.replicate 8 (k 0) ++ [k 80, c 17] ++ List.replicate 6 (k 0) ++ words 192, c 47, 1⟩

def stepRegister (left : Limbs) (right out : Nat) (gate : Swirl.Expr) : Interaction :=
  ⟨2, left.exprs ++ words right ++ (List.range 8).map (fun i =>
    match left with
    | .row start => minus (c (out + i)) (c (start + i))
    | .params start => .add (.param (start + 2 * i + 1)) (c (out + i))), gate, 1⟩

def prefixRow : Member :=
  ⟨17, false, 0, 208, c 1 :: c 2 :: words 29 ++ words 37,
    [c 0 *ₑ (c 18 -ₑ k 1)] ++ zeroTest (c 0) (predExpr (c 2)) 45 46 ++
    [c 0 *ₑ c 45 -ₑ c 47] ++ equalWords (c 47) 56 (fun i => c (192 + i)) ++
    equalWords (c 0) 37 (fun i => c (200 + i)),
    [setRead 1 17 18 19, previousPrefix, prefixHeader, stepRegister (.row 56) 29 200 (c 0)],
    [⟨c 0, c 2, 6, 7⟩, ⟨c 0, predExpr (c 2), 15, 16⟩,
      ⟨c 0, minus (c 17) (c 2), 27, 28⟩]⟩

def singleton : Member :=
  ⟨18, false, 0, 28, c 1 :: words 2, equalWords (c 0) 12 (fun i => c (20 + i)),
    [setRead 1 10 11 12, stepRegister (.params 368) 2 20 (c 0)], []⟩

def checkInventory (key : OracleCircuit) : Bool :=
  checkBus key 34 [store] && checkBus key 35 [prefixRow] && checkBus key 39 [singleton]

set_option maxHeartbeats 0 in
#guard Generated.candidateCircuit.any checkInventory

/-- AXSET header and payload in the same representation as StatementOpening. -/
def Opens (log : J0.Log) (addresses : List J0.Digest) (digest : J0.Digest) : Prop :=
  J0.Absorb log J0.zero ((80 :: ofNat addresses.length :: List.replicate 6 0) :: addresses) digest

theorem Opens.unique {log : J0.Log} {addresses other : List J0.Digest} {digest : J0.Digest}
    (good : ¬J0.Bad log) (left : Opens log addresses digest) (right : Opens log other digest) :
    addresses = other := by
  have eq := J0.Chain.unique good (left.chain J0.Chain.start) (right.chain J0.Chain.start)
  have same : ofNat addresses.length = ofNat other.length ∧ addresses = other := by
    simpa using congrArg List.reverse eq
  exact same.2

structure SetupLogged (params : Array F) (log : J0.Log) : Prop where
  empty : Opens log [] (paramDigest params 352)
  single : (⟨J0.zero, 80 :: 1 :: List.replicate 6 0, paramDigest params 368⟩ : J0.Call) ∈ log
  negative : ∀ i < 8, cell params (368 + 1 + 2 * i) = -cell params (368 + 2 * i)

theorem setup_of_run {p : Equiv.Perm EndToEnd.Block} {params : Array F}
    {start finish seen : Finset EndToEnd.Block}
    (run : (some params, finish) ∈ support ((simulateQ (EndToEnd.forward p) setupParams).run start))
    (le : finish ⊆ seen) : SetupLogged params (J0.Encoding.logOf p seen) := by
  obtain ⟨empty, es, he⟩ := setupParams_header80_zero_of_mem_support run le
  obtain ⟨single, ss, hs⟩ := setupParams_header80_one_of_mem_support run le
  have read {j : Nat} {d : EndToEnd.Digest} (sd : SignedSlots params j d) :
      paramDigest params (16 * j) = J0.Encoding.unpack d := by
    apply List.ext_getElem (by simp [paramDigest, J0.Encoding.unpack])
    intro i hi _
    have bound : i < 8 := by simpa [paramDigest] using hi
    simp [paramDigest, J0.Encoding.unpack, cell, (sd ⟨i, bound⟩).1]
  have e := read es
  have s := read ss
  rw [← e] at he
  rw [← s] at hs
  refine ⟨.step he .done, hs, ?_⟩
  intro i hi
  have tr := ss ⟨i, hi⟩
  simp [cell, show 368 + 1 + 2 * i = 16 * 23 + 2 * i + 1 by omega, tr.1, tr.2]
