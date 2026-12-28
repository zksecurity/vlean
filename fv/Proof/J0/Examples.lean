/-
Concrete witnesses for the hypotheses of the J0 theorem: an accepted execution
whose setup is logged and whose log has no collision, for unary Replace along a
nonempty path, binary Replace, and Rearrange from the empty tree into a branch
over an empty and an opened item. The traces are evaluated against the generated
AIRs by the kernel. The Rearrange log also holds the leaf of one core, which the
output has under it.
-/
import Proof.J0.Join
import Proof.Swirl.SatCheck
import Proof.J0.Reference.Boundary

set_option autoImplicit false
namespace VLean.J0.Examples
open Swirl

/-! ## Digests

Arbitrary nonzero limbs. The log below plays the role of the compression
function, so no value here is a real Poseidon2 output. -/

def nodeState : Digest :=
  [609312442, 761395186, 614261098, 1886583627, 1127226597, 1894035717, 1009247016, 1272006114]
def emptyRoot : Digest :=
  [1676731035, 994357070, 1873200757, 1888529758, 1274419764, 1845394471, 257033307, 44243705]

def setup : Setup := ⟨nodeState, emptyRoot⟩

def pins : Pins where
  kernelCache :=
    [739291823, 449628738, 680635109, 1680726092, 1272565931, 246696127, 107760620, 19077431]
  kernelPre :=
    [121818827, 1885846423, 220515621, 1598584992, 1491311032, 1943053285, 1879680684, 1659805952]
  linkCache :=
    [451162694, 754109790, 1959331891, 1107227779, 77363475, 584014531, 1661765091, 1327943181]
  linkPre :=
    [145994774, 281474263, 24301152, 1188165381, 1768122268, 1254282711, 1714564790, 1551417272]

/-- The two setup calls, from zero. -/
def setupLog : Log := [⟨zero, header 83, nodeState⟩, ⟨zero, header 84, emptyRoot⟩]

/-! ## Shared traces -/

/-- The public key values of an authenticated link child. -/
def keyValues : List F := [0] ++ pins.kernelCache ++ pins.kernelPre ++ List.replicate 49 0

def child (roots : Roots) : Child := ⟨keyValues, roots, pins.kernelCache, pins.linkPre⟩

/-- A live key row in link mode for the given slot. -/
def keyRow (slot : F) : Array F := ([slot, 1, 1, 0, 0] ++ keyValues).toArray

def unsetTrace : Trace := #[#[0, 0]]

/-- The byte table with the given multiplicities. -/
def rangeTrace (m : Nat → F) : Trace :=
  ((List.range 256).map fun i => #[ofNat i, m i]).toArray

def powerTrace : Trace :=
  ((List.range 32).map fun i => #[ofNat i, ofNat (2 ^ i), 0, 0]).toArray

/-- Heights in VK order: every abstracted AIR has a single row. -/
def heightsWith (key : Nat) (dbl path item : Option Nat) : List (Option Nat) :=
  (List.range 45).map fun i =>
    if i = 0 then some key else if i = 21 then some 8 else if i = 40 then some 5
    else if i = 42 then dbl else if i = 43 then path else if i = 44 then item else some 0

/-- The stock receive answering one compression request of a logged call. -/
def stockOf (c : Call) : Event :=
  ((2, c.left ++ c.right ++ List.zipWith (· - ·) c.out c.left), -1)

def bit (b : Bool) : F := if b then 1 else 0

/-- A Double step row of rank `k`: both digests absorb `sib` on the side `dir`. -/
def dblStep (k : F) (dir : Bool) (t u a b sib ma mb pa pb : Digest) : Array F :=
  ([1, 0, k, bit dir] ++ t ++ u ++ a ++ b ++ sib ++ ma ++ mb ++ pa ++ pb).toArray

def dblBase (t u : Digest) : Array F :=
  ([0, 1, 0, 0] ++ t ++ u ++ t ++ u ++ List.replicate 40 0).toArray

def pathStep (i k : F) (dir : Bool) (t x sib m out : Digest) : Array F :=
  ([1, 0, i, k, bit dir] ++ t ++ x ++ sib ++ m ++ out).toArray

def pathBase (i : F) (t : Digest) : Array F :=
  ([0, 1, i, 0, 0] ++ t ++ t ++ List.replicate 24 0).toArray

def itemEmpty (i : F) (t : Digest) : Array F :=
  ([1, 0, 0, i, 0, 0, 0, 0, 0, 0, 0] ++ emptyRoot ++ t ++ List.replicate 24 0).toArray

def itemOpened (i k : F) (x t : Digest) : Array F :=
  ([0, 1, 0, i, k, 0, 0, 0, 0, 0, 0] ++ x ++ t ++ List.replicate 24 0).toArray

/-- A branch whose children have the given sizes minus one, as three bytes each. -/
def itemBranch (i : F) (l r : List F) (x t left right m : Digest) : Array F :=
  ([0, 0, 1, i, 0] ++ l ++ r ++ x ++ t ++ left ++ right ++ m).toArray

def zeroRow (width : Nat) : Array F := (List.replicate width 0).toArray

/-- Stock events and setup facts that do not depend on the traces. -/
theorem stock_ok (log : Log) (calls : List Call)
    (h : calls.all (fun c => decide (c ∈ log) && c.left.length == 8 && c.right.length == 8 &&
      c.out.length == 8) = true) :
    ∀ e ∈ calls.map stockOf, StockEvent log e := by
  intro e he
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp he
  have := List.all_eq_true.mp h c hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
  exact .inr ⟨c, this.1.1.1, this.1.1.2, this.1.2, this.2, rfl⟩

/-- Stock sends that answer no compression request: unit counts on the range,
power and compression buses. -/
theorem stock_ok_units (log : Log) (calls : List Call) (units : List Event)
    (h : calls.all (fun c => decide (c ∈ log) && c.left.length == 8 && c.right.length == 8 &&
      c.out.length == 8) = true)
    (hu : ∀ e ∈ units, e.2 = 1 ∧ e.1.1 ∈ [17, 18, 2]) :
    ∀ e ∈ calls.map stockOf ++ units, StockEvent log e := by
  intro e he
  rcases List.mem_append.mp he with he | he
  · exact stock_ok log calls h e he
  · exact .inl (hu e he)

/-! ## Unary Replace along two steps

The child `a0 → a1` is replaced at depth two: first on the left of `s1`, then on
the right of `s2`, giving `d → f`. -/

namespace Replace

def a0 : Digest :=
  [894014491, 151477446, 731197726, 242077521, 491076608, 258248630, 32234859, 1546417272]
def a1 : Digest :=
  [409926818, 898358812, 448901961, 1155019066, 246615172, 1412919304, 1091565385, 38987562]
def s1 : Digest :=
  [1685836778, 133344242, 838974796, 608435692, 1638363033, 729422694, 2009181420, 1640929606]
def s2 : Digest :=
  [556512395, 1199512576, 1271638162, 339573297, 9276126, 1996099733, 208551511, 19712200]
def m1 : Digest :=
  [1810740243, 1061484702, 141737975, 682269911, 185335812, 857199618, 1897810773, 1575285505]
def m2 : Digest :=
  [1943598475, 173665027, 913002716, 1726160351, 1695097417, 423298621, 292952493, 1155688895]
def m3 : Digest :=
  [1950566699, 1723337442, 933775786, 1756048310, 93377075, 539561472, 988679493, 881813504]
def p0 : Digest :=
  [1444515027, 1819543609, 1754218168, 1262759514, 512688352, 884542485, 1505294104, 829077271]
def p1 : Digest :=
  [1121034737, 1212958908, 1335374285, 1427527622, 1879763076, 781470397, 1288801524, 1693502049]
def d : Digest :=
  [567368455, 1329668160, 1020741268, 1585519314, 2008058230, 790439586, 1061838012, 1641598680]
def f : Digest :=
  [759677879, 160861169, 1914766787, 190545453, 229499557, 1152529278, 973334841, 1788687607]

def a : Child := child ⟨a0, a1⟩
def parent : Roots := ⟨d, f⟩

/-- The compressions requested by the Double rows, in row order. -/
def calls : List Call :=
  [⟨nodeState, a0, m1⟩, ⟨m1, s1, p0⟩, ⟨nodeState, a1, m2⟩, ⟨m2, s1, p1⟩,
   ⟨nodeState, s2, m3⟩, ⟨m3, p0, d⟩, ⟨nodeState, s2, m3⟩, ⟨m3, p1, f⟩]

def log : Log :=
  setupLog ++ [⟨nodeState, a0, m1⟩, ⟨m1, s1, p0⟩, ⟨nodeState, a1, m2⟩, ⟨m2, s1, p1⟩,
    ⟨nodeState, s2, m3⟩, ⟨m3, p0, d⟩, ⟨m3, p1, f⟩]

def stmtRow : Array F := ([0, 1, 0, 2, 0, 0, 0] ++ a0 ++ a1 ++ List.replicate 16 0).toArray

def dblTrace : Trace :=
  #[dblStep 2 false d f a0 a1 s1 m1 m2 p0 p1,
    dblStep 1 true d f p0 p1 s2 m3 m3 d f,
    dblBase d f,
    zeroRow 76]

def ranges : Nat → F := fun i => if i = 0 ∨ i = 1 then 1 else 0

def heights : List (Option Nat) := heightsWith 0 (some 2) none none

def witness : List (Option Trace) :=
  [some #[keyRow 0], some #[stmtRow], some unsetTrace, some (rangeTrace ranges),
   some powerTrace, some dblTrace, none, none]

def stock : List Event := calls.map stockOf

theorem sat : satCheck Generated.circuit setup.params (publicValues pins parent) heights witness
    (childEvents a none ++ stock) = true := by decide +kernel

theorem accepted : Accepted setup log pins a none parent heights witness stock :=
  ⟨⟨rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, ⟨rfl, rfl⟩, rfl, rfl⟩, by simp, ⟨rfl, rfl⟩,
    by decide +kernel, stock_ok log calls (by decide +kernel), sat_of_check sat⟩

theorem logged : setup.Logged log := by unfold Setup.Logged; decide +kernel

theorem not_bad : ¬ Bad log := by unfold Bad; decide +kernel

end Replace

theorem accepted_replace :
    ∃ (s : Setup) (log : Log) (p : Pins) (a : Child) (parent : Roots)
      (heights : List (Option Nat)) (witness : List (Option Trace)) (stock : List Event),
      Accepted s log p a none parent heights witness stock ∧ s.Logged log ∧ ¬ Bad log ∧
      [zero, a.roots.before, a.roots.after, parent.before, parent.after].Nodup ∧
      (∃ rows r, witness[1]? = some (some rows) ∧ rows[0]? = some r ∧ r[1]? = some 1) ∧
      (∃ rows r₀ r₁, witness[5]? = some (some rows) ∧ rows[0]? = some r₀ ∧ rows[1]? = some r₁ ∧
        r₀[0]? = some 1 ∧ r₁[0]? = some 1) :=
  ⟨setup, Replace.log, pins, Replace.a, Replace.parent, Replace.heights, Replace.witness,
    Replace.stock, Replace.accepted, Replace.logged, Replace.not_bad, by decide +kernel,
    ⟨_, _, rfl, rfl, rfl⟩, ⟨_, _, _, rfl, rfl, rfl, rfl, rfl⟩⟩

/-! ## Binary Replace along one step

The edited tree `c0 → dd` and the replacement `ab → bb`. The replacement sits on
the right of `sib` under `dd`; putting `bb` there gives `fb`. -/

namespace Replace2

def c0 : Digest :=
  [397801465, 1561723042, 989953421, 496522169, 1436700524, 198435188, 170288165, 617577580]
def dd : Digest :=
  [168493369, 314219709, 399643866, 420562813, 725655042, 214720396, 1312410042, 1504570260]
def ab : Digest :=
  [153409195, 1358609463, 1507343000, 224704264, 1489694576, 968297369, 923046002, 1246358503]
def bb : Digest :=
  [1956068477, 1776769430, 197042123, 1086696879, 4675077, 1491702743, 1321775139, 807101259]
def sib : Digest :=
  [1362573838, 1697163376, 1738226286, 266588750, 1875756174, 1640036808, 1175578706, 1453089377]
def m : Digest :=
  [901651784, 504765631, 1085818625, 187796907, 1743170099, 382902643, 1550778574, 1550256529]
def fb : Digest :=
  [937204129, 1967081920, 1584614158, 962024788, 1491637795, 20876339, 1570857708, 644492050]

def a : Child := child ⟨c0, dd⟩
def c : Child := child ⟨ab, bb⟩
def parent : Roots := ⟨c0, fb⟩

def calls : List Call :=
  [⟨nodeState, sib, m⟩, ⟨m, ab, dd⟩, ⟨nodeState, sib, m⟩, ⟨m, bb, fb⟩]

def log : Log := setupLog ++ [⟨nodeState, sib, m⟩, ⟨m, ab, dd⟩, ⟨m, bb, fb⟩]

def stmtRow : Array F := ([1, 0, 0, 1, 0, 0, 0] ++ c0 ++ dd ++ ab ++ bb).toArray

def dblTrace : Trace := #[dblStep 1 true dd fb ab bb sib m m dd fb, dblBase dd fb]

def ranges : Nat → F := fun i => if i = 0 then 1 else 0

def heights : List (Option Nat) := heightsWith 1 (some 1) none none

def witness : List (Option Trace) :=
  [some #[keyRow 0, keyRow 1], some #[stmtRow], some unsetTrace, some (rangeTrace ranges),
   some powerTrace, some dblTrace, none, none]

def stock : List Event := calls.map stockOf

theorem sat : satCheck Generated.circuit setup.params (publicValues pins parent) heights witness
    (childEvents a (some c) ++ stock) = true := by decide +kernel

theorem accepted : Accepted setup log pins a (some c) parent heights witness stock :=
  ⟨⟨rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, ⟨rfl, rfl⟩, rfl, rfl⟩,
    by simp [c, child, Child.Sized, Roots.Sized, keyValues, pins, ab, bb], ⟨rfl, rfl⟩,
    by decide +kernel, stock_ok log calls (by decide +kernel), sat_of_check sat⟩

theorem logged : setup.Logged log := by unfold Setup.Logged; decide +kernel

theorem not_bad : ¬ Bad log := by unfold Bad; decide +kernel

end Replace2

theorem accepted_replace2 :
    ∃ (s : Setup) (log : Log) (p : Pins) (a c : Child) (parent : Roots)
      (heights : List (Option Nat)) (witness : List (Option Trace)) (stock : List Event),
      Accepted s log p a (some c) parent heights witness stock ∧ s.Logged log ∧ ¬ Bad log ∧
      [zero, a.roots.before, a.roots.after, c.roots.before, c.roots.after, parent.after].Nodup ∧
      (∃ rows r, witness[1]? = some (some rows) ∧ rows[0]? = some r ∧ r[0]? = some 1) ∧
      (∃ rows r, witness[5]? = some (some rows) ∧ rows[0]? = some r ∧ r[0]? = some 1) :=
  ⟨setup, Replace2.log, pins, Replace2.a, Replace2.c, Replace2.parent, Replace2.heights,
    Replace2.witness, Replace2.stock, Replace2.accepted, Replace2.logged, Replace2.not_bad,
    by decide +kernel, ⟨_, _, rfl, rfl, rfl⟩, ⟨_, _, rfl, rfl, rfl⟩⟩

/-! ## Rearrange into a branch

The child `E → t` is rearranged to `x`, a branch over `E` and `y`, where `y` is
the leaf of `core` and opens to `t` on the left of `E`. The verifier requests
the leaf compressions and the last entries of both lookup tables. -/

namespace Rearrange

/-- The child starts from the empty tree. -/
def r0 : Digest := emptyRoot
def t : Digest :=
  [898215237, 201537672, 1905229189, 783312005, 1471148682, 1685972410, 1864101978, 1565056416]
def x : Digest :=
  [1584229459, 934200123, 504930880, 1563187236, 258220103, 732506053, 1591727076, 1844076570]
def y : Digest :=
  [34984530, 1896876656, 1428842025, 1192355970, 120968244, 715775240, 1324451192, 331285869]
def sib : Digest := emptyRoot
def mi : Digest :=
  [1121377862, 1078134282, 1088646987, 928982520, 1328076304, 267619748, 1970522023, 801830440]
def mp : Digest :=
  [1956962713, 1850040146, 1560729736, 436177516, 599247410, 1511521083, 1500988528, 784729522]

/-- The state after the LEAF header. -/
def leafState : Digest :=
  [197630156, 654340794, 734773730, 155220145, 1892988836, 81560608, 512318907, 354341639]
def core : Digest :=
  [1949382182, 1471798688, 174806288, 642846070, 1752736673, 1190931925, 131036144, 1399251860]

def a : Child := child ⟨r0, t⟩
def parent : Roots := ⟨r0, x⟩

/-- The compressions of the branch row, then of the Path step row. -/
def calls : List Call := [⟨nodeState, emptyRoot, mi⟩, ⟨mi, y, x⟩, ⟨nodeState, y, mp⟩, ⟨mp, sib, t⟩]

/-- The verifier requests the two compressions of `y = hash(LEAF; core)`. -/
def leafCalls : List Call := [⟨zero, header 82, leafState⟩, ⟨leafState, core, y⟩]

def log : Log := setupLog ++ calls ++ leafCalls

/-- The item tree has two leaves. -/
def stmtRow : Array F := ([0, 0, 1, 0, 2, 0, 0] ++ r0 ++ t ++ List.replicate 16 0).toArray

def itemTrace : Trace :=
  #[itemBranch 0 [0, 0, 0] [0, 0, 0] x t emptyRoot y mi, itemEmpty 0 t, itemOpened 1 1 y t,
    zeroRow 51]

def pathTrace : Trace := #[pathStep 1 1 false t y sib mp t, pathBase 1 t]

/-- The power table with row 31 provided once to the power bus and once to the
range bus with five bits. -/
def powerOnce : Trace :=
  ((List.range 32).map fun i =>
    #[ofNat i, ofNat (2 ^ i), if i = 31 then 1 else 0, if i = 31 then 1 else 0]).toArray

/-- Two statement bytes, six branch bytes and the Path rank are zero.
One statement byte is two and the verifier requests 255. -/
def ranges : Nat → F := fun i => if i = 0 then 9 else if i = 2 ∨ i = 255 then 1 else 0

def heights : List (Option Nat) := heightsWith 0 none (some 1) (some 2)

def witness : List (Option Trace) :=
  [some #[keyRow 0], some #[stmtRow], some unsetTrace, some (rangeTrace ranges),
   some powerOnce, none, some pathTrace, some itemTrace]

/-- Unit requests from the verifier on all three shared lookup buses. -/
def units : List Event :=
  (leafCalls.map fun c => ((stockOf c).1, 1)) ++
    [((17, [255, 8]), 1), ((17, [31, 5]), 1), ((18, [31, (2 : F) ^ 31]), 1)]

def stock : List Event := (calls ++ leafCalls).map stockOf ++ units

theorem sat : satCheck Generated.circuit setup.params (publicValues pins parent) heights witness
    (childEvents a none ++ stock) = true := by decide +kernel

theorem accepted : Accepted setup log pins a none parent heights witness stock :=
  ⟨⟨rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, ⟨rfl, rfl⟩, rfl, rfl⟩, by simp, ⟨rfl, rfl⟩,
    by decide +kernel,
    stock_ok_units log (calls ++ leafCalls) units (by decide +kernel) (by decide +kernel),
    sat_of_check sat⟩

theorem logged : setup.Logged log := by unfold Setup.Logged; decide +kernel

theorem not_bad : ¬ Bad log := by unfold Bad; decide +kernel

theorem leaf_core : Leaf log core y :=
  .step (next := leafState) (by decide +kernel) (.step (by decide +kernel) .done)

theorem node_t : Node log y emptyRoot t :=
  logged.node (m := mp) (by decide +kernel) (by decide +kernel)

theorem node_x : Node log emptyRoot y x :=
  logged.node (m := mi) (by decide +kernel) (by decide +kernel)

/-- The leaf of `core` has no other core under it. -/
theorem good_leaf : Good log (fun c => c = core) y := by
  intro c u
  cases under_iff_within.mp u with
  | leaf l => exact Leaf.inj not_bad l leaf_core
  | left n _ | right n _ => exact (leaf_core.not_node not_bad n).elim

/-- The child's statement holds: `E` is good, and so is `t`, the node over `y` and `E`. -/
theorem holds : Holds log (fun c => c = core) a.roots := fun _ =>
  (good_node not_bad node_t).mpr ⟨good_leaf, good_empty not_bad logged.empty⟩

/-- The output root has the leaf of `core` under it, to the right of `E`. -/
theorem under : Under log core x :=
  Under.right node_x ⟨y, [], leaf_core, .done⟩

end Rearrange

theorem accepted_rearrange :
    ∃ (s : Setup) (log : Log) (p : Pins) (a : Child) (parent : Roots)
      (heights : List (Option Nat)) (witness : List (Option Trace)) (stock : List Event),
      Accepted s log p a none parent heights witness stock ∧ s.Logged log ∧ ¬ Bad log ∧
      [zero, a.roots.before, a.roots.after, parent.after].Nodup ∧
      (∃ rows r, witness[1]? = some (some rows) ∧ rows[0]? = some r ∧ r[2]? = some 1) ∧
      (∃ rows r₀ r₁ r₂, witness[7]? = some (some rows) ∧
        rows[0]? = some r₀ ∧ rows[1]? = some r₁ ∧ rows[2]? = some r₂ ∧
        r₀[2]? = some 1 ∧ r₁[0]? = some 1 ∧ r₂[1]? = some 1) ∧
      (∃ rows r, witness[6]? = some (some rows) ∧ rows[0]? = some r ∧ r[0]? = some 1) :=
  ⟨setup, Rearrange.log, pins, Rearrange.a, Rearrange.parent, Rearrange.heights,
    Rearrange.witness, Rearrange.stock, Rearrange.accepted, Rearrange.logged, Rearrange.not_bad,
    by decide +kernel, ⟨_, _, rfl, rfl, rfl⟩, ⟨_, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    ⟨_, _, rfl, rfl, rfl⟩⟩

theorem accepted_opening :
    ∃ (s : Setup) (log : Log) (p : Pins) (a : Child) (parent : Roots)
      (heights : List (Option Nat)) (witness : List (Option Trace)) (stock : List Event)
      (core : Digest),
      Accepted s log p a none parent heights witness stock ∧ s.Logged log ∧ ¬ Bad log ∧
      parent.before = s.empty ∧ core.length = 8 ∧ Holds log (fun c => c = core) a.roots ∧
      Under log core parent.after ∧
      (∃ msg, ((2, msg), 1) ∈ stock) ∧ ((17, [255, 8]), 1) ∈ stock ∧
      ((17, [31, 5]), 1) ∈ stock ∧ ((18, [31, (2 : F) ^ 31]), 1) ∈ stock :=
  ⟨setup, Rearrange.log, pins, Rearrange.a, Rearrange.parent, Rearrange.heights,
    Rearrange.witness, Rearrange.stock, Rearrange.core, Rearrange.accepted, Rearrange.logged,
    Rearrange.not_bad, rfl, rfl, Rearrange.holds, Rearrange.under,
    ⟨(stockOf ⟨zero, header 82, Rearrange.leafState⟩).1.2, by decide +kernel⟩,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

end VLean.J0.Examples
