import Proof.K.Instantiation.Rows

/-! Interpretation of the unit Inst requests of a checked K batch in
`VLean.Core.Inst` of `Spec/Rules/Substitution.lean`. Each request is routed
to its live provider row, whose constraints give one rule of the relation.
The premises of a recursive row are requests on strict children of its
expression, so the induction is on the natural value of the expression id.

The meanings of the ExprArray reads (bus 5) and of the Get requests (bus 8)
are hypotheses, `ArrayReads` and `GetReads`. They are proved separately. No
hypothesis mentions an Inst row or its conclusion. -/

set_option autoImplicit false
namespace VLean.K.Instantiation
open Swirl Expressions
local notation "c" => Swirl.Expr.cur
local notation "num" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

/-- Input, proved separately: the meaning of the expression array store at
its actual unit reads. The message is `[id, snoc, prefix, entry, len, lbr, fvb]`
(`store.rs` array_air). Only the length and the loose bound are used here. -/
structure ArrayReads (events : List Event) (readArray : F → List VLean.Expr) : Prop where
  length : ∀ {id snoc prior entry len lbr fvb : F},
    ((5, [id, snoc, prior, entry, len, lbr, fvb]), (1 : F)) ∈ events →
      (readArray id).length = len.val
  lbr : ∀ {id snoc prior entry len lbr fvb : F},
    ((5, [id, snoc, prior, entry, len, lbr, fvb]), (1 : F)) ∈ events →
      Core.arrayLbr (readArray id) = lbr.val

/-- Input, proved separately: the meaning of an actual unit Get request
`[array, index, entry]` (`rule.rs` get-last and get-prev). -/
def GetReads (events : List Event) (read : F → VLean.Expr)
    (readArray : F → List VLean.Expr) : Prop :=
  ∀ {array index entry : F}, ((8, [array, index, entry]), (1 : F)) ∈ events →
    Core.Get (readArray array) index.val (read entry)

/-- The two inputs hold together on a nonempty list of reads and requests. -/
theorem inputs_satisfiable :
    ∃ (events : List Event) (read : F → VLean.Expr) (readArray : F → List VLean.Expr),
      ((5, [1, 1, 0, 7, 1, 0, 0]), (1 : F)) ∈ events ∧ ((8, [1, 0, 7]), (1 : F)) ∈ events ∧
      ArrayReads events readArray ∧ GetReads events read readArray := by
  refine ⟨[((5, [1, 1, 0, 7, 1, 0, 0]), 1), ((8, [1, 0, 7]), 1)], fun _ => .sort .zero,
    fun id => if id = 1 then [.sort .zero] else [], by decide, by decide, ⟨?_, ?_⟩, ?_⟩
  · intro id snoc prior entry len lbr fvb mem
    simp only [List.mem_cons, Prod.mk.injEq, List.cons.injEq, List.not_mem_nil, or_false] at mem
    obtain ⟨⟨_, rfl, _, _, _, rfl, _⟩, _⟩ | ⟨⟨bus, _⟩, _⟩ := mem
    · rfl
    · exact absurd bus (by decide)
  · intro id snoc prior entry len lbr fvb mem
    simp only [List.mem_cons, Prod.mk.injEq, List.cons.injEq, List.not_mem_nil, or_false] at mem
    obtain ⟨⟨_, rfl, _, _, _, _, rfl, _⟩, _⟩ | ⟨⟨bus, _⟩, _⟩ := mem
    · rfl
    · exact absurd bus (by decide)
  · intro array index entry mem
    simp only [List.mem_cons, Prod.mk.injEq, List.cons.injEq, List.not_mem_nil, or_false] at mem
    obtain ⟨⟨bus, _⟩, _⟩ | ⟨⟨_, rfl, rfl, _⟩, _⟩ := mem
    · exact absurd bus (by decide)
    · exact .get_last [] _ 0 rfl

def Arg.recursive : Arg → Bool
  | .recurse .. => true
  | _ => false

/-- What one field contributes to the rule of a recursive row. Here `x` and
`y` are that field in the openings of the source and of the result. -/
def Arg.Meaning (read : F → VLean.Expr) (array : List VLean.Expr) (cutoff : Nat) (x y : F) :
    Arg → Prop
  | .recurse _ _ false => Core.Inst (read x) array cutoff (read y)
  | .recurse _ _ true => Core.Inst (read x) array (cutoff + 1) (read y)
  | .kept _ _ => y = x ∧ (read x).lbr ≤ cutoff
  | .fixed _ => y = x
  | .none => True

/-- A premise is discharged by the induction hypothesis on its strict
child. A kept child has its loose bound checked against the cutoff. -/
theorem Arg.meaning {arg : Arg} {rule : Rule} {params : Array F} {r : Frame}
    {events : List Event} {source target bound : Nat}
    {read : F → VLean.Expr} {readArray : F → List VLean.Expr}
    (holds : ∀ need ∈ arg.needs rule source target, need.Holds params r events)
    (kBound : (cell r.cur rule.k).val < 2 ^ 28)
    (descent : arg.recursive = true → (cell r.cur source).val < bound)
    (ih : ∀ {e s k out : F}, e.val < bound → UnitRequest events e s k out →
      Core.Inst (read e) (readArray s) k.val (read out))
    (loose : ∀ {id tag x y z lbr fvb lpb ax k : F},
      ((3, [id, tag, x, y, z, lbr, fvb, lpb, ax]), (1 : F)) ∈ events →
      (k - lbr).val < 2 ^ 28 → (read id).lbr ≤ k.val) :
    arg.Meaning read (readArray (cell r.cur rule.s)) (cell r.cur rule.k).val
      (cell r.cur source) (cell r.cur target) := by
  cases arg with
  | recurse input output binder =>
    have hx := holds (.zero (c source -ₑ c input)) (by simp [Arg.needs])
    have hy := holds (.zero (c target -ₑ c output)) (by simp [Arg.needs])
    simp only [Need.Holds, total] at hx hy
    have ex : cell r.cur source = cell r.cur input := by grind
    have ey : cell r.cur target = cell r.cur output := by grind
    cases binder with
    | false =>
      have sent := holds (.request 10 [c input, c rule.s, c rule.k, c output])
        (by simp [Arg.needs])
      simp only [Need.Holds, total, List.map_cons, List.map_nil] at sent
      rw [← ex, ← ey] at sent
      exact ih (descent rfl) sent
    | true =>
      have sent := holds (.request 10 [c input, c rule.s, num 1 +ₑ c rule.k, c output])
        (by simp [Arg.needs])
      simp only [Need.Holds, total, List.map_cons, List.map_nil] at sent
      rw [← ex, ← ey] at sent
      have child := ih (descent rfl) sent
      rw [valAddOne kBound] at child
      exact child
  | kept col start =>
    have hx := holds (.zero (c source -ₑ c col)) (by simp [Arg.needs])
    have hy := holds (.zero (c target -ₑ c col)) (by simp [Arg.needs])
    have sent := holds (record col start) (by simp [Arg.needs])
    have diff := holds (.split (c rule.k +ₑ c (start + 4) *ₑ num (-1)) (start + 8))
      (by simp [Arg.needs])
    simp only [record, Need.Holds, total, List.map_cons, List.map_nil] at hx hy sent diff
    have ex : cell r.cur source = cell r.cur col := by grind
    have ey : cell r.cur target = cell r.cur col := by grind
    have eq : cell r.cur rule.k + cell r.cur (start + 4) * -1 =
        cell r.cur rule.k - cell r.cur (start + 4) := by grind
    rw [eq] at diff
    refine ⟨ey.trans ex.symm, ?_⟩
    rw [ex]
    exact loose sent diff
  | fixed col =>
    have hx := holds (.zero (c source -ₑ c col)) (by simp [Arg.needs])
    have hy := holds (.zero (c target -ₑ c col)) (by simp [Arg.needs])
    simp only [Need.Holds, total] at hx hy
    change cell r.cur target = cell r.cur source
    grind
  | none => trivial

/-- The recursive premises of every listed row are on strict children. -/
theorem node_descends {rule : Rule} {n : Node} (listed : rule ∈ rules)
    (body : rule.body = .node n) :
    (n.x.recursive = true → n.tag ∈ [4, 5, 6, 7]) ∧
    (n.y.recursive = true → n.tag ∈ [4, 5, 6, 7]) ∧
    (n.z.recursive = true → n.tag ∈ [7, 8]) := by
  simp only [rules, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases body <;> decide

/-- inst-skip returns its own expression. -/
theorem skip_out {rule : Rule} {start array : Nat} (listed : rule ∈ rules)
    (body : rule.body = .skip start array) : rule.out = rule.e := by
  simp only [rules, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | rfl | cases body

/-- Each recursive row is one rule of `Core.Inst` on the constructors of
its two openings: app, lam, pi, the four shortcuts, proj and let. -/
theorem Node.inst {rule : Rule} {n : Node} (listed : rule ∈ rules) (body : rule.body = .node n)
    {d : Decoders} {read : F → VLean.Expr} {array : List VLean.Expr} {cutoff : Nat}
    {e out : F} {a b : Array F}
    (tagA : cell a 9 = ofNat n.tag) (tagB : cell b 9 = ofNat n.tag)
    (hx : n.x.Meaning read array cutoff (cell a 10) (cell b 10))
    (hy : n.y.Meaning read array cutoff (cell a 11) (cell b 11))
    (hz : n.z.Meaning read array cutoff (cell a 12) (cell b 12)) :
    Core.Inst (construct d read e a) array cutoff (construct d read out b) := by
  have kindA := congrArg Fin.val tagA
  have kindB := congrArg Fin.val tagB
  simp only [rules, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases body
  · change (cell a 9).val = 4 at kindA
    change (cell b 9).val = 4 at kindB
    simp only [construct, kindA, kindB]
    exact .inst_app _ _ _ _ _ _ hx hy
  · change (cell a 9).val = 5 at kindA
    change (cell b 9).val = 5 at kindB
    simp only [construct, kindA, kindB]
    exact .inst_lam _ _ _ _ _ _ hx hy
  · change (cell a 9).val = 6 at kindA
    change (cell b 9).val = 6 at kindB
    simp only [construct, kindA, kindB]
    exact .inst_pi _ _ _ _ _ _ hx hy
  · change (cell a 9).val = 4 at kindA
    change (cell b 9).val = 4 at kindB
    simp only [construct, kindA, kindB, hx.1]
    exact .inst_app_skip_fn _ _ _ _ _ hx.2 hy
  · change (cell a 9).val = 4 at kindA
    change (cell b 9).val = 4 at kindB
    simp only [construct, kindA, kindB, hy.1]
    exact .inst_app_skip_arg _ _ _ _ _ hx hy.2
  · change (cell a 9).val = 5 at kindA
    change (cell b 9).val = 5 at kindB
    simp only [construct, kindA, kindB, hx.1]
    exact .inst_lam_skip_domain _ _ _ _ _ hx.2 hy
  · change (cell a 9).val = 6 at kindA
    change (cell b 9).val = 6 at kindB
    simp only [construct, kindA, kindB, hx.1]
    exact .inst_pi_skip_domain _ _ _ _ _ hx.2 hy
  · change (cell a 9).val = 8 at kindA
    change (cell b 9).val = 8 at kindB
    change cell b 10 = cell a 10 at hx
    change cell b 11 = cell a 11 at hy
    simp only [construct, kindA, kindB, hx, hy]
    exact .inst_proj _ _ _ _ _ _ hz
  · change (cell a 9).val = 7 at kindA
    change (cell b 9).val = 7 at kindB
    simp only [construct, kindA, kindB]
    exact .inst_let _ _ _ _ _ _ _ _ hx hy hz

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}

/-- Every unit Inst request of a checked K batch is an instance of
`Core.Inst` on the decoded source, substitution array, cutoff and result. -/
theorem inst_of_request
    (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) (exprChecked : Expressions.checkInventory key = true)
    {d : Decoders} (agrees : d.Agrees traces events)
    {readArray : F → List VLean.Expr} (arrays : ArrayReads events readArray)
    (gets : GetReads events (readExpr d traces) readArray)
    {e s k out : F} (sent : UnitRequest events e s k out) :
    Core.Inst (readExpr d traces e) (readArray s) k.val (readExpr d traces out) := by
  induction rank : e.val using Nat.strong_induction_on generalizing e s k out with
  | ind bound ih =>
    obtain ⟨rule, a, trace, pv, j, rowOut, provider⟩ := provider_of_request batch checked sent
    let r := frameAt trace pv j
    have need {item : Need} (mem : item ∈ rule.needs) : item.Holds params r events :=
      provider.need checked batch.bounds mem
    have kBound : (cell r.cur rule.k).val < 2 ^ 28 :=
      need (item := .split (c rule.k) (rule.k + 1)) (by simp [Rule.needs])
    have loose {id tag x y z lbr fvb lpb ax k : F}
        (read : ((3, [id, tag, x, y, z, lbr, fvb, lpb, ax]), (1 : F)) ∈ events)
        (diff : (k - lbr).val < 2 ^ 28) : (readExpr d traces id).lbr ≤ k.val :=
      lbr_le batch exprChecked agrees read diff
    have eVal : (cell r.cur rule.e).val = bound := by
      rw [← provider.eEq]
      exact rank
    rw [provider.eEq, provider.sEq, provider.kEq, provider.outEq]
    change Core.Inst (readExpr d traces (cell r.cur rule.e)) (readArray (cell r.cur rule.s))
      (cell r.cur rule.k).val (readExpr d traces (cell r.cur rule.out))
    cases body : rule.body with
    | skip start array =>
      have src := need (item := record rule.e start) (by simp [Rule.needs, body])
      have arr := need (item := arrayRecord rule.s array) (by simp [Rule.needs, body])
      have closed := need (item := .zero (c (array + 4))) (by simp [Rule.needs, body])
      have diff := need (item := .split (c rule.k +ₑ c (start + 4) *ₑ num (-1)) (array + 6))
        (by simp [Rule.needs, body])
      simp only [record, arrayRecord, Need.Holds, total, List.map_cons, List.map_nil]
        at src arr closed diff
      have eq : cell r.cur rule.k + cell r.cur (start + 4) * -1 =
          cell r.cur rule.k - cell r.cur (start + 4) := by grind
      rw [eq] at diff
      rw [skip_out provider.listed body]
      exact .inst_skip _ _ _ ((arrays.lbr arr).trans (congrArg Fin.val closed)) (loose src diff)
    | var start index array limbs =>
      have src := need (item := record rule.e start) (by simp [Rule.needs, body])
      have bvar := need (item := .zero (c start)) (by simp [Rule.needs, body])
      have field := need (item := .zero (c (start + 1) -ₑ c index)) (by simp [Rule.needs, body])
      have arr := need (item := arrayRecord rule.s array) (by simp [Rule.needs, body])
      have closed := need (item := .zero (c (array + 4))) (by simp [Rule.needs, body])
      have le := need (item := .split (c index +ₑ c rule.k *ₑ num (-1)) limbs)
        (by simp [Rule.needs, body])
      have lt := need (item := .split
        (num (-1) +ₑ c (array + 3) +ₑ c index *ₑ num (-1) +ₑ c rule.k) (limbs + 2))
        (by simp [Rule.needs, body])
      have get := need (item := .request 8
        [c rule.s, c index +ₑ c rule.k *ₑ num (-1), c rule.out]) (by simp [Rule.needs, body])
      simp only [record, arrayRecord, Need.Holds, total, List.map_cons, List.map_nil]
        at src bvar field arr closed le lt get
      obtain ⟨storeRow, ctor, tag, x, _, _⟩ := batch.unit_constructor exprChecked agrees src
      have kind : (cell storeRow 9).val = 0 := congrArg Fin.val (tag.trans bvar)
      have indexEq : cell storeRow 10 = cell r.cur index := by rw [x]; grind
      have offset : cell r.cur index + cell r.cur rule.k * -1 =
          cell r.cur index - cell r.cur rule.k := by grind
      rw [offset] at le get
      have cutoff : (cell r.cur rule.k).val ≤ (cell r.cur index).val := le28 kBound le rfl
      have value : (cell r.cur index - cell r.cur rule.k).val =
          (cell r.cur index).val - (cell r.cur rule.k).val := Fin.sub_val_of_le cutoff
      have inside : (cell r.cur index - cell r.cur rule.k).val < (cell r.cur (array + 3)).val :=
        lt_of_split le lt (by grind)
      rw [ctor]
      simp only [construct, kind, indexEq]
      refine .inst_var _ _ _ _ ((arrays.lbr arr).trans (congrArg Fin.val closed)) cutoff ?_ ?_
      · rw [arrays.length arr, ← value]
        exact inside
      · rw [← value]
        exact gets get
    | node n =>
      have nodeNeed {item : Need} (mem : item ∈ n.needs rule) : item.Holds params r events :=
        need (by simp [Rule.needs, body, mem])
      have src := nodeNeed (item := record rule.e n.source) (by simp [Node.needs])
      have tgt := nodeNeed (item := record rule.out n.target) (by simp [Node.needs])
      have srcTag := nodeNeed (item := .zero (c n.source -ₑ num (ofNat n.tag)))
        (by simp [Node.needs])
      have tgtTag := nodeNeed (item := .zero (c n.target -ₑ num (ofNat n.tag)))
        (by simp [Node.needs])
      simp only [record, Need.Holds, total, List.map_cons, List.map_nil] at src tgt srcTag tgtTag
      have srcKind : cell r.cur n.source = ofNat n.tag := by grind
      have tgtKind : cell r.cur n.target = ofNat n.tag := by grind
      obtain ⟨rowA, ctorA, tagA, xA, yA, zA⟩ := batch.unit_constructor exprChecked agrees src
      obtain ⟨rowB, ctorB, tagB, xB, yB, zB⟩ := batch.unit_constructor exprChecked agrees tgt
      obtain ⟨binary, ternary⟩ := record_descent batch exprChecked src srcKind
      obtain ⟨dx, dy, dz⟩ := node_descends provider.listed body
      have step {e' s' k' out' : F} (smaller : e'.val < (cell r.cur rule.e).val)
          (child : UnitRequest events e' s' k' out') :
          Core.Inst (readExpr d traces e') (readArray s') k'.val (readExpr d traces out') :=
        ih e'.val (eVal ▸ smaller) child rfl
      rw [ctorA, ctorB]
      apply Node.inst provider.listed body (tagA.trans srcKind) (tagB.trans tgtKind)
      · rw [xA, xB]
        exact Arg.meaning (fun need mem => nodeNeed (by simp [Node.needs, mem])) kBound
          (fun recursive => (binary (dx recursive)).1) step loose
      · rw [yA, yB]
        exact Arg.meaning (fun need mem => nodeNeed (by simp [Node.needs, mem])) kBound
          (fun recursive => (binary (dy recursive)).2) step loose
      · rw [zA, zB]
        exact Arg.meaning (fun need mem => nodeNeed (by simp [Node.needs, mem])) kBound
          (fun recursive => ternary (dz recursive)) step loose

end VLean.K.Instantiation
