import Proof.Families.PrefixClosing
import Proof.Families.MutualBranch

/-
The public minors of a recursor that shares its prefix, read as syntax: the closed domain of a
recursive minor (fields and induction hypotheses) at its prefix position, and the positions
`minorsOf` returns for a motive in a block whose prefix lists parameters, motives, then each
member's minors in order.

* `closeDoms_closedMinor`: the stored domain at position `q` of any ordered list of locals is the
  minor's type closed over earlier locals, a `∀` over exactly the binders of the closing, ending at
  the bound variable of the motive at position `p`;
* `RecursiveMinor.closedDomain`: the same for a `RecursiveMinor`, closing `fields ++ hyps`;
* `minorsOf_segment`, `minorsOf_blocks`: the shape of `minorsOf`;
* `MutualFamily.minorsOf_eq`: `minorsOf` of the common prefix at member `i`'s motive is the
  contiguous run of member `i`'s minor positions.
-/

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model

/-! ### The closed domain of a minor -/

theorem bindLocalsAt_sort (s : Nat) (ds : List Nat) (u : ConLeche.Level) :
    bindLocalsAt s ds (.sort u) = .sort u := by
  induction ds with
  | nil => rfl
  | cons d ds ih => simp [bindLocalsAt, ih, ConLeche.Expr.abstract1]

/-- Binders that are ordered and all above a bound stay ordered after the binders below it. -/
theorem orderedAppend {xs ys : List Expr} {d : Nat} (a : OrderedBinders xs) (b : LocalsAfter ys d)
    (below : ∀ x ∈ xs, x.fvb ≤ d) : OrderedBinders (xs ++ ys) := by
  have c := orderedOfLocals b
  refine ⟨fun x h => (List.mem_append.mp h).elim (a.locals x) (c.locals x), ?_⟩
  rw [List.map_append, List.pairwise_append]
  refine ⟨a.increasing, c.increasing, ?_⟩
  intro i hi j hj
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hi
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hj
  have f : x.fvb = localDepth x + 1 := congrArg VLean.Expr.fvb (a.locals x hx)
  have := below x hx
  have := localsAfterDepth b hy
  omega

/-- **A minor's closed domain, from its closing**: the stored domain at position `q` of an ordered
list `Q` of locals, whose local `q` has the type `closePiAt xs concl`, is `concl` closed over `xs`
and then over the earlier locals.  It is a `∀` over exactly `xs`, ending in the bound variable of
the motive at position `p < q`, provided `concl` is headed by the motive and `xs` does not bind
it. -/
theorem closeDoms_closedMinor (ns : Names) {Q : List Expr} (ordQ : OrderedBinders Q)
    {xs : List Expr} (ordX : OrderedBinders xs) {p q : Nat} {motive minor : Expr}
    (atP : Q[p]? = some motive) (atQ : Q[q]? = some minor) (pq : p < q)
    {concl A : ConLeche.Expr} (flat : concl.piTele = (0, concl))
    (head : concl.getAppFn = .fvar (localDepth motive) A)
    (free : localDepth motive ∉ xs.map localDepth)
    (closed : term ns id (localDomain minor) = closePiAt ns id xs concl) :
    let D := bindLocals ((Q.map localDepth).take q) (closePiAt ns id xs concl)
    (closeDoms ns Q)[q]? = some D ∧ D.piTele.1 = xs.length ∧
      D.piTele.2.getAppFn = .bvar (xs.length + (q - 1 - p)) := by
  intro D
  have distinct := ordQ.increasing.imp (fun lt => Nat.ne_of_lt lt)
  refine ⟨?_, ?_⟩
  · unfold closeDoms
    rw [List.getElem?_mapIdx, atQ]
    simp only [Option.map_some, closed]
    rfl
  have atM : (Q.map localDepth)[p]? = some (localDepth motive) := by
    simp [List.getElem?_map, atP]
  have inner : (closePiAt ns id xs concl).piTele =
      (xs.length, bindLocalsAt 0 (xs.map localDepth) concl) := by
    rw [piTele_closePiAt ns xs ordX.locals, flat]
    simp
  have outer : D.piTele = (xs.length, bindLocalsAt xs.length ((Q.map localDepth).take q)
      (bindLocalsAt 0 (xs.map localDepth) concl)) := by
    change (bindLocals _ _).piTele = _
    rw [← bindLocalsAt_zero, piTele_bindLocalsAt, inner]
    simp
  rw [outer]
  refine ⟨rfl, ?_⟩
  dsimp only
  rw [getAppFn_bindLocalsAt, getAppFn_bindLocalsAt, head,
    bindLocalsAt_fvar_free _ _ _ _ free,
    bindLocalsAt_fvar_at _ (distinct.sublist (List.take_sublist _ _)) (i := p)]
  · have hq := (List.getElem?_eq_some_iff.mp atQ).1
    simp only [List.length_take, List.length_map]
    rw [Nat.min_eq_left (Nat.le_of_lt hq)]
    congr 1
    omega
  · rw [List.getElem?_take_of_lt pq]; exact atM

theorem getAppFn_term_motiveApp (ns : Names) (f : Expr) (xs : List Expr) :
    (term ns id (apps f xs)).getAppFn = (term ns id f).getAppFn := by
  unfold apps
  rw [RecursorProof.translateApps, ConLeche.Expr.getAppFn_mkAppN]

/-- The binders of a recursive minor's closing, fields then hypotheses, are ordered, and none is
the motive when the motive lies in the prefix that the fields and hypotheses sit above. -/
theorem RecursiveMinor.closingOrder {fields prefixVars resultIndices hyps calls : List Expr}
    {motive minor ctorApp : Expr} {depth : Nat} {ty rhs : Expr}
    (mn : RecursiveMinor fields prefixVars resultIndices hyps calls motive minor ctorApp depth ty rhs)
    (fieldOrder : LocalsAfter fields (arrayFvb prefixVars)) {dm : Nat} {A : Expr}
    (isMotive : motive = .fvar dm A) (motiveIn : motive ∈ prefixVars) :
    OrderedBinders (fields ++ hyps) ∧ dm ∉ (fields ++ hyps).map localDepth := by
  have bound := memberFvbBound motiveIn
  rw [isMotive] at bound
  simp only [VLean.Expr.fvb] at bound
  have below : ∀ x ∈ fields, x.fvb ≤ max (arrayFvb fields) (arrayFvb prefixVars) :=
    fun x hx => Nat.le_trans (memberFvbBound hx) (Nat.le_max_left _ _)
  refine ⟨orderedAppend (orderedOfLocals fieldOrder) mn.orderedHyps below, ?_⟩
  intro h
  obtain ⟨x, hx, eq⟩ := List.mem_map.mp h
  rcases List.mem_append.mp hx with hx | hx
  · have := localsAfterDepth fieldOrder hx
    omega
  · have := localsAfterDepth mn.orderedHyps hx
    have := Nat.le_max_right (arrayFvb fields) (arrayFvb prefixVars)
    omega

/-- **A recursive minor's closed domain at its prefix position** (the common form of
`IndexedFrame.minorDomain`): in any ordered list `Q` of locals where the motive sits at `p` and the
minor at `q > p`, the stored domain at `q` is the motive application at the constructor, closed over
the fields and the induction hypotheses and then over the earlier locals.  It is a `∀` over exactly
`fields ++ hyps` ending in the motive's bound variable. -/
theorem RecursiveMinor.closedDomain (ns : Names) {fields prefixVars resultIndices hyps calls : List Expr}
    {motive minor ctorApp : Expr} {depth : Nat} {ty rhs : Expr}
    (mn : RecursiveMinor fields prefixVars resultIndices hyps calls motive minor ctorApp depth ty rhs)
    (fieldOrder : LocalsAfter fields (arrayFvb prefixVars)) {dm : Nat} {A : Expr}
    (isMotive : motive = .fvar dm A) (motiveIn : motive ∈ prefixVars)
    {Q : List Expr} (ordQ : OrderedBinders Q) {p q : Nat}
    (atP : Q[p]? = some motive) (atQ : Q[q]? = some minor) (pq : p < q) :
    let D := bindLocals ((Q.map localDepth).take q)
      (closePiAt ns id (fields ++ hyps) (term ns id (.app (apps motive resultIndices) ctorApp)))
    (closeDoms ns Q)[q]? = some D ∧ D.piTele.1 = fields.length + hyps.length ∧
      D.piTele.2.getAppFn = .bvar (fields.length + hyps.length + (q - 1 - p)) := by
  obtain ⟨ordX, free⟩ := mn.closingOrder fieldOrder isMotive motiveIn
  have closed : term ns id (localDomain minor) =
      closePiAt ns id (fields ++ hyps) (term ns id (.app (apps motive resultIndices) ctorApp)) := by
    rw [mn.localExpr]
    exact closePiEq (fun _ _ _ _ _ => id) mn.typeShape ns id Function.injective_id
  have head : (term ns id (.app (apps motive resultIndices) ctorApp)).getAppFn =
      .fvar (localDepth motive) (term ns id A) := by
    change (term ns id (apps motive resultIndices)).getAppFn = _
    rw [getAppFn_term_motiveApp, isMotive]
    rfl
  have := closeDoms_closedMinor ns ordQ ordX atP atQ pq (A := term ns id A) rfl head
    (by rw [isMotive]; exact free) closed
  simpa [List.length_append] using this

/-! ### The positions `minorsOf` returns -/

/-- The test `minorsOf` applies at prefix position `q`, for the motive at position `mot`. -/
def minorTest (pre : List ConLeche.Expr) (mot q : Nat) : Bool :=
  match ((pre.getD q default).piTele.2).getAppFn with
  | .bvar m => decide (mot < q) && m == (pre.getD q default).piTele.1 + (q - 1 - mot)
  | _ => false

/-- The test, as a statement: after the motive, and concluding in the motive's bound variable
behind the binders of the domain. -/
def MinorAt (pre : List ConLeche.Expr) (mot q : Nat) : Prop :=
  mot < q ∧ (pre.getD q default).piTele.2.getAppFn =
    .bvar ((pre.getD q default).piTele.1 + (q - 1 - mot))

theorem minorTest_iff (pre : List ConLeche.Expr) (mot q : Nat) :
    minorTest pre mot q = true ↔ MinorAt pre mot q := by
  unfold minorTest MinorAt
  generalize (pre.getD q default).piTele.1 = c
  generalize (pre.getD q default).piTele.2.getAppFn = h
  cases h <;> first | simp | (simp [Bool.and_eq_true]; omega) | skip

theorem minorsOf_eq_filter (pre : List ConLeche.Expr) (mot : Nat) :
    ConLeche.minorsOf pre mot = (List.range pre.length).filter (minorTest pre mot) := rfl

/-- **`minorsOf`, membership**: the positions of the prefix passing the test. -/
theorem mem_minorsOf {pre : List ConLeche.Expr} {mot q : Nat} :
    q ∈ ConLeche.minorsOf pre mot ↔ q < pre.length ∧ MinorAt pre mot q := by
  rw [minorsOf_eq_filter, List.mem_filter, List.mem_range, minorTest_iff]

theorem filter_range_segment (n base count : Nat) (fit : base + count ≤ n) :
    (List.range n).filter (fun q => decide (base ≤ q ∧ q < base + count)) =
      (List.range count).map (base + ·) := by
  obtain ⟨r, rfl⟩ : ∃ r, n = base + count + r := ⟨n - (base + count), by omega⟩
  rw [List.range_add, List.filter_append, List.range_add, List.filter_append]
  have a : List.filter (fun q => decide (base ≤ q ∧ q < base + count)) (List.range base) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro q hq
    have := List.mem_range.mp hq
    simp; omega
  have b : List.filter (fun q => decide (base ≤ q ∧ q < base + count))
      (List.map (base + ·) (List.range count)) = List.map (base + ·) (List.range count) := by
    apply List.filter_eq_self.mpr
    intro q hq
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
    have := List.mem_range.mp hj
    simp <;> omega
  have c : List.filter (fun q => decide (base ≤ q ∧ q < base + count))
      (List.map (base + count + ·) (List.range r)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro q hq
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
    simp <;> omega
  rw [a, b, c]
  simp

/-- **`minorsOf`, a segment**: if among the prefix positions the test passes exactly on
`[base, base + count)`, `minorsOf` returns that run. -/
theorem minorsOf_segment (pre : List ConLeche.Expr) (mot base count : Nat)
    (fit : base + count ≤ pre.length)
    (exactly : ∀ q, q < pre.length → (MinorAt pre mot q ↔ base ≤ q ∧ q < base + count)) :
    ConLeche.minorsOf pre mot = (List.range count).map (base + ·) := by
  rw [minorsOf_eq_filter, ← filter_range_segment pre.length base count fit]
  apply List.filter_congr
  intro q hq
  have := exactly q (List.mem_range.mp hq)
  rw [Bool.eq_iff_iff, minorTest_iff, this]
  simp

/-- Every position among `cs.sum` belongs to the run of some block. -/
theorem exists_block (cs : List Nat) :
    ∀ t, t < cs.sum → ∃ k, ∃ hk : k < cs.length, ∃ j, j < cs[k] ∧ t = (cs.take k).sum + j := by
  induction cs with
  | nil => intro t h; simp at h
  | cons c cs ih =>
    intro t h
    simp only [List.sum_cons] at h
    by_cases lt : t < c
    · exact ⟨0, by simp, t, by simpa using lt, by simp⟩
    · obtain ⟨k, hk, j, hj, eq⟩ := ih (t - c) (by omega)
      refine ⟨k + 1, by simpa using hk, j, by simpa using hj, ?_⟩
      simp only [List.take_succ_cons, List.sum_cons]
      omega

/-- **`minorsOf` on a block prefix**: the prefix lists `np` parameters, then one motive for each
block, then the minors of block `0`, of block `1`, ..., where block `k` has `cs[k]` of them.  If
the domains at the motives conclude in a sort, and the domain of each block's minor `j` concludes in
the bound variable of its own motive behind the domain's binders, `minorsOf` at the motive of block
`i` returns exactly block `i`'s run of positions. -/
theorem minorsOf_blocks (pre : List ConLeche.Expr) (np : Nat) (cs : List Nat) (i : Nat)
    (hi : i < cs.length) (len : pre.length = np + cs.length + cs.sum)
    (motives : ∀ k, k < cs.length → ∃ u, (pre.getD (np + k) default).piTele.2.getAppFn = .sort u)
    (minors : ∀ k (hk : k < cs.length) j, j < cs[k] →
      (pre.getD (np + cs.length + (cs.take k).sum + j) default).piTele.2.getAppFn =
        .bvar ((pre.getD (np + cs.length + (cs.take k).sum + j) default).piTele.1 +
          (np + cs.length + (cs.take k).sum + j - 1 - (np + k)))) :
    ConLeche.minorsOf pre (np + i) =
      (List.range cs[i]).map (np + cs.length + (cs.take i).sum + ·) := by
  have within : (cs.take i).sum + cs[i] ≤ cs.sum := by
    have := congrArg List.sum (List.take_append_drop i cs)
    rw [List.sum_append] at this
    have h2 : cs[i] ≤ (cs.drop i).sum := by
      rw [List.drop_eq_getElem_cons hi, List.sum_cons]; omega
    omega
  apply minorsOf_segment pre (np + i) _ _ (by omega)
  intro q hq
  constructor
  · rintro ⟨gt, head⟩
    by_cases small : q < np + cs.length
    · obtain ⟨u, hu⟩ := motives (q - np) (by omega)
      rw [show np + (q - np) = q by omega] at hu
      rw [hu] at head
      cases head
    · obtain ⟨k, hk, j, hj, eq⟩ := exists_block cs (q - (np + cs.length)) (by omega)
      have hq : q = np + cs.length + (cs.take k).sum + j := by omega
      have mk := minors k hk j hj
      rw [← hq] at mk
      rw [mk] at head
      have idx := ConLeche.Expr.bvar.inj head
      have ki : k = i := by
        have : q - 1 - (np + k) = q - 1 - (np + i) := by omega
        have lk : (cs.take k).sum + j < cs.sum := by omega
        omega
      subst ki
      omega
  · rintro ⟨lo, hi'⟩
    refine ⟨by omega, ?_⟩
    have mk := minors i hi (q - (np + cs.length + (cs.take i).sum)) (by omega)
    rw [show np + cs.length + (cs.take i).sum + (q - (np + cs.length + (cs.take i).sum)) = q by omega] at mk
    exact mk

/-! ### The common prefix of a mutual block -/

theorem orderedSublist {xs ys : List Expr} (sub : xs.Sublist ys) (o : OrderedBinders ys) :
    OrderedBinders xs :=
  ⟨fun x hx => o.locals x (sub.subset hx), List.Pairwise.sublist (sub.map _) o.increasing⟩

theorem getElem?_of_prefix {α : Type _} {l t : List α} (pre : l <+: t) {q : Nat} {a : α}
    (h : l[q]? = some a) : t[q]? = some a := by
  obtain ⟨s, rfl⟩ := pre
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]
  exact h

theorem getD_of_getElem? {l : List ConLeche.Expr} {q : Nat} {D : ConLeche.Expr}
    (h : l[q]? = some D) : l.getD q default = D := by
  rw [List.getD_eq_getElem?_getD, h]; rfl

/-- **A motive's closed domain concludes in a sort**: the stored domain at the position of a local
whose type is `closePiAt xs body`, for a `body` that concludes in a sort, concludes in that sort,
so it is never the bound variable of a motive. -/
theorem closeDoms_closedSort (ns : Names) {Q : List Expr}
    {xs : List Expr} (ordX : OrderedBinders xs) {q : Nat} {x : Expr} (atQ : Q[q]? = some x)
    {body : ConLeche.Expr} {u : ConLeche.Level} (sort : body.piTele.2 = .sort u)
    (closed : term ns id (localDomain x) = closePiAt ns id xs body) :
    ∃ D, (closeDoms ns Q)[q]? = some D ∧ D.piTele.2.getAppFn = .sort u := by
  refine ⟨bindLocals ((Q.map localDepth).take q) (closePiAt ns id xs body), ?_, ?_⟩
  · unfold closeDoms
    rw [List.getElem?_mapIdx, atQ]
    simp only [Option.map_some, closed]
  · rw [← bindLocalsAt_zero, piTele_bindLocalsAt, piTele_closePiAt ns xs ordX.locals, sort]
    simp only [bindLocalsAt_sort]
    rfl

/-- The motive of member `i` sits at position `numParams + i` of the common prefix. -/
theorem MutualFamily.prefixMotiveAt {roles ann Γ b L} (family : MutualFamily roles ann Γ b L)
    (i : Fin b.members.length) :
    L.prefixVars[b.numParams + i.val]? = some (family.memberLayout i).motive := by
  rw [L.prefixVars_eq, ← family.paramsCount, List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left, List.getElem?_append_left (by rw [family.motivesCount]; exact i.isLt)]
  exact family.motiveAt i

/-- **The closed domain of a mutual minor**: in any ordered list `Q` of locals extending the common
prefix, the stored domain at the minor's position (`family.minorAt`) is a `∀` over the constructor's
fields and induction hypotheses, ending in the bound variable of the member's own motive. -/
theorem MutualFamily.minorDomain {roles ann Γ b L} (family : MutualFamily roles ann Γ b L)
    (ns : Names) {Q : List Expr} (ordQ : OrderedBinders Q) (pre : L.prefixVars <+: Q)
    (i : Fin b.members.length) (j : Fin b.members[i].ctors.length) :
    ∃ D, (closeDoms ns Q)[b.numParams + b.members.length +
        ((b.members.take i).map (fun m => m.ctors.length)).sum + j]? = some D ∧
      D.piTele.1 = b.members[i].ctors[j].numFields + (family.constructorLayout i j).hyps.length ∧
      D.piTele.2.getAppFn = .bvar (D.piTele.1 + (b.numParams + b.members.length +
        ((b.members.take i).map (fun m => m.ctors.length)).sum + j - 1 - (b.numParams + i))) := by
  have cert := family.constructorAt i j
  have atMinor := getElem?_of_prefix pre (family.minorAt i j)
  have atMotive := getElem?_of_prefix pre (family.prefixMotiveAt i)
  have lt : b.numParams + i.val < b.numParams + b.members.length +
      ((b.members.take i).map (fun m => m.ctors.length)).sum + j := by
    have := i.isLt
    omega
  obtain ⟨h1, h2, h3⟩ := cert.minor.closedDomain ns cert.opening.fieldOrder rfl
    (List.mem_of_getElem? (family.prefixMotiveAt i)) ordQ atMotive atMinor lt
  have count : (family.constructorLayout i j).fields.length = b.members[i].ctors[j].numFields :=
    cert.opening.fieldCount
  refine ⟨_, h1, by rw [h2, count], ?_⟩
  rw [h3, h2]

/-- **The motives' closed domains conclude in a sort**. -/
theorem MutualFamily.motiveDomain {roles ann Γ b L} (family : MutualFamily roles ann Γ b L)
    (ns : Names) {Q : List Expr} (pre : L.prefixVars <+: Q)
    (i : Fin b.members.length) :
    ∃ D, (closeDoms ns Q)[b.numParams + i.val]? = some D ∧ ∃ u, D.piTele.2.getAppFn = .sort u := by
  have shape := (family.memberAt i).recursor
  have atMotive := getElem?_of_prefix pre (family.prefixMotiveAt i)
  have ordI : OrderedBinders (family.memberLayout i).indices :=
    orderedSublist ((List.sublist_append_right _ _).trans (List.sublist_append_left _ _))
      (orderedOfLocals shape.localOrder)
  have closed : term ns id (localDomain (family.memberLayout i).motive) =
      closePiAt ns id (family.memberLayout i).indices (term ns id
        (.pi (apps (recursiveFamily b b.members[i]) (L.params ++ (family.memberLayout i).indices))
          (.sort (if b.large then .param 0 else .zero)))) :=
    closePiEq (fun _ _ _ _ _ => id) shape.motiveShape ns id Function.injective_id
  obtain ⟨D, hD, hs⟩ := closeDoms_closedSort ns ordI atMotive (u := _) rfl closed
  exact ⟨D, hD, _, hs⟩

/-- **`minorsOf` on the common prefix**: for the motive of member `i`, `minorsOf` of the first
`recPrefix` closed domains (of any ordered list of locals extending the common prefix) returns
exactly the positions of member `i`'s minors, in constructor order: after the parameters, all the
motives, and the minors of the earlier members. -/
theorem MutualFamily.minorsOf_eq {roles ann Γ b L} (family : MutualFamily roles ann Γ b L)
    (ns : Names) {Q : List Expr} (ordQ : OrderedBinders Q) (pre : L.prefixVars <+: Q)
    (i : Fin b.members.length) :
    ConLeche.minorsOf ((closeDoms ns Q).take b.recPrefix) (b.numParams + i.val) =
      (List.range b.members[i].ctors.length).map (fun j =>
        b.numParams + b.members.length + ((b.members.take i).map (fun m => m.ctors.length)).sum + j) := by
  let cs := b.members.map (fun m => m.ctors.length)
  have csLen : cs.length = b.members.length := by simp [cs]
  have csTake : ∀ k, (cs.take k).sum = ((b.members.take k).map (fun m => m.ctors.length)).sum := by
    intro k; simp [cs, List.map_take]
  have recPre : b.recPrefix = b.numParams + cs.length + cs.sum := by
    simp only [Block.recPrefix, Block.constructorCount, csLen, cs]
  have preLen : ((closeDoms ns Q).take b.recPrefix).length = b.recPrefix := by
    have := pre.length_le
    rw [family.prefixLength] at this
    simp [closeDoms]
    omega
  have hi : i.val < cs.length := by rw [csLen]; exact i.isLt
  have getTake : ∀ q D, (closeDoms ns Q)[q]? = some D → q < b.recPrefix →
      ((closeDoms ns Q).take b.recPrefix).getD q default = D := fun q D h lt =>
    getD_of_getElem? (by rw [List.getElem?_take_of_lt lt]; exact h)
  have main := minorsOf_blocks ((closeDoms ns Q).take b.recPrefix) b.numParams cs i hi
    (by rw [preLen, recPre])
    (by
      intro k hk
      rw [csLen] at hk
      obtain ⟨D, hD, u, hu⟩ := family.motiveDomain ns pre ⟨k, hk⟩
      refine ⟨u, ?_⟩
      rw [getTake _ D hD (by rw [recPre]; simp only [csLen]; omega)]
      exact hu)
    (by
      intro k hk j hj
      rw [csLen] at hk
      have hj' : j < b.members[k].ctors.length := by simpa [cs] using hj
      obtain ⟨D, hD, _, hh⟩ := family.minorDomain ns ordQ pre ⟨k, hk⟩ ⟨j, hj'⟩
      rw [csLen, csTake]
      rw [getTake _ D hD]
      · exact hh
      · rw [recPre]
        have : (cs.take k).sum + j < cs.sum := by
          have := congrArg List.sum (List.take_append_drop k cs)
          rw [List.sum_append] at this
          have h2 : cs[k] ≤ (cs.drop k).sum := by
            rw [List.drop_eq_getElem_cons (by rw [csLen]; exact hk), List.sum_cons]; omega
          have : cs[k] = b.members[k].ctors.length := by simp [cs]
          omega
        rw [← csTake] at *
        simp only [csLen] at *
        omega)
  rw [main, csLen, csTake]
  simp [cs]

end VLean.Core.Families
