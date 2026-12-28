import Proof.K.Nested.Walk.Lookups

/-! The store records and the positivity context which the walk rules share. -/

set_option autoImplicit false
namespace VLean.K.Nested.Walk
open Swirl Expressions CoreSoundness
open Core.Families.Nested.PublicCheck
open Judgment.Application (Store)
open Judgment.Normal (Active)
open LevelNorm (Member Split on eq need natural)
open Infer (Bundle Unit readE readA)
open Select (name readL)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {B : Bundle} {m : Member} {r : Frame} {block first : F} {ctx : ConLeche.NestCtx}
  {table : ConLeche.Name → ConLeche.ConstantVal × Nat} {P : ConLeche.NestCtorNf → Prop}

local notation "v" => cell r.cur

/-! ## Arrays -/

theorem nil_at (B : Bundle)
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (live : Active params events m r) (start : Nat)
    (mem : Apps.arrayRecord m.selector start ∈ m.reads := by decide)
    (tag : on m.selector (c (start+1)) ∈ m.zeros := by decide) :
    readA B d traces (v start) = [] ∧ readNames B d traces (v start) = [] := by
  have empty := Judgment.Stuck.array_nil live store mem (live.poly tag)
  exact ⟨by simp only [readA, Shift.readTerms, empty, List.map_nil],
    by simp only [readNames, Replace.readNames, empty, List.map_nil]⟩

/-- `out = [head] ++ tail`, built through a singleton array. -/
theorem cons_at (B : Bundle)
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checks : HelperChecks key) (live : Active params events m r) (nil single head tail out : Nat)
    (nilRead : Apps.arrayRecord m.selector nil ∈ m.reads := by decide)
    (nilTag : on m.selector (c (nil+1)) ∈ m.zeros := by decide)
    (singleRead : Apps.arrayRecord m.selector single ∈ m.reads := by decide)
    (singleTag : eq m.selector (single+1) (k 1) ∈ m.zeros := by decide)
    (prior : eq m.selector (single+2) (c nil) ∈ m.zeros := by decide)
    (entry : eq m.selector (single+3) (c head) ∈ m.zeros := by decide)
    (join : need m.selector 60 [c single, c tail, c out] ∈ m.reads := by decide) :
    readA B d traces (v out) = readE B d traces (v head) :: readA B d traces (v tail) ∧
      readNames B d traces (v out) =
        Replace.entryName B.names (readExpr (Arrays.withLevels d traces) traces (v head)) ::
          readNames B d traces (v tail) := by
  have read := Tele.cons_at store (Judgment.Stuck.readsConcat store checks.apart.infer.concat) live
    nilRead nilTag singleRead singleTag prior entry join
  exact ⟨by simp only [readA, Shift.readTerms, read, List.map_cons],
    by simp only [readNames, Replace.readNames, read, List.map_cons]⟩

theorem length_at (B : Bundle)
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (live : Active params events m r) (start : Nat)
    (mem : Apps.arrayRecord m.selector start ∈ m.reads := by decide) :
    (readA B d traces (v start)).length = (v (start+4)).val ∧
      (readNames B d traces (v start)).length = (v (start+4)).val ∧ (v (start+4)).val < 2 ^ 28 := by
  have h := Replace.array_length store live mem
  exact ⟨by simpa only [readA, Shift.readTerms, List.length_map] using h.1,
    by simpa only [readNames, Replace.readNames, List.length_map] using h.1, h.2⟩

theorem levels_length (B : Bundle)
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (live : Active params events m r) (start : Nat)
    (mem : LevelNorm.array m.selector start ∈ m.reads := by decide) :
    (Arrays.readLevels traces (v start)).length = (v (start+4)).val ∧
      (readL B traces (v start)).length = (v (start+4)).val ∧ (v (start+4)).val < 2 ^ 28 := by
  have view := Infer.levelView store live mem
  have length : (Arrays.readLevels traces (v start)).length = (v (start+4)).val := by
    simpa [Arrays.readLevels] using view.length
  exact ⟨length, by simpa only [readL, List.length_map] using length, view.bound⟩

/-- The end of an array: its length is the index. -/
theorem drop_end {α : Type _} {xs : List α} {i len : F} (length : xs.length = len.val) (last : i = len) :
    xs.drop i.val = [] :=
  List.drop_eq_nil_of_le (by rw [length, last])

theorem drop_step {α : Type _} {xs : List α} {i : F} {x : α} (hit : xs[i.val]? = some x)
    (small : i.val < 2 ^ 28) : xs.drop i.val = x :: xs.drop (1 + i : F).val := by
  obtain ⟨inside, rfl⟩ := List.getElem?_eq_some_iff.mp hit
  rw [(Select.next_index small).1]
  exact List.drop_eq_getElem_cons inside

/-! ## Expression records -/

/-- A constant whose slot is named by a column. -/
theorem const_at (B : Bundle)
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (live : Active params events m r) (start slot : Nat)
    (mem : Apps.exprRecord m.selector start ∈ m.reads := by decide)
    (tag : eq m.selector (start+1) (k 3) ∈ m.zeros := by decide)
    (target : eq m.selector (start+2) (c slot) ∈ m.zeros := by decide) :
    readE B d traces (v start) = .const (name d (v slot)) (readL B traces (v (start+3))) ∧
      Replace.entryName B.names (readExpr (Arrays.withLevels d traces) traces (v start)) =
        name d (v slot) := by
  have read := (Select.expr_const store live mem).2 (live.column tag)
  rw [live.column target] at read
  constructor
  · simp only [readE, Shift.readTerm, read, term]
    rfl
  · rw [read]
    rfl

theorem fvar_at (B : Bundle)
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (live : Active params events m r) (start : Nat) (index : Swirl.Expr) (type : Nat)
    (record : Apps.exprRecord m.selector start ∈ m.reads := by decide)
    (kind : eq m.selector (start+1) (k 1) ∈ m.zeros := by decide)
    (idx : eq m.selector (start+2) index ∈ m.zeros := by decide)
    (ty : eq m.selector (start+3) (c type) ∈ m.zeros := by decide) :
    readE B d traces (v start) = .fvar (total params r index).val (readE B d traces (v type)) :=
  Tele.fvar_at B.names store live record kind idx ty

theorem pi_at (B : Bundle)
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (live : Active params events m r) (start dom body : Nat)
    (record : Apps.exprRecord m.selector start ∈ m.reads := by decide)
    (tag : eq m.selector (start+1) (k 6) ∈ m.zeros := by decide)
    (lhs : eq m.selector (start+2) (c dom) ∈ m.zeros := by decide)
    (rhs : eq m.selector (start+3) (c body) ∈ m.zeros := by decide) :
    readE B d traces (v start) = .forallE (readE B d traces (v dom)) (readE B d traces (v body)) :=
  Infer.forall_at B.names store live record tag lhs rhs

theorem sort_at (B : Bundle)
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (live : Active params events m r) (start : Nat)
    (record : Apps.exprRecord m.selector start ∈ m.reads := by decide)
    (tag : eq m.selector (start+1) (k 2) ∈ m.zeros := by decide) :
    readE B d traces (v start) = .sort (level B.names (Levels.read traces (v (start+2)))) :=
  Infer.sort_at B.names store live record tag

theorem bvar_at (B : Bundle)
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (live : Active params events m r) (start : Nat) (index : Swirl.Expr)
    (record : Apps.exprRecord m.selector start ∈ m.reads := by decide)
    (tag : on m.selector (c (start+1)) ∈ m.zeros := by decide)
    (idx : eq m.selector (start+2) index ∈ m.zeros := by decide) :
    readE B d traces (v start) = .bvar (total params r index).val := by
  obtain ⟨row, decoded, ht, hx, _, _⟩ := Apps.expr_at store live record
  have zero : cell r.cur (start+1) = 0 := live.poly tag
  simp only [readE, Shift.readTerm, decoded, construct, ht, hx, zero, live.column idx]
  rfl

theorem bvar_zero_at (B : Bundle)
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (live : Active params events m r) (start : Nat)
    (record : Apps.exprRecord m.selector start ∈ m.reads := by decide)
    (tag : on m.selector (c (start+1)) ∈ m.zeros := by decide)
    (idx : on m.selector (c (start+2)) ∈ m.zeros := by decide) :
    readE B d traces (v start) = .bvar 0 := by
  obtain ⟨row, decoded, ht, hx, _, _⟩ := Apps.expr_at store live record
  have zero : cell r.cur (start+1) = 0 := live.poly tag
  have index : cell r.cur (start+2) = 0 := live.poly idx
  simp only [readE, Shift.readTerm, decoded, construct, ht, hx, zero, index]
  rfl

/-- The identity `let` over a value. -/
theorem let_at (B : Bundle)
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (live : Active params events m r) (start type value body : Nat)
    (record : Apps.exprRecord m.selector start ∈ m.reads := by decide)
    (tag : eq m.selector (start+1) (k 7) ∈ m.zeros := by decide)
    (ty : eq m.selector (start+2) (c type) ∈ m.zeros := by decide)
    (val : eq m.selector (start+3) (c value) ∈ m.zeros := by decide)
    (bd : eq m.selector (start+4) (c body) ∈ m.zeros := by decide) :
    readE B d traces (v start) = .letE (readE B d traces (v type)) (readE B d traces (v value))
      (readE B d traces (v body)) := by
  obtain ⟨row, decoded, ht, hx, hy, hz⟩ := Apps.expr_at store live record
  simp only [readE, Shift.readTerm, decoded, construct, ht, hx, hy, hz, live.column tag,
    live.column ty, live.column val, live.column bd]
  rfl

/-! ## The positivity context -/

theorem bit_false {b : Bool} (h : 0 = Occur.bit b) : b = false := by
  cases b with
  | false => rfl
  | true => exact absurd h (by decide)

theorem bit_true {b : Bool} (h : 1 = Occur.bit b) : b = true := by
  cases b with
  | true => rfl
  | false => exact absurd h (by decide)

/-- The three context values a rule reads from the header. -/
structure Scope (B : Bundle) (d : Decoders) (traces : List (Option Trace)) (ctx : ConLeche.NestCtx)
    (np names : F) : Prop where
  np : np.val = ctx.nP
  names : readNames B d traces names = ctx.names
  named : .anonymous ∉ ctx.names

/-- `ctx.hiAt 0`. -/
theorem Scope.zero {np nm : Nat} (scope : Scope B d traces ctx (v np) (v nm))
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (live : Active params events m r)
    (small : natural m.selector np ∈ m.splits := by decide)
    (record : Apps.arrayRecord m.selector nm ∈ m.reads := by decide) :
    (v np + v (nm+4)).val = ctx.hiAt 0 ∧ ctx.hiAt 0 < 2 ^ 29 := by
  obtain ⟨_, length, bound⟩ := length_at B store live nm record
  have low := live.natBound small
  rw [scope.names] at length
  rw [Select.val_add_small low bound]
  have np' := scope.np
  simp only [ConLeche.NestCtx.hiAt]
  omega

theorem holesOf_length : ∀ {ks hs bs : List ConLeche.Expr}, hs.length = ks.length →
    bs.length = ks.length → (holesOf ks hs bs).length = ks.length
  | [], _, _, _, _ => by simp [holesOf]
  | _ :: ks, h :: hs, b :: bs, lh, lb => by
    simp only [holesOf, List.length_cons, Nat.add_right_cancel_iff] at lh lb ⊢
    exact holesOf_length lh lb

theorem Stack.length {pK pH pB : F} (stack : Stack B d traces pK pH pB) :
    (readProg B d traces pK pH pB).length = (readA B d traces pK).length := by
  rw [readProg, List.length_reverse, holesOf_length stack.holes stack.bases]

/-- `ctx.hiAt prog.length`. -/
theorem Scope.frames {np nm pK : Nat} (scope : Scope B d traces ctx (v np) (v nm))
    {pH pB : F} (stack : Stack B d traces (v pK) pH pB)
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (live : Active params events m r)
    (small : natural m.selector np ∈ m.splits := by decide)
    (record : Apps.arrayRecord m.selector nm ∈ m.reads := by decide)
    (keys : Apps.arrayRecord m.selector pK ∈ m.reads := by decide) :
    (v np + v (nm+4) + v (pK+4)).val = ctx.hiAt (readProg B d traces (v pK) pH pB).length ∧
      ctx.hiAt (readProg B d traces (v pK) pH pB).length < 2 ^ 30 := by
  obtain ⟨zero, bound⟩ := scope.zero store live small record
  obtain ⟨length, _, short⟩ := length_at B store live pK keys
  rw [Fin.val_add, zero, stack.length, length, Nat.mod_eq_of_lt (by omega)]
  simp only [ConLeche.NestCtx.hiAt] at bound ⊢
  omega

theorem Scope.occ {np names : F} (scope : Scope B d traces ctx np names)
    (look : Lookups events d traces B) {e hi b : F} {top : Nat} (high : hi.val = top)
    (sent : Unit events 181 [e, names, np, hi, b]) :
    b = Occur.bit ((readE B d traces e).nestOcc ctx.names ctx.nP top) := by
  have read := look.occ sent (scope.names ▸ scope.named)
  rwa [scope.names, scope.np, high] at read

theorem Scope.occ_none {np names : F} (scope : Scope B d traces ctx np names)
    (look : Lookups events d traces B) {es hi : F} {top : Nat} (high : hi.val = top)
    (sent : Unit events 182 [es, names, np, hi, 0, 0]) :
    ∀ x ∈ readA B d traces es, x.nestOcc ctx.names ctx.nP top = false := by
  have read := bit_false (look.occAny sent (scope.names ▸ scope.named))
  rw [scope.names, scope.np, high] at read
  intro x mem
  simpa using List.any_eq_false.mp read x mem

/-! ## Stored types -/

theorem strip_shape (N N' : Names) (n : Nat) (t : VLean.Expr) :
    ((term N id t).stripPis n).isSome = ((term N' id t).stripPis n).isSome := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    cases t with
    | pi a b => simpa [term, ConLeche.Expr.stripPis] using ih b
    | _ => rfl

theorem result_shape (N N' : Names) (t : VLean.Expr) {u : ConLeche.Level}
    (h : (term N id t).piBinders.2 = .sort u) : ∃ u', (term N' id t).piResult = .sort u' := by
  induction t with
  | pi a b _ ih => exact ih (by simpa [term, ConLeche.Expr.piBinders] using h)
  | sort l => exact ⟨_, rfl⟩
  | _ => simp [term, ConLeche.Expr.piBinders] at h

/-- The facts of `family_at` in the walk rules: a stored family whose universe
parameters are counted by `us` and whose type ends in a sort. -/
theorem family_of_requests (look : Lookups events d traces B)
    (out : Outside events d traces block first B ctx table P)
    {i u ty np ni all ctors us n ds res : F}
    (sent : Unit events 241 [block, first, 0, i, u, ty, np, ni, all, ctors])
    (levels : (Arrays.readLevels traces us).length = u.val)
    (telescope : Unit events 201 [ty, n, ds, res])
    {l : ConLeche.Level} (sorted : readE B d traces res = .sort l) :
    ∃ (cv : ConLeche.ConstantVal) (caps : ConLeche.IndCaps),
      ctx.find? (name d i) = some (.indInfo cv caps) ∧
      (readL B traces us).length = cv.levelParams.length ∧ ConLeche.formerDefHeaded cv = false ∧
      (∀ count : Nat, ((readE B d traces ty).stripPis count).isSome = true →
        (cv.type.stripPis count).isSome = true) ∧
      ∀ {ti : F}, Unit events 174 [ty, us, ti] →
        readE B d traces ti = cv.type.instantiateLevelParams cv.levelParams (readL B traces us) := by
  obtain ⟨cv, caps, found, arity, nodup, type, within, _⟩ := out.family sent
  refine ⟨cv, caps, found, by rw [readL, List.length_map, levels, arity], ?_, ?_, ?_⟩
  · have shape := (look.piAll telescope).1
    have ends : (readE B d traces ty).piBinders.2 = .sort l := by rw [shape]; exact sorted
    obtain ⟨u', result⟩ := result_shape _ (declarationNames indexNames cv.levelParams) _ ends
    simp only [ConLeche.formerDefHeaded, ConLeche.formerResSort, type, encode]
    rw [result]
    rfl
  · intro count some'
    rw [type]
    exact (strip_shape _ _ count _).symm.trans some'
  · intro ti sent
    have raw := look.linst sent
    change term B.names id (Substitution.readTerm d traces ti) = _
    rw [raw, type]
    exact instantiate_at nodup (arity ▸ within) (by rw [arity, levels])

end VLean.K.Nested.Walk
