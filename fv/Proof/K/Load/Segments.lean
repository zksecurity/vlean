import Proof.K.Load.Digits

/-! Runs of the production parser over segments. The parser keeps an array of
all earlier nodes. A segment is checked against a fixed table of the AIR's
nodes instead: node `i` read from the text must equal entry `i`. References
then cost one descent in the table, and the segments of an AIR are
independent of each other. -/

set_option autoImplicit false

namespace VLean.K.Load
open Swirl
open private Read readNat readRef readRefs readNode readAir from Proof.K.Encoding

/-! ## Node tables -/

/-- A binary trie on the bits of an index, lowest bit first. -/
inductive Table where
  | leaf (e : Expr)
  | fork (even odd : Table)

noncomputable def Table.get (t : Table) : Nat → Expr :=
  Table.rec (motive := fun _ => Nat → Expr) (fun e _ => e)
    (fun _ _ even odd i =>
      bif Nat.beq (Nat.mod i 2) 0 then even (Nat.div i 2) else odd (Nat.div i 2)) t

/-- The production parser's array after `n` nodes. -/
noncomputable def Table.nodes (t : Table) (n : Nat) : Array Expr := ((List.range n).map t.get).toArray

theorem Table.nodes_get (t : Table) (n i : Nat) (h : i < n) : (t.nodes n)[i]? = some (t.get i) := by
  simp [Table.nodes, List.getElem?_range h]

theorem Table.nodes_push (t : Table) (n : Nat) : (t.nodes n).push (t.get n) = t.nodes (n + 1) := by
  simp [Table.nodes, List.range_succ]

/-! ## Loops of the production parser -/

/-- A pass over consecutive indices, where each step reads from the text. -/
def pass {σ : Type} (step : Nat → σ → StateT Nat Option σ) : List Nat → σ → StateT Nat Option σ
  | [], a => pure a
  | i :: is, a => step i a >>= pass step is

private theorem pass_append {σ : Type} (step : Nat → σ → StateT Nat Option σ) (xs ys : List Nat) (a : σ) :
    pass step (xs ++ ys) a = pass step xs a >>= pass step ys := by
  induction xs generalizing a with
  | nil => simp [pass]
  | cons x xs ih =>
    rw [List.cons_append, pass, pass, bind_assoc]
    congr 1; funext b; exact ih b

private theorem forIn_pass {σ : Type} (step : Nat → σ → StateT Nat Option σ) (n : Nat) (a : σ) :
    forIn [:n] a (fun i s => step i s >>= fun s => pure (ForInStep.yield s)) =
      pass step (List.range' 0 n) a := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_one_sub_one, Nat.div_one]
  generalize List.range' 0 n = xs
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forIn_cons, pass, bind_assoc]
    congr 1; funext s
    rw [pure_bind]
    exact ih s

/-- In every file, wherever the digits `ds` occur, the loop reads exactly them,
runs from index `i` through `n` steps and changes its state from `a` to `b`. -/
def Span {σ : Type} (step : ByteArray → Nat → σ → StateT Nat Option σ)
    (ds : List Nat) (i n : Nat) (a b : σ) : Prop :=
  ∀ data pos rest, Left data pos (ds.map byte ++ rest) →
    ∃ stop, (pass (step data) (List.range' i n) a).run pos = some (b, stop) ∧ Left data stop rest

theorem Span.nil {σ : Type} {step : ByteArray → Nat → σ → StateT Nat Option σ} (i : Nat) (a : σ) :
    Span step [] i 0 a a :=
  fun _ pos _ h => ⟨pos, rfl, h⟩

theorem Span.append {σ : Type} {step : ByteArray → Nat → σ → StateT Nat Option σ}
    {ds es : List Nat} {i n m : Nat} {a b c : σ}
    (first : Span step ds i n a b) (second : Span step es (i + n) m b c) :
    Span step (ds ++ es) i (n + m) a c := by
  intro data pos rest h
  rw [List.map_append, List.append_assoc] at h
  obtain ⟨mid, run, h⟩ := first data pos _ h
  obtain ⟨stop, run', h⟩ := second data mid _ h
  refine ⟨stop, ?_, h⟩
  rw [← List.range'_append_1, pass_append]
  simp only [StateT.run, Bind.bind, StateT.bind] at run run' ⊢
  rw [run]
  exact run'

/-! ## Reading references -/

/-- Read a reference to one of the first `n` nodes. -/
noncomputable def ref {α : Type} (t : Table) (n s : Nat) (next : Expr → Nat → Option α) : Option α :=
  read s fun i s => bif Nat.ble n i then none else next (t.get i) s

theorem ref_sound {α : Type} {t : Table} {n : Nat} {data : ByteArray} {pos s : Nat} {rest : List UInt8}
    {next : Expr → Nat → Option α} {r : α} (here : At data pos s rest) (run : ref t n s next = some r) :
    ∃ e s' pos', (readRef data (t.nodes n)).run pos = some (e, pos') ∧ At data pos' s' rest ∧
      next e s' = some r := by
  obtain ⟨i, s', pos', parsed, there, more⟩ := read_sound here run
  cases bound : Nat.ble n i with
  | true => rw [bound] at more; cases more
  | false =>
    rw [bound] at more
    have lt : i < n := by rw [← Bool.not_eq_true, Nat.ble_eq] at bound; omega
    refine ⟨t.get i, s', pos', ?_, there, more⟩
    simp only [StateT.run] at parsed ⊢
    simp only [readRef, Bind.bind, StateT.bind, parsed, Option.bind_some, t.nodes_get n i lt]
    rfl

/-- Read `k` references. -/
noncomputable def refs {α : Type} (t : Table) (n k s : Nat) (next : List Expr → Nat → Option α) : Option α :=
  Nat.rec (motive := fun _ => Nat → (List Expr → Nat → Option α) → Option α)
    (fun s next => next [] s)
    (fun _ more s next => ref t n s fun e s => more s fun es s => next (e :: es) s) k s next

/-- One step of the production loop that reads a list of references. -/
def refStep (nodes : Array Expr) (data : ByteArray) (_ : Nat) (out : Array Expr) :
    StateT Nat Option (Array Expr) := do
  return out.push (← readRef data nodes)

theorem refs_sound {α : Type} {t : Table} {n k : Nat} {data : ByteArray} {pos s i : Nat}
    {rest : List UInt8} {next : List Expr → Nat → Option α} {r : α} {out : Array Expr}
    (here : At data pos s rest) (run : refs t n k s next = some r) :
    ∃ (es : List Expr) (s' pos' : Nat), es.length = k ∧
      (pass (refStep (t.nodes n) data) (List.range' i k) out).run pos = some (out ++ es, pos') ∧
      At data pos' s' rest ∧ next es s' = some r := by
  induction k generalizing pos s i out next with
  | zero => exact ⟨[], s, pos, rfl, by simp [pass, pure, StateT.pure, StateT.run], here, run⟩
  | succ k ih =>
    have run : (ref t n s fun e s => refs t n k s fun es s => next (e :: es) s) = some r := run
    obtain ⟨e, s₁, pos₁, parsed, here, run⟩ := ref_sound (t := t) (n := n) here run
    obtain ⟨es, s₂, pos₂, len, loop, here, run⟩ := ih (i := i + 1) (out := out.push e) here run
    refine ⟨e :: es, s₂, pos₂, by simp [len], ?_, here, run⟩
    simp only [StateT.run] at parsed loop ⊢
    simp only [List.range'_succ, pass, refStep, Bind.bind, StateT.bind, parsed, Option.bind_some, pure,
      StateT.pure]
    rw [loop]
    simp

private theorem readRefs_eq (data : ByteArray) (nodes : Array Expr) :
    readRefs data nodes = do
      let k ← readNat data
      let out ← pass (refStep nodes data) (List.range' 0 k) #[]
      return out.toList := by
  unfold readRefs
  congr 1; funext k
  rw [← forIn_pass]
  simp only [refStep, bind_assoc, pure_bind]

/-- Read a list of references with its length. -/
noncomputable def list {α : Type} (t : Table) (n s : Nat) (next : List Expr → Nat → Option α) : Option α :=
  read s fun k s => refs t n k s next

theorem list_sound {α : Type} {t : Table} {n : Nat} {data : ByteArray} {pos s : Nat} {rest : List UInt8}
    {next : List Expr → Nat → Option α} {r : α} (here : At data pos s rest) (run : list t n s next = some r) :
    ∃ (es : List Expr) (s' pos' : Nat), (readRefs data (t.nodes n)).run pos = some (es, pos') ∧ At data pos' s' rest ∧
      next es s' = some r := by
  obtain ⟨k, s₁, pos₁, parsed, here, run⟩ := read_sound here run
  obtain ⟨es, s₂, pos₂, _, loop, here, run⟩ := refs_sound (i := 0) (out := #[]) here run
  refine ⟨es, s₂, pos₂, ?_, here, run⟩
  rw [readRefs_eq]
  simp only [StateT.run] at parsed loop ⊢
  simp only [Bind.bind, StateT.bind, parsed, Option.bind_some, loop, pure, StateT.pure]
  simp

/-! ## Reading nodes -/

/-- Read a node after its tag. The most frequent tags come first. -/
noncomputable def plain {α : Type} (t : Table) (n tag s : Nat) (next : Expr → Nat → Option α) : Option α :=
  bif Nat.beq tag 9 then ref t n s fun a s => ref t n s fun b s => next (.mul a b) s
  else bif Nat.beq tag 7 then ref t n s fun a s => ref t n s fun b s => next (.add a b) s
  else bif Nat.beq tag 1 then read s fun c s => next (.cur c) s
  else bif Nat.beq tag 8 then ref t n s fun a s => ref t n s fun b s => next (.sub a b) s
  else bif Nat.beq tag 0 then
    read s fun v s => bif Nat.ble 2013265921 v then none else next (.lit (ofNat v)) s
  else bif Nat.beq tag 10 then ref t n s fun a s => next (.neg a) s
  else bif Nat.beq tag 2 then read s fun c s => next (.next c) s
  else bif Nat.beq tag 3 then read s fun c s => next (.pv c) s
  else bif Nat.beq tag 4 then next .first s
  else bif Nat.beq tag 5 then next .last s
  else bif Nat.beq tag 6 then next .transition s
  else none

/-- The slot of node `i`, given the slots that are left. -/
def slotAt (slots : List SetupSlot) (i : Nat) : Option SetupSlot :=
  match slots with
  | [] => none
  | p :: _ => bif Nat.beq p.node i then some p else none

noncomputable def node {α : Type} (t : Table) (n s : Nat) (slot : Option SetupSlot)
    (next : Expr → Nat → Option α) : Option α :=
  read s fun tag s => match slot with
  | none => plain t n tag s next
  | some p => bif Nat.beq tag 0 then
      read s fun v s => bif Nat.beq v p.expected.val then next (.param p.param) s else none
    else none

private theorem pair_sound {t : Table} {n : Nat} {α : Type} {data : ByteArray} {pos s : Nat}
    {rest : List UInt8} {next : Expr → Nat → Option α} {r : α} (op : Expr → Expr → Expr)
    (here : At data pos s rest)
    (run : (ref t n s fun a s => ref t n s fun b s => next (op a b) s) = some r) :
    ∃ e s' pos', (do return op (← readRef data (t.nodes n)) (← readRef data (t.nodes n)) :
        StateT Nat Option Expr) pos = some (e, pos') ∧ At data pos' s' rest ∧ next e s' = some r := by
  obtain ⟨a, s₁, pos₁, first, here, run⟩ := ref_sound here run
  obtain ⟨b, s₂, pos₂, second, here, run⟩ := ref_sound here run
  refine ⟨_, s₂, pos₂, ?_, here, run⟩
  simp only [StateT.run] at first second
  simp only [Bind.bind, StateT.bind, first, second, Option.bind_some]
  rfl

private theorem operand_sound {α : Type} {data : ByteArray} {pos s : Nat}
    {rest : List UInt8} {next : Expr → Nat → Option α} {r : α} (op : Nat → Expr)
    (here : At data pos s rest) (run : (read s fun v s => next (op v) s) = some r) :
    ∃ e s' pos', (do return op (← readNat data) : StateT Nat Option Expr) pos = some (e, pos') ∧
      At data pos' s' rest ∧ next e s' = some r := by
  obtain ⟨v, s₁, pos₁, parsed, here, run⟩ := read_sound here run
  refine ⟨_, s₁, pos₁, ?_, here, run⟩
  simp only [StateT.run] at parsed
  simp only [Bind.bind, StateT.bind, parsed, Option.bind_some]
  rfl

theorem node_sound {α : Type} {t : Table} {n : Nat} {slot : Option SetupSlot} {data : ByteArray}
    {pos s : Nat} {rest : List UInt8} {next : Expr → Nat → Option α} {r : α}
    (here : At data pos s rest) (run : node t n s slot next = some r) :
    ∃ e s' pos', (readNode data (t.nodes n) slot).run pos = some (e, pos') ∧ At data pos' s' rest ∧
      next e s' = some r := by
  obtain ⟨tag, s₁, pos₁, parsed, here, run⟩ := read_sound here run
  simp only [StateT.run] at parsed
  have tagged (f : Nat → StateT Nat Option Expr) : (readNat data >>= f) pos = f tag pos₁ := by
    simp only [Bind.bind, StateT.bind, parsed, Option.bind_some]
  simp only [StateT.run, readNode, tagged]
  cases slot with
  | some p =>
    cases tag0 : Nat.beq tag 0 with
    | false => simp only [tag0, Bool.cond_false] at run; cases run
    | true =>
      simp only [tag0, Bool.cond_true] at run
      obtain ⟨v, s₂, pos₂, parsed₂, here, run⟩ := read_sound here run
      simp only [StateT.run] at parsed₂
      cases same : Nat.beq v p.expected.val with
      | false => simp only [same, Bool.cond_false] at run; cases run
      | true =>
        simp only [same, Bool.cond_true] at run
        refine ⟨_, s₂, pos₂, ?_, here, run⟩
        simp only [Nat.beq_eq] at tag0 same
        subst tag0 same
        simp [Bind.bind, StateT.bind, parsed₂, guard, pure, StateT.pure]
  | none =>
    rcases tag with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | tag
    · have run : (read s₁ fun v s => bif Nat.ble 2013265921 v then none else next (.lit (ofNat v)) s) =
          some r := run
      obtain ⟨v, s₂, pos₂, parsed₂, here, run⟩ := read_sound here run
      simp only [StateT.run] at parsed₂
      cases small : Nat.ble 2013265921 v with
      | true => simp only [small, Bool.cond_true] at run; cases run
      | false =>
        simp only [small, Bool.cond_false] at run
        refine ⟨_, s₂, pos₂, ?_, here, run⟩
        have lt : v < 2013265921 := by rw [← Bool.not_eq_true, Nat.ble_eq] at small; omega
        simp [Bind.bind, StateT.bind, parsed₂, guard, pure, StateT.pure, lt]
    · exact operand_sound .cur here run
    · exact operand_sound .next here run
    · exact operand_sound .pv here run
    · exact ⟨_, _, _, rfl, here, run⟩
    · exact ⟨_, _, _, rfl, here, run⟩
    · exact ⟨_, _, _, rfl, here, run⟩
    · exact pair_sound .add here run
    · exact pair_sound .sub here run
    · exact pair_sound .mul here run
    · have run : (ref t n s₁ fun a s => next (.neg a) s) = some r := run
      obtain ⟨a, s₂, pos₂, first, here, run⟩ := ref_sound here run
      refine ⟨_, s₂, pos₂, ?_, here, run⟩
      simp only [StateT.run] at first
      simp only [Bind.bind, StateT.bind, first, Option.bind_some]
      rfl
    · cases run

/-! ## Segments of nodes -/

/-- One step of the production loop over the nodes, with its slot counter. -/
def nodeStep (slots : Array SetupSlot) (data : ByteArray) (i : Nat) (a : Array Expr × Nat) :
    StateT Nat Option (Array Expr × Nat) := do
  let slot := slots[a.2]?.filter (fun p => p.node == i)
  let e ← readNode data a.1 slot
  return (a.1.push e, if slot.isSome then a.2 + 1 else a.2)

/-- Read `k` nodes from node `i` on. The result is the list of nodes and the
number of slots used. The segment must end with the last node. -/
noncomputable def nodes (t : Table) (k i s : Nat) (slots : List SetupSlot) (used : Nat)
    (next : List Expr → Nat → Option (List Expr × Nat)) : Option (List Expr × Nat) :=
  Nat.rec (motive := fun _ => Nat → Nat → List SetupSlot → Nat →
      (List Expr → Nat → Option (List Expr × Nat)) → Option (List Expr × Nat))
    (fun _ s _ used next => bif Nat.beq s 1 then next [] used else none)
    (fun _ more i s slots used next =>
      match slotAt slots i with
      | none => node t i s none fun e s => more (Nat.succ i) s slots used fun es u => next (e :: es) u
      | some p => node t i s (some p) fun e s =>
          more (Nat.succ i) s slots.tail (Nat.succ used) fun es u => next (e :: es) u)
    k i s slots used next

/-- The table's entries from `i` on. -/
noncomputable def Table.slice (t : Table) (i k : Nat) : List Expr :=
  Nat.rec (motive := fun _ => Nat → List Expr) (fun _ => []) (fun _ more i => t.get i :: more (Nat.succ i)) k i

private theorem slotAt_eq (slots : Array SetupSlot) (i used : Nat) :
    slotAt (slots.toList.drop used) i = slots[used]?.filter (fun p => p.node == i) := by
  have h : slots[used]? = (slots.toList.drop used)[0]? := by simp
  rw [h]
  cases slots.toList.drop used with
  | nil => rfl
  | cons p ps =>
    simp only [slotAt, List.getElem?_cons_zero, Option.filter]
    by_cases same : p.node = i
    · simp [same]
    · simp [same]

private theorem nodes_run {t : Table} {slots : Array SetupSlot} {data : ByteArray} {rest : List UInt8}
    (k i s used pos : Nat) (next : List Expr → Nat → Option (List Expr × Nat)) (out : List Expr × Nat)
    (here : At data pos s rest)
    (run : nodes t k i s (slots.toList.drop used) used next = some out) :
    ∃ es u, next es u = some out ∧ (es = t.slice i k → ∃ stop,
      pass (nodeStep slots data) (List.range' i k) (t.nodes i, used) pos =
        some ((t.nodes (i + k), u), stop) ∧ Left data stop rest) := by
  induction k generalizing i s used pos next with
  | zero =>
    have run : (bif Nat.beq s 1 then next [] used else none) = some out := run
    cases last : Nat.beq s 1 with
    | false => rw [last] at run; cases run
    | true =>
      rw [last] at run
      refine ⟨[], used, run, fun _ => ⟨pos, rfl, ?_⟩⟩
      rw [Nat.beq_eq] at last
      subst last
      exact here.finish
  | succ k ih =>
    have step (slot : Option SetupSlot) (same : slotAt (slots.toList.drop used) i = slot)
        (used' : Nat) (count : used' = if slot.isSome then used + 1 else used)
        (run : node t i s slot (fun e s => nodes t k (i + 1) s (slots.toList.drop used') used'
          fun es u => next (e :: es) u) = some out) :
        ∃ es u, next es u = some out ∧ (es = t.slice i (k + 1) → ∃ stop,
          pass (nodeStep slots data) (List.range' i (k + 1)) (t.nodes i, used) pos =
            some ((t.nodes (i + (k + 1)), u), stop) ∧ Left data stop rest) := by
      obtain ⟨e, s₁, pos₁, parsed, here, run⟩ := node_sound here run
      obtain ⟨es, u, done, follow⟩ := ih (i + 1) s₁ used' pos₁ _ here run
      refine ⟨e :: es, u, done, fun eq => ?_⟩
      obtain ⟨he, hes⟩ := List.cons.inj (show e :: es = t.get i :: t.slice (i + 1) k from eq)
      obtain ⟨stop, loop, left⟩ := follow hes
      refine ⟨stop, ?_, left⟩
      simp only [StateT.run] at parsed
      rw [List.range'_succ, pass]
      simp only [nodeStep, ← slotAt_eq, same, Bind.bind, StateT.bind, parsed, Option.bind_some, pure,
        StateT.pure]
      rw [he, t.nodes_push, ← count, loop, Nat.add_assoc, Nat.add_comm 1 k]
    cases slot : slotAt (slots.toList.drop used) i with
    | none =>
      refine step none slot used rfl ?_
      simp only [nodes, slot] at run
      exact run
    | some p =>
      refine step (some p) slot (used + 1) rfl ?_
      simp only [nodes, slot, List.tail_drop] at run
      exact run

/-- The kernel check of a segment of nodes. -/
theorem Span.of_nodes {t : Table} {slots : Array SetupSlot} {p : Piece} {i k used used' : Nat}
    (mark : marked p = true)
    (run : nodes t k i p.2 (slots.toList.drop used) used (fun es u => some (es, u)) =
      some (t.slice i k, used')) :
    Span (nodeStep slots) (digits p.1 p.2) i k (t.nodes i, used) (t.nodes (i + k), used') := by
  intro data pos rest here
  obtain ⟨es, u, same, follow⟩ := nodes_run k i p.2 used pos _ _ (At.start mark here) run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj same)
  exact follow rfl

theorem Span.nodes_nil {t : Table} {slots : Array SetupSlot} (i used : Nat) :
    Span (nodeStep slots) (unpack []) i 0 (t.nodes i, used) (t.nodes i, used) := .nil i _

theorem Span.nodes_cons {t : Table} {slots : Array SetupSlot} {p : Piece} {ps : List Piece}
    {i j k l m a b c : Nat} (first : Span (nodeStep slots) (digits p.1 p.2) i k (t.nodes i, a) (t.nodes j, b))
    (next : i + k = j)
    (second : Span (nodeStep slots) (unpack ps) j l (t.nodes j, b) (t.nodes m, c)) :
    Span (nodeStep slots) (unpack (p :: ps)) i (k + l) (t.nodes i, a) (t.nodes m, c) := by
  subst next
  exact first.append second

/-! ## Segments of references and interactions -/

/-- Wherever the digits `ds` occur, the loop appends the `k` items `es`. -/
def Adds {ι : Type} (step : ByteArray → Nat → Array ι → StateT Nat Option (Array ι))
    (ds : List Nat) (k : Nat) (es : List ι) : Prop :=
  ∀ i out, Span step ds i k out (out ++ es)

theorem Adds.nil {ι : Type} {step : ByteArray → Nat → Array ι → StateT Nat Option (Array ι)} :
    Adds step (unpack []) 0 [] := by
  intro i out
  rw [show out ++ ([] : List ι) = out by simp]
  exact .nil i out

theorem Adds.cons {ι : Type} {step : ByteArray → Nat → Array ι → StateT Nat Option (Array ι)}
    {p : Piece} {ps : List Piece} {k l : Nat} {es fs : List ι} (first : Adds step (digits p.1 p.2) k es)
    (second : Adds step (unpack ps) l fs) : Adds step (unpack (p :: ps)) (k + l) (es ++ fs) := by
  intro i out
  have split : out ++ (es ++ fs : List ι) = (out ++ es : Array ι) ++ fs := by
    apply Array.ext'
    rw [Array.toList_appendList, Array.toList_appendList, Array.toList_appendList, List.append_assoc]
  rw [split]
  exact (first i out).append (second (i + k) (out ++ es))

/-- Accept a list only at the end of its segment. -/
noncomputable def close {α : Type} (out : α) (s : Nat) : Option α := bif Nat.beq s 1 then some out else none

private theorem close_eq {α : Type} {out r : α} {s : Nat} (run : close out s = some r) : s = 1 ∧ out = r := by
  unfold close at run
  cases last : Nat.beq s 1 with
  | false => rw [last] at run; cases run
  | true =>
    rw [last] at run
    exact ⟨Nat.beq_eq.mp last, Option.some.inj run⟩

theorem Adds.of_refs {t : Table} {n k : Nat} {p : Piece} {es : List Expr} (mark : marked p = true)
    (run : refs t n k p.2 close = some es) : Adds (refStep (t.nodes n)) (digits p.1 p.2) k es := by
  intro i out data pos rest here
  obtain ⟨_, s, stop, _, loop, here, run⟩ := refs_sound (i := i) (out := out) (At.start mark here) run
  obtain ⟨rfl, rfl⟩ := close_eq run
  exact ⟨stop, loop, here.finish⟩

/-- One step of the production loop over the interactions. -/
def busStep (nodes : Array Expr) (data : ByteArray) (_ : Nat) (out : Array Interaction) :
    StateT Nat Option (Array Interaction) := do
  let bus ← readNat data
  let weight ← readNat data
  let count ← readRef data nodes
  let message ← readRefs data nodes
  return out.push ⟨bus, message, count, weight⟩

/-- Read `k` interactions. -/
noncomputable def buses {α : Type} (t : Table) (n k s : Nat)
    (next : List Interaction → Nat → Option α) : Option α :=
  Nat.rec (motive := fun _ => Nat → (List Interaction → Nat → Option α) → Option α)
    (fun s next => next [] s)
    (fun _ more s next =>
      read s fun bus s => read s fun weight s => ref t n s fun count s => list t n s fun message s =>
        more s fun out s => next (⟨bus, message, count, weight⟩ :: out) s) k s next

private theorem buses_sound {t : Table} {n k : Nat} {data : ByteArray} {pos s i : Nat}
    {rest : List UInt8} {next : List Interaction → Nat → Option (List Interaction)}
    {r : List Interaction} {out : Array Interaction}
    (here : At data pos s rest) (run : buses t n k s next = some r) :
    ∃ (es : List Interaction) (s' pos' : Nat),
      (pass (busStep (t.nodes n) data) (List.range' i k) out).run pos = some (out ++ es, pos') ∧
      At data pos' s' rest ∧ next es s' = some r := by
  induction k generalizing pos s i out next with
  | zero => exact ⟨[], s, pos, by simp [pass, pure, StateT.pure, StateT.run], here, run⟩
  | succ k ih =>
    have run : (read s fun bus s => read s fun weight s => ref t n s fun count s =>
        list t n s fun message s => buses t n k s fun out s =>
          next (⟨bus, message, count, weight⟩ :: out) s) = some r := run
    obtain ⟨bus, s₁, pos₁, one, here, run⟩ := read_sound here run
    obtain ⟨weight, s₂, pos₂, two, here, run⟩ := read_sound here run
    obtain ⟨count, s₃, pos₃, three, here, run⟩ := ref_sound here run
    obtain ⟨message, s₄, pos₄, four, here, run⟩ := list_sound here run
    obtain ⟨es, s₅, pos₅, loop, here, run⟩ :=
      ih (i := i + 1) (out := out.push ⟨bus, message, count, weight⟩) here run
    refine ⟨⟨bus, message, count, weight⟩ :: es, s₅, pos₅, ?_, here, run⟩
    simp only [StateT.run] at one two three four loop ⊢
    simp only [List.range'_succ, pass, busStep, Bind.bind, StateT.bind, one, two, three, four,
      Option.bind_some, pure, StateT.pure]
    rw [loop]
    simp

theorem Adds.of_buses {t : Table} {n k : Nat} {p : Piece} {es : List Interaction} (mark : marked p = true)
    (run : buses t n k p.2 close = some es) : Adds (busStep (t.nodes n)) (digits p.1 p.2) k es := by
  intro i out data pos rest here
  obtain ⟨_, s, stop, loop, here, run⟩ := buses_sound (i := i) (out := out) (At.start mark here) run
  obtain ⟨rfl, rfl⟩ := close_eq run
  exact ⟨stop, loop, here.finish⟩

/-! ## A whole AIR -/

private theorem readAir_eq (data : ByteArray) (slots : Array SetupSlot) :
    readAir data slots = do
      let id ← readNat data
      let size ← readNat data
      let st ← pass (nodeStep slots data) (List.range' 0 size) (#[], 0)
      guard (st.2 == slots.size)
      let k ← readNat data
      let zeros ← pass (refStep st.1 data) (List.range' 0 k) #[]
      let m ← readNat data
      let out ← pass (busStep st.1 data) (List.range' 0 m) #[]
      return ⟨id, zeros.toList, out.toList⟩ := by
  unfold readAir
  simp only [← forIn_pass, readRefs_eq, refStep, busStep, nodeStep, bind_assoc, pure_bind]
  congr 1; funext id
  congr 1; funext size
  congr 1
  congr 1; funext i st
  split <;> simp_all

/-- Read two numbers, or one, that fill a segment. -/
noncomputable def header (s : Nat) : Option (Nat × Nat) :=
  read s fun id s => read s fun size s => close (id, size) s
noncomputable def count (s : Nat) : Option Nat := read s fun k s => close k s

private theorem header_sound {p : Piece} {id size pos : Nat} {data : ByteArray} {rest : List UInt8}
    (mark : marked p = true) (run : header p.2 = some (id, size))
    (here : Left data pos ((digits p.1 p.2).map byte ++ rest)) :
    ∃ mid stop, readNat data pos = some (id, mid) ∧ readNat data mid = some (size, stop) ∧
      Left data stop rest := by
  obtain ⟨_, _, mid, one, here, run⟩ := read_sound (At.start mark here) run
  obtain ⟨_, _, stop, two, here, run⟩ := read_sound here run
  obtain ⟨rfl, same⟩ := close_eq run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
  exact ⟨mid, stop, one, two, here.finish⟩

private theorem count_sound {p : Piece} {k pos : Nat} {data : ByteArray} {rest : List UInt8}
    (mark : marked p = true) (run : count p.2 = some k)
    (here : Left data pos ((digits p.1 p.2).map byte ++ rest)) :
    ∃ stop, readNat data pos = some (k, stop) ∧ Left data stop rest := by
  obtain ⟨_, _, stop, one, here, run⟩ := read_sound (At.start mark here) run
  obtain ⟨rfl, rfl⟩ := close_eq run
  exact ⟨stop, one, here.finish⟩

/-- An AIR decodes to the result of its segments when the segments, in order,
make up its string chunks. -/
theorem decode_of_segments {groups : List (List Piece)} {slots : Array SetupSlot} {t : Table}
    {id size k m used : Nat} {p q r : Piece} {ns zs bs : List Piece} {zeros : List Expr}
    {interactions : List Interaction}
    (cut : (Nat.beq (join groups.flatten).1 (join (p :: ns ++ (q :: zs ++ (r :: bs)))).1 &&
      Nat.beq (join groups.flatten).2 (join (p :: ns ++ (q :: zs ++ (r :: bs)))).2) = true)
    (pm : marked p = true) (qm : marked q = true) (rm : marked r = true)
    (start : header p.2 = some (id, size))
    (nodes : Span (nodeStep slots) (unpack ns) 0 size (t.nodes 0, 0) (t.nodes size, used))
    (all : used = slots.size)
    (zeroCount : count q.2 = some k) (zeroRefs : Adds (refStep (t.nodes size)) (unpack zs) k zeros)
    (busCount : count r.2 = some m) (sent : Adds (busStep (t.nodes size)) (unpack bs) m interactions) :
    decodeAir (groups.map text).toArray slots = some ⟨id, zeros, interactions⟩ := by
  unfold decodeAir
  generalize h : (groups.map text).toArray.foldl (fun acc chunk => acc ++ chunk.toUTF8) ByteArray.empty = data
  have bytes := h ▸ bytes_of_groups groups
  rw [unpack_congr cut] at bytes
  simp only [unpack, List.flatMap_append, List.flatMap_cons, List.map_append, List.append_assoc] at bytes
  have here : Left data 0 _ := ⟨bytes, Nat.zero_le _⟩
  obtain ⟨p₁, p₂, one, two, here⟩ := header_sound pm start here
  obtain ⟨p₃, three, here⟩ := nodes data p₂ _ here
  obtain ⟨p₄, four, here⟩ := count_sound qm zeroCount here
  obtain ⟨p₅, five, here⟩ := zeroRefs 0 #[] data p₄ _ here
  obtain ⟨p₆, six, here⟩ := count_sound rm busCount here
  rw [← List.append_nil ((bs.flatMap _).map byte)] at here
  obtain ⟨p₇, seven, here⟩ := sent 0 #[] data p₆ _ here
  have stop := here.done
  simp only [StateT.run] at three five seven
  have base : t.nodes 0 = #[] := rfl
  rw [base] at three
  subst stop all
  dsimp only
  rw [readAir_eq]
  simp only [StateT.run, Bind.bind, StateT.bind, one, two, three, four, five, six, seven,
    Option.bind_some, guard, beq_self_eq_true, ite_true, pure, StateT.pure]
  simp

end VLean.K.Load
