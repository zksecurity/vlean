import Proof.EndToEnd.Joins.Frame
import Proof.J.Boundary

/-! Translate the checked recursion boundary to the local join soundness inputs. -/

set_option autoImplicit false
namespace VLean.EndToEnd.JoinFrame
open Swirl hiding Child
open J0.Encoding (logOf unpackRoots)

def joinCircuit : J.Depth → RecursiveCircuit
  | .zero => J0.Encoding.recursiveCircuit
  | .one | .two => J.Generated.recursiveCircuit

abbrev childTail (d : J.Depth) : Nat := if d = .zero then 45 else 43

structure ChildFrame (s : Setup) (d : J.Depth) (x : Export) (c : J0.Child) : Prop where
  sized : c.Sized
  values : x.publicValues = c.keyValues.toArray :: c.roots.values.toArray ::
    List.replicate (childTail d) #[]
  cache : ∃ cache : Digest, x.cache = some cache ∧ c.cache = cache.toList
  preHash : c.preHash = (x.source.preHash s).toList

private theorem join_events (cache preHash : Digest)
    (keys : List F) (roots : J0.Roots) (slot : Nat) :
    J0.Encoding.recursiveCircuit.childEvents slot
      ⟨[keys.toArray, roots.values.toArray] ++ List.replicate 43 #[], some cache, preHash⟩ =
      some ((J0.Child.mk keys roots cache.toList preHash.toList).events (ofNat slot)) := by
  simp [RecursiveCircuit.childEvents, RecursiveCircuit.pvEvents, J0.Encoding.recursiveCircuit,
    J0.Child.events, J0.pvEvents, List.zipIdx, J0.Generated.pvBus, J0.Generated.preHashBus,
    J0.Generated.cachedCommitBus]
  rfl

private theorem wire {s : Setup} {d : J.Depth} {x : Export} {slot : Nat}
    {events : List Event}
    (arities : x.publicValues.map Array.size = 66 :: 16 :: List.replicate (childTail d) 0)
    (wired : (joinCircuit d).childEvents slot (x.child s) = some events) :
    ∃ c : J0.Child, ChildFrame s d x c ∧ events = c.events (ofNat slot) := by
  obtain ⟨keys, roots, ks, pvs⟩ := publicVectors arities
  cases hc : x.cache with
  | none =>
    cases d <;> simp [joinCircuit, J.Generated.recursiveCircuit, RecursiveCircuit.childEvents,
      J0.Encoding.recursiveCircuit, Export.child, hc] at wired
  | some cache =>
    let c : J0.Child := ⟨keys.toList, unpackRoots roots, cache.toList,
      (x.source.preHash s).toList⟩
    refine ⟨c, ⟨?_, ?_, ⟨cache, hc, rfl⟩, rfl⟩, ?_⟩
    · exact ⟨by simpa [c] using ks, J0.Encoding.unpackRoots_sized roots, by simp [c], by simp [c]⟩
    · simpa only [c, Array.toArray_toList, unpackValues] using pvs
    · have input : x.child s =
          ⟨[keys.toList.toArray, c.roots.values.toArray] ++ List.replicate (childTail d) #[],
            some cache, x.source.preHash s⟩ := by
        simp [Export.child, hc, c, unpackValues, pvs]
      rw [input] at wired
      have hw : (joinCircuit d).childEvents slot
          ⟨[keys.toList.toArray, c.roots.values.toArray] ++ List.replicate (childTail d) #[],
            some cache, x.source.preHash s⟩ = some (c.events (ofNat slot)) := by
        cases d
        · exact J0.Encoding.link_events cache (x.source.preHash s) keys.toList c.roots slot
        · exact join_events cache (x.source.preHash s) keys.toList c.roots slot
        · exact join_events cache (x.source.preHash s) keys.toList c.roots slot
      exact Option.some.inj (wired.symm.trans hw)

private theorem wireChildren {s : Setup} {d : J.Depth} {x : Export} {y : Option Export}
    {groups : List (List Event)}
    (arities : ∀ z ∈ x :: y.toList, z.publicValues.map Array.size =
      66 :: 16 :: List.replicate (childTail d) 0)
    (wired : (((x :: y.toList).map (fun z => z.child s)).zipIdx.mapM
      fun (z, i) => (joinCircuit d).childEvents i z) = some groups) :
    ∃ (a : J0.Child) (b : Option J0.Child),
      a.Sized ∧ (∀ c ∈ b, c.Sized) ∧
      (∀ c ∈ a :: b.toList, ∃ z ∈ x :: y.toList, ChildFrame s d z c) ∧
      groups.flatten = J0.childEvents a b := by
  cases y with
  | none =>
    change ((joinCircuit d).childEvents 0 (x.child s)).bind
      (fun es => some [es]) = some groups at wired
    obtain ⟨es, he, finish⟩ := Option.bind_eq_some_iff.mp wired
    obtain ⟨a, ha, rfl⟩ := wire (arities x (by simp)) he
    cases Option.some.inj finish
    exact ⟨a, none, ha.sized, by simp, by simpa using ha, by simp [J0.childEvents]; rfl⟩
  | some y =>
    change ((joinCircuit d).childEvents 0 (x.child s)).bind (fun es =>
      ((joinCircuit d).childEvents 1 (y.child s)).bind (fun fs => some [es, fs])) =
        some groups at wired
    obtain ⟨es, he, finish⟩ := Option.bind_eq_some_iff.mp wired
    obtain ⟨fs, hf, finish⟩ := Option.bind_eq_some_iff.mp finish
    obtain ⟨a, ha, rfl⟩ := wire (arities x (by simp)) he
    obtain ⟨b, hb, rfl⟩ := wire (arities y (by simp)) hf
    cases Option.some.inj finish
    refine ⟨a, some b, ha.sized, by simpa using hb.sized, ?_, ?_⟩
    · intro c hc
      simp only [Option.toList_some, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact ⟨x, by simp, ha⟩
      · exact ⟨y, by simp, hb⟩
    · simp [J0.childEvents]
      rfl

private def verifierStock (p : Equiv.Perm Block) (d : J.Depth) (w : Witness) : List Event :=
  w.requests.map (fun k => (k, 1)) ++ w.providers.map (providerEvent p (joinCircuit d).toOracleCircuit)

private theorem stockEvent {p : Equiv.Perm Block} {seen : Finset Block} {d : J.Depth}
    {w : Witness} {params : Array F} {children : List Swirl.Child} {events : List Event}
    (checked : RecursiveChecked p seen (joinCircuit d) params children w)
    (rows : RowsChecked p seen (joinCircuit d).toOracleCircuit params w events) :
    ∀ e ∈ verifierStock p d w, J0.StockEvent (logOf p seen) e := by
  intro e he
  rcases List.mem_append.mp he with h | h
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h
    have bus : k.1 ∈ [2, 17, 18] := by cases d <;> exact checked.requests k hk
    exact .inl ⟨rfl, by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at bus ⊢
      tauto⟩
  · obtain ⟨provider, hp, rfl⟩ := List.mem_map.mp h
    obtain ⟨left, right, out⟩ := J0.Encoding.call_sizes p provider.1
    refine .inr ⟨J0.Encoding.call p provider.1, ?_, left, right, out, ?_⟩
    · exact (J0.Encoding.mem_logOf p seen _).mpr ⟨_, rows.exposed provider hp, rfl⟩
    · rw [J0.Encoding.call_raw]
      have bus : (joinCircuit d).compressBus = 2 := by cases d <;> rfl
      simp [providerEvent, bus, J0.Encoding.call, J0.Encoding.unpack]

theorem parentBoundary {kernel : OracleCircuit} {pub : Public} {p : Equiv.Perm Block}
    {seen : Finset Block} {d : J.Depth} {cache : Digest} {w : Witness}
    {x : Export} {y : Option Export}
    (parent : ParentChecked p seen (recursiveKeys kernel) pub d.key cache w (x :: y.toList))
    (arities : ∀ z ∈ x :: y.toList, z.publicValues.map Array.size =
      66 :: 16 :: List.replicate (childTail d) 0) :
    ∃ (a : J0.Child) (b : Option J0.Child) (stock : List Event),
      a.Sized ∧ (∀ c ∈ b, c.Sized) ∧
      (∀ c ∈ a :: b.toList, ∃ z ∈ x :: y.toList, ChildFrame pub.setup d z c) ∧
      stock.length ≤ (joinCircuit d).stockLimit ∧
      (∀ e ∈ stock, J0.StockEvent (logOf p seen) e) ∧
      Sat (joinCircuit d).circuit (pub.setup.params d.key) w.publicValues w.heights w.traces
        (J0.childEvents a b ++ stock) := by
  obtain ⟨c, hc, recursive⟩ := parent.recursive
  have eq : c = joinCircuit d := by cases d <;> exact (Option.some.inj hc).symm
  subst c
  obtain ⟨groups, wired, rows⟩ := recursive.rows
  obtain ⟨a, b, sa, sb, children, events⟩ := wireChildren arities wired
  refine ⟨a, b, verifierStock p d w, sa, sb, children, ?_, stockEvent recursive rows, ?_⟩
  · simpa only [verifierStock, List.length_append, List.length_map] using rows.stock
  · rw [← events]
    exact rows.sat

end VLean.EndToEnd.JoinFrame
