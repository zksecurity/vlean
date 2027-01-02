import Proof.J0.AddressHeader
import Proof.EndToEnd.Readback.Reserved.Catalog.Records
import Proof.EndToEnd.Readback.Wrappers.SetupModel
import Proof.EndToEnd.Readback.Table
import Proof.K.Slot.CtorPositions

/-! The premises of `described_of_setup` hold together, also for the four
families whose constructors have no address node, and controls show that the
description and the decoder reject changed data.

The log is that of `Pins.setup_exists` with five more calls. Each absorbs the
block of a family into the state after a constructor header, and returns the
digest of a new node. -/
set_option autoImplicit false
set_option maxRecDepth 3000
namespace VLean.EndToEnd.ReservedNames.Catalog
open Swirl K J0 Core.Admission Encoder
open K.History (Assignment)
open private flat from Proof.EndToEnd.Readback.Pins.Trace
open private fresh model model_injective model_fresh literal_apart literalCount stepCount stepBounds step_unique
  modelParams model_replay from Proof.EndToEnd.Readback.Wrappers.SetupModel

/-- The calls that the setup lacks, as steps. The left nodes are the states
after the headers of constructors 0 and 1. -/
private def more : List (Nat × Nat) := [(615, 2767), (617, 2767), (615, 2844), (615, 5709), (615, 6990)]

private theorem more_new : more.all (fun e => !SetupData.steps.toList.contains e) = true := by
  rw [SetupData.steps, Array.toList_flatten]
  decide +kernel

private def nodes : List (Nat × ConLeche.Name) :=
  dependencies ++ extra ++ recursors ++ children.zipIdx.map fun e => (9727 + e.2, e.1.2.2)

private theorem nodes_bound : ∀ e ∈ nodes, e.1 < 9732 := by decide +kernel
private theorem nodes_distinct : (nodes.map Prod.fst).Nodup := by decide +kernel
private theorem names_distinct : (nodes.map Prod.snd).Nodup := by decide +kernel
private theorem names_apart : nodes.all (fun e => match e.2 with
    | .num .anonymous _ => false
    | _ => true) = true := by decide +kernel

private theorem headers : Pins.checkTable [(615, [59]), (617, [60])] = true := by
  rw [Pins.checkTable, SetupData.steps, Array.toList_flatten, flat]
  decide +kernel

/-- A local reference to a constructor does not decode, and neither
does a constant whose node has no name in the catalog. The control below
decodes the same constant with the node of `Nat`. -/
example : refNode 614 [(1, [52])] 1 = none ∧
    termAt [] 614 [(1, [6, 613, 505]), (613, [18, 514, 612]), (505, [38])] 5 1 = none ∧
    termAt [] 614 [(1, [6, 614, 505]), (614, [15, 613]), (505, [38])] 5 1 =
      some (.const (.str .anonymous "Nat") []) := by
  refine ⟨?_, ?_, ?_⟩ <;> rfl

private theorem literal59 : SetupData.literals[59]? = some #address![54, 1, 0, 0] := by rfl
private theorem literal60 : SetupData.literals[60]? = some #address![54, 1, 0, 1] := by rfl

attribute [local irreducible] SetupData.literals SetupData.steps SetupData.roots

private theorem model_distinct {m n : Nat} (hm : m < 9732) (hn : n < 9732)
    (h : model m = model n) : m = n := by
  rcases Nat.lt_or_ge m 460 with lm | lm <;> rcases Nat.lt_or_ge n 460 with ln | ln
  · exact model_injective (by omega) (by omega) h
  · exact absurd h (literal_apart lm ln)
  · exact absurd h.symm (literal_apart ln lm)
  · rw [model_fresh lm, model_fresh ln] at h
    have limb : ofNat m = ofNat n := congrArg (fun v : Vector F 8 => v[0]) h
    have eq : m % 2013265921 = n % 2013265921 := congrArg Fin.val limb
    omega

private theorem model_nonzero {n : Nat} (le : 460 ≤ n) : (model n).toList ≠ J0.zero := by
  intro eq
  rw [model_fresh le] at eq
  exact absurd (congrArg (fun l => l[1]?) eq) (by simp [J0.zero, fresh])

private def steps : List (Nat × Nat) := SetupData.steps.toList ++ more

private def log : J0.Log := steps.mapIdx fun i e =>
  ⟨(model e.1).toList, (model e.2).toList, (model (460 + i)).toList⟩

private theorem steps_nodup : steps.Nodup := by
  refine List.nodup_append.mpr ⟨?_, by decide, ?_⟩
  · refine List.nodup_iff_getElem?_ne_getElem?.mpr fun i j lt hj eq => ?_
    have found := List.getElem?_eq_getElem hj
    exact absurd (step_unique (eq.trans found) found) (by omega)
  · rintro e mem _ other rfl
    simpa [mem] using List.all_eq_true.mp more_new e other

private theorem mem_log {c : J0.Call} (h : c ∈ log) :
    ∃ i e, steps[i]? = some e ∧ i < 9272 ∧ e.1 < 9732 ∧ e.2 < 9732 ∧
      c = ⟨(model e.1).toList, (model e.2).toList, (model (460 + i)).toList⟩ := by
  obtain ⟨i, lt, eq⟩ := List.mem_mapIdx.mp h
  have bounds : (steps[i]).1 < 9732 ∧ (steps[i]).2 < 9732 := by
    rcases List.mem_append.mp (List.getElem_mem lt) with mem | mem
    · have := of_decide_eq_true (List.all_eq_true.mp stepBounds _ mem)
      omega
    · exact (by decide : ∀ e ∈ more, e.1 < 9732 ∧ e.2 < 9732) _ mem
  refine ⟨i, _, List.getElem?_eq_getElem lt, ?_, bounds.1, bounds.2, eq.symm⟩
  rw [steps, List.length_append, Array.length_toList, stepCount] at lt
  exact lt

private theorem log_good : ¬J0.Bad log := by
  rintro (⟨c, mem, out⟩ | ⟨c, mem, d, mem', out, apart⟩)
  · obtain ⟨i, e, _, _, _, _, rfl⟩ := mem_log mem
    exact model_nonzero (Nat.le_add_right _ _) out
  · obtain ⟨i, e, hi, li, _, _, rfl⟩ := mem_log mem
    obtain ⟨j, f, hj, lj, _, _, rfl⟩ := mem_log mem'
    have same := model_distinct (by omega) (by omega) (Vector.toList_inj.mp out)
    obtain rfl : i = j := by omega
    obtain rfl := Option.some.inj (hi.symm.trans hj)
    simp at apart

private theorem log_functional : J0.Functional log := by
  intro c mem d mem' left right
  obtain ⟨i, e, hi, _, l, r, rfl⟩ := mem_log mem
  obtain ⟨j, f, hj, _, l', r', rfl⟩ := mem_log mem'
  obtain rfl : e = f := Prod.ext (model_distinct l l' (Vector.toList_inj.mp left))
    (model_distinct r r' (Vector.toList_inj.mp right))
  rw [(List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp hi).1 steps_nodup).mp (hi.trans hj.symm)]

private theorem step_mem {i : Nat} {e : Nat × Nat} (h : steps[i]? = some e) :
    (⟨(model e.1).toList, (model e.2).toList, (model (460 + i)).toList⟩ : J0.Call) ∈ log := by
  obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp h
  exact List.mem_mapIdx.mpr ⟨i, lt, by rw [eq]⟩

private theorem replay : ExportCore.SetupReplay model modelParams log where
  literal := model_replay.literal
  step i left right h := by
    rw [literalCount]
    rw [← Array.getElem?_toList] at h
    exact step_mem ((List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1).trans h)
  root := model_replay.root

/-- The new node of each missing constructor is its address. -/
private theorem child_node : ∀ e ∈ children.zipIdx,
    Child model log e.1.1 e.1.2.1 (model (9727 + e.2)).toList := by
  have logged := Logged.of_check replay headers
  have first : Absorb log J0.zero [address![54, 1, 0, 0]] (model 615).toList := by
    have opened := logged 615 [59] rfl
    rwa [List.map_cons, replay.literal 59 #address![54, 1, 0, 0] literal59] at opened
  have second : Absorb log J0.zero [address![54, 1, 0, 1]] (model 617).toList := by
    have opened := logged 617 [60] rfl
    rwa [List.map_cons, replay.literal 60 #address![54, 1, 0, 1] literal60] at opened
  have call (i l r : Nat) (h : more[i]? = some (l, r)) :
      (⟨(model l).toList, (model r).toList, (model (9727 + i)).toList⟩ : J0.Call) ∈ log := by
    have found : steps[9267 + i]? = some (l, r) := by
      rw [steps, List.getElem?_append_right (by rw [Array.length_toList, stepCount]; omega),
        Array.length_toList, stepCount, Nat.add_sub_cancel_left]
      exact h
    have := step_mem found
    rwa [show 460 + (9267 + i) = 9727 + i by omega] at this
  have join {header mid bound out : J0.Digest} (left : Absorb log J0.zero [header] mid)
      (right : (⟨mid, bound, out⟩ : J0.Call) ∈ log) : Absorb log J0.zero [header, bound] out := by
    cases left with
    | step head tail =>
      cases tail
      exact .step head (.step right .done)
  simp only [children, List.zipIdx_cons, List.zipIdx_nil, List.forall_mem_cons]
  exact ⟨join first (call 0 _ _ rfl), join second (call 1 _ _ rfl), join first (call 2 _ _ rfl),
    join first (call 3 _ _ rfl), join first (call 4 _ _ rfl), by simp⟩

/-! ### The names -/

private noncomputable def label (k : Nat) : ConLeche.Name := by
  classical
  exact if h : ∃ e ∈ nodes, addressSlot (model e.1).toList = k then h.choose.2
    else .num .anonymous k

private theorem label_cases (k : Nat) : label k = .num .anonymous k ∨
    ∃ e ∈ nodes, addressSlot (model e.1).toList = k ∧ label k = e.2 := by
  unfold label
  split
  · next h => exact .inr ⟨_, h.choose_spec.1, h.choose_spec.2, rfl⟩
  · exact .inl rfl

private theorem name_not_num {e : Nat × ConLeche.Name} (mem : e ∈ nodes) (k : Nat) :
    e.2 ≠ .num .anonymous k := by
  intro eq
  have := List.all_eq_true.mp names_apart e mem
  rw [eq] at this
  cases this

private theorem label_injective : Function.Injective label := by
  intro i j eq
  rcases label_cases i with left | ⟨e, he, rfl, left⟩ <;>
    rcases label_cases j with right | ⟨f, hf, rfl, right⟩
  · exact (ConLeche.Name.num.inj (left.symm.trans (eq.trans right))).2
  · exact absurd (right.symm.trans (eq.symm.trans left)) (name_not_num hf i)
  · exact absurd (left.symm.trans (eq.trans right)) (name_not_num he j)
  · rw [List.inj_on_of_nodup_map names_distinct he hf (left.symm.trans (eq.trans right))]

private theorem label_node {n : Nat} {a : ConLeche.Name} (mem : (n, a) ∈ nodes) :
    label (addressSlot (model n).toList) = a := by
  have yes : ∃ e ∈ nodes, addressSlot (model e.1).toList = addressSlot (model n).toList := ⟨_, mem, rfl⟩
  unfold label
  rw [dite_eq_left yes]
  obtain ⟨inside, eq⟩ := yes.choose_spec
  have same := model_distinct (nodes_bound _ inside) (nodes_bound _ mem)
    (Vector.toList_inj.mp (addressSlot_injective eq))
  rw [List.inj_on_of_nodup_map nodes_distinct inside mem same]

private noncomputable def ids : Assignment :=
  ⟨addressSlot, label, addressSlot_injective, label_injective, fun _ _ => True⟩

private theorem named : Named model log ids where
  basic n name mem := label_node (by simp only [nodes, List.mem_append]; exact .inl (.inl (.inl mem)))
  added n name mem := label_node (by simp only [nodes, List.mem_append]; exact .inl (.inl (.inr mem)))
  recs n name mem := label_node (by simp only [nodes, List.mem_append]; exact .inl (.inr mem))
  constructors root j name mem d child := by
    obtain ⟨i, found⟩ := List.mem_iff_getElem?.mp mem
    have inside := List.mk_mem_zipIdx_iff_getElem?.mpr found
    rw [K.Slot.CtorPositions.absorb_functional log_functional child (child_node _ inside)]
    exact label_node (List.mem_append_right _ (List.mem_map.mpr ⟨_, inside, rfl⟩))

private theorem present (n : Nat) : Present model log n := by
  intro j name mem
  obtain ⟨i, found⟩ := List.mem_iff_getElem?.mp mem
  exact ⟨_, child_node _ (List.mk_mem_zipIdx_iff_getElem?.mpr found)⟩

/-- All premises hold together for every family of the catalog. -/
theorem described_premises :
    ∃ (arena : Nat → Vector F 8) (params : Array F) (log : J0.Log) (ids : Assignment),
      K.ExportCore.SetupReplay arena params log ∧ ¬J0.Bad log ∧ J0.Functional log ∧
      Named arena log ids ∧ ∀ n ∈ roots,
        (∀ j name, (n, j, name) ∈ children → ∃ d, Child arena log n j d) ∧
        described log ids (arena n).toList :=
  ⟨model, modelParams, log, ids, replay, log_good, log_functional, named,
    fun n root => ⟨present n, described_of_setup replay log_good named root (present n)⟩⟩

/-! ### Controls -/

/-- No description of the block of `Or` lists `Or.inr` first. -/
theorem or_order {arena : Nat → Vector F 8} {log : J0.Log} {ids : Assignment}
    (named : Named arena log ids) {id : Reserved.FamilyIdentity} {former : J0.Digest}
    {type : ConLeche.Expr}
    (swapped : id.constructors[0]? = some (.str (.str .anonymous "Or") "inr", type)) :
    ¬Description log ids (arena 2767).toList id former := by
  intro described
  obtain ⟨a, opened, _, spec⟩ := described.constructors 0 _ swapped
  have inl := named.constructors 2767 0 (.str (.str .anonymous "Or") "inl") (by decide) a opened
  have same : ConLeche.Name.str (.str .anonymous "Or") "inl" = .str (.str .anonymous "Or") "inr" :=
    inl.symm.trans spec.name
  exact absurd same (by decide)

end VLean.EndToEnd.ReservedNames.Catalog

#print axioms VLean.EndToEnd.ReservedNames.Catalog.described_of_setup
#print axioms VLean.EndToEnd.ReservedNames.Catalog.described_premises
#print axioms VLean.EndToEnd.ReservedNames.Catalog.or_order
