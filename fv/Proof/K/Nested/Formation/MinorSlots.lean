import Proof.K.Nested.Select.Certificate
import Proof.K.Nested.Formation.Recursors

/-! The generator visits every constructor. Each visit uses one minor index
for both the constructor entry and the minor search. The header has a unique
entry there, so other readers get exactly the index found by the search. -/

set_option autoImplicit false
namespace VLean.K.Nested.Formation
open Swirl Expressions Core Core.Families Core.Families.Nested Core.Families.Nested.PublicCheck
open private ctor_at from Proof.K.Nested.Formation.Generation
open Select (name)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {before : Context} {groups : List SourceGroup} {roles : Roles}
  {src : Sources before groups} {p : PublicBlock} {w : RelaxedWitness} {r : Frame} {j : Nat}
  {H : Header.Tables} {T : HeaderRest.Tables}

theorem visited (formed : Formed events d traces (cell r.cur 56) (cell r.cur 80) roles src p w)
    (released : Gates.Released events r) {i n : Nat} {x : ConLeche.ClassCtor}
    (found : (w.gen.ctors.getD i [])[n]? = some x) :
    ∃ a b slot nf tyD tyN s : F, a.val = i ∧ b.val = n ∧
      Generator.Unit events 234 [cell r.cur 56, cell r.cur 80, a, b, slot, nf, tyD, tyN, s] ∧
      Generator.Unit events 353 [cell r.cur 56, cell r.cur 80, a, slot, s] := by
  obtain ⟨a, b, ha, hb, sent⟩ :=
    formed.generator.visited released.gen i n (Nat.zero_le n) (ctor_at found)
  obtain ⟨slot, nf, tyD, tyN, s, gen, minor⟩ := formed.generator.ctorRequests sent
  exact ⟨a, b, slot, nf, tyD, tyN, s, ha, hb, gen, minor⟩

theorem minorSlot (batch : Batch key params pvs heights traces events)
    (checked : HeaderRest.checkInventory key = true)
    (row : Header.Row key params pvs traces events Header.hdr j r)
    (tables : HeaderRest.Recovers key params pvs traces events r T)
    (rep : HeaderRest.Represents d traces r H T p w)
    (formed : Formed events d traces (cell r.cur 56) (cell r.cur 80) roles src p w)
    (released : Gates.Released events r) {i n slot nf tyD tyN s : F}
    (sent : Generator.Unit events 234 [cell r.cur 56, cell r.cur 80, i, n, slot, nf, tyD, tyN, s]) :
    ∃ ihs, ConLeche.classMinorSlot (m := ConLeche.CheckM) w.read i.val (name d slot) =
      .ok (s.val, ihs) := by
  obtain ⟨x, hit, _⟩ := rep.genCtor_read tables batch checked row sent
  obtain ⟨a, b, slot', _, _, _, s', ha, hb, read, request⟩ := visited formed released hit
  obtain rfl : a = i := Fin.ext ha
  obtain rfl : b = n := Fin.ext hb
  obtain ⟨u, v, hu, hv, hs, _, _, _, hm⟩ := tables.genCtor_read batch checked row sent
  obtain ⟨u', v', hu', hv', hs', _, _, _, hm'⟩ := tables.genCtor_read batch checked row read
  obtain rfl : u' = u := Option.some.inj (hu'.symm.trans hu)
  obtain rfl : v' = v := Option.some.inj (hv'.symm.trans hv)
  rw [← hs', hs, ← hm', hm] at request
  obtain ⟨ihs, _, unique⟩ := formed.generator.minorSlot request
  exact ⟨ihs, unique⟩

theorem generatorCounts (batch : Batch key params pvs heights traces events)
    (checked : HeaderRest.checkInventory key = true)
    (row : Header.Row key params pvs traces events Header.hdr j r)
    (tables : HeaderRest.Recovers key params pvs traces events r T)
    (rep : HeaderRest.Represents d traces r H T p w) :
    (w.read.slots.filter ConLeche.ClassSlot.isMinor).length = (w.gen.ctors.map List.length).sum := by
  have count := (HeaderRest.slots_count tables batch checked row).2.1
  have lengths : w.gen.ctors.map List.length = T.classes.map (·.ctors.length) := by
    have same := congrArg (List.map List.length) rep.ctors
    simp only [List.map_map, Function.comp_def, List.length_map] at same
    rw [same]
    refine List.map_congr_left fun x mem => ?_
    obtain ⟨_, hx⟩ := List.getElem?_of_mem mem
    simpa using congrArg List.length (HeaderRest.cls_facts batch checked row tables hx).constructors
  rw [lengths, rep.slots, ← List.countP_eq_length_filter, List.countP_map, ← show
    HeaderRest.ctorCount T.classes = (T.classes.map (·.ctors.length)).sum from rfl, ← count]
  unfold HeaderRest.minors
  congr 1
  funext x
  cases h : x.motive <;> simp [HeaderRest.SlotData.slot, h,
    ConLeche.ClassSlot.isMinor]

theorem minorAt (batch : Batch key params pvs heights traces events)
    (checked : HeaderRest.checkInventory key = true)
    (row : Header.Row key params pvs traces events Header.hdr j r)
    (tables : HeaderRest.Recovers key params pvs traces events r T)
    (rep : HeaderRest.Represents d traces r H T p w)
    (formed : Formed events d traces (cell r.cur 56) (cell r.cur 80) roles src p w)
    (released : Gates.Released events r) {i : Nat} {x : ConLeche.ClassCtor}
    (mem : x ∈ w.gen.ctors.getD i []) :
    x.kinds.length = x.nF ∧ ∃ s ihs,
      w.read.slots[s]? = some (.minor i x.cv.name ihs) ∧
      ConLeche.classMinorSlot (m := ConLeche.CheckM) w.read i x.cv.name = .ok (s, ihs) := by
  obtain ⟨_, hit⟩ := List.getElem?_of_mem mem
  obtain ⟨a, b, slot, _, _, _, s, rfl, rfl, sent, request⟩ := visited formed released hit
  obtain ⟨y, found, named, _, _, _, size⟩ := rep.genCtor_read tables batch checked row sent
  obtain rfl : y = x := Option.some.inj (found.symm.trans hit)
  obtain ⟨ihs, atSlot, unique⟩ := formed.generator.minorSlot request
  rw [named]
  exact ⟨size, s.val, ihs, atSlot, unique⟩

structure Counts (p : PublicBlock) (w : RelaxedWitness) : Prop where
  slots : ∀ (i : Nat) (x : ConLeche.ClassCtor), x ∈ w.gen.ctors.getD i [] →
    ∃ s ihs, ConLeche.classMinorSlot (m := ConLeche.CheckM) w.read i x.cv.name = .ok (s, ihs)
  kinds : ∀ i, ∀ x ∈ w.gen.ctors.getD i [], x.kinds.length = x.nF
  minors : (w.read.slots.filter ConLeche.ClassSlot.isMinor).length = (w.gen.ctors.map List.length).sum
  records : (shape p w.sort).recs.length = w.read.recCls.length
  generatedLengths : w.gtys.length = (shape p w.sort).recs.length ∧
    w.gens.length = (shape p w.sort).recs.length

theorem counts (batch : Batch key params pvs heights traces events)
    (checked : HeaderRest.checkInventory key = true)
    (row : Header.Row key params pvs traces events Header.hdr j r)
    (tables : HeaderRest.Recovers key params pvs traces events r T)
    (data : Header.Represents d traces r H p w)
    (rep : HeaderRest.Represents d traces r H T p w)
    (formed : Formed events d traces (cell r.cur 56) (cell r.cur 80) roles src p w)
    (released : Gates.Released events r) : Counts p w := by
  have length : (shape p w.sort).recs.length = H.recs.length := by
    simpa [shape] using congrArg List.length data.recursors
  refine ⟨?_, ?_, generatorCounts batch checked row tables rep, by rw [length, rep.recCls, List.length_map],
    by simp [length, rep.gtys, rep.gens]⟩
  · intro i x mem
    obtain ⟨_, s, ihs, _, unique⟩ := minorAt batch checked row tables rep formed released mem
    exact ⟨_, _, unique⟩
  · exact fun _ _ mem => (minorAt batch checked row tables rep formed released mem).1

theorem selectionRows (set : Compare.Setting key params pvs heights traces events d)
    (checked : HeaderRest.checkInventory key = true)
    (row : Header.Row key params pvs traces events Header.hdr j r)
    (base : Header.Recovers key params pvs traces events r H)
    (tables : HeaderRest.Recovers key params pvs traces events r T)
    (data : Header.Represents d traces r H p w)
    (rep : HeaderRest.Represents d traces r H T p w)
    (formed : Formed events d traces (cell r.cur 56) (cell r.cur 80) roles src p w)
    (released : Gates.Released events r) :
    Select.Rows events d traces (cell r.cur 56) (cell r.cur 80)
      (Select.rowBundle roles src p) (Select.certificateHeader p w) w.gen w.read := by
  have same := Typing.withLevels_eq set.readLevel set.readLevels
  have slots := @minorSlot key params pvs heights traces events d before groups roles src p w r j H T
    set.store.batch checked row tables rep formed released
  have rows : Select.Rows events d traces (cell r.cur 56) (cell r.cur 80)
      (Select.rowBundle roles src p) (HeaderRest.headerOf p w) w.gen w.read := by
    refine HeaderRest.selectRows (d := d) (same.symm ▸ set.store) checked rfl row base tables
      (same.symm ▸ data) (same.symm ▸ rep) (fun read => slots read) ?_
    intro i n s fvs sent x ihs at_ unique
    obtain ⟨_, t, vs, slot, equation⟩ := minorAt set.store.batch checked row tables rep formed released
      (List.mem_of_getElem? at_)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj (equation.symm.trans unique))
    have kinds := formed.generator.fieldsOf sent (x := x) (ctor_at at_) slot x.cv.name
    rw [show (0 : F).val = 0 from rfl, List.drop_zero, List.drop_zero] at kinds
    exact kinds
  exact ⟨rows.counts, rows.clsCtor, rows.genCtor, rows.kind, rows.fields⟩

end VLean.K.Nested.Formation
