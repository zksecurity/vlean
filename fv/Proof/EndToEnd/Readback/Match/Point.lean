import Proof.EndToEnd.Readback.Match.Point.Opening
import Proof.EndToEnd.Readback.Match.Point.Record
import Proof.EndToEnd.Readback.Match.Point.Permitted
import Proof.K.History.Schedule

/-! An axiom, a definition, a theorem or an opaque constant of the
submitted context matches the declaration published at its address. The
history can hold that declaration under any internal name, and it can hold
another proof of a theorem. The consumer's own execution gives the address
preimage. No agreement of the records is assumed. -/

set_option autoImplicit false
namespace VLean.EndToEnd
open Swirl Core.Admission Core.Families TermAdmission CoreSoundness
open Encoder (addressName digestAt pointTag pointHeader pointBodies PointOpening)
open K.History (Assignment)
open K.Judgment (references)
open ConLeche (sorryAxName)
open private resolveClaim declNames from Proof.EndToEnd.Encoder
open private filled_table filled_type fillNames from Proof.EndToEnd.Readback.History
open private preimages_eq from Proof.K.Point.Opening

variable {log : J0.Log} {claim : Claim} {ids : Assignment} {kept : List Declaration}
  {Γ : Context} {names : ConLeche.Name → ConLeche.Name} {d : ConLeche.Declaration} {tag : F}
  {z : J0.Digest}

/-- The published declaration at the address of a context declaration. -/
structure PointSource (names : ConLeche.Name → ConLeche.Name) (kept : List Declaration)
    (d : ConLeche.Declaration) (tag : F) (q : Point) : Prop where
  member : Declaration.point q ∈ kept
  tag : K.Point.tag q.value = tag
  agrees : PointAgrees kept names q (pointHeader d)
  bodies : (K.Point.bodies q.value).map
    (term (declarationNames (consumerNames kept names) (pointHeader d).levelParams) id) =
      pointBodies d

private theorem declared (kind : pointTag d = some tag) : declNames d = [(pointHeader d).name] := by
  cases d <;> first | rfl | cases kind

private theorem tag_point (kind : pointTag d = some tag) : tag ∈ ([48, 49, 50, 51] : List F) := by
  cases d <;> cases kind <;> decide

theorem point_source (good : ¬J0.Bad log) (ok : K.History.Admitted ids log kept Γ)
    (shared : SharedNames log claim ids.slot kept names)
    (mem : d ∈ claim.context) (kind : pointTag d = some tag) (context : ContextAddress log claim z)
    (named : addressName log z ∈ d.constants.map (·.name)) (used : HasType Γ (ids.slot z)) :
    ∃ q, PointSource names kept d tag q := by
  have reached := context
  obtain ⟨a, i, schedule, ds, addr, info, order, table, before, n, record, run, resolved, built,
    found, rfl⟩ := context
  have res := Encoder.resolveClaim_resolved resolved
  have base {i n} (entry : (i, n) ∈ historyEntries kept) :
      (consumerNames kept names).constant i = names n :=
    congrArg names (inputNameAt ok.reaches entry)
  have filled : Encoder.AddressNames ds table ids.slot
      (fillNames log ids.slot kept (consumerNames kept names)) :=
    filled_table good ids.distinct shared base run resolved built
  obtain ⟨_, _, _, _, at_⟩ := run.encoded_at good resolved built mem
  obtain ⟨own, hit, nodup, small, label, ty, tail, opened, type, bodies⟩ :=
    at_.point good filled kind
  have name : addressName log (digestAt ds record.digest) = (pointHeader d).name := by
    obtain ⟨c, has, eq⟩ := List.mem_map.mp named
    have owned := res.declares d mem c has
    rw [declared kind] at owned
    exact eq.symm.trans (List.mem_singleton.mp owned)
  have key : n = (pointHeader d).name :=
    ((run.table_named good resolved built).lookup found).symm.trans name
  obtain rfl : own = record := Option.some.inj (hit.symm.trans (key ▸ found))
  obtain ⟨m, entry⟩ := (typeInHistory ok.reaches _).mp used
  obtain ⟨other, atSlot, evidence⟩ := ok.recorded.origin entry
  obtain rfl := ids.distinct atSlot
  rcases evidence with ⟨q, member, index, binding⟩ | ⟨h, rest, package, path⟩
  · obtain ⟨arity, _, ty', tail', path, count, qType, qBodies⟩ := binding.fields
    have same := preimages_eq good path opened
    simp only [K.Point.addressHeader, List.cons.injEq] at same
    obtain ⟨⟨tags, _, _, _, _, rfl, _⟩, _, rfl, rfl⟩ := same
    have support := pointSupported ok.reaches member
    have own : (q.index, q.name) ∈ historyEntries kept :=
      List.mem_flatMap.mpr ⟨.point q, member, List.mem_singleton_self _⟩
    refine ⟨q, member, tags, ⟨?_, nodup, count.trans small, support.1.1, ?_⟩, ?_⟩
    · rw [index] at own
      exact (shared own reached).trans name
    · dsimp only at type
      rw [← qType, filled_type log ids.slot support.1.2] at type
      exact type
    · rw [← bodies, qBodies, List.map_map]
      apply List.map_congr_left
      intro t inside
      have read : K.Expressions.readDigest log (references log ids.slot) t ∈
          K.Point.bodies q.value := qBodies ▸ List.mem_map_of_mem inside
      have refs : References (fun i => ∃ n, (i, n) ∈ historyEntries kept)
          (K.Expressions.readDigest log (references log ids.slot) t) := by
        cases value : q.value <;> rw [value] at read <;>
          simp only [K.Point.bodies, List.mem_singleton, List.not_mem_nil] at read
        all_goals
          rw [read]
          exact (support.2 _ (by rw [value]; rfl)).2
      exact (filled_type log ids.slot refs).symm
  · have eq := (List.cons.inj (preimages_eq good path opened)).1
    rw [eq] at package
    have point := tag_point kind
    simp only [List.mem_cons, List.not_mem_nil, or_false] at point
    rcases point with rfl | rfl | rfl | rfl <;>
      exact absurd package (by simp only [K.Point.addressHeader, List.head?_cons]; decide)

/-- A theorem or an opaque constant of the context has its record in the
history, whatever internal labels the history uses. -/
theorem sealed_dependency (good : ¬J0.Bad log) (ok : K.History.Admitted ids log kept Γ)
    (shared : SharedNames log claim ids.slot kept names)
    (mem : d ∈ claim.context) (kind : pointTag d = some tag) (hidden : tag = 50 ∨ tag = 51)
    (context : ContextAddress log claim z)
    (named : addressName log z ∈ d.constants.map (·.name)) (used : HasType Γ (ids.slot z)) :
    ∀ k ∈ d.constants, ∃ src ∈ ConLeche.constantsOf (translate kept),
      ConstantMatch names src k := by
  obtain ⟨q, source⟩ := point_source good ok shared mem kind context named used
  have tags := source.tag
  intro k has
  cases d <;> cases kind
  case axiomDecl => exact absurd hidden (by decide)
  case defnDecl => exact absurd hidden (by decide)
  case thmDecl =>
    obtain rfl := List.mem_singleton.mp has
    cases value : q.value <;> rw [value] at tags
    case theoremDecl => exact ⟨_, theorem_source source.member value, source.agrees.thmInfo⟩
    all_goals exact absurd tags (by simp only [K.Point.tag]; decide)
  case opaqueDecl =>
    obtain rfl := List.mem_singleton.mp has
    cases value : q.value <;> rw [value] at tags
    case opaqueDecl => exact ⟨_, opaque_source source.member value, source.agrees.axiomInfo⟩
    all_goals exact absurd tags (by simp only [K.Point.tag]; decide)

/-- The point case of `Slice.dependencies`. The renaming has to fix
`sorryAx` if the history uses that label, since the public reader treats
the name specially in axioms and in definition bodies. -/
theorem point_dependency (good : ¬J0.Bad log) (ok : K.History.Admitted ids log kept Γ)
    (shared : SharedNames log claim ids.slot kept names) (fixed : SorryFixed kept names)
    (mem : d ∈ claim.context) (kind : pointTag d = some tag)
    (context : ContextAddress log claim z)
    (named : addressName log z ∈ d.constants.map (·.name)) (used : HasType Γ (ids.slot z)) :
    ∀ k ∈ d.constants, ∃ src ∈ ConLeche.constantsOf (translate kept),
      ConstantMatch names src k := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, resolved, _⟩ := id context
  have res := Encoder.resolveClaim_resolved resolved
  obtain ⟨q, source⟩ := point_source good ok shared mem kind context named used
  have tags := source.tag
  intro k has
  cases d <;> cases kind
  case thmDecl => exact sealed_dependency good ok shared mem rfl (.inl rfl) context named used k has
  case opaqueDecl =>
    exact sealed_dependency good ok shared mem rfl (.inr rfl) context named used k has
  case axiomDecl cv =>
    obtain ⟨p, _, permitted⟩ := Encoder.Resolved.permitted resolved mem
    rw [Encoder.permitted_constants permitted] at has
    obtain rfl := List.mem_singleton.mp has
    have off : q.name ≠ sorryAxName := by
      intro eq
      have entry : (q.index, sorryAxName) ∈ historyEntries kept :=
        List.mem_flatMap.mpr ⟨.point q, source.member, eq ▸ List.mem_singleton_self _⟩
      have label : names q.name = cv.name := source.agrees.label
      rw [eq, fixed _ entry] at label
      exact (res.fresh _ mem cv.name List.mem_cons_self).2.2 label.symm
    cases value : q.value <;> rw [value] at tags
    case axiomDecl =>
      exact ⟨_, axiom_source ok.reaches source.member value off, source.agrees.axiomInfo⟩
    all_goals exact absurd tags (by simp only [K.Point.tag]; decide)
  case defnDecl cv body hint =>
    have bodies := source.bodies
    cases value : q.value <;> rw [value] at tags bodies
    case definition e =>
      have translated : term (declarationNames (consumerNames kept names) cv.levelParams) id e =
          body := (List.cons.inj bodies).1
      obtain ⟨closed, refs⟩ := (pointSupported ok.reaches source.member).2 e (by rw [value]; rfl)
      have total : ConLeche.usesSorry body = false := by
        by_contra present
        have uses := Bool.eq_true_of_not_eq_false present
        rw [← translated] at uses
        have refers := refers_of_mentions closed.1 uses
        rw [translated] at refers
        exact (res.dep_fresh mem (Encoder.mem_declDeps.mpr (.defnValue refers))).2.2 rfl
      rw [ConLeche.Declaration.constants, total] at has
      obtain rfl := List.mem_singleton.mp has
      have avoids := source.agrees.body_total ok.reaches fixed refs (translated.symm ▸ total)
      exact ⟨_, definition_source source.member value avoids,
        source.agrees.defnInfo closed translated⟩
    all_goals exact absurd tags (by simp only [K.Point.tag]; decide)

/-- An assignment that never uses the label `sorryAx` meets the condition. -/
theorem sorryFixed_of_labels (ok : K.History.Admitted ids log kept Γ)
    (free : ∀ i, ids.name i ≠ sorryAxName) : SorryFixed kept names :=
  fun i entry => (free i (ok.recorded.named entry)).elim

end VLean.EndToEnd
