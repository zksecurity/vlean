import Proof.AdmissionSoundness.PublicationScope
import Proof.AdmissionSoundness.ConversionWitness
import Spec.Rules.BatchBoundary
import Proof.BatchBoundary.PointIdentity

set_option autoImplicit false
namespace VLean.AdmissionRules.Boundary

private def rawRows (cols : Columns) (b : Buses) (ins outs : List Occurrence) (st : Statement) : Prop :=
  Imports b ins ∧ st.imports = ins.map Occurrence.core ∧ Exports b outs st.exports ∧
  ∀ id v, Occurrence.declaration id v ∈ ins → ∃ o, ImportOpening cols id o v

theorem importPublications (cols : Columns) (b : Buses) (ins outs : List Occurrence)
    (st : Statement) (rows : rawRows cols b ins outs st) (id : Cell) (v : Value)
    (used : Occurrence.declaration id v ∈ ins) :
    v ∈ st.imports ∧ b.verifiedImport id v ∧
    ∃ (s : Slot) (o : Opening), cols.slot id = some s ∧ s.rank = 0 ∧ s.kind = o.fields.kind ∧
      cols.members s.setId = some o.axioms ∧ o.fields.check s o.type o.axioms ∧
      v = o.core s ∧ Binding cols s o ∧
      (∀ u ty r, PublishedFact id s o (.constType id u ty r) →
        r = 0 ∧ u = s.u ∧ cols.expression ty = some o.type) ∧
      (∀ body r, PublishedFact id s o (.constValue id body r) →
        r = 0 ∧ ∃ val, o.fields = .definition val ∧ cols.expression body = some val) := by
  obtain ⟨index,hx⟩ := List.mem_iff_getElem?.mp used
  have observed := rows.1.2 index _ hx
  obtain ⟨o,s,look,rank,kind,ax,fits,core,binds⟩ := rows.2.2.2 id v used
  refine ⟨rows.2.1 ▸ List.mem_map.mpr ⟨_,used,rfl⟩,observed.2,s,o,look,rank,kind,ax,
    fits,core,binds,?_,?_⟩
  · intro u ty r pub
    cases pub with
    | type enabled => exact ⟨rfl,rfl,binds.1 enabled⟩
  · intro body r pub
    cases pub with
    | body enabled =>
      obtain ⟨v,h,_,atId⟩ := binds.2 enabled
      exact ⟨rfl,v,h,atId⟩

private theorem treeReads {b : Buses} {start : Nat} {xs : List Occurrence} {t : Tree}
    (h : ExportTree b start xs t) :
    t.leaves = xs.map Occurrence.core ∧
    ∀ x ∈ xs, ∀ id v, x = .declaration id v → b.declarationExport id ∧ b.exportCore id v := by
  induction h with
  | leaf start x _ h =>
    refine ⟨rfl,?_⟩
    rintro y hy id v rfl
    obtain rfl := List.mem_singleton.mp hy
    exact h
  | node _ _ _ _ _ _ _ _ _ _ l r =>
    refine ⟨by simp [Tree.leaves,l.1,r.1],?_⟩
    intro x hx i v eq
    rcases List.mem_append.mp hx with hx | hx
    · exact l.2 x hx i v eq
    · exact r.2 x hx i v eq


theorem exportPublications (cols : Columns) (b : Buses) (ins outs : List Occurrence)
    (st : Statement) (rows : rawRows cols b ins outs st) :
    st.exports.leaves = outs.map Occurrence.core ∧
    ∀ x ∈ outs, ∀ id v, x = .declaration id v → b.declarationExport id ∧ b.exportCore id v := by
  rcases rows.2.2.1.2 with ⟨rfl,empty⟩ | tree
  · simp [empty,Tree.leaves]
  · exact treeReads tree

-- Two batches open the same theorem address and interface with different
-- dependency lists. In the second one a definition opens its type containing
-- a reference to that theorem, although its own list is empty.
theorem importedSetWitness :
    ∃ (first second : Columns) (t d : Slot) (small large defn : Opening) (axiomAddr : Value),
      t.kind = 2 ∧ d.kind = 1 ∧ small.fields = .theoremSlot ∧ large.fields = .theoremSlot ∧
      small.type = large.type ∧ small.axioms = [] ∧ large.axioms = [axiomAddr] ∧
      small.bindType = true ∧ large.bindType = true ∧ defn.bindType = true ∧ defn.bindValue = true ∧
      first.slot 0 = some t ∧ second.slot 0 = some t ∧ second.slot 1 = some d ∧
      ImportOpening first 0 small (small.core t) ∧ ImportOpening second 0 large (large.core t) ∧
      small.core t ≠ large.core t ∧ defn.axioms = [] ∧
      (∃ head, defn.type = .app head (.constant t.address [])) ∧
      ImportOpening second 1 defn (defn.core d) := by
  let prop : Value := .leaf (.sort .zero)
  let tType : Value := .pi prop (.pi (.leaf (.bvar 0)) (.leaf (.bvar 1)))
  let tName := ConLeche.Name.str .anonymous "T"
  let dName := ConLeche.Name.str .anonymous "D"
  let ax := Value.record .addrAxiom [0] [.name (.str .anonymous "h"),tType]
  let tAddr := Value.record .addrThm [0] [.name tName,tType]
  let head := Value.lam tType prop
  let dType := Value.app head (.constant tAddr [])
  let dAddr := Value.record .addrDef [0] [.name dName,dType,tType]
  let t : Slot := ⟨2,tName,0,tAddr,0,0,0,0,0⟩
  let d : Slot := ⟨1,dName,0,dAddr,0,1,0,1,1⟩
  let first : Columns := ⟨fun i => if i = 0 then some t else none,
    fun i => if i = 0 then some tType else none, fun i => if i = 0 then some [] else none⟩
  let second : Columns := ⟨fun i => if i = 0 then some t else if i = 1 then some d else none,
    fun i => if i = 0 then some tType else if i = 1 then some dType else none,
    fun i => if i = 0 then some [ax] else if i = 1 then some [] else none⟩
  let small : Opening := ⟨tType,.theoremSlot,[],true,false⟩
  let large : Opening := ⟨tType,.theoremSlot,[ax],true,false⟩
  let defn : Opening := ⟨dType,.definition tType,[],true,true⟩
  refine ⟨first,second,t,d,small,large,defn,ax,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    rfl,rfl,rfl,?_,?_,?_,rfl,⟨head,rfl⟩,?_⟩
  · exact ⟨t,rfl,rfl,rfl,rfl,rfl,rfl,(fun _ => rfl),Bool.noConfusion⟩
  · exact ⟨t,rfl,rfl,rfl,rfl,rfl,rfl,(fun _ => rfl),Bool.noConfusion⟩
  · decide
  · exact ⟨d,rfl,rfl,rfl,rfl,rfl,rfl,(fun _ => rfl),fun _ => ⟨tType,rfl,rfl,rfl⟩⟩

open ConLeche.SetTheory
-- Even an honestly modelled point prefix can have two interpretations of
-- the same axiom. An independently modelled larger environment can exclude
-- one of them. The name is identical on both sides of AgreeOn.
open VLean.AdmissionSoundness VLean.CoreSoundness in
theorem incompatibleBaseWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (s : Store) (j : Inputs s) (reserved : ConLeche.Name → Option Value) (b : StoreBuses)
      (slots : List Cell) (root ax : Cell) (a₀ a₁ : Value → List Nat → V),
      s.Valid j reserved b ∧ PointTrace s j slots ∧ CoreMessages s j slots ∧
      (∀ i ∈ slots, unpinned s i) ∧ NoJudgmentImports s j ∧ root ∈ slots ∧
      let ks := dependencySlice s slots root
      ax ∈ ks ∧ (s.slot ax).kind = 0 ∧ LocalRealizers V s ks root a₀ ∧
      RealizesAxioms V s slots a₁ ∧ a₀ (s.slot ax).address [] ≠ a₁ (s.slot ax).address [] ∧
      ∃ (base : ModelledPrefix V) (whole : ConLeche.Model.EnvModel V (target s slots)),
        base.env = target s ks ∧ base.source = source s ks ∧
        base.declarations = Core.RecursorRows.emptyDeclarations ∧ base.names = slotNames ∧
        Interprets V s ks a₀ base.model.M ∧ Interprets V s slots a₁ whole.M ∧
        (∀ m : ConLeche.Model.EnvModel V (target s slots),
          ¬ConLeche.Sem.AgreeOn base.env base.model.M m.M) := by
  let ks := dependencySlice Conversion.store Conversion.slots 2
  have kept : (2 : Cell) ∈ ks := by decide
  have hasP : (1 : Cell) ∈ ks := by decide
  have real := Conversion.realizes V
  have slice := (Conversion.separate V).1
  obtain ⟨_,base,interp,cover⟩ := localModelCovered Conversion.valid Conversion.trace Conversion.locality
    (by decide : (2 : Cell) ∈ Conversion.slots) slice
  obtain ⟨whole,allInterp⟩ := pointModel Conversion.valid Conversion.trace Conversion.messages
    (prefixReferences Conversion.valid Conversion.trace Conversion.messages) real
  refine ⟨Conversion.store,Conversion.inputs,(fun _ => none),Conversion.buses,
    Conversion.slots,2,1,(fun _ _ => empty),Conversion.valuation V,Conversion.valid,Conversion.trace,
    Conversion.messages,Conversion.unpinned,Conversion.noImports,by decide,hasP,rfl,slice,real,?_,
    ⟨source _ ks,Core.RecursorRows.emptyDeclarations,slotNames,target _ ks,base,cover,
      pointAgreements _ _ slotNames rfl,pointPublicationScope _ ks⟩,
    whole,rfl,rfl,rfl,rfl,interp,allInterp,?_⟩
  · have ne : (empty : V) ≠ truthVal True := fun eq =>
      not_mem_empty _ (eq ▸ pt_mem_truthVal trivial)
    simpa only [Conversion.valuation,show (Conversion.store.slot 1).address = (Conversion.slot 1).address from rfl,
      ite_true] using ne
  · intro m agrees
    have q := publishedMember m (i := 3) (by decide) [] rfl
    change Mem _ (m.M (slotNames.constant 2) []) at q
    have baseP := interp 1 hasP []
    change base.M (slotNames.constant 1) [] = empty at baseP
    have alias := interp 2 kept []
    change base.M (slotNames.constant 2) [] = base.M (slotNames.constant 1) [] at alias
    have atAlias := congrFun (agrees (slotNames.constant 2)
      (by change ((target Conversion.store ks).find? (slotNames.constant (2 : Cell).val)).isSome = true
          rw [foundSlot (s := Conversion.store) kept]; rfl)) []
    rw [← atAlias,alias,baseP] at q
    exact not_mem_empty _ q

open VLean.AdmissionSoundness in
theorem pointRecordReuse (addresses : List Value)
    (s t : Store) (j : Inputs s) (k : Inputs t) (i h : Cell) (v w : Value)
    (one : Admission s j (publications s i v)) (two : Admission t k (publications t h w))
    (point : (s.slot i).kind.val ≤ 3) (otherPoint : (t.slot h).kind.val ≤ 3)
    (same : (s.slot i).address = (t.slot h).address) :
    (∀ a ∈ addresses, ∀ b ∈ addresses, addressName addresses a = addressName addresses b → a = b) ∧
    (s.slot i).kind = (t.slot h).kind ∧
    batchRecord s (addressName addresses) i = batchRecord t (addressName addresses) h ∧
    ((s.slot i).kind = 1 ∨ (s.slot i).kind = 3 →
      batchTemplate s (addressName addresses) i (s.slot i).value =
      batchTemplate t (addressName addresses) h (t.slot h).value) := by
  exact ⟨addressNameInjective addresses, samePointRecord _ one two point otherPoint same⟩

end VLean.AdmissionRules.Boundary
