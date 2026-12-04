import Proof.AdmissionSoundness.PublicationScope
import Proof.AdmissionSoundness.ConversionWitness
import Spec.Rules.BatchBoundary
import Proof.BatchBoundary.InstallPoint
import Proof.BatchBoundary.ConsumerBoundary
import Proof.BatchBoundary.ExportRecords

set_option autoImplicit false
namespace VLean.AdmissionRules.Boundary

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


-- A sanity check on the opening's selected bindings and rank-zero outputs.
theorem importPublications (s : Store) (j : Inputs s) (b : StoreBuses) (ports : Ports)
    (ins outs : List Occurrence) (st : Statement) (rows : StoreRows s j b ports ins outs st)
    (id : Cell) (v : Value) (used : Occurrence.declaration id v ∈ ins) :
    v ∈ st.imports ∧ s.stored .slot id ∧ (s.slot id).rank = 0 ∧ b.imported id ∧ ports.verified id v ∧
    ∃ o, ports.opened id v o ∧ ImportOpening (storeColumns s) id o v ∧
      o.axioms = (s.axiomSet (s.slot id).axioms).members ∧
      (o.bindType = true → s.stored .expr (s.slot id).ty ∧ s.termValue (s.slot id).ty = o.type ∧
        j.available (.constType id (s.slot id).u (s.slot id).ty 0)) ∧
      (o.bindValue = true → ∃ val, o.fields = .definition val ∧ s.stored .expr (s.slot id).value ∧
        s.termValue (s.slot id).value = val ∧ j.available (.constValue id (s.slot id).value 0)) ∧
      (∀ msg, PublishedMessage id (slotView s id) o msg → OnBus s j b ports msg) := by
  classical
  obtain ⟨index,hx⟩ := List.mem_iff_getElem?.mp used
  obtain ⟨⟨hs,rank⟩,hv⟩ := rows.imports.2 index _ hx
  obtain ⟨o,seen⟩ := rows.opening _ _ used
  obtain ⟨_,opening,pub⟩ := rows.openingRow _ _ _ seen
  obtain ⟨col,hc,_,_,hm,_,_,bound⟩ := rows.openingRow _ _ _ seen |>.2.1
  have colEq : col = slotView s id := by simpa [storeColumns,hs] using hc.symm
  subst col
  have setEq : o.axioms = (s.axiomSet (s.slot id).axioms).members := by
    change (if s.stored .axiomSet (s.slot id).axioms then some _ else none) = some o.axioms at hm
    split at hm
    · exact (Option.some.inj hm).symm
    · contradiction
  have exprEq {e : Cell} {t : Value} (he : (storeColumns s).expression e = some t) :
      s.stored .expr e ∧ s.termValue e = t := by
    unfold storeColumns at he
    dsimp only at he
    split at he <;> first | exact ⟨by assumption,Option.some.inj he⟩ | contradiction
  refine ⟨rows.values ▸ List.mem_map.mpr ⟨_,used,rfl⟩,hs,rank,pub _ .imported,hv,
    o,seen,opening,setEq,?_,?_,pub⟩
  · intro enabled
    have e := exprEq (bound.1 enabled)
    exact ⟨e.1,e.2,pub _ (.fact (.type enabled))⟩
  · intro enabled
    obtain ⟨v,hv,_,he⟩ := bound.2 enabled
    have e := exprEq he
    exact ⟨v,hv,e.1,e.2,pub _ (.fact (.body enabled))⟩

-- Rank-zero reads in Inputs have an enabled provider for this same local slot
-- and a core in the public import sequence.
theorem importedRead (s : Store) (j : Inputs s) (b : StoreBuses) (ports : Ports)
    (ins outs : List Occurrence) (st : Statement) (rows : StoreRows s j b ports ins outs st)
    (id : Cell) (f : Fact) (owner : importOwner f = some id) (rank : (s.slot id).rank = 0)
    (read : j.available f) :
    ∃ v o, v ∈ st.imports ∧ Occurrence.declaration id v ∈ ins ∧ ports.opened id v o ∧
      ImportOpening (storeColumns s) id o v ∧ PublishedMessage id (slotView s id) o (.fact f) := by
  obtain ⟨v,o,h,p⟩ := rows.factOrigin f id owner rank read
  obtain ⟨used,opened,_⟩ := rows.openingRow _ _ _ h
  exact ⟨v,o,rows.values ▸ List.mem_map.mpr ⟨_,used,rfl⟩,used,h,opened,p⟩

theorem exportPublications (s : Store) (j : Inputs s) (b : StoreBuses) (ports : Ports)
    (reserved : ConLeche.Name → Option Value) (valid : s.Valid j reserved b)
    (ins outs : List Occurrence) (st : Statement) (rows : StoreRows s j b ports ins outs st) :
    st.exports.leaves = outs.map Occurrence.core ∧
    ∀ id v, Occurrence.declaration id v ∈ outs → b.exportOccurrence id ∧ s.stored .slot id ∧
      (s.slot id).rank ≠ 0 ∧ s.privateSlot id = false ∧ j.available (.admitted id (s.slot id).rank) ∧
      j.available (.exportCore id v) ∧ ExportProvider s j id v ∧
      ∃ info, v = Value.record .core [] [(s.slot id).address,info,Value.axioms (s.axiomSet (s.slot id).axioms).members] := by
  rcases rows.exports.2 with ⟨rfl,empty⟩ | tree
  · simp [empty,Tree.leaves]
  obtain ⟨leaves,lookup⟩ := treeReads tree
  refine ⟨leaves,?_⟩
  intro id v mem
  obtain ⟨occ,core⟩ := lookup _ mem _ _ rfl
  obtain ⟨stored,nonzero,pub⟩ := valid.exportedPublic _ occ
  have admitted := (valid.slots id stored).2.2.2.2.2.2.2.2.2.2.2 nonzero
  have origin := rows.exportOrigin id v core
  exact ⟨occ,stored,nonzero,pub,admitted.1,core,origin,providerCore origin⟩

-- One validated consumer store opens a definition and an axiom and exports a
-- theorem. Both imported type providers and the definition body are enabled.
open VLean.AdmissionSoundness in
theorem storeBoundaryWitness :
    ∃ (s : Store) (j : Inputs s) (b : StoreBuses) (ports : Ports) (ins outs : List Occurrence)
      (st : Statement) (ax defn thm : Cell) (av dv tv : Value) (ao do_ : Opening),
      s.Valid j (fun _ => none) b ∧ StoreRows s j b ports ins outs st ∧
      (s.slot ax).kind = 0 ∧ (s.slot defn).kind = 1 ∧ (s.slot thm).kind = 2 ∧
      Occurrence.declaration ax av ∈ ins ∧ Occurrence.declaration defn dv ∈ ins ∧
      ports.opened ax av ao ∧ ao.bindType = true ∧ ports.opened defn dv do_ ∧
      do_.bindType = true ∧ do_.bindValue = true ∧ Occurrence.declaration thm tv ∈ outs ∧
      Admission s j (publications s thm tv) := by
  refine ⟨PointConsumer.store,PointConsumer.inputs,PointConsumer.buses,PointConsumer.ports,
    _,_,_,1,0,4,Conversion.core 1,Conversion.core 0,Conversion.core 4,PointConsumer.opening 1,PointConsumer.opening 0,PointConsumer.valid,PointConsumer.rows,rfl,rfl,rfl,?_,?_,
    ?_,rfl,?_,rfl,rfl,?_,PointConsumer.consumerTheorem⟩
  · exact List.mem_map_of_mem (by decide : (1 : Cell) ∈ PointConsumer.imports)
  · exact List.mem_map_of_mem (by decide : (0 : Cell) ∈ PointConsumer.imports)
  · exact ⟨by decide,rfl,rfl⟩
  · exact ⟨by decide,rfl,rfl⟩
  · exact List.mem_map_of_mem (by decide : (4 : Cell) ∈ PointConsumer.exports)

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

open VLean.AdmissionSoundness in
theorem installOrReusePoint (V : Type _) [ConLeche.SetTheory V] (base : ModelledPrefix V)
    (d : PointEntry) (reserved : ConLeche.Name → Option Value) (b : StoreBuses)
    (valid : d.store.Valid d.inputs reserved b) (stored : d.store.stored .slot d.slot)
    (domain : Value → Prop) (name : Value → ConLeche.Name) (a : Value → List Nat → V)
    (included : domain d.address) (distinct : ∀ x, domain x → ∀ y, domain y → name x = name y → x = y)
    (names : base.names = batchNames d.store name) (numeric : ∃ k, name d.address = .num .anonymous k)
    (prior : PointHistory V domain name a base.env base.model.M)
    (coordinate : OrdinaryCoordinate base.source d.store d.slot)
    (bridge : PointReadsAt d.store d.inputs d.slot base.source base.declarations)
    (real : (d.store.slot d.slot).kind = 0 → ∀ vs, vs.length = (formals d.store d.slot).length →
      ConLeche.SetTheory.Mem (a d.address vs) (ConLeche.Sem.eval base.model.M
        (ConLeche.Level.assign (formals d.store d.slot) vs) ConLeche.σ₀ ConLeche.ρ₀
        (batchTemplate d.store name d.slot (d.store.slot d.slot).ty))) :
    ∃ p : ModelledPrefix V,
      p.source = publishPoints base.source d.store [d.slot] ∧ p.declarations = base.declarations ∧
      p.names = base.names ∧ p.env = (if (base.env.find? (name d.address)).isSome then base.env
        else ⟨batchRecord d.store name d.slot :: base.env.consts, base.env.tables⟩) ∧
      ConLeche.Sem.AgreeOn base.env base.model.M p.model.M ∧ p.model.lfpBlocks = base.model.lfpBlocks ∧
      PointHistory V domain name a p.env p.model.M ∧ d.Installed V name a p.env p.model.M ∧
      (∀ vs, vs.length = (formals d.store d.slot).length →
        ConLeche.SetTheory.Mem (p.model.M (name d.address) vs) (ConLeche.Sem.eval p.model.M
          (ConLeche.Level.assign (formals d.store d.slot) vs) ConLeche.σ₀ ConLeche.ρ₀
          (batchTemplate d.store name d.slot (d.store.slot d.slot).ty))) :=
  extendPoint V base d reserved b valid stored domain name a included distinct names numeric prior coordinate bridge real

end VLean.AdmissionRules.Boundary
