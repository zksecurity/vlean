import Proof.EndToEnd.Selection.Source
import Proof.K.Judgment.Eligible

/-! Only implicit addresses with types in the retained history are visible
during replay. Each such row pays for the slot before the cut. For the
successor packing rule the zero and successor come from the same family. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Selection
open Swirl Core Core.Families Core.Admission TermAdmission
open K.History K.AxiomSets K.Judgment
open FamilySoundness.NestedRelaxedRoleSlots (blockMatches_decode recNames_of_step)
open ConLeche (natZeroName natSuccName)

private def together (id : Reserved.FamilyIdentity) : Bool :=
  id.former.1 != natZeroName &&
    (!(id.constructors.map Prod.fst).contains natZeroName ||
      (id.constructors.map Prod.fst).contains natSuccName)

private theorem paired {n : ConLeche.Name} {id : Reserved.FamilyIdentity}
    (found : Reserved.familyRecord n = some id ∨ Reserved.generatedFamilies.lookup n = some id) :
    together id = true := by
  rcases found with found | found
  · unfold Reserved.familyRecord at found
    dsimp only at found
    repeat' first | split at found | contradiction
    all_goals obtain rfl := Option.some.inj found.symm; subst_vars; decide
  · have check : Reserved.generatedFamilies.all (fun r => together r.2) = true := by decide
    obtain ⟨l,r,eq,_⟩ := List.lookup_eq_some_iff.mp found
    exact List.all_eq_true.mp check _ (eq ▸ List.mem_append_right l (.head r))

private theorem paired_entry {b : Core.Families.Block} {roles : Roles} {ann : Nat → Option Nat}
    {before after : Context} {h : Reserved.History} (step : FamilyStep roles ann before b after)
    (matched : Reserved.blockMatches h b = true) {e : Entry} (member : e ∈ b.entries)
    (zero : e.constant.name = natZeroName) :
    ∃ f ∈ b.entries, f.constant.name = natSuccName := by
  obtain ⟨m,id,only,found,former,size,ctor⟩ := blockMatches_decode matched
  have pair := paired found
  simp only [together, Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true, Bool.not_eq_true',
    List.contains_eq_mem, decide_eq_false_iff_not, decide_eq_true_eq] at pair
  obtain ⟨m', mem, entry⟩ := Closure.entryMember member
  have same : m' = m := by simpa [only] using mem
  subst m'
  rcases entry with former' | recursor | ⟨c,hc,eq⟩
  · exact (pair.1 (former.symm.trans ((congrArg Constant.name former').symm.trans zero))).elim
  · rw [recursor, recNames_of_step step m mem] at zero
    simp [ConLeche.natZeroName] at zero
  · obtain ⟨k,get⟩ := List.mem_iff_getElem?.mp hc
    have lt : k < id.constructors.length := by rw [size]; exact (List.getElem?_eq_some_iff.mp get).1
    have name := ctor k c _ get (List.getElem?_eq_getElem lt)
    have present : natZeroName ∈ id.constructors.map Prod.fst :=
      List.mem_map.mpr ⟨_,List.getElem_mem lt,name.symm.trans ((congrArg Constant.name eq).symm.trans zero)⟩
    obtain ⟨ct,hct,named⟩ := List.mem_map.mp (pair.2.resolve_left (not_not.mpr present))
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hct
    have bound : j < m.ctors.length := by rw [← size]; exact (List.getElem?_eq_some_iff.mp hj).1
    obtain ⟨f,hf,feq⟩ := Closure.ctorEntry mem (List.getElem_mem bound)
    exact ⟨f,hf, (congrArg Constant.name feq).trans
      ((ctor _ _ _ (List.getElem?_eq_getElem bound) hj).trans named)⟩

theorem successor_of_zero {ds : List Declaration} {Γ : Context} (ok : Admits ds Γ) {i : Nat}
    (zero : (i,natZeroName) ∈ historyEntries ds) :
    ∃ j, (j,natSuccName) ∈ historyEntries ds := by
  have prot : natZeroName ∈ Reserved.protectedNames := by decide
  induction ok with
  | empty => contradiction
  | @point prior before after d prev _ step ih =>
    rcases List.mem_append.mp zero with now | old
    · cases step with
      | admit _ auth =>
        have name : d.name = natZeroName := (congrArg Prod.snd (List.mem_singleton.mp now)).symm
        exact (PublishedPins.point_name_exclusion auth (name ▸ (by decide :
          natZeroName ∈ PublishedPins.familyNames ++ PublishedPins.quotientNames))).elim
    · obtain ⟨j,h⟩ := ih old
      exact ⟨j,List.mem_append_right _ h⟩
  | @quotient prior before after d prev _ step ih =>
    rcases List.mem_append.mp zero with now | old
    · have ne (p : QuotientPackage.Part) : natZeroName ≠ QuotientPackage.memberName p := by
        cases p <;> decide
      exact (ne d.part (congrArg Prod.snd (List.mem_singleton.mp now))).elim
    · obtain ⟨j,h⟩ := ih old
      exact ⟨j,List.mem_append_right _ h⟩
  | @family prior before after b prev fresh names auth step ih =>
    rcases List.mem_append.mp zero with now | old
    · obtain ⟨e,mem,eq⟩ := List.mem_map.mp now
      have name : e.constant.name = natZeroName := congrArg Prod.snd eq
      obtain ⟨f,hf,named⟩ := paired_entry step (auth e mem (name ▸ prot)) mem name
      exact ⟨_,List.mem_append_left _ (List.mem_map.mpr ⟨f,hf,Prod.ext rfl named⟩)⟩
    · obtain ⟨j,h⟩ := ih old
      exact ⟨j,List.mem_append_right _ h⟩
  | @nested prior before after p src w prev _ unprotected step ih =>
    rcases List.mem_append.mp zero with now | old
    · obtain ⟨c,mem,eq⟩ := List.mem_map.mp now
      have name : c.name = natZeroName := congrArg Prod.snd eq
      exact (unprotected c mem (name ▸ prot)).elim
    · obtain ⟨j,h⟩ := ih old
      exact ⟨j,List.mem_append_right _ h⟩

noncomputable def mask (Δ : Context) (i : Nat) : Bool := by
  classical
  exact decide (HasType Δ i)

@[simp] theorem mask_eq {Δ : Context} {i : Nat} : mask Δ i = true ↔ HasType Δ i := by
  simp [mask]

variable {key : OracleCircuit} {params : Array F} {log : J0.Log} {ids : Assignment}
  {ds kept : List Declaration} {Γ Δ : Context} {b : Batch key params log}
  {bound : List J0.Digest} {n : Nat}

/-- A mask for a later replay may also enable the entries currently in
formation. Its typed prefix remains visible, and the two packing pins are
enabled together in the direction needed by successor reduction. -/
structure Allows (ids : Assignment) (Δ : Context) (allow : Nat → Bool) : Prop where
  old : ∀ i, HasType Δ i → allow i = true
  succ : ∀ i j, ids.name i = natZeroName → ids.name j = natSuccName →
    allow i = true → allow j = true

theorem mask_allows (small : Admitted ids log kept Δ) : Allows ids Δ (mask Δ) where
  old _ h := mask_eq.mpr h
  succ i j zero succ on_ := by
    obtain ⟨_,entry⟩ := (typeInHistory small.reaches _).mp (mask_eq.mp on_)
    obtain ⟨k,hit⟩ := successor_of_zero small.reaches
      (((small.recorded.named entry).symm.trans zero) ▸ entry)
    have eq := ids.labels (succ.trans (small.recorded.named hit).symm)
    exact mask_eq.mpr ((typeInHistory small.reaches _).mpr ⟨_,eq.symm ▸ hit⟩)

theorem eligible_of_allows {allow : Nat → Bool} (env : SelectionSetup key params log ids)
    (visible : Allows ids Δ allow)
    (cut : b.Cut n) (past : Available b ids bound Δ n) (logged : K.AxiomSets.SetupLogged params log) :
    Eligible params b.events (b.localReader ids) allow n := by
  have store := b.store ids env.layout env.setup
  have atSlot {i : F} {d : J0.Digest} (sent : ((28,i :: d),(1:F)) ∈ b.events) :
      ids.slot d = (b.localReader ids).slot i := store.external.address sent
  constructor
  · intro i kind u ty v hv ax last tail rank len flag start slot addr tp lt read j other
    apply visible.old
    rw [← atSlot other, atSlot addr]
    exact past _ (Prior.of_type env.layout env.rules.packages.nested.members cut tp lt)
      ⟨i,kind,ax,⟨_,_,_,_,_,_,slot⟩,rfl,⟨len,flag,_,[],read,logged.empty,.nil,List.nil_subset _⟩⟩
  · intro i addr on_ j target
    have zero : ids.name (ids.slot (K.ExportCore.paramDigest params 560)) = natZeroName :=
      env.rules.named ⟨1,by decide⟩
    have succ : ids.name (ids.slot (K.ExportCore.paramDigest params 592)) = natSuccName :=
      env.rules.named ⟨2,by decide⟩
    rw [← atSlot addr] at on_
    rw [← atSlot target]
    exact visible.succ _ _ zero succ on_

theorem eligible (env : SelectionSetup key params log ids) (small : Admitted ids log kept Δ)
    (cut : b.Cut n) (past : Available b ids bound Δ n) (logged : K.AxiomSets.SetupLogged params log) :
    Eligible params b.events (b.localReader ids) (mask Δ) n := by
  exact eligible_of_allows env (mask_allows small) cut past logged

end VLean.EndToEnd.Selection
