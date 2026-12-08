import Proof.TermAdmission.NestedInstalledFires
import Proof.TermAdmission.NestedHistoryNames

/-!
The recursor records' pins (`targetRecPins`) of a nested public block at its canonical names, from the
record translation and the certificate's naming equations alone: the level parameters, the unreserved
names, the own and auxiliary name sets, the distinct names, and the constructor grouping. Syntax guards
only; nothing here runs a checker operation.
-/

set_option autoImplicit false
namespace VLean.TermAdmission.NestedPins
open Core Core.Admission Core.Families Core.Families.Nested CoreSoundness
open VLean.FamilySoundness.NestedPublicBridge (records)
open VLean.TermAdmission.NestedAgreements (NestedPublication)
open VLean.FamilySoundness.NestedCheckedInstall (ParsedNested aligned split_records)

/-- What `readBlock` reads as the eliminator: the large one when the first recursor's level parameters
are a fresh name followed by the block's, else the small one. -/
theorem readBlock_large {nP : Nat} {block : List ConLeche.ConstantInfo} {shape : ConLeche.BlockShape}
    (h : ConLeche.readBlock nP block = .ok shape) :
    ∃ cvTs cs rs, ConLeche.blockSplit block = some (cvTs, cs, rs) ∧
      ∃ cvT0 cvTs' cvR0 mI rP rules rs',
        cvTs = cvT0 :: cvTs' ∧ rs = (cvR0, mI, rP, rules) :: rs' ∧
        ((shape.large = true ∧ ∃ relps, cvR0.levelParams = shape.elim :: relps ∧
            relps = cvT0.levelParams ∧ cvT0.levelParams.contains shape.elim = false) ∨
         (shape.large = false ∧ ∀ e relps, cvR0.levelParams = e :: relps →
            ¬ (relps = cvT0.levelParams ∧ cvT0.levelParams.contains e = false))) := by
  unfold ConLeche.readBlock at h
  obtain ⟨cvTs, cs, rs, hsp⟩ :
      ∃ cvTs cs rs, ConLeche.blockSplit block = some (cvTs, cs, rs) := by
    cases hs : ConLeche.blockSplit block with
    | none => rw [hs] at h; exact nomatch h
    | some q => obtain ⟨a, b, c⟩ := q; exact ⟨a, b, c, rfl⟩
  rw [hsp] at h
  refine ⟨cvTs, cs, rs, hsp, ?_⟩
  cases cvTs with
  | nil => exact nomatch h
  | cons cvT0 cvTs' =>
  cases rs with
  | nil => exact nomatch h
  | cons r0 rs' =>
  obtain ⟨cvR0, mI0, rP0, rules0⟩ := r0
  refine ⟨cvT0, cvTs', cvR0, mI0, rP0, rules0, rs', rfl, rfl, ?_⟩
  simp only at h
  cases hmc : ConLeche.blockMemberCounts nP (cvT0 :: cvTs').length cs.length
      ((cvT0 :: cvTs').map (·.name)) ((cvR0, mI0, rP0, rules0) :: rs') 0 (cvT0 :: cvTs') with
  | error e => rw [hmc] at h; exact nomatch h
  | ok nIdxs =>
  rw [hmc] at h
  simp only at h
  split at h
  · exact nomatch h
  split at h
  · exact nomatch h
  split at h
  · exact nomatch h
  split at h
  · next elim helim =>
    have hp := Except.ok.inj h
    refine .inl ⟨by rw [← hp], ?_⟩
    have he : shape.elim = elim := by rw [← hp]
    rw [he]
    revert helim
    generalize cvR0.levelParams = L
    cases L with
    | nil => intro hh; exact nomatch hh
    | cons e relps =>
      intro hh
      simp only at hh
      split at hh
      · next hfresh =>
        simp only [Option.some.injEq] at hh
        subst hh
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at hfresh
        exact ⟨relps, rfl, hfresh.1, hfresh.2⟩
      · exact nomatch hh
  · next helim =>
    have hp := Except.ok.inj h
    refine .inr ⟨by rw [← hp], ?_⟩
    intro e relps hl ⟨h1, h2⟩
    rw [hl] at helim
    simp [h1] at helim
    exact absurd (List.contains_iff_mem.mpr helim) (by rw [h2]; decide)

theorem familyFormals_contains_motive (k : Nat) : (familyFormals k).contains motiveFormal = false := by
  unfold familyFormals
  simp [List.contains_iff_mem, motiveFormal]

/-- The eliminator the recogniser reads off the public stream is the block's. -/
theorem shape_large {p : PublicBlock} {n : Names} {shape : ConLeche.BlockShape}
    (read : ConLeche.readBlock p.original.numParams (records p n) = .ok shape) :
    shape.large = p.original.large ∧ (shape.large = true → shape.elim = motiveFormal) := by
  obtain ⟨cvTs, cs, rs, hsp, cvT0, cvTs', cvR0, mI, rP, rules, rs', hT, hR, hcase⟩ := readBlock_large read
  rw [split_records] at hsp
  obtain ⟨hcv, -, hrs⟩ : cvTs = _ ∧ cs = _ ∧ rs = _ := by
    simpa [and_assoc] using (Option.some.inj hsp).symm
  obtain ⟨m0, ms, hms⟩ : ∃ m0 ms, p.original.members = m0 :: ms := by
    cases hm : p.original.members with
    | nil => rw [hm] at hcv; simp [hT] at hcv
    | cons m0 ms => exact ⟨m0, ms, rfl⟩
  rw [hms] at hcv
  unfold PublicBlock.recursors at hrs
  rw [hms] at hrs
  simp only [List.map_cons, List.cons_append] at hcv hrs
  rw [hT] at hcv
  rw [hR] at hrs
  simp only [List.cons.injEq] at hcv hrs
  have hT0 : cvT0.levelParams = familyFormals p.original.numUniverses := by rw [hcv.1]; rfl
  have hR0 : cvR0.levelParams = p.original.recFormals := by
    have := hrs.1
    have e := (Prod.mk.inj this).1
    rw [e]; rfl
  cases hl : p.original.large
  · -- small
    rcases hcase with ⟨hlg, relps, hrel, hrp, -⟩ | ⟨hlg, hno⟩
    · exfalso
      rw [hR0, hrp, hT0] at hrel
      simp only [Block.recFormals, hl] at hrel
      simp only [Bool.false_eq_true, ↓reduceIte] at hrel
      have := congrArg List.length hrel
      simp at this
    · exact ⟨hlg, fun h => by rw [hlg] at h; exact absurd h (by decide)⟩
  · -- large
    rcases hcase with ⟨hlg, relps, hrel, hrp, hfresh⟩ | ⟨hlg, hno⟩
    · refine ⟨hlg, fun _ => ?_⟩
      rw [hR0, hrp, hT0] at hrel
      simp [Block.recFormals, hl] at hrel
      exact hrel.symm
    · exfalso
      refine hno motiveFormal (familyFormals p.original.numUniverses) (by rw [hR0]; simp [Block.recFormals, hl])
        ⟨hT0.symm, by rw [hT0]; exact familyFormals_contains_motive _⟩

theorem filter_parallel {α β γ : Type} (P : Nat → Bool) :
    ∀ (l : List α) (l' : List β) (f : α → Nat) (g : β → Nat) (h : α → γ) (h' : β → γ),
      l.map f = l'.map g → l.map h = l'.map h' →
      (l.filter fun a => P (f a)).map h = (l'.filter fun b => P (g b)).map h'
  | [], [], _, _, _, _, _, _ => rfl
  | [], _ :: _, _, _, _, _, hf, _ => by simp at hf
  | _ :: _, [], _, _, _, _, hf, _ => by simp at hf
  | a :: l, b :: l', f, g, h, h', hf, hh => by
    simp only [List.map_cons, List.cons.injEq] at hf hh
    have ih := filter_parallel P l l' f g h h' hf.2 hh.2
    simp only [List.filter_cons, hf.1, hh.1, ih]
    cases P (g b) <;> simp [ih, hh.1]

theorem shape_lps {p : PublicBlock} {n : Names} {shape : ConLeche.BlockShape}
    (al : VLean.FamilySoundness.NestedCheckedInstall.Aligned p n shape)
    {first : Member} (hfirst : p.original.members.head? = some first) :
    shape.lps = familyFormals p.original.numUniverses := by
  have hmem := List.mem_of_getElem? (List.head?_eq_getElem?.symm.trans hfirst)
  obtain ⟨ms, hms, hdecl, hcvT, -⟩ := al.members 0 first (List.head?_eq_getElem? ▸ hfirst)
  unfold ConLeche.BlockShape.lps
  rw [List.head?_eq_getElem?, hms]
  simp [hcvT, hdecl, Constant.translate]

/-- The target a recursor record reads off its translated type: an original recursor names its member,
an auxiliary one no member. -/
theorem recTarget_orig {p : PublicBlock} {n : Names} {shape : ConLeche.BlockShape}
    (al : VLean.FamilySoundness.NestedCheckedInstall.Aligned p n shape)
    {m : Member} (hm : m ∈ p.original.members)
    {dom body : Expr} {args : List Expr}
    (hpi : PiTail m.recursor.type (p.recPrefix + m.numIndices) (.pi dom body))
    (hspine : Spine dom (.const m.former.index
      (universes p.original.numUniverses p.original.large.toNat)) args) :
    ConLeche.recTargetOf shape.memberNames (p.recPrefix + m.numIndices)
      (term (declarationNames n p.original.recFormals) id m.recursor.type) < shape.k := by
  obtain ⟨pre, hpre⟩ := FamilySoundness.NestedPublicMajors.piTail_stripPis
    (declarationNames n p.original.recFormals) hpi
  obtain ⟨hfn, -⟩ := FamilySoundness.NestedPublicMajors.spine_term
    (declarationNames n p.original.recFormals) hspine
  have hmem : n.constant m.former.index ∈ shape.memberNames := by
    rw [al.names]; exact List.mem_map_of_mem (f := fun x : Member => n.constant x.former.index) hm
  have hk : shape.memberNames.length = shape.k := by simp [ConLeche.BlockShape.memberNames, ConLeche.BlockShape.k]
  unfold ConLeche.recTargetOf
  rw [hpre]
  have hdn : (declarationNames n p.original.recFormals).constant = n.constant := rfl
  simp only [hfn, term, ConLeche.Expr.getAppFn, hdn]
  obtain ⟨j, hj⟩ : ∃ j, shape.memberNames.findIdx? (· == n.constant m.former.index) = some j := by
    have : (shape.memberNames.findIdx? (· == n.constant m.former.index)).isSome = true := by
      rw [List.findIdx?_isSome]; exact List.any_eq_true.mpr ⟨_, hmem, by simp⟩
    exact Option.isSome_iff_exists.mp this
  rw [hj]
  have := (List.findIdx?_eq_some_iff_findIdx_eq.mp hj).1
  simpa [hk] using this

theorem recTarget_aux {p : PublicBlock} {n : Names} {shape : ConLeche.BlockShape}
    (al : VLean.FamilySoundness.NestedCheckedInstall.Aligned p n shape)
    (inj : ∀ i j, n.constant i = n.constant j → i = j)
    {a : RecursorRecord} {dom body : Expr} {h : Nat} {us : List Level} {args : List Expr}
    (hpi : PiTail a.constant.type (p.recPrefix + a.numIndices) (.pi dom body))
    (hspine : Spine dom (.const h us) args) (hout : h ∉ p.original.members.map (·.former.index)) :
    ConLeche.recTargetOf shape.memberNames (p.recPrefix + a.numIndices)
      (term (declarationNames n p.original.recFormals) id a.constant.type) = shape.k := by
  obtain ⟨pre, hpre⟩ := FamilySoundness.NestedPublicMajors.piTail_stripPis
    (declarationNames n p.original.recFormals) hpi
  obtain ⟨hfn, -⟩ := FamilySoundness.NestedPublicMajors.spine_term
    (declarationNames n p.original.recFormals) hspine
  have hk : shape.memberNames.length = shape.k := by simp [ConLeche.BlockShape.memberNames, ConLeche.BlockShape.k]
  have hnot : shape.memberNames.findIdx? (· == n.constant h) = none := by
    rw [List.findIdx?_eq_none_iff]
    intro nm hnm
    rw [al.names] at hnm
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hnm
    cases hb : (n.constant m.former.index == n.constant h)
    · rfl
    · exact absurd (List.mem_map.mpr ⟨m, hm, inj _ _ (beq_iff_eq.mp hb)⟩) hout
  unfold ConLeche.recTargetOf
  rw [hpre]
  have hdn : (declarationNames n p.original.recFormals).constant = n.constant := rfl
  simp only [hfn, term, ConLeche.Expr.getAppFn, hdn, hnot, Option.getD_none]
  exact hk

theorem recursors_index (b : Block) :
    b.recursors.map (·.constant.index) = b.members.map (·.recursor.index) := by
  have h := List.zipIdx_map_fst 0 b.members
  simp only [Block.recursors,List.map_map,Function.comp_def]
  calc _ = (b.members.zipIdx.map Prod.fst).map (·.recursor.index) := by rw [List.map_map]; rfl
    _ = _ := by rw [h]

theorem recursor_indices_nodup {roles before hidden p after}
    (cert : NestedPublication roles before hidden p after) :
    (p.recursors.map (·.constant.index)).Nodup := by
  have ids := cert.indices
  simp only [Block.entries, List.map_append] at ids
  have hR : p.recursors.map (·.constant.index) =
      p.original.recursors.map (·.constant.index) ++ p.auxiliary.map (·.constant.index) := by
    unfold PublicBlock.recursors
    rw [List.map_append, recursors_index]
    simp [List.map_map, Function.comp_def]
  rw [hR]
  refine ids.sublist ?_
  simp [List.append_assoc]

theorem targetRecPins_of_records {roles before hidden p after} {n : Names}
    {shape : ConLeche.BlockShape}
    (cert : NestedPublication roles before hidden p after)
    (read : ConLeche.readBlock p.original.numParams (records p n) = .ok shape)
    (parsed : ParsedNested p n shape) (inj : ∀ i j, n.constant i = n.constant j → i = j)
    (majors : PublicMajors p)
    (origNames : ∀ m ∈ p.original.members,
      n.constant m.recursor.index = (n.constant m.former.index).str "rec")
    (auxNames : ∀ (i : Nat) a first, p.auxiliary[i]? = some a → p.original.members.head? = some first →
      n.constant a.constant.index = (n.constant first.former.index).str ("rec_" ++ toString (i + 1)))
    (unreserved : ∀ x ∈ p.recursors, ConLeche.reservedRecName (n.constant x.constant.index) = false) :
    ConLeche.targetRecPins (m := ConLeche.CheckM) shape (records p n) = .ok () := by
  have al := aligned read parsed
  obtain ⟨first, hfirst⟩ : ∃ first, p.original.members.head? = some first := by
    cases hm : p.original.members with
    | nil =>
      have := al.names
      rw [hm] at this
      obtain ⟨-, -, hne, -⟩ := ConLeche.readBlock_inv read
      exact absurd (by simpa [ConLeche.BlockShape.memberNames] using this) hne
    | cons m ms => exact ⟨m, rfl⟩
  have hlarge := shape_large read
  have hlps := shape_lps al hfirst
  -- the stored records, name by name and target by target
  have hrecN : shape.recs.map (·.cvR.name) = p.recursors.map (fun x => n.constant x.constant.index) := by
    have := congrArg (List.map fun t => t.1.name) al.recs
    simpa [List.map_map, Function.comp_def, Constant.translate] using this
  let g : RecursorRecord → Nat := fun x => ConLeche.recTargetOf shape.memberNames
    (p.recPrefix + x.numIndices) (term (declarationNames n p.original.recFormals) id x.constant.type)
  have hrecT : shape.recs.map (·.tgt) = p.recursors.map g := by
    have := congrArg (List.map fun t => ConLeche.recTargetOf shape.memberNames t.2.1 t.1.type) al.recs
    have e : shape.recs.map (·.tgt) =
        shape.recs.map (fun rc => ConLeche.recTargetOf shape.memberNames rc.mI rc.cvR.type) :=
      List.map_congr_left fun rc hrc => NestedFires.rec_tgt read rc hrc
    rw [e]
    simpa [List.map_map, Function.comp_def, Constant.translate, g] using this
  -- the original recursors are the own ones, the auxiliary ones the others
  obtain ⟨origRecs, horig, hidx, hrecs⟩ : ∃ o : List RecursorRecord,
      (∀ x ∈ o, ∃ m ∈ p.original.members, x.constant = m.recursor ∧ x.numIndices = m.numIndices) ∧
      o.map (·.constant.index) = p.original.members.map (·.recursor.index) ∧
      p.recursors = o ++ p.auxiliary :=
    ⟨_, fun x hx => by
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hx
      exact ⟨m, hm, rfl, rfl⟩, by simp [List.map_map, Function.comp_def], rfl⟩
  have hgo : ∀ x ∈ origRecs, g x < shape.k := by
    intro x hx
    obtain ⟨m, hm, hc, hi⟩ := horig x hx
    obtain ⟨dom, body, args, hpi, hspine, -⟩ := majors.original m hm
    have := recTarget_orig al hm hpi hspine
    simp only [g, hc, hi]
    exact this
  have hga : ∀ x ∈ p.auxiliary, g x = shape.k := by
    intro x hx
    obtain ⟨dom, body, h, us, args, hpi, hspine, hout⟩ := majors.auxiliary x hx
    exact recTarget_aux al inj hpi hspine hout
  have hfo : p.recursors.filter (fun x => decide (g x < shape.k)) = origRecs := by
    rw [hrecs, List.filter_append,
      List.filter_eq_self.mpr (fun x hx => by simpa using hgo x hx),
      List.filter_eq_nil_iff.mpr (fun x hx => by simp [hga x hx])]
    simp
  have hfa : p.recursors.filter (fun x => !decide (g x < shape.k)) = p.auxiliary := by
    rw [hrecs, List.filter_append,
      List.filter_eq_nil_iff.mpr (fun x hx => by simpa using hgo x hx),
      List.filter_eq_self.mpr (fun x hx => by simp [hga x hx])]
    simp
  have hown := filter_parallel (fun t => decide (t < shape.k)) shape.recs p.recursors (·.tgt) g
    (·.cvR.name) (fun x => n.constant x.constant.index) hrecT hrecN
  have haux := filter_parallel (fun t => !decide (t < shape.k)) shape.recs p.recursors (·.tgt) g
    (·.cvR.name) (fun x => n.constant x.constant.index) hrecT hrecN
  simp only [hfo] at hown
  simp only [hfa] at haux
  have hlpsR : ∀ rc ∈ shape.recs, rc.cvR.levelParams = p.original.recFormals := by
    intro rc hrc
    have e := congrArg (List.map fun t => t.1.levelParams) al.recs
    simp only [List.map_map, Function.comp_def, Constant.translate] at e
    have hmem : rc.cvR.levelParams ∈ shape.recs.map (fun rc => rc.cvR.levelParams) :=
      List.mem_map_of_mem (f := fun rc : ConLeche.RecShape => rc.cvR.levelParams) hrc
    rw [e] at hmem
    obtain ⟨x, -, hx⟩ := List.mem_map.mp hmem
    exact hx.symm
  have h1 : ConLeche.blockRecLpsOk shape = true := by
    unfold ConLeche.blockRecLpsOk
    rw [List.all_eq_true]
    intro rc hrc
    rw [hlpsR rc hrc, hlps]
    cases hl : p.original.large
    · have : shape.large = false := hlarge.1.trans hl
      simp [this, Block.recFormals, hl]
    · have h2 : shape.large = true := hlarge.1.trans hl
      simp [h2, Block.recFormals, hl, hlarge.2 h2]
  have h2 : ConLeche.blockRecNamesUnreserved shape = true := by
    unfold ConLeche.blockRecNamesUnreserved
    rw [List.all_eq_true]
    intro rc hrc
    have hmem : rc.cvR.name ∈ shape.recs.map (·.cvR.name) := List.mem_map_of_mem (f := (·.cvR.name)) hrc
    rw [hrecN] at hmem
    obtain ⟨x, hx, hxn⟩ := List.mem_map.mp hmem
    rw [← hxn]
    simp [unreserved x hx]
  have hnames : shape.memberNames = p.original.members.map (fun m => n.constant m.former.index) := al.names
  have hownNames : (shape.recs.filter fun rc => decide (rc.tgt < shape.k)).map (·.cvR.name) =
      shape.members.map (fun ms => ms.cvT.name.str "rec") := by
    have e1 : (shape.recs.filter fun rc => decide (rc.tgt < shape.k)).map (·.cvR.name) =
        origRecs.map (fun x => n.constant x.constant.index) := hown
    have e2 : origRecs.map (fun x => n.constant x.constant.index) =
        p.original.members.map (fun m => n.constant m.recursor.index) := by
      have := congrArg (List.map n.constant) hidx
      simpa [List.map_map, Function.comp_def] using this
    have e3 : shape.members.map (fun ms => ms.cvT.name.str "rec") =
        shape.memberNames.map (fun nm => nm.str "rec") := by
      simp [ConLeche.BlockShape.memberNames]
    rw [e1, e2, e3, hnames, List.map_map]
    apply List.map_congr_left
    intro m hm
    exact origNames m hm
  have h3 : ConLeche.blockRecNameSetOk { shape with recs := shape.recs.filter fun rc => rc.tgt < shape.k } = true := by
    unfold ConLeche.blockRecNameSetOk
    simp only [ConLeche.BlockShape.recs]
    rw [hownNames]
    simp [List.all_eq_true]
    exact fun x hx => ⟨x, hx, rfl⟩
  -- the auxiliary names
  have hauxNames : (shape.recs.filter fun rc => !decide (rc.tgt < shape.k)).map (·.cvR.name) =
      (List.range p.auxiliary.length).map fun i =>
        ((shape.memberNames.head?).getD .anonymous).str s!"rec_{i + 1}" := by
    have e1 : (shape.recs.filter fun rc => !decide (rc.tgt < shape.k)).map (·.cvR.name) =
        p.auxiliary.map (fun x => n.constant x.constant.index) := haux
    rw [e1]
    apply List.ext_getElem?
    intro i
    by_cases hi : i < p.auxiliary.length
    · obtain ⟨a, ha⟩ : ∃ a, p.auxiliary[i]? = some a := ⟨_, List.getElem?_eq_getElem hi⟩
      have hn := auxNames i a first ha hfirst
      have hhead : (shape.memberNames.head?).getD .anonymous = n.constant first.former.index := by
        rw [hnames]
        have := List.head?_eq_getElem? ▸ hfirst
        rw [List.head?_map, hfirst]
        rfl
      simp [List.getElem?_map, ha, List.getElem?_range hi, hhead, hn]
      rfl
    · have : p.auxiliary[i]? = none := List.getElem?_eq_none (by omega)
      simp [List.getElem?_map, this, List.getElem?_range, hi]
  have h4 : (let gotAux := (shape.recs.filter fun rc => !decide (rc.tgt < shape.k)).map (·.cvR.name)
      let wantAux := (List.range (shape.recs.filter fun rc => !decide (rc.tgt < shape.k)).length).map
        fun i => ((shape.memberNames.head?).getD .anonymous).str s!"rec_{i + 1}"
      (gotAux.length == wantAux.length && wantAux.all (gotAux.contains ·) &&
        gotAux.all (wantAux.contains ·))) = true := by
    have hlen : (shape.recs.filter fun rc => !decide (rc.tgt < shape.k)).length = p.auxiliary.length := by
      have := congrArg List.length hauxNames
      simpa using this
    simp only [hlen]
    rw [hauxNames]
    simp [List.all_eq_true]
  have h5 : (shape.recs.map (·.cvR.name)).Nodup := by
    have e : p.recursors.map (fun x => n.constant x.constant.index) =
        (p.recursors.map (·.constant.index)).map n.constant := by
      simp [List.map_map, Function.comp_def]
    rw [hrecN, e]
    exact List.Pairwise.map n.constant (fun a b hab e => hab (inj _ _ e)) (recursor_indices_nodup cert)
  have hgroups := parsed.groups
  have hlenM : shape.members.length = p.original.members.length := by
    have := congrArg List.length hgroups
    simpa using this
  have hlenR : shape.recs.length = p.recursors.length := by
    have := congrArg List.length hrecN
    simpa using this
  have hctors : shape.allCtors.map (·.1.name) = p.original.members.flatMap
      (fun m => m.ctors.map fun c => n.constant c.index) := by
    unfold ConLeche.BlockShape.allCtors
    rw [hgroups]
    simp [List.map_flatMap, Function.comp_def, List.flatMap_map, Constant.translate]
    rfl
  unfold ConLeche.targetRecPins
  rw [split_records]
  have hk : shape.k = p.original.members.length := hlenM
  have hc : (List.map (fun x => x.fst.name) shape.allCtors ==
      List.map (fun x => x.fst.name)
        (List.flatMap (fun m => List.map (fun c =>
          (c.translate n (familyFormals p.original.numUniverses), p.original.numParams, c.numFields)) m.ctors)
          p.original.members)) = true := by
    have : List.map (fun x => x.fst.name) shape.allCtors =
        List.map (fun x => x.fst.name)
          (List.flatMap (fun m => List.map (fun c =>
            (c.translate n (familyFormals p.original.numUniverses), p.original.numParams, c.numFields)) m.ctors)
            p.original.members) := by
      rw [hctors]
      simp [List.map_flatMap, Function.comp_def, Constant.translate]
    simp [this]
  simp only [h1, h2, h3, h4, if_true]
  rw [if_pos h5]
  simp [hk, hlenR, hc]
  rfl

private theorem formerNameEntry {p : PublicBlock} {m : Member} (mem : m ∈ p.original.members) :
    (m.former.index,m.former.name) ∈ (Declaration.nested p).constants := by
  obtain ⟨i,hit⟩ := List.getElem?_of_mem mem
  have entry : (⟨m.former,.former i,p.original.numUniverses⟩ : Entry) ∈ p.original.entries :=
    List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.mpr ⟨(m,i),List.mk_mem_zipIdx_iff_getElem?.mpr hit,rfl⟩))
  exact List.mem_map_of_mem (List.mem_append_left _ (List.mem_map_of_mem entry))

private theorem recursorNameEntry {p : PublicBlock} {m : Member} (mem : m ∈ p.original.members) :
    (m.recursor.index,m.recursor.name) ∈ (Declaration.nested p).constants := by
  obtain ⟨i,hit⟩ := List.getElem?_of_mem mem
  have entry : (⟨m.recursor,.recursor i,p.original.numUniverses+p.original.large.toNat⟩ : Entry) ∈
      p.original.entries :=
    List.mem_append_right _ (List.mem_map.mpr ⟨(m,i),List.mk_mem_zipIdx_iff_getElem?.mpr hit,rfl⟩)
  exact List.mem_map_of_mem (List.mem_append_left _ (List.mem_map_of_mem entry))

theorem historyNamesOriginalRec' {xs Γ p roles before hidden after}
    (h : Admits xs Γ) (seen : Declaration.nested p ∈ xs)
    (step : NestedPublication roles before hidden p after) (extra : List ConLeche.Name)
    {m : Member} (mem : m ∈ p.original.members) :
    (historyNames xs extra).constant m.recursor.index =
      ((historyNames xs extra).constant m.former.index).str "rec" := by
  rw [historyNamesNested h seen (recursorNameEntry mem) extra,
    historyNamesNested h seen (formerNameEntry mem) extra,(step.originalNames m mem).1]
  rfl

theorem historyNamesAuxRec' {xs Γ p roles before hidden after}
    (h : Admits xs Γ) (seen : Declaration.nested p ∈ xs)
    (step : NestedPublication roles before hidden p after) (extra : List ConLeche.Name)
    {i : Nat} {r : RecursorRecord} {first : Member}
    (auxAt : p.auxiliary[i]? = some r) (firstAt : p.original.members.head? = some first) :
    (historyNames xs extra).constant r.constant.index =
      ((historyNames xs extra).constant first.former.index).str ("rec_" ++ toString (i+1)) := by
  have here : (r.constant.index,r.constant.name) ∈ (Declaration.nested p).constants :=
    List.mem_map_of_mem (List.mem_append_right _ (List.mem_map_of_mem (List.mem_of_getElem? auxAt)))
  have firstMem := List.mem_of_getElem? (List.head?_eq_getElem?.symm.trans firstAt)
  rw [historyNamesNested h seen here extra,
    historyNamesNested h seen (formerNameEntry firstMem) extra,step.auxNames i r first auxAt firstAt]
  rfl

/-- **The recursor pins at the history's canonical names.** The original recursors are named after their
formers, the auxiliary ones after the first former and their position, and none takes a reserved name. -/
theorem targetRecPins_historyNames {xs : List Declaration} {Γ : Context} {roles before hidden p after}
    {extra : List ConLeche.Name} {shape : ConLeche.BlockShape}
    (history : Admits xs Γ) (seen : Declaration.nested p ∈ xs)
    (cert : NestedPublication roles before hidden p after)
    (read : ConLeche.readBlock p.original.numParams (records p (historyNames xs extra)) = .ok shape)
    (parsed : ParsedNested p (historyNames xs extra) shape) (majors : PublicMajors p) :
    ConLeche.targetRecPins (m := ConLeche.CheckM) shape (records p (historyNames xs extra)) = .ok () := by
  refine targetRecPins_of_records cert read parsed
    (fun i j e => historyNamesInjective history extra e) majors
    (fun m mem => historyNamesOriginalRec' history seen cert extra mem)
    (fun i a first ha hf => historyNamesAuxRec' history seen cert extra ha hf) ?_
  intro x hx
  have present : (x.constant.index, x.constant.name) ∈ (Declaration.nested p).constants := by
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨m, mem, rfl⟩ := List.mem_map.mp hx
      obtain ⟨i, hit⟩ := List.getElem?_of_mem mem
      have entry : (⟨m.recursor, .recursor i, p.original.numUniverses + p.original.large.toNat⟩ : Entry) ∈
          p.original.entries :=
        List.mem_append_right _ (List.mem_map.mpr ⟨(m, i), List.mk_mem_zipIdx_iff_getElem?.mpr hit, rfl⟩)
      exact List.mem_map_of_mem (List.mem_append_left _ (List.mem_map_of_mem entry))
    · exact List.mem_map_of_mem (List.mem_append_right _ (List.mem_map_of_mem hx))
  exact historyNamesNestedUnreservedRec history seen present extra

end VLean.TermAdmission.NestedPins
