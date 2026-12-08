import Proof.Families.NestedPublicGeneratorRename
import Proof.Families.NestedPublicWalkBridge
import Proof.Families.NestedLiteralMajors
import Proof.Legacy.NestedPublicCertificate
import Proof.Families.NestedLiteralRules

/-!
# The public class certificates, transported to the actual environment

The raw public certificate resolves each class key against a finite source view (`MajorLiteral`)
and types an outside class's parameters against the source typing view (`PinsLiteral`). Along a
globally injective constant map from the source names to the history's names, these become the
proof-side literal certificates of the actual stored environment, whose typing environment is a
separate target environment related to the source view by `InstRenamedLookups`. Only forward lookup
relations (`FamilyLookups`, `ConstructorsResolve`, `QuotAvoid`) are used; no equality of
environments or of their parameter-count functions is assumed.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace VLean.FamilySoundness.NestedPublicClassesRename
open ConLeche VLean.TermAdmission.PublicRename
  VLean.FamilySoundness.NestedGeneratorRename VLean.FamilySoundness.NestedLiteralRename
  VLean.FamilySoundness.NestedWalkNames VLean.FamilySoundness.NestedWalkContexts
  VLean.FamilySoundness.NestedLiteralWalkRename VLean.FamilySoundness.NestedPublicRows
  VLean.FamilySoundness.NestedPublicRowsRename VLean.FamilySoundness.NestedPublicGeneratorRename

section Classes
variable (c : Name → Name) (inj : Function.Injective c) {fe fe' : FEnv}
  (hF : FamilyLookups c fe.find? fe'.find?) (hR : ConstructorsResolve fe.find?)
  (hQ : QuotAvoid c fe.find?)
include inj hF hR hQ

/-- **A raw class resolution is an actual one** at the renamed shape, parameters and key. -/
theorem majorLiteral_rename {p : BlockShape} {params : List ConLeche.Expr} {key : ClassKey}
    {M : TargetMajor}
    (h : VLean.Core.Families.Nested.PublicCheck.MajorLiteral fe p params key M) :
    VLean.FamilySoundness.NestedLiteralMajors.MajorLiteral fe' (renameBlockShape c p)
      (params.map (renameExpr c id)) (renameClassKey c id key) (renameTargetMajor c id M) := by
  cases h with
  | member I us args t m member atMember levels parameters =>
    have hmem : (renameBlockShape c p).memberNames.findIdx? (· == c I) = some t := by
      rw [renameBlockShape_memberNames, findIdx_map_injective c inj]; exact member
    have hat : (renameBlockShape c p).members[t]? = some (renameMemberShape c m) := by
      simp [renameBlockShape, atMember]
    have hlev : us.map (renameLevel id) = (renameBlockShape c p).lps.map .param := by
      rw [renameBlockShape_lps, renameLevels_id, levels]
    have hpar : (args.map (renameExpr c id)).take (renameBlockShape c p).nP =
        (params.map (renameExpr c id)).take (renameBlockShape c p).nP := by
      rw [renameBlockShape_nP, ← List.map_take, ← List.map_take, parameters]
    have := VLean.FamilySoundness.NestedLiteralMajors.MajorLiteral.member (fe := fe')
      (p := renameBlockShape c p) (params := params.map (renameExpr c id)) (c I)
      (us.map (renameLevel id)) (args.map (renameExpr c id)) t (renameMemberShape c m) hmem hat hlev hpar
    simpa [renameClassKey, renameTargetMajor, renameMemberShape, renameBlockShape_nP,
      List.map_take, renameLevels_id] using this
  | outside I us args np ctors cv caps ty s notMember notQuot constructors arity scope nested
      stored literal inst sort sameLevel =>
    obtain ⟨caps', hstored, -, -, -⟩ := hF.former I cv caps stored
    have hmem : (renameBlockShape c p).memberNames.findIdx? (· == c I) = none := by
      rw [renameBlockShape_memberNames, findIdx_map_injective c inj]; exact notMember
    have hq : c I ≠ quotName := hQ I cv caps stored notQuot
    have hctors := targetCtorsOf_rename c inj hF hR constructors
    have htake : (args.map (renameExpr c id)).take np = (args.take np).map (renameExpr c id) := by
      rw [List.map_take]
    have hinst : instPisWith ((args.map (renameExpr c id)).take np)
        ((renameConstantVal c id cv).type.instantiateLevelParams (renameConstantVal c id cv).levelParams
          (us.map (renameLevel id))) = some (renameExpr c id ty) := by
      have := renameExpr_instPisWith c id (args.take np)
        (Expr.instantiateLevelParams cv.levelParams us cv.type)
      rw [inst] at this
      rw [htake]
      simp only [Option.map_some] at this
      simp only [renameConstantVal, List.map_id, renameLevels_id,
        ← renameExpr_instantiateLevelParams]
      exact this.symm
    have := VLean.FamilySoundness.NestedLiteralMajors.MajorLiteral.outside (fe := fe')
      (p := renameBlockShape c p) (params := params.map (renameExpr c id)) (c I)
      (us.map (renameLevel id)) (args.map (renameExpr c id)) np (ctors.map (renameCtor c))
      (renameConstantVal c id cv) caps' (renameExpr c id ty) s hmem hq hctors
      (by rw [htake]; simpa using arity)
      (by simpa only [htake, List.all_map, Function.comp_def, bvarB_rename, fvarB_rename,
            renameBlockShape_nP] using scope)
      (by simpa only [htake, List.any_map, Function.comp_def, renameBlockShape_memberNames,
            nestOcc_rename c inj] using nested)
      hstored (by rw [formerDefHeaded_rename]; exact literal) hinst
      (by rw [piBinders_snd_rename, sort]; simp [renameExpr, renameLevel_id])
      (by simpa [renameBlockShape] using sameLevel)
    refine (congrArg (fun M => VLean.FamilySoundness.NestedLiteralMajors.MajorLiteral fe'
      (renameBlockShape c p) (params.map (renameExpr c id))
      (renameClassKey c id ⟨I, us, args⟩) M) ?_).mp this
    unfold renameTargetMajor
    simp only [List.map_nil, piBinders_length_rename, htake]
    rfl

end Classes

section Pins
variable (c : Name → Name) {fe fe' : FEnv} (hF : FamilyLookups c fe.find? fe'.find?)
  {env : Env} (hI : InstRenamedLookups c env fe'.env)
include hF hI

/-- **A raw pin certificate is an actual one**: the parameters of an outside class are typed
literally against the family, at the target typing environment. -/
theorem pinsLiteral_rename {d : Nat} {M : TargetMajor}
    (h : VLean.Core.Families.Nested.PublicCheck.PinsLiteral fe env d M) :
    VLean.FamilySoundness.NestedLiteralMajors.PinsLiteral fe' d (renameTargetMajor c id M) := by
  intro hm
  have hm0 : M.member = none := hm
  obtain ⟨typed, cv, caps, stored, arity, literal, spine⟩ := h hm0
  obtain ⟨caps', hstored, -, -, -⟩ := hF.former M.ind cv caps stored
  refine ⟨?_, renameConstantVal c id cv, caps', hstored, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨a0, ha0, rfl⟩ := List.mem_map.mp ha
    obtain ⟨ty, hty⟩ := typed a0 ha0
    exact ⟨_, literalInferI_rename hI hty.toLiteral⟩
  · simpa [renameTargetMajor, renameConstantVal] using arity
  · rw [formerDefHeaded_rename]; exact literal
  · have := spineTypedI_rename hI spine.toSpineTyped
    simpa [renameTargetMajor, renameConstantVal, renameLevels_id,
      renameExpr_instantiateLevelParams] using this

end Pins

/-! ## The class reading -/

section Read
variable (c : Name → Name)

theorem piBinders_fst_rename (e : ConLeche.Expr) :
    (renameExpr c id e).piBinders.1 = e.piBinders.1.map (renameExpr c id) := by
  induction e with
  | forallE t b _ ihb => simp [renameExpr, Expr.piBinders, ihb]
  | _ => simp [renameExpr, Expr.piBinders]

/-- The inductive hypothesis of a field of a minor premise, as `classReadMinor` reads it. -/
def lastFvarIdx (d t : Nat) (a : ConLeche.Expr) : Option (Nat × Nat) :=
  match a.getAppFn with
  | .fvar f _ => if d ≤ f then some (f - d, t) else none
  | _ => none

def ihOfFv (nP : Nat) (motPos : List Nat) (d : Nat) (x : ConLeche.Expr) : Option (Nat × Nat) :=
  match x.fvarTypeD.piResult.getAppFn with
  | .fvar p' _ =>
    match classOfMotiveVar nP motPos p' with
    | some t =>
      match x.fvarTypeD.piResult.getAppArgs.getLast? with
      | some a => lastFvarIdx d t a
      | none => none
    | none => none
  | _ => none

theorem lastFvarIdx_rename (d t : Nat) (a : ConLeche.Expr) :
    lastFvarIdx d t (renameExpr c id a) = lastFvarIdx d t a := by
  unfold lastFvarIdx
  rw [renameExpr_getAppFn]
  cases a.getAppFn <;> simp [renameExpr]

theorem ihOfFv_rename (nP : Nat) (motPos : List Nat) (d : Nat) (x : ConLeche.Expr) :
    ihOfFv nP motPos d (renameExpr c id x) = ihOfFv nP motPos d x := by
  unfold ihOfFv
  rw [← renameExpr_fvarTypeD, renameExpr_piResult, renameExpr_getAppFn, renameExpr_getAppArgs,
    List.getLast?_map]
  cases hh : x.fvarTypeD.piResult.getAppFn <;> simp [renameExpr]
  rename_i i ty
  cases hc : classOfMotiveVar nP motPos i <;> simp
  cases hl : x.fvarTypeD.piResult.getAppArgs.getLast? <;> simp [lastFvarIdx_rename]

/-- The slot a minor premise's opening reads. -/
def minorOf (nP : Nat) (motPos : List Nat) (d : Nat) (fvs : List ConLeche.Expr)
    (concl : ConLeche.Expr) : Option ClassSlot :=
  match concl.getAppFn with
  | .fvar p _ =>
    match classOfMotiveVar nP motPos p with
    | some cc =>
      match concl.getAppArgs.getLast? with
      | some a =>
        match a.getAppFn with
        | .const C _ =>
          some (.minor cc C ((List.range fvs.length).filterMap fun q =>
            ihOfFv nP motPos d (fvs.getD q default)))
        | _ => none
      | none => none
    | none => none
  | _ => none

theorem classReadMinor_eq (nP : Nat) (motPos : List Nat) (d : Nat) (dom : ConLeche.Expr) :
    classReadMinor nP motPos d dom =
      (openPisAtFvars dom.piBinders.1.length dom d).bind fun q => minorOf nP motPos d q.1 q.2 := by
  unfold classReadMinor
  dsimp only
  cases openPisAtFvars dom.piBinders.1.length dom d with
  | none => rfl
  | some q =>
    obtain ⟨fvs, concl⟩ := q
    simp only [Option.bind_some, minorOf]
    cases hf : concl.getAppFn <;> simp only [hf, bind, Option.bind, pure]
    rename_i p ty
    cases hc : classOfMotiveVar nP motPos p <;> simp only [hc]
    cases hl : concl.getAppArgs.getLast? <;> simp only [hl]
    rename_i a
    cases ha : a.getAppFn <;> simp only [ha]
    rfl

theorem minorOf_rename (nP : Nat) (motPos : List Nat) (d : Nat) (fvs : List ConLeche.Expr)
    (concl : ConLeche.Expr) :
    minorOf nP motPos d (fvs.map (renameExpr c id)) (renameExpr c id concl) =
      (minorOf nP motPos d fvs concl).map (renameClassSlot c id) := by
  unfold minorOf
  rw [renameExpr_getAppFn, renameExpr_getAppArgs, List.getLast?_map]
  cases hfn : concl.getAppFn <;> try simp [renameExpr]
  rename_i p ty
  cases hc : classOfMotiveVar nP motPos p <;> simp
  rename_i cc
  cases hl : concl.getAppArgs.getLast? <;> simp
  rename_i a
  rw [renameExpr_getAppFn]
  cases ha : a.getAppFn <;> try simp [renameExpr]
  rename_i C us
  simp only [renameExpr, renameClassSlot, Option.map_some, List.length_map, Option.some.injEq,
    ClassSlot.minor.injEq, true_and, and_true]
  apply filterMap_congr'
  intro q _
  have := getD_map_default (renameExpr c id) (rename_default c) fvs q
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map] at this ⊢
  rw [this, ihOfFv_rename]

theorem classReadMinor_rename (nP : Nat) (motPos : List Nat) (d : Nat) (dom : ConLeche.Expr)
    (sl : ClassSlot) (h : classReadMinor nP motPos d dom = some sl) :
    classReadMinor nP motPos d (renameExpr c id dom) = some (renameClassSlot c id sl) := by
  rw [classReadMinor_eq] at h ⊢
  rw [piBinders_length_rename]
  cases ho : openPisAtFvars dom.piBinders.1.length dom d with
  | none => rw [ho] at h; exact nomatch h
  | some q =>
    rw [ho] at h
    simp only [Option.bind_some] at h
    rw [openPis_rename c _ dom d ho]
    simp only [Option.bind_some]
    rw [minorOf_rename, h]
    rfl

/-- The slot a prefix binder reads. -/
def slotOf (nPc : Name → Nat) (np : Nat) (motPos : List Nat) (d : Nat) (dom : ConLeche.Expr) :
    Option ClassSlot :=
  match dom.piResult with
  | .sort _ =>
    match dom.piBinders.1.getLast? with
    | some mdom =>
      match mdom.getAppFn with
      | .const I us => some (ClassSlot.motive ⟨I, us, mdom.getAppArgs.take (nPc I)⟩)
      | _ => none
    | none => none
  | _ => classReadMinor np motPos d dom

def nextMot (motPos : List Nat) (d np : Nat) : Option ClassSlot → List Nat
  | some (.motive _) => motPos ++ [d - np]
  | _ => motPos

theorem classReadSlots_succ (nPc : Name → Nat) (np n : Nat) (motPos : List Nat) (d : Nat)
    (dom body : ConLeche.Expr) :
    classReadSlots nPc np (n + 1) motPos d (.forallE dom body) =
      (slotOf nPc np motPos d dom).bind fun slot =>
        (classReadSlots nPc np n (nextMot motPos d np (some slot)) (d + 1)
          (body.instantiate1 (.fvar d dom))).map (slot :: ·) := by
  rw [classReadSlots]
  unfold slotOf
  cases hd : dom.piResult with
  | sort u =>
    simp only [bind, Option.bind]
    cases hl : dom.piBinders.1.getLast? with
    | none => simp [hl]
    | some mdom =>
      cases hf : mdom.getAppFn <;> simp [nextMot, hl, hf]
      cases classReadSlots nPc np n (motPos ++ [d - np]) (d + 1) (body.instantiate1 (.fvar d dom)) <;> rfl
  | _ =>
    cases hm : classReadMinor np motPos d dom with
    | none => simp [bind, Option.bind, hd, hm]
    | some sl =>
      cases sl with
      | motive k =>
        simp [nextMot, bind, Option.bind, hd, hm]
        cases classReadSlots nPc np n (motPos ++ [d - np]) (d + 1) (body.instantiate1 (.fvar d dom)) <;> rfl
      | minor cc C ihs =>
        simp [nextMot, bind, Option.bind, hd, hm]
        cases classReadSlots nPc np n motPos (d + 1) (body.instantiate1 (.fvar d dom)) <;> rfl

theorem slotOf_rename (nPc nPc' : Name → Nat) (np : Nat) (motPos : List Nat) (d : Nat)
    (dom : ConLeche.Expr) (sl : ClassSlot) (h : slotOf nPc np motPos d dom = some sl)
    (hagree : ∀ key, sl = .motive key → nPc' (c key.ind) = nPc key.ind) :
    slotOf nPc' np motPos d (renameExpr c id dom) = some (renameClassSlot c id sl) := by
  unfold slotOf at h ⊢
  rw [renameExpr_piResult]
  cases hd : dom.piResult with
  | sort u =>
    rw [hd] at h
    simp only [renameExpr, renameLevel_id]
    rw [piBinders_fst_rename, List.getLast?_map]
    cases hl : dom.piBinders.1.getLast? with
    | none => simp [hl] at h
    | some mdom =>
      simp only [hl, Option.map_some] at h ⊢
      rw [renameExpr_getAppFn]
      cases hf : mdom.getAppFn with
      | const I us =>
        simp only [hf] at h ⊢
        simp only [Option.some.injEq] at h
        subst h
        have := hagree _ rfl
        simp only [renameExpr, renameClassSlot, renameClassKey, renameLevels_id, this,
          renameExpr_getAppArgs, List.map_take]
      | _ => simp [hf] at h
  | _ =>
    rw [hd] at h
    all_goals first
      | (simp only [renameExpr]; exact classReadMinor_rename c np motPos d dom sl h ▸ rfl)
      | skip

theorem nextMot_rename (motPos : List Nat) (d np : Nat) (sl : ClassSlot) :
    nextMot motPos d np (some (renameClassSlot c id sl)) = nextMot motPos d np (some sl) := by
  cases sl <;> rfl

theorem classReadSlots_rename (nPc nPc' : Name → Nat) (np : Nat) :
    ∀ (n : Nat) (motPos : List Nat) (d : Nat) (e : ConLeche.Expr) (slots : List ClassSlot),
      classReadSlots nPc np n motPos d e = some slots →
      (∀ sl ∈ slots, ∀ key, sl = .motive key → nPc' (c key.ind) = nPc key.ind) →
      classReadSlots nPc' np n motPos d (renameExpr c id e) =
        some (slots.map (renameClassSlot c id))
  | 0, motPos, d, e, slots, h, _ => by
    simp only [classReadSlots, Option.some.injEq] at h
    subst h; rfl
  | n + 1, motPos, d, e, slots, h, hagree => by
    cases e with
    | forallE dom body =>
      rw [classReadSlots_succ] at h
      simp only [renameExpr]
      rw [classReadSlots_succ]
      cases hs : slotOf nPc np motPos d dom with
      | none => rw [hs] at h; simp at h
      | some sl =>
        rw [hs] at h
        simp only [Option.bind_some] at h
        cases hr : classReadSlots nPc np n (nextMot motPos d np (some sl)) (d + 1)
            (body.instantiate1 (.fvar d dom)) with
        | none => rw [hr] at h; simp at h
        | some rest =>
          rw [hr] at h
          simp only [Option.map_some, Option.some.injEq] at h
          subst h
          have hs' := slotOf_rename c nPc nPc' np motPos d dom sl hs
            (hagree sl List.mem_cons_self)
          have ih := classReadSlots_rename nPc nPc' np n (nextMot motPos d np (some sl)) (d + 1)
            (body.instantiate1 (.fvar d dom)) rest hr
            (fun sl' hsl' => hagree sl' (List.mem_cons_of_mem _ hsl'))
          rw [hs']
          simp only [Option.bind_some]
          rw [renameExpr_instantiate1] at ih
          simp only [renameExpr] at ih
          rw [nextMot_rename, ih]
          simp
    | _ => simp [classReadSlots] at h

theorem motPos_rename (slots : List ClassSlot) :
    ((List.range (slots.map (renameClassSlot c id)).length).filter fun s =>
      match (slots.map (renameClassSlot c id))[s]? with | some (.motive _) => true | _ => false) =
    (List.range slots.length).filter fun s =>
      match slots[s]? with | some (.motive _) => true | _ => false := by
  rw [List.length_map]
  apply List.filter_congr
  intro s _
  rw [List.getElem?_map]
  cases hs : slots[s]? with
  | none => rfl
  | some sl => cases sl <;> rfl

def motPosOf (slots : List ClassSlot) : List Nat :=
  (List.range slots.length).filter fun s =>
    match slots[s]? with | some (.motive _) => true | _ => false

def recClassOf (nP : Nat) (motPos : List Nat) (rc : RecShape) : Option Nat := do
  let (_, concl) ← openPisAtFvars (rc.mI + 1) rc.cvR.type 0
  let .fvar q _ := concl.getAppFn | none
  classOfMotiveVar nP motPos q

theorem classRead_eq (nP : Nat) (nPc : Name → Nat) (recs : List RecShape) :
    classRead nP nPc recs = (do
      let rc0 ← recs.head?
      let (_, body) ← openPisAtFvars nP rc0.cvR.type 0
      let slots ← classReadSlots nPc nP (rc0.rP - nP) [] nP body
      let recCls ← recs.mapM (recClassOf nP (motPosOf slots))
      pure ⟨slots, recCls⟩) := rfl

theorem motPosOf_rename (slots : List ClassSlot) :
    motPosOf (slots.map (renameClassSlot c id)) = motPosOf slots := motPos_rename c slots

theorem recClassOf_rename (nP : Nat) (motPos : List Nat) (rc : RecShape) :
    recClassOf nP motPos (renameRecShape c rc) = recClassOf nP motPos rc := by
  unfold recClassOf
  simp only [renameRecShape, renameConstantVal]
  cases ho : openPisAtFvars (rc.mI + 1) rc.cvR.type 0 with
  | none =>
    have := renameExpr_openPisAtFvars c id (rc.mI + 1) rc.cvR.type 0
    rw [ho] at this
    simp only [Option.map_none] at this
    simp [← this]
  | some q =>
    rw [openPis_rename c _ _ _ ho]
    simp only [bind, Option.bind]
    rw [renameExpr_getAppFn]
    cases hf : q.2.getAppFn <;> simp [renameExpr]

theorem mapM_recs_rename (nP : Nat) (motPos : List Nat) :
    ∀ recs : List RecShape, (recs.map (renameRecShape c)).mapM (recClassOf nP motPos) =
      recs.mapM (recClassOf nP motPos)
  | [] => rfl
  | rc :: rest => by
    simp only [List.map_cons, List.mapM_cons, recClassOf_rename, mapM_recs_rename nP motPos rest]

theorem classRead_rename (p : BlockShape) (nPc nPc' : Name → Nat) (rd : ClassRead)
    (h : classRead p.nP nPc p.recs = some rd)
    (hagree : ∀ key ∈ rd.classes, nPc' (c key.ind) = nPc key.ind) :
    classRead (renameBlockShape c p).nP nPc' (renameBlockShape c p).recs =
      some (renameClassRead c rd) := by
  rw [classRead_eq] at h ⊢
  have hrecs : (renameBlockShape c p).recs = p.recs.map (renameRecShape c) := rfl
  rw [hrecs, List.head?_map]
  simp only [bind, Option.bind] at h ⊢
  cases hh : p.recs.head? with
  | none => rw [hh] at h; exact nomatch h
  | some rc0 =>
    rw [hh] at h
    simp only [Option.map_some] at h ⊢
    cases ho : openPisAtFvars p.nP rc0.cvR.type 0 with
    | none => rw [ho] at h; exact nomatch h
    | some q =>
      obtain ⟨fvs, body⟩ := q
      rw [ho] at h
      simp only at h
      have ho' : openPisAtFvars (renameBlockShape c p).nP (renameRecShape c rc0).cvR.type 0 =
          some (fvs.map (renameExpr c id), renameExpr c id body) :=
        openPis_rename c _ _ _ ho
      rw [ho']
      simp only
      cases hs : classReadSlots nPc p.nP (rc0.rP - p.nP) [] p.nP body with
      | none => rw [hs] at h; exact nomatch h
      | some slots =>
        rw [hs] at h
        simp only at h
        cases hrc : p.recs.mapM (recClassOf p.nP (motPosOf slots)) with
        | none => rw [hrc] at h; exact nomatch h
        | some recCls =>
          rw [hrc] at h
          simp only [pure, Option.some.injEq] at h
          subst h
          have hag : ∀ sl ∈ slots, ∀ key, sl = ClassSlot.motive key →
              nPc' (c key.ind) = nPc key.ind := by
            intro sl hsl key hk
            subst hk
            apply hagree
            exact List.mem_filterMap.mpr ⟨.motive key, hsl, rfl⟩
          have hs' := classReadSlots_rename c nPc nPc' p.nP _ [] p.nP body slots hs hag
          have hrP : (renameRecShape c rc0).rP - (renameBlockShape c p).nP = rc0.rP - p.nP := rfl
          rw [hrP]
          simp only [renameBlockShape_nP] at hs' ⊢
          rw [hs']
          simp only
          rw [motPosOf_rename, mapM_recs_rename, hrc]
          rfl

end Read

section NPc
variable (c : Name → Name) (inj : Function.Injective c) {fe fe' : FEnv}
  (hF : FamilyLookups c fe.find? fe'.find?)

theorem contains_of_findIdx {l : List Name} {I : Name} {t : Nat}
    (h : l.findIdx? (· == I) = some t) : l.contains I = true := by
  obtain ⟨hlt, hp, -⟩ := List.findIdx?_eq_some_iff_getElem.mp h
  apply List.contains_iff_mem.mpr
  have : l[t] = I := by simpa using hp
  exact this ▸ List.getElem_mem hlt

theorem not_contains_of_findIdx {l : List Name} {I : Name}
    (h : l.findIdx? (· == I) = none) : l.contains I = false := by
  have := List.findIdx?_eq_none_iff.mp h
  apply Bool.eq_false_iff.mpr
  intro hc
  have hm := List.contains_iff_mem.mp hc
  have := this I hm
  simp at this

include inj hF in
/-- A resolved class head has the same parameter count at the target. -/
theorem classNPcOf_rename
    {p : BlockShape} {params : List ConLeche.Expr} {key : ClassKey} {M : TargetMajor}
    (h : VLean.Core.Families.Nested.PublicCheck.MajorLiteral fe p params key M) :
    classNPcOf (renameBlockShape c p) fe' (c key.ind) = classNPcOf p fe key.ind := by
  cases h with
  | member I us args t m member atMember levels parameters =>
    have h1 := contains_of_findIdx member
    have h2 : (renameBlockShape c p).memberNames.contains (c I) = true := by
      rw [renameBlockShape_memberNames, contains_map_injective c inj]; exact h1
    unfold classNPcOf
    rw [h1, h2]
    simp [renameBlockShape_nP]
  | outside I us args np ctors cv caps ty s notMember notQuot constructors arity scope nested
      stored literal inst sort sameLevel =>
    have h1 := not_contains_of_findIdx notMember
    have h2 : (renameBlockShape c p).memberNames.contains (c I) = false := by
      rw [renameBlockShape_memberNames, contains_map_injective c inj]; exact h1
    obtain ⟨caps', hstored, -, -, hnp⟩ := hF.former I cv caps stored
    unfold classNPcOf
    rw [h1, h2]
    simp [stored, hstored, hnp]


include inj hF in
/-- **The class reading transports**, given a positive resolution of every class it reads: the
renamed block reads the renamed classes off its renamed recursors. The parameter-count function of
the target needs to agree with the source's only at the class heads, which the resolutions give. -/
theorem classRead_rename_of_majors {p : BlockShape} {params : List ConLeche.Expr} {rd : ClassRead}
    (read : classRead p.nP (classNPcOf p fe) p.recs = some rd)
    (majors : ∀ key ∈ rd.classes, ∃ key' M, key'.ind = key.ind ∧
      VLean.Core.Families.Nested.PublicCheck.MajorLiteral fe p params key' M) :
    classRead (renameBlockShape c p).nP (classNPcOf (renameBlockShape c p) fe')
      (renameBlockShape c p).recs = some (renameClassRead c rd) :=
  classRead_rename c p _ _ rd read (fun key hk => by
    obtain ⟨key', M, hind, hM⟩ := majors key hk
    rw [← hind]
    exact classNPcOf_rename c inj hF hM)

end NPc


end VLean.FamilySoundness.NestedPublicClassesRename
