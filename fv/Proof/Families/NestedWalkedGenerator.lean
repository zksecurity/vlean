import Proof.Families.NestedPublicRows
import Proof.Families.NestedLiteralRules

/-!
# The public generator over a walked datum

`NestedPublicGenerator.pubCtor` reads a class's constructor with the class's own literal
specialization `tyD` as both the declared and the walked telescope. The checker's `classCtorOf` opens
the FIRST recorded normal form `e0.ty` of the constructor, the walked datum, for the field kinds, and
reads `tyD` separately for the declared specialization. They can differ: a recursive field whose
type, instantiated at the class's parameters, contains a beta-redex has a reduced walked form.

* `pubGenWithData` takes the walked datum per class and constructor as input; the field kinds are
  `classFieldsOf` on its opening, the declared telescope stays the literal specialization.
* `RowRef` is the public row of a constructor against a reference telescope `T` (for the walked
  datum, `T = x.tyN`); `RowP` is the case `T = x.tyD`. The proofs of `NestedPublicRows` go through
  with the reference abstract: `classCtorOf_okRef`, and `classCtorOf_agreeN` for `T = x.tyN`, which
  needs no equation between `x.tyN` and `x.tyD`.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedWalkedGenerator
open ConLeche
open VLean.Families.NestedGeneratedRule (ER er_mkAppN er_abstract1 er_closeLams er_of_closed)
open VLean.FamilySoundness.NestedDatumIndependence
open VLean.FamilySoundness.NestedPublicGenerator
open VLean.FamilySoundness.NestedPublicRows
open VLean.FamilySoundness.NestedLiteralInference

/-! ## The generator input over a walked datum -/

/-- **A class's constructor with a given walked datum**: the field kinds read off the datum's
opening, the declared telescope the class's literal specialization. -/
def pubCtorWith (p : BlockShape) (rd : ClassRead) (M : TargetMajor) (c : Nat)
    (ctor : ConstantVal × Nat) (tyN : Expr) : Option ClassCtor := do
  let tyD ← instPisWith M.ds (targetCtorAt M ctor.1)
  let (_, ihs) ← (classMinorSlot (m := Except CheckError) rd c ctor.1.name).toOption
  let (fvs, _) ← openPisAtFvars ctor.2 tyN (p.nP + p.k)
  let kinds ← (classFieldsOf (m := Except CheckError) p ctor.1.name ihs 0 fvs).toOption
  pure ⟨ctor.1, ctor.2, kinds, tyD, tyN⟩

/-- The earlier reading is the case of the walked datum being the declared specialization. -/
theorem pubCtor_eq_with (p : BlockShape) (rd : ClassRead) (M : TargetMajor) (c : Nat)
    (ctor : ConstantVal × Nat) :
    pubCtor p rd M c ctor =
      (instPisWith M.ds (targetCtorAt M ctor.1)).bind fun tyD => pubCtorWith p rd M c ctor tyD := by
  unfold pubCtor pubCtorWith
  cases instPisWith M.ds (targetCtorAt M ctor.1) <;> simp

/-- Every class's constructors over the walked data, one datum per constructor, in class order. -/
def pubCtorsWith (p : BlockShape) (rd : ClassRead) (Ms : List TargetMajor)
    (data : List (List Expr)) : Option (List (List ClassCtor)) :=
  (List.range Ms.length).mapM fun c => do
    let M := Ms.getD c default
    let ds := data.getD c []
    if ds.length = M.ctors.length then
      (M.ctors.zip ds).mapM fun q => pubCtorWith p rd M c q.1 q.2
    else none

/-- **The public generator input over walked data.** The same function of the parsed block, its
parameters, the environment and the class reading as `pubGen`, plus one walked datum per class and
constructor. -/
def pubGenWithData (fe : FEnv) (p : BlockShape) (params : List Expr) (rd : ClassRead)
    (data : List (List Expr)) : Option ClassGen := do
  let Ms ← pubMajors fe p params rd
  let ctors ← pubCtorsWith p rd Ms data
  let formerTys ← Ms.mapM (pubFormerTy fe p)
  let g0 : ClassGen := ⟨p.nP, params, Ms, formerTys, rd.slots, ctors,
    structElimLevel p.elim p.large, []⟩
  let pre ← g0.prefixBinders
  pure { g0 with pre := pre }

/-- The walked datum of a constructor in a class's recorded table: its first entry's type. -/
def datumOf (nfs : List NestCtorNf) (ctor : Name) : Option Expr :=
  ((nfs.filter (·.ctor == ctor)).head?).map (·.ty)

/-- The walked data of the classes: per class, per constructor, from the class's table. -/
def walkedData (Ms : List TargetMajor) : Option (List (List Expr)) :=
  Ms.mapM fun M => M.ctors.mapM fun ctor => datumOf M.nfs ctor.1.name

theorem datumOf_of_filter {nfs : List NestCtorNf} {ctor : Name} {e0 : NestCtorNf}
    {es : List NestCtorNf} (h : nfs.filter (·.ctor == ctor) = e0 :: es) :
    datumOf nfs ctor = some e0.ty := by
  simp [datumOf, h]

/-! ## Rows against a reference telescope -/

/-- **A public row against a reference telescope `T`** (the walked datum `x.tyN`, or the declared
specialization `x.tyD`): the earlier `RowP` with the reference abstract. No equation between `x.tyN`
and `x.tyD` is involved. -/
structure RowRef (p : BlockShape) (g : ClassGen) (rd : ClassRead) (c : Nat) (x : ClassCtor)
    (T : ConLeche.Expr) (e : NestCtorNf) : Prop where
  ctor : e.ctor = x.cv.name
  tele : teleRelB (specsOf g x) (ER T) (ER e.ty) = true
  kinds : ∀ s ihs, classMinorSlot (m := CheckM) rd c x.cv.name = .ok (s, ihs) →
    ∃ fvs r, openPisAtFvars x.nF e.ty (p.nP + p.k) = some (fvs, r) ∧
      classFieldsOf (m := CheckM) p x.cv.name ihs 0 fvs = .ok x.kinds
  leaf : ∀ (i t tele : Nat), x.kinds.getD i .ordinary = .recursive t tele →
    ∃ bs l us, canonLeaf (p.nP + p.k) x.nF e.ty i tele = some (bs, l) ∧
      l.getAppFn = .const (g.cls.getD t default).ind us ∧
      (ConLeche.Expr.mkAppN (.const (g.cls.getD t default).ind us)
        (l.getAppArgs.take (g.cls.getD t default).nPc)).nestOcc p.memberNames 0 0 = true

/-- The earlier rows are the rows against the declared specialization. -/
theorem RowP.toRef {p : BlockShape} {g : ClassGen} {rd : ClassRead} {c : Nat} {x : ClassCtor}
    {e : NestCtorNf} (row : RowP p g rd c x e) : RowRef p g rd c x x.tyD e :=
  ⟨row.ctor, row.tele, row.kinds, row.leaf⟩

/-- A row against the walked datum of the public constructor is an equivalent datum, with no
equation between the walked and the declared telescope. -/
theorem datumAgree_of_rowN {p : BlockShape} {g : ClassGen} {rd : ClassRead} {c : Nat}
    {x : ClassCtor} {e : NestCtorNf} (row : RowRef p g rd c x x.tyN e) :
    DatumAgree g x { x with tyN := e.ty } :=
  datumAgree_of_teleRel row.tele

/-- One row's recursive field at the datum's variables, read against the
reference telescope `T`: its telescope and leaf, erased, and its leaf head. -/
theorem rowRef_field {p : BlockShape} {g : ClassGen} {rd : ClassRead} {c : Nat} {x : ClassCtor}
    {T : ConLeche.Expr} {e : NestCtorNf} (row : RowRef p g rd c x T e) {fvs : List ConLeche.Expr}
    (hfv : ∀ v ∈ fvs, ∃ i A, v = .fvar i A) (hcan : fvs.map ER = cfvs (p.nP + p.k) x.nF)
    (hlen : fvs.length = x.nF) {wsD : List ConLeche.Expr} (hD : targetPiDomsWith fvs T = some wsD)
    {j t tele : Nat} (hj : j < x.nF)
    (hk : x.kinds.getD j .ordinary = .recursive t tele) :
    ∃ f teleW leafW us bsD lD, ((targetPiDomsWith fvs e.ty).getD [])[j]? = some f ∧
      f.stripPis tele = some (teleW, leafW) ∧
      leafW.getAppFn = .const (g.cls.getD t default).ind us ∧
      (ER (wsD.getD j default)).stripPis tele = some (bsD, lD) ∧
      teleW.map ER = bsD ∧ (ER leafW).getAppFn = lD.getAppFn ∧
      leafW.getAppArgs.length = lD.getAppArgs.length ∧
      (leafW.getAppArgs.drop (g.cls.getD t default).nPc).map ER =
        lD.getAppArgs.drop (g.cls.getD t default).nPc ∧
      (ConLeche.Expr.mkAppN (.const (g.cls.getD t default).ind us)
        (leafW.getAppArgs.take (g.cls.getD t default).nPc)).nestOcc p.memberNames 0 0 = true := by
  have hss : fvs.length = (specsOf g x).length := by simp [specsOf, hlen]
  obtain ⟨hsome, hrel⟩ := piDoms_rel (specsOf g x) fvs _ _ hfv hss row.tele
  rw [hD] at hsome
  obtain ⟨wse, hwe⟩ : ∃ wse, targetPiDomsWith fvs e.ty = some wse := by
    cases h : targetPiDomsWith fvs e.ty <;> rw [h] at hsome <;> simp at hsome ⊢
  have hlD := NestedPublicRows.targetPiDomsWith_length _ _ _ hD
  have hle := NestedPublicRows.targetPiDomsWith_length _ _ _ hwe
  have hs : (specsOf g x)[j]? = some (some ((g.cls.getD t default).nPc, tele)) := by
    simp only [specsOf, List.getElem?_map, List.getElem?_range hj, Option.map_some, hk]
  have hfr := hrel wsD wse hD hwe j _ _ hs
  obtain ⟨bsD, lD, bsE, lE, h1, h2, h3, h4, h5, h6⟩ := fieldRelB_strip _ _ _ _ hfr
  -- the row's actual field and its erased strip
  have hfe : ((targetPiDomsWith fvs e.ty).getD [])[j]? = some (wse.getD j default) := by
    rw [hwe, Option.getD_some, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    rfl
  have hstr := er_stripPis tele (wse.getD j default)
  rw [h2] at hstr
  obtain ⟨⟨teleW, leafW⟩, hsW, hq⟩ : ∃ q, (wse.getD j default).stripPis tele = some q ∧
      (q.1.map ER, ER q.2) = (bsE, lE) := by
    cases h : (wse.getD j default).stripPis tele <;> rw [h] at hstr <;> simp at hstr
    exact ⟨_, rfl, by rw [hstr.1, hstr.2]⟩
  simp only [Prod.mk.injEq] at hq
  obtain ⟨hq1, hq2⟩ := hq
  -- the row's leaf reading at the canonical opening is this strip
  obtain ⟨bs, l, us, hcl, hhead, hocc⟩ := row.leaf j t tele hk
  have hcan' : canonLeaf (p.nP + p.k) x.nF e.ty j tele = some (bsE, lE) := by
    have := er_targetPiDomsWith fvs e.ty
    rw [hwe, hcan] at this
    simp only [canonLeaf, ← this, Option.map_some, bind, Option.bind]
    rw [getD_map_er (by omega), h2]
  rw [hcan'] at hcl
  simp only [Option.some.injEq, Prod.mk.injEq] at hcl
  obtain ⟨-, rfl⟩ := hcl
  have hheadW : leafW.getAppFn = .const (g.cls.getD t default).ind us := by
    apply er_eq_const
    rw [er_getAppFn, hq2, hhead]
  refine ⟨_, teleW, leafW, us, bsD, lD, hfe, hsW, hheadW, h1, by rw [hq1, h3], ?_, ?_, ?_, ?_⟩
  · rw [hq2, h4]
  · rw [← List.length_map (f := ER), ← er_getAppArgs, hq2, h5]
  · rw [List.map_drop, ← er_getAppArgs, hq2, h6]
  · rw [← nestOcc_er, er_mkAppN, List.map_take, ← er_getAppArgs, hq2]
    exact hocc

theorem classCtorOf_okRef {env : Env} {p : BlockShape} {formerTys : List ConLeche.Expr} {rd : ClassRead}
    {Ms : List TargetMajor} {g : ClassGen} {c : Nat} {x : ClassCtor} {e0 : NestCtorNf}
    {es : List NestCtorNf} {s : Nat} {ihs : List (Nat × Nat)} {T : ConLeche.Expr}
    (hE : (Ms.getD c default).nfs.filter (·.ctor == x.cv.name) = e0 :: es)
    (rows : ∀ e ∈ e0 :: es, RowRef p g rd c x T e)
    (hslot : classMinorSlot (m := CheckM) rd c x.cv.name = .ok (s, ihs))
    (hkl : x.kinds.length = x.nF)
    (hMs : MajorsAgree Ms g)
    (htyD : instPisWith (g.cls.getD c default).ds (targetCtorAt (g.cls.getD c default) x.cv) =
      some x.tyD)
    (rm : ∀ e ∈ e0 :: es, RowMatchLiteral env p formerTys g x e) :
    classCtorOf (pureOps .verified) env p formerTys rd Ms c (x.cv, x.nF) =
      .ok { x with tyN := e0.ty } := by
  have r0 := rows e0 List.mem_cons_self
  obtain ⟨fvs, r, hop, hks⟩ := r0.kinds s ihs hslot
  obtain ⟨hpd, hcan⟩ := open_piDoms _ _ _ _ _ hop
  obtain ⟨hlen, hfv⟩ := openPis_fvars _ _ _ _ _ hop
  have hm := matchInput_of_literal (Ms := Ms) hcan hMs rm
  have htyD' : instPisWith (Ms.getD c default).ds (targetCtorAt (Ms.getD c default) x.cv) =
      some x.tyD := by
    obtain ⟨-, hl, hd, -, -, -, hmem, -⟩ := majorsAgree_fields hMs c
    simp only [targetCtorAt, hl, hd, hmem]
    exact htyD
  -- the public telescope at the datum's variables
  have hss : fvs.length = (specsOf g x).length := by simp [specsOf, hlen]
  obtain ⟨hsome0, -⟩ := piDoms_rel (specsOf g x) fvs _ _ hfv hss r0.tele
  rw [hpd] at hsome0
  obtain ⟨wsD, hD⟩ : ∃ wsD, targetPiDomsWith fvs T = some wsD := by
    cases h : targetPiDomsWith fvs T <;> rw [h] at hsome0 <;> simp at hsome0 ⊢
  have hfields : classFieldsAgree (pureOps .verified) env p formerTys Ms fvs x.cv.name (e0 :: es) 0
      x.kinds = .ok () := by
    apply classFieldsAgree_ok
    intro j t tele hj
    have hk : x.kinds.getD j .ordinary = .recursive t tele := by
      rw [List.getD_eq_getElem?_getD, hj]; rfl
    have hjn : j < x.nF := by
      rw [← hkl]; exact (List.getElem?_eq_some_iff.mp hj).1
    simp only [Nat.zero_add]
    -- the datum's field
    obtain ⟨f0, teleB, leaf, us0, bsD, lD, hf0, hs0, hh0, hD0, ht0, hhe0, hl0, hi0, -⟩ :=
      rowRef_field r0 hfv hcan hlen hD hjn hk
    have hf0' : (fvs.getD j default).fvarTypeD = f0 := by
      rw [hpd] at hf0
      simp only [Option.getD_some, List.getElem?_map] at hf0
      rw [List.getD_eq_getElem?_getD]
      cases h : fvs[j]? <;> rw [h] at hf0 <;> simp at hf0
      rw [← hf0]; rfl
    refine ⟨teleB, leaf, by rw [hf0']; exact hs0, ?_, ?_⟩
    · simp only [classLeafAt, hh0, (majorsAgree_fields hMs t).1, beq_self_eq_true]
    · apply classNodesAgree_ok
      intro e he
      obtain ⟨f, teleW, leafW, us, bsD', lD', hf, hsW, hhW, hD', htW, hheW, hlW, hiW, hoW⟩ :=
        rowRef_field (rows e he) hfv hcan hlen hD hjn hk
      rw [hD0] at hD'
      simp only [Option.some.injEq, Prod.mk.injEq] at hD'
      obtain ⟨rfl, rfl⟩ := hD'
      refine ⟨f, hf, ?_⟩
      have hnPc := (majorsAgree_fields hMs t).2.2.2.1
      apply targetK53_ok (teleW := teleW) (leafW := leafW) (I := (g.cls.getD t default).ind)
        (us' := us) (us := us0)
      · rw [stripPis_length _ _ _ _ hs0]; exact hsW
      · exact htW.trans ht0.symm
      · exact hhW
      · exact hh0
      · rw [hlW, hl0]
      · rw [hnPc]; exact hiW.trans hi0.symm
      · rw [hnPc]; exact hoW
      · exact hm e he j t tele hk f teleW leafW us hf hsW hhW
  unfold classCtorOf
  simp only [hE, List.head?_cons, unwrapOr, hslot, hop, hks, hfields, htyD', bind, Except.bind,
    pure, Except.pure]

/-- **What `pubCtorWith` computed, read back**: the declared telescope is the literal specialization,
the minor slot and the kinds are read off the walked datum's opening. -/
theorem pubCtorWith_spec {p : BlockShape} {rd : ClassRead} {M : TargetMajor} {c : Nat}
    {ctor : ConstantVal × Nat} {tyN : Expr} {x : ClassCtor}
    (h : pubCtorWith p rd M c ctor tyN = some x) :
    x.cv = ctor.1 ∧ x.nF = ctor.2 ∧ x.tyN = tyN ∧
      instPisWith M.ds (targetCtorAt M ctor.1) = some x.tyD ∧
      ∃ s ihs fvs r, classMinorSlot (m := CheckM) rd c ctor.1.name = .ok (s, ihs) ∧
        openPisAtFvars ctor.2 tyN (p.nP + p.k) = some (fvs, r) ∧
        classFieldsOf (m := CheckM) p ctor.1.name ihs 0 fvs = .ok x.kinds := by
  unfold pubCtorWith at h
  simp only [bind] at h
  obtain ⟨tyD, h1, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨s, ihs⟩, h2, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨fvs, r⟩, h3, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ks, h4, h⟩ := Option.bind_eq_some_iff.mp h
  simp only [pure, Option.some.injEq] at h
  subst h
  refine ⟨rfl, rfl, rfl, h1, s, ihs, fvs, r, ?_, h3, ?_⟩
  · cases hh : classMinorSlot (m := Except CheckError) rd c ctor.1.name with
    | error e => simp [hh, Except.toOption] at h2
    | ok v => simp only [hh, Except.toOption, Option.some.injEq] at h2; subst h2; rfl
  · cases hh : classFieldsOf (m := Except CheckError) p ctor.1.name ihs 0 fvs with
    | error e => simp [hh, Except.toOption] at h4
    | ok v => simp only [hh, Except.toOption, Option.some.injEq] at h4; subst h4; rfl

/-- **The kinds clause of the first row, from the generator's own reading**: when the datum is the
row's own normal form, the row's opening is the one the kinds were read off. -/
theorem kinds_of_pubCtorWith {p : BlockShape} {rd : ClassRead} {M : TargetMajor} {c : Nat}
    {ctor : ConstantVal × Nat} {x : ClassCtor} {e0 : NestCtorNf}
    (h : pubCtorWith p rd M c ctor e0.ty = some x) :
    ∀ s ihs, classMinorSlot (m := CheckM) rd c x.cv.name = .ok (s, ihs) →
      ∃ fvs r, openPisAtFvars x.nF e0.ty (p.nP + p.k) = some (fvs, r) ∧
        classFieldsOf (m := CheckM) p x.cv.name ihs 0 fvs = .ok x.kinds := by
  obtain ⟨h1, h2, h3, -, s0, ihs0, fvs, r, hs, ho, hk⟩ := pubCtorWith_spec h
  intro s ihs hslot
  rw [h1] at hslot
  rw [hs] at hslot
  simp only [Except.ok.injEq, Prod.mk.injEq] at hslot
  obtain ⟨-, rfl⟩ := hslot
  refine ⟨fvs, r, ?_, ?_⟩
  · rw [h2]; exact ho
  · rw [h1]; exact hk

/-- With the datum the checker's own (`x.tyN = e0.ty`), `classCtorOf` returns the public
constructor itself. -/
theorem classCtorOf_eq_of_datum {env : Env} {p : BlockShape} {formerTys : List ConLeche.Expr}
    {rd : ClassRead} {Ms : List TargetMajor} {g : ClassGen} {c : Nat} {x : ClassCtor}
    {e0 : NestCtorNf} {es : List NestCtorNf} {s : Nat} {ihs : List (Nat × Nat)}
    (hE : (Ms.getD c default).nfs.filter (·.ctor == x.cv.name) = e0 :: es)
    (rows : ∀ e ∈ e0 :: es, RowRef p g rd c x x.tyN e)
    (hslot : classMinorSlot (m := CheckM) rd c x.cv.name = .ok (s, ihs))
    (hkl : x.kinds.length = x.nF) (hMs : MajorsAgree Ms g)
    (htyD : instPisWith (g.cls.getD c default).ds (targetCtorAt (g.cls.getD c default) x.cv) =
      some x.tyD)
    (rm : ∀ e ∈ e0 :: es, RowMatchLiteral env p formerTys g x e)
    (hN : x.tyN = e0.ty) :
    classCtorOf (pureOps .verified) env p formerTys rd Ms c (x.cv, x.nF) = .ok x := by
  rw [classCtorOf_okRef hE rows hslot hkl hMs htyD rm, ← hN]

/-- **The constructor stage at one class and constructor, with a walked datum.** The public
constructor carries the walked datum `x.tyN`; every row the class's selection keeps is a row against
it; `classCtorOf` accepts, returns the public constructor with the first row as its datum, and that
datum is an equivalent one. The declared specialization is read separately (`htyD`); nothing equates
it with `x.tyN`. -/
theorem classCtorOf_agreeN {env : Env} {p : BlockShape} {formerTys : List ConLeche.Expr}
    {rd : ClassRead} {Ms : List TargetMajor} {g : ClassGen} {c : Nat} {x : ClassCtor}
    {e0 : NestCtorNf} {es : List NestCtorNf} {s : Nat} {ihs : List (Nat × Nat)}
    (hE : (Ms.getD c default).nfs.filter (·.ctor == x.cv.name) = e0 :: es)
    (rows : ∀ e ∈ e0 :: es, RowRef p g rd c x x.tyN e)
    (hslot : classMinorSlot (m := CheckM) rd c x.cv.name = .ok (s, ihs))
    (hkl : x.kinds.length = x.nF) (hMs : MajorsAgree Ms g)
    (htyD : instPisWith (g.cls.getD c default).ds (targetCtorAt (g.cls.getD c default) x.cv) =
      some x.tyD)
    (rm : ∀ e ∈ e0 :: es, RowMatchLiteral env p formerTys g x e) :
    ∃ y, classCtorOf (pureOps .verified) env p formerTys rd Ms c (x.cv, x.nF) = .ok y ∧
      DatumAgree g x y :=
  ⟨_, classCtorOf_okRef hE rows hslot hkl hMs htyD rm,
    datumAgree_of_rowN (rows e0 List.mem_cons_self)⟩

end VLean.FamilySoundness.NestedWalkedGenerator
