/- The helper points over `BitVec` and `UInt32`: `BitVec.toFin` at 327, `BitVec.toNat` at 328, `BitVec.ofNatLT` at 329,
`UInt32.size` at 330, `UInt32.toBitVec` at 331 and `UInt32.toNat` at 332. -/
import Proof.TermAdmission.NatWitnessUInt32

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace VLean.TermAdmission.NatWitnessBitVecOps
open Core Core.Admission Core.Families Core.Families.Example CoreSoundness
open Core.Recursive (baseFull)
open Core.Families.Example.Natural (N)
open NatAddWitness.PProdBlock (piAt publishedType)
open NatLeFamily (constAt fvarChecked)
open CoreSoundness.IotaWitness (spine)
open NatDec (ltApp)
open NatWitnessBitVec (powTwo finPow atN n0 PowSlots powTyped typeX typeAtN typeNatAt typeN0)

private abbrev one : Level := .succ .zero
private def bvc : Expr := .const 280 []
private def bvName : ConLeche.Name := .str .anonymous "BitVec"

/-- What the `BitVec` family publishes that the projection reads. -/
structure BvSlots (G : Context) : Prop where
  nat : G.1.constType 0 0 (.sort one) 0
  data : G.2.indData 280 1 0 1 0
  parent : G.2.ctorOf 293 280 0
  fields : G.2.ctorData 293 1 1 0
  universes : G.2.universeCount 280 = 0
  former : G.1.constType 280 0 NatWitnessBitVec.formerType 0
  ctor : G.1.constType 293 0 NatWitnessBitVec.ctorType 0

theorem BvSlots.published (roles : Roles) (G : Context) (nat : G.1.constType 0 0 (.sort one) 0) :
    BvSlots (published roles G NatWitnessBitVec.block) :=
  ⟨.inl nat,.inr ⟨NatWitnessBitVec.member,.head _,rfl,rfl,rfl,rfl,rfl⟩,
    .inr ⟨NatWitnessBitVec.member,.head _,NatWitnessBitVec.ctor,rfl,rfl,rfl⟩,
    .inr ⟨NatWitnessBitVec.member,.head _,NatWitnessBitVec.ctor,.head _,rfl,rfl,rfl⟩,rfl,
    publishedType roles G NatWitnessBitVec.block.entries NatWitnessBitVec.fe (.head _),
    publishedType roles G NatWitnessBitVec.block.entries NatWitnessBitVec.ce (.tail _ (.head _))⟩

theorem BvSlots.point {G : Context} (s : BvSlots G) {p : Point} (off : p.index ≠ 280) :
    BvSlots (publishPoint G p) := by
  refine ⟨.inl s.nat,s.data,s.parent,s.fields,?_,.inl s.former,.inl s.ctor⟩
  change (if 280 = p.index then p.universes else G.2.universeCount 280) = 0
  rw [ite_eq_right (Ne.symm off),s.universes]

/-! `BitVec.toFin` at slot 327. -/

def toFinType : Expr := .pi N (.pi (.app bvc (.bvar 0)) (finPow (.bvar 1)))
def toFinValue : Expr := .lam N (.lam (.app bvc (.bvar 0)) (.proj 280 0 (.bvar 0)))
def toFinName : ConLeche.Name := bvName.str "toFin"
def toFinPoint : Point := ⟨327,toFinName,0,toFinType,.definition toFinValue⟩

section ToFin
variable {G : Context}

theorem toFinProjection (s : BvSlots G) :
    Core.Check G.1 G.2 (.proj 280 0 (.fvar 1 atN)) (finPow n0) := by
  have f : Core.Infer G.1 G.2 NatWitnessBitVec.F NatWitnessBitVec.formerType :=
    baseFull (.infer_const _ _ 0 _ _ _ rfl s.former (.linsts_skip _ _ rfl rfl) ⟨rfl,rfl⟩)
  have a := appInfer (Γ := G) (x := n0) (A := N) (B := .sort one) f rfl (by decide) ⟨rfl,rfl⟩
  refine Recursive.deriveFull (.core (.check_proj _ _ _ _ ?_ ⟨rfl,rfl⟩))
  refine ⟨atN,atN,NatWitnessBitVec.ctorType,NatWitnessBitVec.ctorType,293,1,0,0,[],[n0],[],[],s.universes.symm,
    by decide,s.parent,IotaWitness.spine 280 [] [n0],rfl,.linsts_skip _ _ rfl rfl,
    baseFull (.check_fvar _ _ ⟨rfl,rfl⟩),.inl rfl,s.data,s.fields,s.ctor,?_,
    rfl,NatWitnessBitVec.formerType,0,1,one,s.former,.inl ⟨.pi_tail_step _ _ _ _ (.pi_tail_nil _),rfl⟩⟩
  apply ProjectionRows.Result.proj_result_data (finPow n0) atN
  · exact ⟨_,one,a,.inl rfl,rfl⟩
  · exact .proj_cursor_param [] n0 N (.pi (finPow (.bvar 0)) (.app NatWitnessBitVec.F (.bvar 1)))
      (.pi (finPow n0) atN) .proj_cursor_nil (show ([] : List Expr).length < 1 from Nat.one_pos)
      (plugCorrect [n0] rfl (.pi (finPow (.bvar 0)) (.app NatWitnessBitVec.F (.bvar 1))) 0 (by decide))

local macro "opScope" : tactic => `(tactic|
  simp [Example.agrees,Example.bind,N,n0,atN,bvc,finPow,powTwo,NatWitnessBitVec.F,NatWitnessBitVec.Fn,apps,Expr.lbr])

theorem toFinFormed (s : BvSlots G) (p : PowSlots G) (fin : G.1.constType 289 0 NatWitnessFin.formerType 0) : ∃ w, HasSort G toFinType w := by
  have self := piAt (Γ := G) (d := 1) (A := atN) (B := finPow n0) (k := one) (typeAtN s.former)
    (typeX fin (powTyped p)) (.limax_same _)
    (by simp [Expr.fvb,Example.bind,atN,n0,N,finPow,powTwo,apps,NatWitnessBitVec.F,NatWitnessBitVec.Fn] <;> decide)
    (by simp [Expr.lbr,Example.bind,atN,n0,N,finPow,powTwo,apps,NatWitnessBitVec.F,NatWitnessBitVec.Fn] <;> decide)
    (by simp [Example.plug,Example.bind,atN,n0,N,finPow,powTwo,apps,NatWitnessBitVec.F,NatWitnessBitVec.Fn])
    (by simp [Expr.lbr,Example.bind,atN,n0,N,finPow,powTwo,apps,NatWitnessBitVec.F,NatWitnessBitVec.Fn] <;> decide)
  exact ⟨_,_,piAt (Γ := G) (d := 0) (A := N) (k := one) (typeNatAt p.nat) self (.limax_same _)
    (by decide) (by decide) rfl rfl,.inl rfl⟩

theorem toFinChecked (s : BvSlots G) : Core.Check G.1 G.2 toFinValue toFinType := by
  open EqualityElimination in
  have body := lamCheck (Γ := G) (D := atN) (d := 1) (b := .proj 280 0 (.bvar 0)) (T := finPow n0) (l := one)
    (typeAtN s.former) (toFinProjection s) (by decide) ⟨rfl,rfl⟩ (by opScope) (by decide)
  exact EqualityElimination.lamCheck (Γ := G) (D := N) (d := 0)
    (b := .lam (.app bvc (.bvar 0)) (.proj 280 0 (.bvar 0))) (T := .pi atN (finPow n0)) (l := one)
    (constAt s.nat rfl rfl rfl) body (by decide) ⟨rfl,rfl⟩ (by opScope) (by decide)

theorem toFinStep {G : Context} {auth : Point → Prop} (s : BvSlots G) (p : PowSlots G)
    (fin : G.1.constType 289 0 NatWitnessFin.formerType 0) (fresh : Fresh G 327)
    (matched : auth toFinPoint) : PointStep auth G toFinPoint (publishPoint G toFinPoint) := by
  obtain ⟨w,formed⟩ := toFinFormed s p fin
  refine .admit fresh matched ⟨rfl,rfl,by decide⟩ w formed ?_ (fun _ h => nomatch h)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by decide⟩,toFinType,toFinChecked s,.inl rfl⟩

end ToFin

theorem toFin_published (G : Context) : (publishPoint G toFinPoint).1.constType 327 0 toFinType 0 :=
  .inr ⟨rfl,rfl,rfl⟩

/-! `BitVec.toNat` at slot 328. -/

def toNatType : Expr := .pi N (.pi (.app bvc (.bvar 0)) N)
def toNatValue : Expr :=
  .lam N (.lam (.app bvc (.bvar 0))
    (.app (.app (.const 292 []) (powTwo (.bvar 1))) (.app (.app (.const 327 []) (.bvar 1)) (.bvar 0))))
def toNatName : ConLeche.Name := bvName.str "toNat"
def toNatPoint : Point := ⟨328,toNatName,0,toNatType,.definition toNatValue⟩

/-- What `BitVec.toNat` reads: the `BitVec` former, `Fin.val`, `BitVec.toFin` and the typed `2 ^ n`. -/
structure ToNatSlots (G : Context) : Prop where
  pow : PowSlots G
  fin : G.1.constType 289 0 NatWitnessFin.formerType 0
  finVal : G.1.constType 292 0 NatWitnessFin.projType 0
  bv : G.1.constType 280 0 NatWitnessBitVec.formerType 0
  toFin : G.1.constType 327 0 toFinType 0

section ToNat
variable {G : Context}

local macro "tnScope" : tactic => `(tactic|
  simp [Example.agrees,Example.bind,N,n0,atN,bvc,finPow,powTwo,NatWitnessBitVec.F,NatWitnessBitVec.Fn,apps,Expr.lbr])

theorem toNatFormed (s : ToNatSlots G) : ∃ w, HasSort G toNatType w := by
  have self := piAt (Γ := G) (d := 1) (A := atN) (B := N) (k := one) (typeAtN s.bv)
    (typeNatAt s.pow.nat) (.limax_same _)
    (by simp [Expr.fvb,Example.bind,atN,n0,N,NatWitnessBitVec.F] <;> decide)
    (by simp [Expr.lbr,Example.bind,atN,n0,N,NatWitnessBitVec.F] <;> decide)
    (by simp [Example.plug,Example.bind,atN,n0,N,NatWitnessBitVec.F])
    (by simp [Expr.lbr,Example.bind,atN,n0,N,NatWitnessBitVec.F] <;> decide)
  exact ⟨_,_,piAt (Γ := G) (d := 0) (A := N) (k := one) (typeNatAt s.pow.nat) self (.limax_same _)
    (by decide) (by decide) rfl rfl,.inl rfl⟩

theorem toNatChecked (s : ToNatSlots G) : Core.Check G.1 G.2 toNatValue toNatType := by
  have v1 := appCheck (Γ := G) (A := N) (constAt s.finVal rfl rfl rfl) (powTyped s.pow)
    (by simp [Expr.lbr,powTwo,apps,N,n0]) (by decide) ⟨by simp [Expr.lbr,powTwo,apps,N,n0],rfl⟩
  have tf := constAt s.toFin rfl rfl rfl
  have a1 := appCheck (Γ := G) (A := N) tf typeN0 rfl (by decide) ⟨rfl,rfl⟩
  have a2 := appCheck (Γ := G) (A := atN) a1 (fvarChecked 1 atN rfl) rfl (by decide) ⟨rfl,rfl⟩
  have res := appCheck (Γ := G) (A := finPow n0) (B := N) v1 a2 (by simp [Expr.lbr,finPow,powTwo,apps,N,n0,
      NatWitnessBitVec.Fn,NatWitnessBitVec.F]) (by decide) ⟨by simp [Expr.lbr,finPow,powTwo,apps,N,n0,
      NatWitnessBitVec.Fn,NatWitnessBitVec.F],rfl⟩
  open EqualityElimination in
  have body := lamCheck (Γ := G) (D := atN) (d := 1)
    (b := .app (.app (.const 292 []) (powTwo n0)) (.app (.app (.const 327 []) n0) (.bvar 0))) (T := N) (l := one)
    (typeAtN s.bv) res (by simp [Expr.fvb,Example.bind,powTwo,apps,N,n0,atN,NatWitnessBitVec.F] <;> decide) ⟨rfl,rfl⟩
    (by tnScope) (by simp [Expr.lbr,Example.bind,powTwo,apps,N,n0,atN,NatWitnessBitVec.F] <;> decide)
  exact EqualityElimination.lamCheck (Γ := G) (D := N) (d := 0)
    (b := .lam (.app bvc (.bvar 0)) (.app (.app (.const 292 []) (powTwo (.bvar 1)))
      (.app (.app (.const 327 []) (.bvar 1)) (.bvar 0)))) (T := .pi atN N) (l := one)
    (typeNatAt s.pow.nat) body (by simp [Expr.fvb,Example.bind,powTwo,apps,N,n0,atN,bvc,NatWitnessBitVec.F] <;> decide)
    ⟨rfl,rfl⟩ (by tnScope) (by simp [Expr.lbr,Example.bind,powTwo,apps,N,n0,atN,bvc,NatWitnessBitVec.F] <;> decide)

theorem toNatStep {auth : Point → Prop} (s : ToNatSlots G) (fresh : Fresh G 328)
    (matched : auth toNatPoint) : PointStep auth G toNatPoint (publishPoint G toNatPoint) := by
  obtain ⟨w,formed⟩ := toNatFormed s
  refine .admit fresh matched ⟨rfl,rfl,by decide⟩ w formed ?_ (fun _ h => nomatch h)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by decide⟩,toNatType,toNatChecked s,.inl rfl⟩

end ToNat

theorem toNat_published (G : Context) : (publishPoint G toNatPoint).1.constType 328 0 toNatType 0 :=
  .inr ⟨rfl,rfl,rfl⟩

/-! `BitVec.ofNatLT` at slot 329. -/

def ofNatLTType : Expr :=
  .pi N (.pi N (.pi (ltApp (.bvar 0) (powTwo (.bvar 1))) (.app bvc (.bvar 2))))
def ofNatLTValue : Expr :=
  .lam N (.lam N (.lam (ltApp (.bvar 0) (powTwo (.bvar 1)))
    (.app (.app (.const 293 []) (.bvar 2))
      (.app (.app (.app (.const 290 []) (powTwo (.bvar 2))) (.bvar 1)) (.bvar 0)))))
def ofNatLTName : ConLeche.Name := bvName.str "ofNatLT"
def ofNatLTPoint : Point := ⟨329,ofNatLTName,0,ofNatLTType,.definition ofNatLTValue⟩

/-- What `BitVec.ofNatLT` reads: `BitVec`, `Fin` and `Fin.mk`, the order on `Nat` and the typed `2 ^ n`. -/
structure OfNatLTSlots (G : Context) : Prop where
  pow : PowSlots G
  lt : NatWitnessFin.Needs G
  fin : G.1.constType 289 0 NatWitnessFin.formerType 0
  finMk : G.1.constType 290 0 NatWitnessFin.ctorType 0
  bv : G.1.constType 280 0 NatWitnessBitVec.formerType 0
  bvCtor : G.1.constType 293 0 NatWitnessBitVec.ctorType 0

section OfNatLT
variable {G : Context}

private def nn : Expr := .fvar 1 N
private def hh : Expr := .fvar 2 (ltApp nn (powTwo n0))

theorem typeLtN (s : OfNatLTSlots G) : Core.Check G.1 G.2 (ltApp nn (powTwo n0)) (.sort .zero) :=
  NatWitnessFin.typeLt s.lt (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) (powTyped s.pow) rfl
    (by simp [Expr.lbr,powTwo,apps,N,n0])

local macro "olScope" : tactic => `(tactic|
  simp [Example.agrees,Example.bind,N,n0,nn,hh,atN,bvc,finPow,powTwo,ltApp,NatWitnessBitVec.F,NatWitnessBitVec.Fn,
    apps,Expr.lbr])
local macro "olFvb" : tactic => `(tactic|
  simp [Expr.fvb,Expr.lbr,Example.bind,N,n0,nn,hh,atN,bvc,finPow,powTwo,ltApp,NatWitnessBitVec.F,NatWitnessBitVec.Fn,
    apps] <;> decide)

theorem ofNatLTFormed (s : OfNatLTSlots G) : ∃ w, HasSort G ofNatLTType w := by
  have p1 := piAt (Γ := G) (d := 2) (A := ltApp nn (powTwo n0)) (B := atN) (k := one) (typeLtN s) (typeAtN s.bv)
    (.limax_zero_l _) (by olFvb) (by olFvb) (by simp [Example.plug,Example.bind,N,n0,nn,atN,ltApp,powTwo,apps,
      NatWitnessBitVec.F,NatWitnessBitVec.Fn]) (by olFvb)
  have p2 := piAt (Γ := G) (d := 1) (A := N) (k := one) (typeNatAt s.pow.nat) p1 (.limax_same _)
    (by olFvb) (by olFvb) (by simp [Example.plug,Example.bind,N,n0,nn,atN,ltApp,powTwo,apps,
      NatWitnessBitVec.F,NatWitnessBitVec.Fn]) (by olFvb)
  exact ⟨_,_,piAt (Γ := G) (d := 0) (A := N) (k := one) (typeNatAt s.pow.nat) p2 (.limax_same _)
    (by olFvb) (by olFvb) (by simp [Example.plug,Example.bind,N,n0,nn,atN,ltApp,powTwo,apps,
      NatWitnessBitVec.F,NatWitnessBitVec.Fn]) (by olFvb),.inl rfl⟩

theorem ofNatLTChecked (s : OfNatLTSlots G) : Core.Check G.1 G.2 ofNatLTValue ofNatLTType := by
  have m1 := appCheck (Γ := G) (A := N) (constAt s.finMk rfl rfl rfl) (powTyped s.pow)
    (by decide) (by decide) ⟨by decide,by decide⟩
  have m2 := appCheck (Γ := G) (A := N) m1 (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩) : Core.Check G.1 G.2 nn N) rfl
    (by decide) ⟨by decide,by decide⟩
  have m3 := appCheck (Γ := G) (A := ltApp nn (powTwo n0)) m2
    (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩) : Core.Check G.1 G.2 hh (ltApp nn (powTwo n0))) (by decide)
    (by decide) ⟨by decide,by decide⟩
  have o1 := appCheck (Γ := G) (A := N) (constAt s.bvCtor rfl rfl rfl) typeN0 rfl (by decide) ⟨rfl,rfl⟩
  have o2 := appCheck (Γ := G) (A := finPow n0) o1 m3 (by decide)
    (by decide) ⟨by decide,by decide⟩
  open EqualityElimination in
  have l2 := lamCheck (Γ := G) (D := ltApp nn (powTwo n0)) (d := 2)
    (b := .app (.app (.const 293 []) n0) (.app (.app (.app (.const 290 []) (powTwo n0)) nn) (.bvar 0)))
    (T := atN) (l := .zero) (typeLtN s) o2 (by olFvb) ⟨rfl,rfl⟩ (by olScope) (by olFvb)
  open EqualityElimination in
  have l1 := lamCheck (Γ := G) (D := N) (d := 1)
    (b := .lam (ltApp (.bvar 0) (powTwo n0))
      (.app (.app (.const 293 []) n0) (.app (.app (.app (.const 290 []) (powTwo n0)) (.bvar 1)) (.bvar 0))))
    (l := one) (typeNatAt s.pow.nat) l2 (by olFvb) ⟨rfl,rfl⟩ (by olScope) (by olFvb)
  exact EqualityElimination.lamCheck (Γ := G) (D := N) (d := 0)
    (b := .lam N (.lam (ltApp (.bvar 0) (powTwo (.bvar 1)))
      (.app (.app (.const 293 []) (.bvar 2)) (.app (.app (.app (.const 290 []) (powTwo (.bvar 2))) (.bvar 1)) (.bvar 0)))))
    (l := one) (typeNatAt s.pow.nat) l1 (by olFvb) ⟨rfl,rfl⟩ (by olScope) (by olFvb)

theorem ofNatLTStep {auth : Point → Prop} (s : OfNatLTSlots G) (fresh : Fresh G 329)
    (matched : auth ofNatLTPoint) : PointStep auth G ofNatLTPoint (publishPoint G ofNatLTPoint) := by
  obtain ⟨w,formed⟩ := ofNatLTFormed s
  refine .admit fresh matched ⟨rfl,rfl,by decide⟩ w formed ?_ (fun _ h => nomatch h)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by decide⟩,ofNatLTType,ofNatLTChecked s,.inl rfl⟩

end OfNatLT

/-! `UInt32.size` at slot 330. -/

def sizeValue : Expr := NatWitnessOfNat.numeral 4294967296
def sizeName : ConLeche.Name := (ConLeche.Name.str .anonymous "UInt32").str "size"
def sizePoint : Point := ⟨330,sizeName,0,N,.definition sizeValue⟩

/-- What `UInt32.size` reads: the numeral machinery of `OfNat`. -/
structure SizeSlots (G : Context) : Prop where
  numerals : NatWitnessOfNat.NumeralSlots G
  natAddress : G.1.natAddress 0 = true
  natSupport : Core.NatSlots G.1

theorem sizeStep {G : Context} {auth : Point → Prop} (s : SizeSlots G) (fresh : Fresh G 330)
    (matched : auth sizePoint) : PointStep auth G sizePoint (publishPoint G sizePoint) := by
  have n : Core.Check G.1 G.2 N (.sort one) := constAt s.numerals.basis.nat.former rfl rfl rfl
  refine .admit fresh matched ⟨rfl,rfl,by simp [exprLpb,lpb,sizePoint,N,Expr.lbr,Expr.fvb]⟩ _ ⟨_,n,.inl rfl⟩ ?_
    (fun _ h => nomatch h)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by simp [exprLpb,lpb,sizePoint,sizeValue,NatWitnessOfNat.numeral,apps,N,Expr.lbr,Expr.fvb]⟩,N,
    NatWitnessOfNat.numeralTyped s.numerals (n := 4294967296) (by unfold natBounded; decide) s.natAddress s.natSupport,
    .inl rfl⟩

theorem size_published (G : Context) : (publishPoint G sizePoint).1.constType 330 0 N 0 := .inr ⟨rfl,rfl,rfl⟩

/-! `UInt32.toBitVec` at slot 331. -/

private def uF : Expr := NatWitnessUInt32.F
private def u32 : ConLeche.Name := .str .anonymous "UInt32"

def toBitVecType : Expr := .pi uF NatWitnessUInt32.bv32
def toBitVecValue : Expr := .lam uF (.proj 214 0 (.bvar 0))
def toBitVecName : ConLeche.Name := u32.str "toBitVec"
def toBitVecPoint : Point := ⟨331,toBitVecName,0,toBitVecType,.definition toBitVecValue⟩

/-- What the `UInt32` family publishes that the projection reads, with the `BitVec` former and the typed `32`. -/
structure U32Slots (G : Context) : Prop where
  data : G.2.indData 214 0 0 1 0
  parent : G.2.ctorOf 325 214 0
  fields : G.2.ctorData 325 0 1 0
  universes : G.2.universeCount 214 = 0
  former : G.1.constType 214 0 NatWitnessUInt32.formerType 0
  ctor : G.1.constType 325 0 NatWitnessUInt32.ctorType 0
  bv : G.1.constType 280 0 NatWitnessBitVec.formerType 0
  num : NatWitnessUInt32.NumTyped G

theorem U32Slots.published (roles : Roles) (G : Context) (bv : G.1.constType 280 0 NatWitnessBitVec.formerType 0)
    (num : NatWitnessUInt32.NumTyped (published roles G NatWitnessUInt32.block)) :
    U32Slots (published roles G NatWitnessUInt32.block) :=
  ⟨.inr ⟨NatWitnessUInt32.member,.head _,rfl,rfl,rfl,rfl,rfl⟩,
    .inr ⟨NatWitnessUInt32.member,.head _,NatWitnessUInt32.ctor,rfl,rfl,rfl⟩,
    .inr ⟨NatWitnessUInt32.member,.head _,NatWitnessUInt32.ctor,.head _,rfl,rfl,rfl⟩,rfl,
    publishedType roles G NatWitnessUInt32.block.entries NatWitnessUInt32.fe (.head _),
    publishedType roles G NatWitnessUInt32.block.entries NatWitnessUInt32.ce (.tail _ (.head _)),.inl bv,num⟩

section ToBitVec
variable {G : Context}

theorem toBitVecProjection (s : U32Slots G) :
    Core.Check G.1 G.2 (.proj 214 0 (.fvar 0 uF)) NatWitnessUInt32.bv32 := by
  have f : Core.Infer G.1 G.2 uF NatWitnessUInt32.formerType :=
    baseFull (.infer_const _ _ 0 _ _ _ rfl s.former (.linsts_skip _ _ rfl rfl) ⟨rfl,rfl⟩)
  refine Recursive.deriveFull (.core (.check_proj _ _ _ _ ?_ ⟨rfl,rfl⟩))
  refine ⟨uF,uF,NatWitnessUInt32.ctorType,NatWitnessUInt32.ctorType,325,1,0,0,[],[],[],[],s.universes.symm,
    by decide,s.parent,IotaWitness.spine 214 [] [],rfl,.linsts_skip _ _ rfl rfl,
    baseFull (.check_fvar _ _ ⟨rfl,rfl⟩),.inl rfl,s.data,s.fields,s.ctor,?_,
    rfl,NatWitnessUInt32.formerType,0,0,one,s.former,.inl ⟨.pi_tail_nil _,rfl⟩⟩
  apply ProjectionRows.Result.proj_result_data NatWitnessUInt32.bv32 uF
  · exact ⟨_,one,f,.inl rfl,rfl⟩
  · exact .proj_cursor_nil

theorem toBitVecFormed (s : U32Slots G) : ∃ w, HasSort G toBitVecType w :=
  ⟨_,_,piAt (Γ := G) (d := 0) (A := uF) (B := NatWitnessUInt32.bv32) (k := one) (NatWitnessUInt32.typeF s.former)
    (NatWitnessUInt32.typeBv s.bv s.num) (.limax_same _) (by decide) (by decide) rfl rfl,.inl rfl⟩

theorem toBitVecChecked (s : U32Slots G) : Core.Check G.1 G.2 toBitVecValue toBitVecType := by
  open EqualityElimination in
  exact lamCheck (Γ := G) (D := uF) (d := 0) (b := .proj 214 0 (.bvar 0)) (T := NatWitnessUInt32.bv32) (l := one)
    (NatWitnessUInt32.typeF s.former) (toBitVecProjection s) (by decide) ⟨rfl,rfl⟩
    (by simp [Example.agrees,Example.bind,uF,NatWitnessUInt32.F,NatWitnessUInt32.bv32,NatWitnessUInt32.num32,
      apps,N,Expr.lbr]) (by decide)

theorem toBitVecStep {auth : Point → Prop} (s : U32Slots G) (fresh : Fresh G 331)
    (matched : auth toBitVecPoint) : PointStep auth G toBitVecPoint (publishPoint G toBitVecPoint) := by
  obtain ⟨w,formed⟩ := toBitVecFormed s
  refine .admit fresh matched ⟨rfl,rfl,by decide⟩ w formed ?_ (fun _ h => nomatch h)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by decide⟩,toBitVecType,toBitVecChecked s,.inl rfl⟩

end ToBitVec

theorem toBitVec_published (G : Context) : (publishPoint G toBitVecPoint).1.constType 331 0 toBitVecType 0 :=
  .inr ⟨rfl,rfl,rfl⟩

/-! `UInt32.toNat` at slot 332. -/

def u32ToNatType : Expr := .pi uF N
def u32ToNatValue : Expr :=
  .lam uF (.app (.app (.const 328 []) NatWitnessUInt32.num32) (.app (.const 331 []) (.bvar 0)))
def u32ToNatName : ConLeche.Name := u32.str "toNat"
def u32ToNatPoint : Point := ⟨332,u32ToNatName,0,u32ToNatType,.definition u32ToNatValue⟩

/-- What `UInt32.toNat` reads: `UInt32`, `BitVec.toNat`, `UInt32.toBitVec` and the typed `32`. -/
structure U32ToNatSlots (G : Context) : Prop where
  former : G.1.constType 214 0 NatWitnessUInt32.formerType 0
  nat : G.1.constType 0 0 (.sort one) 0
  num : NatWitnessUInt32.NumTyped G
  toNat : G.1.constType 328 0 toNatType 0
  toBitVec : G.1.constType 331 0 toBitVecType 0

section U32ToNat
variable {G : Context}

theorem u32ToNatFormed (s : U32ToNatSlots G) : ∃ w, HasSort G u32ToNatType w :=
  ⟨_,_,piAt (Γ := G) (d := 0) (A := uF) (B := N) (k := one) (NatWitnessUInt32.typeF s.former)
    (typeNatAt s.nat) (.limax_same _) (by decide) (by decide) rfl rfl,.inl rfl⟩

theorem u32ToNatChecked (s : U32ToNatSlots G) : Core.Check G.1 G.2 u32ToNatValue u32ToNatType := by
  have t1 := appCheck (Γ := G) (A := N) (constAt s.toNat rfl rfl rfl) s.num (by decide) (by decide) ⟨by decide,by decide⟩
  have t2 := appCheck (Γ := G) (A := uF) (constAt s.toBitVec rfl rfl rfl) (fvarChecked 0 uF rfl) rfl (by decide)
    ⟨rfl,rfl⟩
  have res := appCheck (Γ := G) (A := NatWitnessUInt32.bv32) (B := N) t1 t2 (by decide) (by decide) ⟨by decide,by decide⟩
  open EqualityElimination in
  exact lamCheck (Γ := G) (D := uF) (d := 0)
    (b := .app (.app (.const 328 []) NatWitnessUInt32.num32) (.app (.const 331 []) (.bvar 0))) (T := N) (l := one)
    (NatWitnessUInt32.typeF s.former) res (by decide) ⟨rfl,rfl⟩
    (by simp [Example.agrees,Example.bind,uF,NatWitnessUInt32.F,NatWitnessUInt32.num32,apps,N,Expr.lbr]) (by decide)

theorem u32ToNatStep {auth : Point → Prop} (s : U32ToNatSlots G) (fresh : Fresh G 332)
    (matched : auth u32ToNatPoint) : PointStep auth G u32ToNatPoint (publishPoint G u32ToNatPoint) := by
  obtain ⟨w,formed⟩ := u32ToNatFormed s
  refine .admit fresh matched ⟨rfl,rfl,by decide⟩ w formed ?_ (fun _ h => nomatch h)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by decide⟩,u32ToNatType,u32ToNatChecked s,.inl rfl⟩

end U32ToNat

/-- The exported names of every slot the six points read. -/
def names : Reserved.History := fun i =>
  let root := ConLeche.Name.str .anonymous
  if i = 0 then some (root "Nat")
  else if i = 31 then some ((root "OfNat").str "ofNat")
  else if i = 32 then some (root "instOfNatNat")
  else if i = 79 then some ((root "LT").str "lt")
  else if i = 80 then some (root "instLTNat")
  else if i = 214 then some (root "UInt32")
  else if i = 280 then some (root "BitVec")
  else if i = 289 then some (root "Fin")
  else if i = 290 then some ((root "Fin").str "mk")
  else if i = 292 then some ((root "Fin").str "val")
  else if i = 293 then some ((root "BitVec").str "ofFin")
  else if i = 313 then some (root "instNatPowNat")
  else if i = 317 then some (root "instPowNat")
  else if i = 321 then some ((root "HPow").str "hPow")
  else if i = 322 then some (root "instHPow")
  else if i = 325 then some ((root "UInt32").str "ofBitVec")
  else if i = 327 then some ((root "BitVec").str "toFin")
  else if i = 328 then some ((root "BitVec").str "toNat")
  else if i = 331 then some ((root "UInt32").str "toBitVec") else none

theorem toFinMatched : Reserved.pointMatches names toFinPoint = true := by decide
theorem toNatMatched : Reserved.pointMatches names toNatPoint = true := by decide
theorem ofNatLTMatched : Reserved.pointMatches names ofNatLTPoint = true := by decide
theorem sizeMatched : Reserved.pointMatches names sizePoint = true := by decide
theorem toBitVecMatched : Reserved.pointMatches names toBitVecPoint = true := by decide
theorem u32ToNatMatched : Reserved.pointMatches names u32ToNatPoint = true := by decide

end VLean.TermAdmission.NatWitnessBitVecOps
