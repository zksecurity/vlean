/- The conversions of the `Char.ofNat` cone, derived from deltas, betas and projections. This file holds the
common reductions: the delta of a closed constant, its lift through an application spine, and a call that
unfolds the head and beta-reduces. -/
import Proof.TermAdmission.NatWitnessCharThms
import Proof.TermAdmission.NatWitnessCharAux
import Proof.TermAdmission.NatWitnessBitVecOps

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace VLean.TermAdmission.NatWitnessCharConv
open Core Core.Admission Core.Families Core.Families.Example CoreSoundness
open Core.Recursive (baseFull)
open Core.Families.Example.Natural (N)
open NatDec (ltApp)
open NatWitnessOfNat (numeral)
open NatWitnessCharOfNat

variable {G : Context}

/-- The delta step of a closed constant without universe parameters. -/
theorem redDelta {c : Nat} {v T : Expr} (hc : G.1.natOpClass c = 0) (he : G.1.eliminator c = false)
    (hv : G.1.constValue c v 0) (ht : G.1.constType c 0 T 0) (fv : v.fvb = 0) (lp : exprLpb v = 0)
    (lb : v.lbr = 0) : Core.Red G.1 G.2 (.const c []) v :=
  baseFull (.red_delta c 0 0 [] v T v rfl hc he hv ht (.linsts_skip _ _ fv lp) ⟨rfl,lb⟩)

theorem lbrApps {f : Expr} {args : List Expr} (hf : f.lbr = 0) (ha : ∀ a ∈ args, a.lbr = 0) :
    (apps f args).lbr = 0 := by
  induction args generalizing f with
  | nil => exact hf
  | cons a as ih =>
    have first := ha a List.mem_cons_self
    exact ih (f := .app f a) (by simp [Expr.lbr,hf,first]) (fun b hb => ha b (List.mem_cons_of_mem _ hb))

/-- A head reduction lifts through an application spine. -/
theorem redSpine {f f' : Expr} (h : Core.Red G.1 G.2 f f') (hf : f.lbr = 0) (hf' : f'.lbr = 0) :
    ∀ args : List Expr, (∀ a ∈ args, a.lbr = 0) → Core.Red G.1 G.2 (apps f args) (apps f' args) := by
  intro args
  induction args generalizing f f' with
  | nil => intro _; exact h
  | cons a as ih =>
    intro ha
    have la := ha a List.mem_cons_self
    exact ih (f := .app f a) (f' := .app f' a)
      (baseFull (.red_app f f' a h ⟨by simp [Expr.lbr,hf,la],by simp [Expr.lbr,hf',la]⟩))
      (by simp [Expr.lbr,hf,la]) (by simp [Expr.lbr,hf',la]) (fun b hb => ha b (List.mem_cons_of_mem _ hb))

/-- Unfold a closed constant applied to closed arguments and beta-reduce `k+1` times. -/
theorem redCall {c : Nat} {v T : Expr} (hc : G.1.natOpClass c = 0) (he : G.1.eliminator c = false)
    (hv : G.1.constValue c v 0) (ht : G.1.constType c 0 T 0) (fv : v.fvb = 0) (lp : exprLpb v = 0)
    (lb : v.lbr = 0) (args : List Expr) (ha : ∀ a ∈ args, a.lbr = 0) {k : Nat} {out : Expr}
    (hb : Recursive.betaChain (k+1) (apps v args) = some out) (endCl : out.lbr = 0) :
    Core.Red G.1 G.2 (apps (.const c []) args) out :=
  baseFull (.red_trans _ _ _ (redSpine (redDelta hc he hv ht fv lp lb) rfl lb args ha)
    (Recursive.betaChainRow hb endCl) ⟨lbrApps rfl ha,endCl⟩)

/-! ## `Nat.isValidChar e` unfolds to its body -/

/-- The slot reads of the delta of `Nat.isValidChar` and the shapes of the two heads of the conversion. -/
structure ValidReads (G : Context) : Prop where
  valC : G.1.natOpClass 333 = 0
  valE : G.1.eliminator 333 = false
  valV : G.1.constValue 333 NatWitnessValidChar.natValue 0
  valT : G.1.constType 333 0 NatWitnessValidChar.natType 0
  orC : G.1.natOpClass 337 = 0
  orE : G.1.eliminator 337 = false
  decC : G.1.natOpClass 162 = 0
  decE : G.1.eliminator 162 = false

private theorem valueClosed : NatWitnessValidChar.natValue.lbr = 0 ∧ NatWitnessValidChar.natValue.fvb = 0 ∧
    exprLpb NatWitnessValidChar.natValue = 0 := ⟨by decide,by decide,by decide⟩

theorem redValid (s : ValidReads G) {e : Expr} (le : e.lbr = 0) : Core.Red G.1 G.2 (valid e) (orE e) := by
  have d := redDelta s.valC s.valE s.valV s.valT valueClosed.2.1 valueClosed.2.2 valueClosed.1
  have a := baseFull (.red_app _ _ e d ⟨by simp [Expr.lbr,le],by simp [Expr.lbr,NatWitnessValidChar.natValue,N,ltApp,apps,numeral,le]⟩)
  have b : Core.Red G.1 G.2 (.app NatWitnessValidChar.natValue e) (orE e) :=
    Recursive.beta (a := N) le (by simp [NatWitnessValidChar.natValue,ltApp,apps,numeral,N,Expr.lbr])
      ⟨by simp [Expr.lbr,NatWitnessValidChar.natValue,ltApp,apps,numeral,N,le],
       by simp [Recursive.openOne,Expr.lbr,NatWitnessValidChar.natValue,ltApp,apps,numeral,N,le,orE,andE,pA,pP,pQ]⟩
  exact baseFull (.red_trans _ _ _ a b ⟨by simp [Expr.lbr,valid,le],by simp [Expr.lbr,orE,andE,pA,pP,pQ,ltApp,apps,numeral,N,le]⟩)

theorem shapeConst (c : Nat) (xs : List Expr) (he : G.1.eliminator c = false) (hc : G.1.natOpClass c = 0) :
    Core.Shape G.1 (apps (.const c []) xs) :=
  .shape_const _ c [] xs (IotaWitness.spine c [] xs) he (fun h => (h hc).elim) (fun h => by rw [hc] at h; cases h)

/-- Delta-reducing the `Nat.isValidChar` side converts. -/
theorem convDec (s : ValidReads G) : Core.DefEq G.1 G.2 (dec (orE n0)) (dec (valid n0)) true := by
  have le : n0.lbr = 0 := by decide
  have rev : Core.DefEq G.1 G.2 (valid n0) (orE n0) true :=
    baseFull (.defeq_red _ _ _ true true false (redValid s le) (fun h => nomatch h) (fun _ => rfl)
      (fun _ => shapeConst 337 [pA n0,andE n0] s.orE s.orC) ⟨by decide,by decide,.inr rfl⟩)
  have fwd : Core.DefEq G.1 G.2 (orE n0) (valid n0) true :=
    baseFull (.defeq_symm _ _ true true rev ⟨by decide,by decide,.inr rfl⟩)
  exact baseFull (.defeq_app (.const 162 []) (orE n0) (.const 162 []) (valid n0) true true (fun h => (h rfl).elim)
    (fun _ => fwd) (shapeConst 162 [orE n0] s.decE s.decC) (shapeConst 162 [valid n0] s.decE s.decC)
    ⟨by decide,by decide,.inr rfl⟩)

/-! ## `UInt32.isValidChar x` unfolds twice -/

structure ProofReads (G : Context) : Prop where
  valid : ValidReads G
  u32C : G.1.natOpClass 215 = 0
  u32E : G.1.eliminator 215 = false
  u32V : G.1.constValue 215 NatWitnessValidChar.u32Value 0
  u32T : G.1.constType 215 0 NatWitnessValidChar.u32Type 0

theorem redUInt32Valid (s : ProofReads G) :
    Core.Red G.1 G.2 (.app (.const 215 []) u32Zero) (orE NatWitnessCharThms.xx) := by
  have first : Core.Red G.1 G.2 (.app (.const 215 []) u32Zero) (valid NatWitnessCharThms.xx) :=
    redCall (args := [u32Zero]) (k := 0) s.u32C s.u32E s.u32V s.u32T (by decide) (by decide) (by decide)
      (by decide) rfl (by decide)
  exact baseFull (.red_trans _ _ _ first (redValid s.valid (by decide)) ⟨by decide,by decide⟩)

/-- The type of `_proof_2` converts to `UInt32.isValidChar` of the default value. -/
theorem convProof (s : ProofReads G) :
    Core.DefEq G.1 G.2 proof2Type (.app (.const 215 []) u32Zero) true := by
  have rev : Core.DefEq G.1 G.2 (.app (.const 215 []) u32Zero) (orE NatWitnessCharThms.xx) true :=
    baseFull (.defeq_red _ _ _ true true false (redUInt32Valid s) (fun h => nomatch h) (fun _ => rfl)
      (fun _ => shapeConst 337 [pA NatWitnessCharThms.xx,andE NatWitnessCharThms.xx] s.valid.orE s.valid.orC)
      ⟨by decide,by decide,.inr rfl⟩)
  exact baseFull (.defeq_symm _ _ true true rev ⟨by decide,by decide,.inr rfl⟩)

/-! ## `UInt32.toNat (UInt32.ofBitVec (BitVec.ofNatLT 32 n h))` reduces to `n` -/

/-- The four slot reads of a delta. -/
structure DeltaRead (G : Context) (c : Nat) (v T : Expr) : Prop where
  cls : G.1.natOpClass c = 0
  elim : G.1.eliminator c = false
  value : G.1.constValue c v 0
  type : G.1.constType c 0 T 0

theorem redCallD {c : Nat} {v T : Expr} (d : DeltaRead G c v T) (args : List Expr) {k : Nat} {out : Expr}
    (hv : v.fvb = 0 ∧ exprLpb v = 0 ∧ v.lbr = 0) (ha : ∀ a ∈ args, a.lbr = 0)
    (hb : Recursive.betaChain (k+1) (apps v args) = some out) (endCl : out.lbr = 0) :
    Core.Red G.1 G.2 (apps (.const c []) args) out :=
  redCall d.cls d.elim d.value d.type hv.1 hv.2.1 hv.2.2 args ha hb endCl

/-- A projection of a constructor application reduces to the field. -/
theorem redProjCtor {c i k np nf q : Nat} {x major out : Expr} {args : List Expr} {flag : Nat}
    (step : x = major ∨ Core.Red G.1 G.2 x major) (fields : G.2.ctorData k np nf q) (hi : i < nf)
    (parent : G.2.ctorOf k c 0) (spine : Spine major (.const k []) args) (get : Get args (np + i) out)
    (data : G.2.indData c np 0 1 flag) (hl : args.length = np + nf) (univ : G.2.universeCount c = 0)
    (cl : closedPair (.proj c i x) out) : Core.Red G.1 G.2 (.proj c i x) out := by
  apply Recursive.deriveFull
  refine .core (.reduce (.red_proj c i x major out step ?_ cl))
  exact ⟨k,np,nf,0,q,[],args,fields,hi,parent,spine,get,⟨rfl,⟨flag,data⟩,hl,univ.symm⟩⟩

theorem redTrans {a b c : Expr} (h1 : Core.Red G.1 G.2 a b) (h2 : Core.Red G.1 G.2 b c) (la : a.lbr = 0)
    (lc : c.lbr = 0) : Core.Red G.1 G.2 a c :=
  baseFull (.red_trans _ _ _ h1 h2 ⟨la,lc⟩)

/-- The structure slots of the three families the chain walks through. -/
structure ChainReads (G : Context) : Prop where
  valid : ProofReads G
  toNat332 : DeltaRead G 332 NatWitnessBitVecOps.u32ToNatValue NatWitnessBitVecOps.u32ToNatType
  toNat328 : DeltaRead G 328 NatWitnessBitVecOps.toNatValue NatWitnessBitVecOps.toNatType
  finVal : DeltaRead G 292 NatWitnessFin.projValue NatWitnessFin.projType
  toFin : DeltaRead G 327 NatWitnessBitVecOps.toFinValue NatWitnessBitVecOps.toFinType
  toBitVec : DeltaRead G 331 NatWitnessBitVecOps.toBitVecValue NatWitnessBitVecOps.toBitVecType
  ofNatLT : DeltaRead G 329 NatWitnessBitVecOps.ofNatLTValue NatWitnessBitVecOps.ofNatLTType
  fin : NatWitnessFin.Slots G
  bv : NatWitnessBitVecOps.BvSlots G
  u32 : NatWitnessBitVecOps.U32Slots G

def Bx : Expr := NatWitnessCharAux.built n0 NatWitnessCharAux.hh
def bvx : Expr := NatWitnessCharAux.builtBv n0 NatWitnessCharAux.hh
def tbv : Expr := .app (.const 331 []) Bx
def tfin : Expr := apps (.const 327 []) [NatWitnessUInt32.num32,tbv]
def privApp : Expr := apps (.const auxPrivateSlot []) [n0,NatWitnessCharAux.hh]
def finMkE : Expr := apps (.const 290 []) [NatWitnessBitVec.powTwo (numeral 32),n0,privApp]
def ofFinE : Expr := apps (.const 293 []) [numeral 32,finMkE]

local macro "cl" : tactic => `(tactic|decide)

theorem redToN0 (s : ChainReads G) : Core.Red G.1 G.2 (.app (.const 332 []) Bx) n0 := by
  have r1 : Core.Red G.1 G.2 (apps (.const 332 []) [Bx]) (apps (.const 328 []) [NatWitnessUInt32.num32,tbv]) :=
    redCallD s.toNat332 [Bx] (k := 0) (by decide) (by decide) rfl (by decide)
  have r2 : Core.Red G.1 G.2 (apps (.const 328 []) [NatWitnessUInt32.num32,tbv])
      (apps (.const 292 []) [NatWitnessBitVec.powTwo NatWitnessUInt32.num32,tfin]) :=
    redCallD s.toNat328 [NatWitnessUInt32.num32,tbv] (k := 1) (by decide) (by decide) rfl (by decide)
  have r3 : Core.Red G.1 G.2 (apps (.const 292 []) [NatWitnessBitVec.powTwo NatWitnessUInt32.num32,tfin])
      (.proj 289 0 tfin) :=
    redCallD s.finVal [NatWitnessBitVec.powTwo NatWitnessUInt32.num32,tfin] (k := 1) (by decide) (by decide) rfl
      (by decide)
  have r4a : Core.Red G.1 G.2 tfin (.proj 280 0 tbv) :=
    redCallD s.toFin [NatWitnessUInt32.num32,tbv] (k := 1) (by decide) (by decide) rfl (by decide)
  have r4b1 : Core.Red G.1 G.2 tbv (.proj 214 0 Bx) :=
    redCallD s.toBitVec [Bx] (k := 0) (by decide) (by decide) rfl (by decide)
  have r4b2 : Core.Red G.1 G.2 (.proj 214 0 Bx) bvx :=
    redProjCtor (major := Bx) (args := [bvx]) (.inl rfl) s.u32.fields (by decide) s.u32.parent
      (IotaWitness.spine 325 [] [bvx]) (getOfLookup rfl) s.u32.data rfl s.u32.universes ⟨by decide,by decide⟩
  have r4b3 : Core.Red G.1 G.2 bvx ofFinE :=
    redCallD s.ofNatLT [numeral 32,n0,privApp] (k := 2) (by decide) (by decide) rfl (by decide)
  have r4b : Core.Red G.1 G.2 tbv ofFinE :=
    redTrans (redTrans r4b1 r4b2 (by decide) (by decide)) r4b3 (by decide) (by decide)
  have r4c : Core.Red G.1 G.2 (.proj 280 0 tbv) finMkE :=
    redProjCtor (major := ofFinE) (args := [numeral 32,finMkE]) (.inr r4b) s.bv.fields (by decide) s.bv.parent
      (IotaWitness.spine 293 [] [numeral 32,finMkE]) (getOfLookup rfl) s.bv.data rfl s.bv.universes ⟨by decide,by decide⟩
  have r4 : Core.Red G.1 G.2 tfin finMkE := redTrans r4a r4c (by decide) (by decide)
  have r5 : Core.Red G.1 G.2 (.proj 289 0 tfin) n0 :=
    redProjCtor (major := finMkE) (args := [NatWitnessBitVec.powTwo (numeral 32),n0,privApp]) (.inr r4) s.fin.fields
      (by decide) s.fin.parent (IotaWitness.spine 290 [] [NatWitnessBitVec.powTwo (numeral 32),n0,privApp])
      (getOfLookup rfl) s.fin.data rfl s.fin.universes ⟨by decide,by decide⟩
  exact redTrans r1 (redTrans r2 (redTrans r3 r5 (by decide) (by decide)) (by decide) (by decide)) (by decide)
    (by decide)

/-- `Nat.isValidChar n` converts to `UInt32.isValidChar` of the value built from `n`. -/
theorem convValid (s : ChainReads G) :
    Core.DefEq G.1 G.2 (valid n0) (.app (.const 215 []) Bx) true := by
  have rA : Core.Red G.1 G.2 (.app (.const 215 []) Bx) (valid (.app (.const 332 []) Bx)) :=
    redCall (args := [Bx]) (k := 0) s.valid.u32C s.valid.u32E s.valid.u32V s.valid.u32T (by decide) (by decide)
      (by decide) (by decide) rfl (by decide)
  have argEq : Core.DefEq G.1 G.2 (.app (.const 332 []) Bx) n0 true :=
    baseFull (.defeq_red _ _ _ true true false (redToN0 s) (fun h => nomatch h) (fun _ => rfl)
      (fun _ => .shape_other _ _ [] (.spine_head _ (fun _ _ h => nomatch h)) trivial)
      ⟨by decide,by decide,.inr rfl⟩)
  have tail : Core.DefEq G.1 G.2 (valid (.app (.const 332 []) Bx)) (valid n0) true :=
    baseFull (.defeq_app (.const 333 []) (.app (.const 332 []) Bx) (.const 333 []) n0 true true
      (fun h => (h rfl).elim) (fun _ => argEq) (shapeConst 333 [.app (.const 332 []) Bx] s.valid.valid.valE s.valid.valid.valC)
      (shapeConst 333 [n0] s.valid.valid.valE s.valid.valid.valC) ⟨by decide,by decide,.inr rfl⟩)
  have rev : Core.DefEq G.1 G.2 (.app (.const 215 []) Bx) (valid n0) true :=
    baseFull (.defeq_red _ _ _ true true true rA (fun _ => tail) (fun h => nomatch h) (fun h => nomatch h)
      ⟨by decide,by decide,.inr rfl⟩)
  exact baseFull (.defeq_symm _ _ true true rev ⟨by decide,by decide,.inr rfl⟩)

end VLean.TermAdmission.NatWitnessCharConv
