/- `LE.le Nat instLENat a b` and `LT.lt Nat instLTNat a b` unfold to `Nat.le a b` and
`Nat.lt a b`; `Nat.lt a b` unfolds to `Nat.le (a+1) b`. The conversions read the delta values of
the projections and instances and the structure data of the two classes from the history. -/
import Proof.TermAdmission.NatWitnessLT
import Proof.TermAdmission.NatWitnessLE

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace VLean.TermAdmission.NatOrderUnfold
open Core Core.Admission Core.Families CoreSoundness
open Core.Recursive (baseFull)
open Core.Families.Example.Natural (N Z S L)
open NatAddWitness.PProdBlock (piAt)

def leApp (x y : Expr) : Expr := apps (.const 74 [.zero]) [N,.const 75 [],x,y]
def natLeApp (x y : Expr) : Expr := .app (.app (.const 65 []) x) y

/-- What the `LE.le` unfolding reads. -/
structure LeUnfold (G : Context) : Prop where
  cls : NatWitnessLE.Slots G
  projType : G.1.constType 74 1 NatWitnessLE.projType 0
  projValue : G.1.constValue 74 NatWitnessLE.projValue 0
  projClass : G.1.natOpClass 74 = 0
  projElim : G.1.eliminator 74 = false
  instType : G.1.constType 75 0 NatWitnessLE.instType 0
  instValue : G.1.constValue 75 NatWitnessLE.instValue 0
  instClass : G.1.natOpClass 75 = 0
  instElim : G.1.eliminator 75 = false

private def projValueAtZero : Expr :=
  .lam (.sort L) (.lam (.app (.const 71 [.zero]) (.bvar 0)) (.proj 71 0 (.bvar 0)))

private theorem projValueLevels : LInstS NatWitnessLE.projValue [.zero] projValueAtZero := by
  unfold NatWitnessLE.projValue projValueAtZero
  repeat' first
  | exact .linsts_skip _ _ rfl rfl
  | exact .lget_last [] _ _ rfl
  | apply LInstS.linsts_lam <;> try rfl
  | apply LInstS.linsts_app <;> try rfl
  | apply LInstS.linsts_const <;> try rfl
  | apply LInstS.linsts_sort <;> try rfl
  | refine LInstAS.linstas_snoc [] [] _ _ _ (.linstas_nil _) ?_
  | apply LInstLS.linstls_succ
  | apply LInstLS.linstls_param

variable {G : Context}

/-- `LE.le Nat instLENat` unfolds to `Nat.le`. -/
theorem redLe (u : LeUnfold G) {x y : Expr} (lx : x.lbr = 0) (ly : y.lbr = 0) :
    Core.Red G.1 G.2 (leApp x y) (natLeApp x y) := by
  let inst := Expr.const 75 []
  let c := apps (.const 72 [.zero]) [N,.const 65 []]
  have projDelta : Core.Red G.1 G.2 (.const 74 [.zero]) projValueAtZero :=
    baseFull (.red_delta _ _ 0 _ _ _ _ rfl u.projClass u.projElim u.projValue u.projType projValueLevels ⟨rfl,rfl⟩)
  have a1 := baseFull (.red_app _ _ N projDelta ⟨rfl,rfl⟩)
  have a2 := baseFull (.red_app _ _ inst a1 ⟨rfl,rfl⟩)
  have beta : Core.Red G.1 G.2 (apps projValueAtZero [N,inst]) (.proj 71 0 inst) :=
    Recursive.betaChainRow (k := 1) rfl rfl
  have headRed : Core.Red G.1 G.2 (apps (.const 74 [.zero]) [N,inst]) (.proj 71 0 inst) :=
    baseFull (.red_trans _ _ _ a2 beta ⟨rfl,rfl⟩)
  have instDelta : Core.Red G.1 G.2 inst c :=
    baseFull (.red_delta _ _ 0 _ _ _ _ rfl u.instClass u.instElim u.instValue u.instType
      (.linsts_skip _ _ rfl rfl) ⟨rfl,rfl⟩)
  have field : Core.Red G.1 G.2 (.proj 71 0 inst) (.const 65 []) := by
    apply Recursive.deriveFull
    refine .core (.reduce (.red_proj 71 0 inst c (.const 65 []) (.inr instDelta) ?_ ⟨rfl,rfl⟩))
    exact ⟨72,1,1,0,0,[.zero],[N,.const 65 []],u.cls.fields,by decide,u.cls.parent,
      IotaWitness.spine 72 [.zero] [N,.const 65 []],getOfLookup rfl,⟨rfl,⟨0,u.cls.data⟩,rfl,u.cls.universes.symm⟩⟩
  have toField : Core.Red G.1 G.2 (apps (.const 74 [.zero]) [N,inst]) (.const 65 []) :=
    baseFull (.red_trans _ _ _ headRed field ⟨rfl,rfl⟩)
  have s1 := baseFull (.red_app _ _ x toField ⟨by simp [Expr.lbr,apps,N,lx,inst,Core.Families.Example.Natural.N],by simp [Expr.lbr,lx]⟩)
  exact baseFull (.red_app _ _ y s1 ⟨by simp [Expr.lbr,apps,N,lx,ly,inst,Core.Families.Example.Natural.N],by simp [Expr.lbr,lx,ly]⟩)

def ltApp (x y : Expr) : Expr := apps (.const 79 [.zero]) [N,.const 80 [],x,y]
def natLtApp (x y : Expr) : Expr := .app (.app (.const 70 []) x) y

/-- What the `LE.le` unfolding reads. -/
structure LtUnfold (G : Context) : Prop where
  cls : NatWitnessLT.Slots G
  projType : G.1.constType 79 1 NatWitnessLT.projType 0
  projValue : G.1.constValue 79 NatWitnessLT.projValue 0
  projClass : G.1.natOpClass 79 = 0
  projElim : G.1.eliminator 79 = false
  instType : G.1.constType 80 0 NatWitnessLT.instType 0
  instValue : G.1.constValue 80 NatWitnessLT.instValue 0
  instClass : G.1.natOpClass 80 = 0
  instElim : G.1.eliminator 80 = false

private def projValueAtZeroT : Expr :=
  .lam (.sort L) (.lam (.app (.const 76 [.zero]) (.bvar 0)) (.proj 76 0 (.bvar 0)))

private theorem projValueLevelsT : LInstS NatWitnessLT.projValue [.zero] projValueAtZeroT := by
  unfold NatWitnessLT.projValue projValueAtZeroT
  repeat' first
  | exact .linsts_skip _ _ rfl rfl
  | exact .lget_last [] _ _ rfl
  | apply LInstS.linsts_lam <;> try rfl
  | apply LInstS.linsts_app <;> try rfl
  | apply LInstS.linsts_const <;> try rfl
  | apply LInstS.linsts_sort <;> try rfl
  | refine LInstAS.linstas_snoc [] [] _ _ _ (.linstas_nil _) ?_
  | apply LInstLS.linstls_succ
  | apply LInstLS.linstls_param

variable {G : Context}

/-- `LT.lt Nat instLTNat` unfolds to `Nat.lt`. -/
theorem redLt (u : LtUnfold G) {x y : Expr} (lx : x.lbr = 0) (ly : y.lbr = 0) :
    Core.Red G.1 G.2 (ltApp x y) (natLtApp x y) := by
  let inst := Expr.const 80 []
  let c := apps (.const 77 [.zero]) [N,.const 70 []]
  have projDelta : Core.Red G.1 G.2 (.const 79 [.zero]) projValueAtZeroT :=
    baseFull (.red_delta _ _ 0 _ _ _ _ rfl u.projClass u.projElim u.projValue u.projType projValueLevelsT ⟨rfl,rfl⟩)
  have a1 := baseFull (.red_app _ _ N projDelta ⟨rfl,rfl⟩)
  have a2 := baseFull (.red_app _ _ inst a1 ⟨rfl,rfl⟩)
  have beta : Core.Red G.1 G.2 (apps projValueAtZeroT [N,inst]) (.proj 76 0 inst) :=
    Recursive.betaChainRow (k := 1) rfl rfl
  have headRed : Core.Red G.1 G.2 (apps (.const 79 [.zero]) [N,inst]) (.proj 76 0 inst) :=
    baseFull (.red_trans _ _ _ a2 beta ⟨rfl,rfl⟩)
  have instDelta : Core.Red G.1 G.2 inst c :=
    baseFull (.red_delta _ _ 0 _ _ _ _ rfl u.instClass u.instElim u.instValue u.instType
      (.linsts_skip _ _ rfl rfl) ⟨rfl,rfl⟩)
  have field : Core.Red G.1 G.2 (.proj 76 0 inst) (.const 70 []) := by
    apply Recursive.deriveFull
    refine .core (.reduce (.red_proj 76 0 inst c (.const 70 []) (.inr instDelta) ?_ ⟨rfl,rfl⟩))
    exact ⟨77,1,1,0,0,[.zero],[N,.const 70 []],u.cls.fields,by decide,u.cls.parent,
      IotaWitness.spine 77 [.zero] [N,.const 70 []],getOfLookup rfl,⟨rfl,⟨0,u.cls.data⟩,rfl,u.cls.universes.symm⟩⟩
  have toField : Core.Red G.1 G.2 (apps (.const 79 [.zero]) [N,inst]) (.const 70 []) :=
    baseFull (.red_trans _ _ _ headRed field ⟨rfl,rfl⟩)
  have s1 := baseFull (.red_app _ _ x toField ⟨by simp [Expr.lbr,apps,N,lx,inst,Core.Families.Example.Natural.N],by simp [Expr.lbr,lx]⟩)
  exact baseFull (.red_app _ _ y s1 ⟨by simp [Expr.lbr,apps,N,lx,ly,inst,Core.Families.Example.Natural.N],by simp [Expr.lbr,lx,ly]⟩)


def natLeApp' (x y : Expr) : Expr := natLeApp x y

/-- `Nat.lt a b` unfolds to `Nat.le (a+1) b`. -/
theorem redNatLt (nl : G.1.constValue 70 NatLt.ltValue 0) (nt : G.1.constType 70 0 NatLt.ltType 0)
    (cl : G.1.natOpClass 70 = 0) (el : G.1.eliminator 70 = false) (a b : Nat) :
    Core.Red G.1 G.2 (natLtApp (.fvar a N) (.fvar b N)) (natLeApp (.app S (.fvar a N)) (.fvar b N)) := by
  let x := Expr.fvar a N
  let y := Expr.fvar b N
  have lx : x.lbr = 0 := rfl
  have ly : y.lbr = 0 := rfl
  have delta : Core.Red G.1 G.2 (.const 70 []) NatLt.ltValue :=
    baseFull (.red_delta _ _ 0 _ _ _ _ rfl cl el nl nt (.linsts_skip _ _ rfl rfl) ⟨rfl,rfl⟩)
  have a1 := baseFull (.red_app _ _ x delta ⟨by simp [Expr.lbr,lx,NatLt.ltValue,N,Core.Families.Example.Natural.N],by simp [Expr.lbr,lx,NatLt.ltValue,NatLeFamily.leAt,NatLeFamily.F,S,N,Core.Families.Example.Natural.S,Core.Families.Example.Natural.N]⟩)
  have a2 := baseFull (.red_app _ _ y a1 ⟨by simp [Expr.lbr,lx,ly,NatLt.ltValue,N,Core.Families.Example.Natural.N],by simp [Expr.lbr,lx,ly,NatLt.ltValue,NatLeFamily.leAt,NatLeFamily.F,S,N,Core.Families.Example.Natural.S,Core.Families.Example.Natural.N]⟩)
  have beta : Core.Red G.1 G.2 (apps NatLt.ltValue [x,y]) (natLeApp (.app S x) y) :=
    Recursive.betaChainRow (k := 1) (by simp [Recursive.betaChain,Recursive.betaStep,NatLt.ltValue,natLeApp,NatLeFamily.leAt,NatLeFamily.F,apps,Recursive.openOne,S,N,Core.Families.Example.Natural.S,Core.Families.Example.Natural.N,Expr.lbr,lx,ly])
      (by simp [Expr.lbr,natLeApp,lx,ly,S,Core.Families.Example.Natural.S])
  exact baseFull (.red_trans _ _ _ a2 beta ⟨by simp [Expr.lbr,natLtApp,lx,ly],by simp [Expr.lbr,natLeApp,lx,ly,S,Core.Families.Example.Natural.S]⟩)

end VLean.TermAdmission.NatOrderUnfold
