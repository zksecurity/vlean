/- The protected `Nat.xor` and the Boolean operation it passes to `Nat.bitwise`:
`instBEqOfDecidableEq` at slot 264, `bne` at 265 and `Nat.xor` at 266. The BEq class itself is the family
at 260 to 262 with the projection `BEq.beq` at 263, in `NatWitnessBEq`. -/
import Proof.TermAdmission.NatWitnessBEq
import Proof.TermAdmission.NatWitnessBoolOps
import Proof.TermAdmission.NatWitnessBitwise

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace VLean.TermAdmission.NatWitnessBEqOps
open Core Core.Admission Core.Families Core.Families.Example
open Core.Recursive (baseFull)
open Core.Families.Example.Natural (N L)
open NatAddWitness.PUnitBlock (piAt)
open NatAddWitnessCases (fixedConst checkN)
open NatAddWitnessCases.MatchOne (appCheckC piDefEq)
open VLean.TermAdmission.EqualityElimination (lamCheck)

private abbrev u : Level := .param 0
private abbrev Su : Level := .succ u
private abbrev P : Expr := .sort .zero
def Bl : Expr := .const 15 []

/-! ## The exported records -/

def dumpInstType : Expr := (.pi (.sort (.succ (.param 0))) (.pi (.app (.const 131 [.succ (.param 0)]) (.bvar 0)) (.app (.const 260 [.param 0]) (.bvar 1))))
def dumpInstValue : Expr := (.lam (.sort (.succ (.param 0))) (.lam (.app (.const 131 [.succ (.param 0)]) (.bvar 0)) (.app (.app (.const 261 [.param 0]) (.bvar 1)) (.lam (.bvar 1) (.lam (.bvar 2) (.app (.app (.const 165 []) (.app (.app (.app (.const 170 [.succ (.param 0)]) (.bvar 3)) (.bvar 1)) (.bvar 0))) (.app (.app (.bvar 2) (.bvar 1)) (.bvar 0))))))))
def dumpBneType : Expr := (.pi (.sort (.succ (.param 0))) (.pi (.app (.const 260 [.param 0]) (.bvar 0)) (.pi (.bvar 1) (.pi (.bvar 2) (.const 15 [])))))
def dumpBneValue : Expr := (.lam (.sort (.succ (.param 0))) (.lam (.app (.const 260 [.param 0]) (.bvar 0)) (.lam (.bvar 1) (.lam (.bvar 2) (.app (.const 196 []) (.app (.app (.app (.app (.const 263 [.param 0]) (.bvar 3)) (.bvar 2)) (.bvar 1)) (.bvar 0)))))))
def dumpXorType : Expr := (.pi (.const 0 []) (.pi (.const 0 []) (.const 0 [])))
def dumpXorValue : Expr := (.app (.const 252 []) (.app (.app (.const 265 [.zero]) (.const 15 [])) (.app (.app (.const 264 [.zero]) (.const 15 [])) (.const 195 []))))

def instName : ConLeche.Name := .str .anonymous "instBEqOfDecidableEq"
def bneName : ConLeche.Name := .str .anonymous "bne"
def xorName : ConLeche.Name := ConLeche.natName.str "xor"
def instPoint : Point := ⟨264,instName,1,dumpInstType,.definition dumpInstValue⟩
def bnePoint : Point := ⟨265,bneName,1,dumpBneType,.definition dumpBneValue⟩
def xorPoint : Point := ⟨266,xorName,0,dumpXorType,.definition dumpXorValue⟩

/-! ## `instBEqOfDecidableEq` -/

open NatWitnessDecEqAlias (typeAt valueAt)

structure InstSlots (G : Context) : Prop where
  beq : NatWitnessBEq.Slots G
  eq : G.1.constType 170 1 QuotientPackage.eqType 0
  dec : G.1.constType 162 0 DecidableClass.formerType 0
  alias : G.1.constType 131 1 (typeAt u) 0
  aliasValue : G.1.constValue 131 (valueAt u) 0
  aliasPlain : G.1.natOpClass 131 = 0
  aliasNoElim : G.1.eliminator 131 = false
  decide : G.1.constType 165 0 DecidableClass.projType 0

private theorem lget0 (w : Level) : LGet [w] 0 w := .lget_last [] _ _ rfl

private theorem aliasTypeLevels : LInstS (typeAt u) [Su] (typeAt Su) :=
  .linsts_pi _ _ _ _ _ rfl (.linsts_sort _ _ _ rfl (.linstls_param 0 _ _ (lget0 Su)))
    (.linsts_sort _ _ _ rfl (.linstls_max _ _ Natural.L Su (.max Natural.L Su) _ (by decide)
      (.linstls_skip _ _ rfl) (.linstls_param 0 _ _ (lget0 Su)) (by familyMaxFact)))

private theorem aliasValueLevels : LInstS (valueAt u) [Su] (valueAt Su) := by
  unfold valueAt
  repeat' first
  | exact .linsts_skip _ _ rfl rfl
  | exact .lget_last [] _ _ rfl
  | refine LInstAS.linstas_snoc [] [] _ _ _ (.linstas_nil _) ?_
  | apply LInstS.linsts_pi <;> try rfl
  | apply LInstS.linsts_lam <;> try rfl
  | apply LInstS.linsts_app <;> try rfl
  | apply LInstS.linsts_sort <;> try rfl
  | apply LInstS.linsts_const <;> try rfl
  | apply LInstLS.linstls_param

def aα : Expr := NatWitnessBEq.A u
def dα : Expr := .app (.const 131 [Su]) aα
def instL : Expr := .fvar 1 dα
def aL : Expr := .fvar 2 aα
def bL : Expr := .fvar 3 aα
def decA (e : Expr) : Expr := .app (.const 162 []) e
def eqS (a b : Expr) : Expr := NatModuloNamedPattern.eq Su aα a b

section Typing
variable {G : Context}

theorem typeAlias (s : InstSlots G) : Core.Check G.1 G.2 (.const 131 [Su]) (typeAt Su) :=
  baseFull (.check_const _ _ 0 _ _ _ rfl s.alias aliasTypeLevels ⟨rfl,rfl⟩)

theorem typeDα (s : InstSlots G) : Core.Check G.1 G.2 dα (.sort (.max Natural.L Su)) :=
  appCheck (Γ := G) (A := .sort Su) (B := .sort (.max Natural.L Su)) (typeAlias s) (NatWitnessBEq.localA u) rfl
    (by decide) ⟨rfl,rfl⟩

theorem aliasRed (s : InstSlots G) :
    Core.Red G.1 G.2 dα (.pi aα (.pi aα (decA (eqS (.bvar 1) (.bvar 0))))) := by
  have d : Core.Red G.1 G.2 (.const 131 [Su]) (valueAt Su) :=
    baseFull (.red_delta 131 1 0 [Su] (valueAt u) (typeAt u) (valueAt Su) rfl s.aliasPlain s.aliasNoElim
      s.aliasValue s.alias aliasValueLevels ⟨rfl,rfl⟩)
  have f : Core.Red G.1 G.2 dα (.app (valueAt Su) aα) := baseFull (.red_app _ _ _ d ⟨rfl,rfl⟩)
  exact NatAddGo.redTrans f (Recursive.betaStepRow rfl ⟨rfl,rfl⟩) ⟨rfl,rfl⟩

theorem lamBind {d : Nat} {D e T : Expr} {k : Level}
    (dom : Core.Check G.1 G.2 D (.sort k)) (val : Core.Check G.1 G.2 e T)
    (fresh : (Expr.lam D (Example.bind d 0 e)).fvb ≤ d)
    (closed : closedPair (.lam D (Example.bind d 0 e)) (.pi D (Example.bind d 0 T)))
    (scope : agrees d D T) (small : (Example.bind d 0 T).fvb ≤ d)
    (opened : plug [.fvar d D] 0 (Example.bind d 0 e) = e) :
    Core.Check G.1 G.2 (.lam D (Example.bind d 0 e)) (.pi D (Example.bind d 0 T)) :=
  lamCheck (b := Example.bind d 0 e) dom (by rw [opened]; exact val) fresh closed scope small

def instBody : Expr :=
  .app (.app (.const 261 [u]) aα) (.lam aα (Example.bind 2 0 (.lam aα (Example.bind 3 0
    (apps (.const 165 []) [eqS aL bL,.app (.app instL aL) bL])))))

theorem typeBodyEq (s : InstSlots G) :
    Core.Check G.1 G.2 (apps (.const 165 []) [eqS aL bL,.app (.app instL aL) bL]) Bl := by
  have ha : Core.Check G.1 G.2 aL aα := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have hb : Core.Check G.1 G.2 bL aα := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have inst : Core.Check G.1 G.2 instL dα := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have eq := NatModuloNamedPattern.typedEq s.eq Su (NatWitnessBEq.localA u) ha hb rfl rfl rfl
  have i1 := NatDivMatch.appCheckR (Γ := G) (A := aα) (A' := aα) (B := .pi aα (decA (eqS (.bvar 1) (.bvar 0)))) inst
    (aliasRed s) ha (fun h => (h rfl).elim) rfl (by decide) ⟨by decide,by decide⟩
  have i2 := appCheck (Γ := G) (A := aα) (B := decA (eqS aL (.bvar 0))) (by simpa [plug,decA,eqS,NatModuloNamedPattern.eq,apps,NatDivMatch.plugSelf _ aα 0 (by decide),NatDivMatch.plugSelf _ aα 1 (by decide)] using i1) hb rfl
    (by decide) ⟨by decide,by decide⟩
  have dc := appCheck (Γ := G) (A := P) (B := .pi (.app (.const 162 []) (.bvar 0)) Bl) (fixedConst s.decide rfl rfl rfl)
    eq (by decide) (by decide) ⟨by decide,by decide⟩
  have dc' : Core.Check G.1 G.2 (.app (.const 165 []) (eqS aL bL)) (.pi (decA (eqS aL bL)) Bl) := by
    simpa [plug,decA,Bl,eqS,aα,NatAddGo.plugClosed _ (show (eqS aL bL).lbr = 0 by decide)] using dc
  have g := appCheck (Γ := G) (A := decA (eqS aL bL)) (B := Bl) dc' i2 (by decide) (by decide) ⟨by decide,by decide⟩
  simpa [apps,plug,Bl] using g

theorem instChecked (s : InstSlots G) : Core.Check G.1 G.2 dumpInstValue
    (.pi (.sort Su) (Example.bind 0 0 (.pi dα (Example.bind 1 0 (NatWitnessBEq.atA u))))) := by
  have b := typeBodyEq s
  have l3 := lamBind (G := G) (d := 3) (D := aα) (e := apps (.const 165 []) [eqS aL bL,.app (.app instL aL) bL]) (T := Bl)
    (NatWitnessBEq.localA u) b (by decide) ⟨by decide,by decide⟩ (by simp [agrees,Example.bind,NatWitnessBEq.A,NatWitnessBEq.F,NatWitnessBEq.S,aα,dα,instL,aL,bL,Bl,eqS,decA,NatModuloNamedPattern.eq,apps,Expr.fvb,Expr.lbr,NatWitnessBEq.atA,instBody]) (by simp [agrees,Example.bind,NatWitnessBEq.A,NatWitnessBEq.F,NatWitnessBEq.S,aα,dα,instL,aL,bL,Bl,eqS,decA,NatModuloNamedPattern.eq,apps,Expr.fvb,Expr.lbr,NatWitnessBEq.atA,instBody]) rfl
  have l2 := lamBind (G := G) (d := 2) (D := aα)
    (e := .lam aα (Example.bind 3 0 (apps (.const 165 []) [eqS aL bL,.app (.app instL aL) bL])))
    (T := .pi aα (Example.bind 3 0 Bl)) (NatWitnessBEq.localA u) l3 (by decide) ⟨by decide,by decide⟩ (by simp [agrees,Example.bind,NatWitnessBEq.A,NatWitnessBEq.F,NatWitnessBEq.S,aα,dα,instL,aL,bL,Bl,eqS,decA,NatModuloNamedPattern.eq,apps,Expr.fvb,Expr.lbr,NatWitnessBEq.atA,instBody]) (by simp [agrees,Example.bind,NatWitnessBEq.A,NatWitnessBEq.F,NatWitnessBEq.S,aα,dα,instL,aL,bL,Bl,eqS,decA,NatModuloNamedPattern.eq,apps,Expr.fvb,Expr.lbr,NatWitnessBEq.atA,instBody]) rfl
  have c : Core.Check G.1 G.2 (.const 261 [u]) (NatWitnessBEq.ctorAt u) :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.beq.ctor (NatWitnessBEq.instC u) ⟨rfl,rfl⟩)
  have b1 := appCheck (Γ := G) (A := .sort Su) (B := _) c (NatWitnessBEq.localA u) rfl (by decide) ⟨by decide,by decide⟩
  have b2 := appCheck (Γ := G) (A := _) (B := _) b1 l2 (by decide) (by decide) ⟨by decide,by decide⟩
  have m1 := lamBind (G := G) (d := 1) (D := dα) (e := instBody) (T := NatWitnessBEq.atA u) (typeDα s)
    (by have h := b2; simp only [plug,NatDivMatch.plugSelf _ (NatWitnessBEq.A u) 0 (by decide)] at h; exact h) (by decide) ⟨by decide,by decide⟩ (by simp [agrees,Example.bind,NatWitnessBEq.A,NatWitnessBEq.F,NatWitnessBEq.S,aα,dα,instL,aL,bL,Bl,eqS,decA,NatModuloNamedPattern.eq,apps,Expr.fvb,Expr.lbr,NatWitnessBEq.atA,instBody]) (by simp [agrees,Example.bind,NatWitnessBEq.A,NatWitnessBEq.F,NatWitnessBEq.S,aα,dα,instL,aL,bL,Bl,eqS,decA,NatModuloNamedPattern.eq,apps,Expr.fvb,Expr.lbr,NatWitnessBEq.atA,instBody]) rfl
  exact lamBind (G := G) (d := 0) (D := .sort Su) (e := .lam dα (Example.bind 1 0 instBody))
    (T := .pi dα (Example.bind 1 0 (NatWitnessBEq.atA u))) (baseFull (.check_sort _ ⟨rfl,rfl⟩)) m1 (by decide) ⟨by decide,by decide⟩ (by simp [agrees,Example.bind,NatWitnessBEq.A,NatWitnessBEq.F,NatWitnessBEq.S,aα,dα,instL,aL,bL,Bl,eqS,decA,NatModuloNamedPattern.eq,apps,Expr.fvb,Expr.lbr,NatWitnessBEq.atA,instBody]) (by simp [agrees,Example.bind,NatWitnessBEq.A,NatWitnessBEq.F,NatWitnessBEq.S,aα,dα,instL,aL,bL,Bl,eqS,decA,NatModuloNamedPattern.eq,apps,Expr.fvb,Expr.lbr,NatWitnessBEq.atA,instBody]) rfl

theorem instFormed (s : InstSlots G) : ∃ k, HasSort G dumpInstType k := by
  have body := NatWitnessBEq.typeAtA s.beq.former u
  have c1 := piAt (Γ := G) (d := 1) (A := dα) (B := NatWitnessBEq.atA u) (typeDα s) body (by familyImaxFact)
    (by decide) (by decide) rfl rfl
  exact ⟨_,_,piAt (Γ := G) (d := 0) (A := .sort Su) (baseFull (.check_sort _ ⟨rfl,rfl⟩)) c1 (by familyImaxFact)
    (by decide) (by decide) rfl rfl,.inl rfl⟩

end Typing

theorem instStep {G : Context} {auth : Point → Prop} (s : InstSlots G) (fresh : Fresh G 264)
    (authentic : auth instPoint) : PointStep auth G instPoint (publishPoint G instPoint) := by
  obtain ⟨k,hk⟩ := instFormed s
  refine .admit fresh authentic ⟨rfl,rfl,by decide⟩ k hk ?_ (fun _ h => nomatch h)
  intro v h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by decide⟩,_,instChecked s,.inl rfl⟩

/-! ## `bne` -/

structure BneSlots (G : Context) : Prop where
  beq : NatWitnessBEq.Slots G
  proj : G.1.constType 263 1 NatWitnessBEq.projType 0
  not : G.1.constType 196 0 NatWitnessBoolOps.unaryType 0

def iB : Expr := .fvar 1 (NatWitnessBEq.atA u)
def aB : Expr := .fvar 2 aα
def bB : Expr := .fvar 3 aα
def bneCall : Expr := .app (.const 196 []) (apps (.const 263 [u]) [aα,iB,aB,bB])

local macro "projLevels" : tactic => `(tactic|
  repeat' first
  | exact .linsts_skip _ _ rfl rfl
  | exact .lget_last [] _ _ rfl
  | apply LInstS.linsts_pi <;> try rfl
  | apply LInstS.linsts_app <;> try rfl
  | apply LInstS.linsts_const <;> try rfl
  | apply LInstS.linsts_sort <;> try rfl
  | refine LInstAS.linstas_snoc [] [] _ _ _ (.linstas_nil _) ?_
  | apply LInstLS.linstls_succ
  | apply LInstLS.linstls_param)

theorem projLevelsId : LInstS NatWitnessBEq.projType [u] NatWitnessBEq.projType := by
  unfold NatWitnessBEq.projType NatWitnessBEq.F NatWitnessBEq.Pr
  projLevels

section BneTyping
variable {G : Context}

theorem bneCallChecked (s : BneSlots G) : Core.Check G.1 G.2 bneCall Bl := by
  have c : Core.Check G.1 G.2 (.const 263 [u]) NatWitnessBEq.projType :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.proj projLevelsId ⟨rfl,rfl⟩)
  have c1 := appCheck (Γ := G) (A := .sort Su) (B := _) c (NatWitnessBEq.localA u) rfl (by decide) ⟨by decide,by decide⟩
  have c2 := appCheck (Γ := G) (A := _) (B := _) c1 (baseFull (.check_fvar 1 _ ⟨rfl,rfl⟩)) rfl (by decide) ⟨by decide,by decide⟩
  have c3 := appCheck (Γ := G) (A := _) (B := _) c2 (baseFull (.check_fvar 2 aα ⟨rfl,rfl⟩)) rfl (by decide) ⟨by decide,by decide⟩
  have c4 := appCheck (Γ := G) (A := _) (B := _) c3 (baseFull (.check_fvar 3 aα ⟨rfl,rfl⟩)) rfl (by decide) ⟨by decide,by decide⟩
  exact appCheck (Γ := G) (A := Bl) (B := Bl) (fixedConst s.not rfl rfl rfl) c4 rfl (by decide)
    ⟨by decide,by decide⟩

def bneInfer : Expr := .pi (.sort Su) (Example.bind 0 0 (.pi (NatWitnessBEq.atA u) (Example.bind 1 0
  (.pi aα (Example.bind 2 0 (.pi aα (Example.bind 3 0 Bl)))))))

theorem bneChecked (s : BneSlots G) : Core.Check G.1 G.2 dumpBneValue bneInfer := by
  have b := bneCallChecked s
  have l3 := lamBind (G := G) (d := 3) (D := aα) (e := bneCall) (T := Bl) (NatWitnessBEq.localA u) b (by decide) ⟨by decide,by decide⟩ (by simp [agrees,Example.bind,NatWitnessBEq.A,NatWitnessBEq.F,NatWitnessBEq.S,aα,Bl,NatWitnessBEq.atA,bneCall,Expr.fvb,Expr.lbr,aB,bB,iB,NatWitnessBoolOps.unaryType,BoolWitness.choice,apps]) (by simp [agrees,Example.bind,NatWitnessBEq.A,NatWitnessBEq.F,NatWitnessBEq.S,aα,Bl,NatWitnessBEq.atA,bneCall,Expr.fvb,Expr.lbr,aB,bB,iB,NatWitnessBoolOps.unaryType,BoolWitness.choice,apps]) rfl
  have l2 := lamBind (G := G) (d := 2) (D := aα) (e := .lam aα (Example.bind 3 0 bneCall)) (T := .pi aα (Example.bind 3 0 Bl))
    (NatWitnessBEq.localA u) l3 (by decide) ⟨by decide,by decide⟩ (by simp [agrees,Example.bind,NatWitnessBEq.A,NatWitnessBEq.F,NatWitnessBEq.S,aα,Bl,NatWitnessBEq.atA,bneCall,Expr.fvb,Expr.lbr,aB,bB,iB,NatWitnessBoolOps.unaryType,BoolWitness.choice,apps]) (by simp [agrees,Example.bind,NatWitnessBEq.A,NatWitnessBEq.F,NatWitnessBEq.S,aα,Bl,NatWitnessBEq.atA,bneCall,Expr.fvb,Expr.lbr,aB,bB,iB,NatWitnessBoolOps.unaryType,BoolWitness.choice,apps]) rfl
  have l1 := lamBind (G := G) (d := 1) (D := NatWitnessBEq.atA u) (e := .lam aα (Example.bind 2 0 (.lam aα (Example.bind 3 0 bneCall))))
    (T := .pi aα (Example.bind 2 0 (.pi aα (Example.bind 3 0 Bl)))) (NatWitnessBEq.typeAtA s.beq.former u) l2 (by decide) ⟨by decide,by decide⟩ (by simp [agrees,Example.bind,NatWitnessBEq.A,NatWitnessBEq.F,NatWitnessBEq.S,aα,Bl,NatWitnessBEq.atA,bneCall,Expr.fvb,Expr.lbr,aB,bB,iB,NatWitnessBoolOps.unaryType,BoolWitness.choice,apps]) (by simp [agrees,Example.bind,NatWitnessBEq.A,NatWitnessBEq.F,NatWitnessBEq.S,aα,Bl,NatWitnessBEq.atA,bneCall,Expr.fvb,Expr.lbr,aB,bB,iB,NatWitnessBoolOps.unaryType,BoolWitness.choice,apps]) rfl
  exact lamBind (G := G) (d := 0) (D := .sort Su)
    (e := .lam (NatWitnessBEq.atA u) (Example.bind 1 0 (.lam aα (Example.bind 2 0 (.lam aα (Example.bind 3 0 bneCall))))))
    (T := .pi (NatWitnessBEq.atA u) (Example.bind 1 0 (.pi aα (Example.bind 2 0 (.pi aα (Example.bind 3 0 Bl))))))
    (baseFull (.check_sort _ ⟨rfl,rfl⟩)) l1 (by decide) ⟨by decide,by decide⟩ (by simp [agrees,Example.bind,NatWitnessBEq.A,NatWitnessBEq.F,NatWitnessBEq.S,aα,Bl,NatWitnessBEq.atA,bneCall,Expr.fvb,Expr.lbr,aB,bB,iB,NatWitnessBoolOps.unaryType,BoolWitness.choice,apps]) (by simp [agrees,Example.bind,NatWitnessBEq.A,NatWitnessBEq.F,NatWitnessBEq.S,aα,Bl,NatWitnessBEq.atA,bneCall,Expr.fvb,Expr.lbr,aB,bB,iB,NatWitnessBoolOps.unaryType,BoolWitness.choice,apps]) rfl

theorem bneFormed (s : BneSlots G) : ∃ k, HasSort G dumpBneType k := by
  have bool : Core.Check G.1 G.2 Bl (.sort Natural.L) := fixedConst s.beq.bool rfl rfl rfl
  have c3 := piAt (Γ := G) (d := 3) (A := aα) (B := Bl) (NatWitnessBEq.localA u) bool (by familyImaxFact)
    (by decide) (by decide) rfl rfl
  have c2 := piAt (Γ := G) (d := 2) (A := aα) (B := .pi aα Bl) (NatWitnessBEq.localA u) c3 (by familyImaxFact)
    (by decide) (by decide) rfl rfl
  have c1 := piAt (Γ := G) (d := 1) (A := NatWitnessBEq.atA u) (B := .pi aα (.pi aα Bl))
    (NatWitnessBEq.typeAtA s.beq.former u) c2 (by familyImaxFact) (by decide) (by decide) rfl rfl
  exact ⟨_,_,piAt (Γ := G) (d := 0) (A := .sort Su) (baseFull (.check_sort _ ⟨rfl,rfl⟩)) c1 (by familyImaxFact)
    (by decide) (by decide) rfl rfl,.inl rfl⟩

end BneTyping

theorem bneStep {G : Context} {auth : Point → Prop} (s : BneSlots G) (fresh : Fresh G 265)
    (authentic : auth bnePoint) : PointStep auth G bnePoint (publishPoint G bnePoint) := by
  obtain ⟨k,hk⟩ := bneFormed s
  refine .admit fresh authentic ⟨rfl,rfl,by decide⟩ k hk ?_ (fun _ h => nomatch h)
  intro v h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by decide⟩,_,bneChecked s,.inl rfl⟩

/-! ## `Nat.xor` -/

/-- Level parameter zero instantiated at zero. -/
def lvZ : Level → Level
  | .zero => .zero
  | .succ a => .succ (lvZ a)
  | .max a b => .max (lvZ a) (lvZ b)
  | .imax a b => .imax (lvZ a) (lvZ b)
  | .param 0 => .zero
  | .param i => .param i

def instZ : Expr → Expr
  | .sort l => .sort (lvZ l)
  | .const c us => .const c (us.map lvZ)
  | .app a b => .app (instZ a) (instZ b)
  | .lam a b => .lam (instZ a) (instZ b)
  | .pi a b => .pi (instZ a) (instZ b)
  | .proj c i x => .proj c i (instZ x)
  | e => e

local macro "instLevelsZ" : tactic => `(tactic|
  repeat' first
  | exact .linsts_skip _ _ rfl rfl
  | exact .lget_last [] _ _ rfl
  | apply LInstS.linsts_pi <;> try rfl
  | apply LInstS.linsts_app <;> try rfl
  | apply LInstS.linsts_lam <;> try rfl
  | apply LInstS.linsts_sort <;> try rfl
  | exact .linsts_const _ _ _ _ rfl (.linstas_snoc [] [] _ _ _ (.linstas_nil _) (.linstls_param 0 _ _ (.lget_last [] _ _ rfl)))
  | exact .linsts_const _ _ _ _ rfl (.linstas_snoc [] [] _ _ _ (.linstas_nil _) (.linstls_succ _ _ _ (.linstls_param 0 _ _ (.lget_last [] _ _ rfl))))
  | apply LInstS.linsts_const <;> try rfl
  | apply LInstLS.linstls_succ
  | apply LInstLS.linstls_param)

theorem bneLevelsZero : LInstS dumpBneType [.zero] (instZ dumpBneType) := by
  unfold dumpBneType
  instLevelsZ

theorem instLevelsZero : LInstS dumpInstType [.zero] (instZ dumpInstType) := by
  unfold dumpInstType
  instLevelsZ

def bitwiseType : Expr := .pi NatWitnessBitwise.opT (.pi N (.pi N N))

structure XorSlots (G : Context) : Prop where
  nat : NatAddWitnessCases.NatSlots G
  bool : G.1.constType 15 0 (.sort Natural.L) 0
  decBool : G.1.constType 195 0 (NatWitnessDecEqAlias.instanceType true) 0
  inst : G.1.constType 264 1 dumpInstType 0
  bne : G.1.constType 265 1 dumpBneType 0
  bitwise : G.1.constType 252 0 bitwiseType 0

section XorTyping
variable {G : Context}

def boolOp : Expr :=
  apps (.const 265 [.zero]) [Bl,apps (.const 264 [.zero]) [Bl,.const 195 []]]

theorem boolOpChecked (s : XorSlots G) : Core.Check G.1 G.2 boolOp NatWitnessBitwise.opT := by
  have bool : Core.Check G.1 G.2 Bl (.sort Natural.L) := fixedConst s.bool rfl rfl rfl
  have ci : Core.Check G.1 G.2 (.const 264 [.zero]) (instZ dumpInstType) :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.inst instLevelsZero ⟨rfl,rfl⟩)
  have i1 := appCheck (Γ := G) (A := .sort Natural.L) (B := _) ci bool rfl (by decide) ⟨by decide,by decide⟩
  have i2 := appCheck (Γ := G) (A := _) (B := _) i1 (fixedConst s.decBool rfl rfl rfl) rfl (by decide)
    ⟨by decide,by decide⟩
  have cb : Core.Check G.1 G.2 (.const 265 [.zero]) (instZ dumpBneType) :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.bne bneLevelsZero ⟨rfl,rfl⟩)
  have b1 := appCheck (Γ := G) (A := .sort Natural.L) (B := _) cb bool rfl (by decide) ⟨by decide,by decide⟩
  have b2 := appCheck (Γ := G) (A := _) (B := _) b1 i2 (by decide) (by decide)
    ⟨by decide,by decide⟩
  exact b2

theorem xorChecked (s : XorSlots G) : Core.Check G.1 G.2 dumpXorValue dumpXorType := by
  exact appCheck (Γ := G) (A := NatWitnessBitwise.opT) (B := .pi N (.pi N N)) (fixedConst s.bitwise rfl rfl rfl)
    (boolOpChecked s) (by decide) (by decide) ⟨by decide,by decide⟩

theorem xorFormed (s : XorSlots G) : ∃ k, HasSort G dumpXorType k := by
  have n := checkN s.nat
  have c1 := piAt (Γ := G) (d := 1) (A := N) (B := N) n n (.limax_same _) (by decide) (by decide) rfl rfl
  exact ⟨_,_,piAt (Γ := G) (d := 0) (A := N) n c1 (.limax_same _) (by decide) (by decide) rfl rfl,.inl rfl⟩

end XorTyping

theorem xorStep {G : Context} {auth : Point → Prop} (s : XorSlots G) (fresh : Fresh G 266)
    (authentic : auth xorPoint) : PointStep auth G xorPoint (publishPoint G xorPoint) := by
  obtain ⟨k,hk⟩ := xorFormed s
  refine .admit fresh authentic ⟨rfl,rfl,by decide⟩ k hk ?_ (fun _ h => nomatch h)
  intro v h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by decide⟩,_,xorChecked s,.inl rfl⟩

private def hist : Reserved.History := fun i =>
  match i with
  | 0 => some ConLeche.natName
  | 15 => some ConLeche.boolName
  | 131 => some (.str .anonymous "DecidableEq")
  | 165 => some ((ConLeche.Name.str .anonymous "Decidable").str "decide")
  | 170 => some ConLeche.eqName
  | 195 => some (.str .anonymous "instDecidableEqBool")
  | 196 => some (ConLeche.boolName.str "not")
  | 252 => some ((ConLeche.natName.str "bitwise"))
  | 260 => some (.str .anonymous "BEq")
  | 261 => some ((ConLeche.Name.str .anonymous "BEq").str "mk")
  | 263 => some ((ConLeche.Name.str .anonymous "BEq").str "beq")
  | 264 => some instName
  | 265 => some bneName
  | _ => none

set_option maxRecDepth 100000 in
theorem authenticated : Reserved.pointMatches hist instPoint = true ∧ Reserved.pointMatches hist bnePoint = true ∧
    Reserved.pointMatches hist xorPoint = true := by decide

end VLean.TermAdmission.NatWitnessBEqOps
