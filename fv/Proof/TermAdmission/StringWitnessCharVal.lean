/- The exported field projection used by the UTF-8 encoder. -/
import Proof.TermAdmission.StringCharWitnessFamilies
import Proof.TermAdmission.NatWitnessBitVecOps

set_option autoImplicit false
namespace VLean.TermAdmission.StringWitnessCharVal
open Core Core.Admission Core.Families Core.Families.Example CoreSoundness
open Core.Recursive (baseFull)
open NatAddWitnessCases (fixedConst)
open EqualityElimination (lamCheck)

private abbrev L : Level := .succ .zero
def C : Expr := .const 201 []
def U : Expr := .const 214 []
def type : Expr := .pi C U
def value : Expr := .lam C (.proj 201 0 (.bvar 0))
def name : ConLeche.Name := ConLeche.charName.str "val"
def point : Point := ⟨371,name,0,type,.definition value⟩

structure Slots (G : Context) : Prop where
  data : G.2.indData 201 0 0 1 0
  parent : G.2.ctorOf 212 201 0
  fields : G.2.ctorData 212 0 2 0
  universes : G.2.universeCount 201 = 0
  former : G.1.constType 201 0 WitnessStringFamilies.formerType 0
  ctor : G.1.constType 212 0 (WitnessStringFamilies.ctorType true) 0
  u32 : G.1.constType 214 0 NatWitnessUInt32.formerType 0

section
variable {G : Context}

theorem projection (s : Slots G) :
    Core.Check G.1 G.2 (.proj 201 0 (.fvar 0 C)) U := by
  let ct := WitnessStringFamilies.ctorType true
  have f : Core.Infer G.1 G.2 C (.sort L) :=
    baseFull (.infer_const _ _ 0 _ _ _ rfl s.former (.linsts_skip _ _ rfl rfl) ⟨rfl,rfl⟩)
  refine Recursive.deriveFull (.core (.check_proj _ _ _ _ ?_ ⟨rfl,rfl⟩))
  refine ⟨C,C,ct,ct,212,2,0,0,[],[],[],[],s.universes.symm,
    by decide,s.parent,IotaWitness.spine 201 [] [],rfl,.linsts_skip _ _ rfl rfl,
    baseFull (.check_fvar _ _ ⟨rfl,rfl⟩),.inl rfl,s.data,s.fields,s.ctor,?_,
    rfl,.sort L,0,0,L,s.former,.inl ⟨.pi_tail_nil _,rfl⟩⟩
  apply ProjectionRows.Result.proj_result_data U
    (.pi (.app (.const 215 []) (.bvar 0)) C)
  · exact ⟨_,L,f,.inl rfl,rfl⟩
  · exact .proj_cursor_nil

theorem formed (s : Slots G) : HasSort G type L :=
  ⟨_,piCheck (Γ := G) (A := C) (B := U) (fixedConst s.former rfl rfl rfl)
    (fixedConst s.u32 rfl rfl rfl) (.limax_same _) rfl,.inl rfl⟩

theorem checked (s : Slots G) : Core.Check G.1 G.2 value type :=
  lamCheck (Γ := G) (D := C) (d := 0) (b := .proj 201 0 (.bvar 0)) (T := U) (l := L)
    (fixedConst s.former rfl rfl rfl) (projection s) (by decide) ⟨rfl,rfl⟩
    (by simp [agrees,U]) (by decide)

theorem step {auth : Point → Prop} (s : Slots G) (fresh : Fresh G 371) (matched : auth point) :
    PointStep auth G point (publishPoint G point) := by
  refine .admit fresh matched ⟨rfl,rfl,by decide⟩ L (formed s) ?_ (fun _ h => nomatch h)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by decide⟩,type,checked s,.inl rfl⟩
end

private def reference : Reserved.History := fun i =>
  if i = 201 then some ConLeche.charName
  else if i = 214 then some (.str .anonymous "UInt32")
  else none

theorem matched : Reserved.pointMatches reference point = true := by decide

end VLean.TermAdmission.StringWitnessCharVal
