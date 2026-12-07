import Proof.CoreSoundness.Agreements.Environment
import ConLeche.Verify.EnvGuards

set_option autoImplicit false
namespace VLean.CoreSoundness.LiteralSupport
open VLean.Core
variable {V : Type _} [ConLeche.SetTheory V] {env : ConLeche.Env} {s : Environment} {n : Names}

private theorem stored {c ar p : Nat} {t : Expr} {name : ConLeche.Name}
    (ag : EnvironmentAgreement s n env) (decl : s.constType c ar t p) (pin : n.constant c = name) :
    (env.find? name).isSome = true := by
  obtain ⟨ci,found,_⟩ := ag.typeLookup _ _ _ _ decl
  rw [← pin,found]; rfl

theorem natStored (m : ConLeche.Model.EnvModel V env) (ag : EnvironmentAgreement s n env) (slots : NatSlots s) :
    ConLeche.natLitStored env = true := by
  obtain ⟨⟨z,p,t,pin,decl⟩,⟨k,q,t',pin',decl'⟩⟩ := slots
  have zero := stored ag decl (ag.natCtorLookup _ _ _ false pin decl)
  have succ := stored ag decl' (ag.natCtorLookup _ _ _ true pin' decl')
  obtain ⟨ci,found⟩ := Option.isSome_iff_exists.mp zero
  have shape := m.wf.shapes _ (ConLeche.Env.find?_mem found)
  change env.find? ConLeche.natZeroName = some ci at found
  simp (decide := true) only [ConLeche.litShapeOk,ConLeche.Env.find?_name found,↓reduceIte,
    ConLeche.natZeroOk, Bool.and_eq_true,beq_iff_eq,List.isEmpty_iff] at shape
  have resolves := (m.wf.consts _ (ConLeche.Env.find?_mem found)).2.2.1
  rw [shape.2] at resolves
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨resolves,zero⟩,succ⟩

private theorem slot {pin : StringPin} {ar : Nat} (ag : EnvironmentAgreement s n env) (h : StringSlot s pin ar) :
    (env.find? (stringName pin)).isSome = true := by
  obtain ⟨c,p,head⟩ := h
  exact stored ag head.2 (ag.stringHead _ _ _ _ head)

theorem stringStored (m : ConLeche.Model.EnvModel V env) (ag : EnvironmentAgreement s n env) (slots : StringSlots s) :
    ConLeche.strLitStored env = true := by
  obtain ⟨nat,ofList,nil,cons,ofNat⟩ := slots
  obtain ⟨ci,found⟩ := Option.isSome_iff_exists.mp (slot ag ofList)
  change env.find? ConLeche.stringOfListName = some ci at found
  have shape := m.wf.shapes _ (ConLeche.Env.find?_mem found)
  simp (decide := true) only [ConLeche.litShapeOk,ConLeche.Env.find?_name found,↓reduceIte,
    ConLeche.stringOfListTyOk,Bool.and_eq_true] at shape
  have resolves := (m.wf.consts _ (ConLeche.Env.find?_mem found)).2.2.1
  obtain ⟨_,type⟩ := shape
  split at type
  next l us c t eq =>
    simp only [Bool.and_eq_true,beq_iff_eq] at type
    obtain ⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩ := type
    rw [eq] at resolves
    simp only [ConLeche.Expr.constsResolve,Bool.and_eq_true] at resolves
    simp only [ConLeche.strLitStored,Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨⟨⟨natStored m ag nat,resolves.2⟩,slot ag ofList⟩,resolves.1.1⟩,slot ag nil⟩,slot ag cons⟩,resolves.1.2⟩,slot ag ofNat⟩
  next => contradiction

end VLean.CoreSoundness.LiteralSupport
