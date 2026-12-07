/- The single-constructor, unindexed families reached by the Nat
certificates. Their raw telescope code is read from the pinned identity
and checked against the records produced by con-leche. -/
import Proof.Families.SingletonNamedReplay
import Proof.TermAdmission.NamedTemplate

set_option autoImplicit false
namespace VLean.TermAdmission.CertificateSingleton
open Core Core.Admission Core.Families CoreSoundness
open ConLeche (Name ConstantInfo Env)
open NamedReplay

inductive Pin where
  | le | lt | beq | decidable | psigma | trueProp
  deriving DecidableEq

def Pin.key : Pin → Name
  | .le => .str .anonymous "LE"
  | .lt => .str .anonymous "LT"
  | .beq => .str .anonymous "BEq"
  | .decidable => .str .anonymous "Decidable"
  | .psigma => .str .anonymous "PSigma"
  | .trueProp => .str .anonymous "True"

def Pin.ctor (p : Pin) : Name :=
  p.key.str (match p with
    | .decidable | .trueProp => "intro"
    | _ => "mk")

def Pin.arity : Pin → Nat
  | .le | .lt | .beq => 1
  | .psigma => 2
  | _ => 0

def Pin.params : Pin → Nat
  | .le | .lt | .beq | .decidable => 1
  | .psigma => 2
  | .trueProp => 0

def Pin.fields : Pin → Nat
  | .trueProp => 0
  | .decidable | .psigma => 2
  | _ => 1

def Pin.family (p : Pin) : Reserved.FamilyIdentity :=
  (Reserved.NatData.families.lookup p.key).getD ⟨[],0,(.anonymous,.sort .zero),[]⟩

def Pin.formerType (p : Pin) : ConLeche.Expr := p.family.former.2

def Pin.ctorType (p : Pin) : ConLeche.Expr :=
  (p.family.constructors.headD (.anonymous,.sort .zero)).2

theorem Pin.record (p : Pin) :
    (Reserved.familyRecord p.key).orElse (fun _ => Reserved.NatData.families.lookup p.key) =
    some ⟨familyFormals p.arity,p.params,(p.key,p.formerType),[(p.ctor,p.ctorType)]⟩ := by cases p <;> rfl

private def Pin.keys (p : Pin) : List Name :=
  [p.key, ConLeche.boolName, ConLeche.boolName.str "Reflects"]

private def Pin.readIndex (p : Pin) (n : Name) : Option Nat :=
  if n ∈ p.keys then some (p.keys.idxOf n) else none

def Pin.rawNames (p : Pin) : Names :=
  ⟨fun i => p.keys[i]?.getD .anonymous,.num .anonymous⟩

def Pin.rawFormer (p : Pin) : Expr :=
  (NamedTemplate.read p.readIndex p.formerType).getD (.sort .zero)

def Pin.rawCtor (p : Pin) : Expr :=
  (NamedTemplate.read p.readIndex p.ctorType).getD (.sort .zero)

theorem Pin.rawCode (p : Pin) :
    term p.rawNames id p.rawFormer = p.formerType ∧ term p.rawNames id p.rawCtor = p.ctorType := by
  cases p <;> exact ⟨rfl,rfl⟩

theorem Pin.locals (p : Pin) (i : Nat) :
    p.rawNames.constant i ∉ ["optParam","autoParam","outParam","semiOutParam"].map (.str .anonymous ·) := by
  rcases i with _ | _ | _ | i
  all_goals cases p
  all_goals first | decide | change Name.anonymous ∉ _; decide

private def Pin.openFormer (p : Pin) : ReferenceOpening :=
  (referenceOpen some p.params 0 [] p.rawFormer).getD ⟨[],[],p.rawFormer⟩

private def Pin.openCtor (p : Pin) : ReferenceOpening :=
  (referenceOpen some (p.params+p.fields) 2 p.openFormer.vars p.rawCtor).getD ⟨[],[],p.rawCtor⟩

def Pin.ps (p : Pin) : List Expr := p.openFormer.vars
def Pin.fs (p : Pin) : List Expr := p.openCtor.vars.drop p.params
def Pin.fieldDomains (p : Pin) : List Expr := p.openCtor.domains.drop p.params
def Pin.paramDomains (p : Pin) : List Expr := p.openCtor.domains.take p.params

theorem Pin.formerOpening (p : Pin) :
    RawOpening (fun _ => none) 0 p.rawFormer p.ps p.openFormer.domains p.openFormer.terminal := by
  exact referenceOpen_sound (strip := referenceStrip (fun _ => none) 16) (count := p.params)
    (d := 0) (params := []) (o := p.openFormer)
    (fun _ _ h => referenceStrip_sound (by simp) h) (by cases p <;> rfl)

theorem Pin.ctorOpening (p : Pin) : RawOpening (fun _ => none) p.params p.rawCtor (p.ps ++ p.fs)
    (p.paramDomains ++ p.fieldDomains) p.openCtor.terminal := by
  have sound : RawOpening (fun _ => none) p.ps.length p.rawCtor (p.ps ++ p.fs)
      (p.paramDomains ++ p.fieldDomains) p.openCtor.terminal := by
    exact referenceOpen_sound (strip := referenceStrip (fun _ => none) 16) (count := p.params+p.fields)
      (d := 2) (params := p.ps) (o := ⟨p.ps ++ p.fs,p.paramDomains ++ p.fieldDomains,p.openCtor.terminal⟩)
      (fun _ _ h => referenceStrip_sound (by simp) h) (by cases p <;> rfl)
  have len : p.ps.length = p.params := by cases p <;> rfl
  rw [← len]
  exact sound

theorem Pin.positions (p : Pin) :
    p.ps.map localDepth = List.range p.params ∧
      p.fs.map localDepth = List.range' (p.params+2) p.fields ∧ p.paramDomains.length = p.params := by
  cases p <;> exact ⟨rfl,rfl,rfl⟩

theorem Pin.fieldsIndependent (p : Pin) {d : Expr} (mem : d ∈ p.fieldDomains) :
    (term p.rawNames id d).nestOcc [p.key] 0 0 = false := by
  have all : p.fieldDomains.all (fun d => !(term p.rawNames id d).nestOcc [p.key] 0 0) = true := by
    cases p <;> decide
  have yes := List.all_eq_true.mp all d mem
  cases eq : (term p.rawNames id d).nestOcc [p.key] 0 0 <;> simp_all


def Pin.motive (p : Pin) : ConLeche.Expr :=
  singletonMotive p.key p.arity (p.ps.map (term p.rawNames id)) true

def Pin.minor (p : Pin) : ConLeche.Expr :=
  singletonMinor p.ctor p.arity (p.ps.map (term p.rawNames id)) (p.fs.map (term p.rawNames id)) p.motive

def Pin.prefix (p : Pin) : List ConLeche.Expr := p.ps.map (term p.rawNames id) ++ [p.motive,p.minor]

def Pin.recType (p : Pin) : ConLeche.Expr := closePis p.prefix
  (.forallE (singletonMajor p.key p.arity (p.ps.map (term p.rawNames id))) (.app p.motive (.bvar 0)))

def Pin.equation (p : Pin) : ConLeche.Expr :=
  let fs := p.fs.map (term p.rawNames id)
  closeLams (p.prefix ++ fs) (ConLeche.Expr.mkAppN p.minor fs)

def Pin.isK (p : Pin) : Bool := decide (p = .trueProp)

def Pin.cvFormer (p : Pin) : ConLeche.ConstantVal :=
  ⟨p.key,familyFormals p.arity,p.formerType⟩

def Pin.cvCtor (p : Pin) : ConLeche.ConstantVal :=
  ⟨p.ctor,familyFormals p.arity,p.ctorType⟩

def Pin.cvRec (p : Pin) : ConLeche.ConstantVal :=
  ⟨p.key.str "rec",motiveFormal :: familyFormals p.arity,p.recType⟩

def Pin.rule (p : Pin) : ConLeche.RecRule :=
  ⟨p.ctor,p.fields,.plain,p.equation⟩

def Pin.formerInfo (p : Pin) : ConstantInfo :=
  .indInfo p.cvFormer {
    eta := true
    all := [p.key]
    nparams := p.params
    ctors := [p.ctor]
    neverZero := (ConLeche.formerZ p.cvFormer).isNever }

def Pin.ctorInfo (p : Pin) : ConstantInfo := .ctorInfo p.cvCtor p.params p.fields p.key

def Pin.recInfo (p : Pin) : ConstantInfo :=
  .recInfo p.cvRec (p.params+2) (p.params+2) p.isK [p.rule]

end VLean.TermAdmission.CertificateSingleton
