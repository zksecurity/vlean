/- Join the checked character encoder and byte fold. The validation theorem
   uses an exact typed object-language proof proxy for its non-vacuity witness. -/
import Proof.TermAdmission.StringWitnessArrayEmpty
import Proof.TermAdmission.StringWitnessValidity

set_option autoImplicit false
namespace VLean.TermAdmission.StringWitnessEncode
open Core Core.Admission Core.Families Core.Families.Example
open Core.Recursive (baseFull)
open Core.Families.Example.Natural (L)
open NatAddWitnessCases (fixedConst)
open NatAddWitness.PUnitBlock (piAt)
open EqualityElimination (lamCheck)
open NatWitnessCharThms (witnessPointOf thmPointOf witnessStepOf thmStepOf)
open StringWitnessUtf8Char (B LB)
open StringWitness (charType chars valid encode)
open StringWitnessArrayEmpty (BA)

private abbrev u : Level := .param 0
private abbrev v : Level := .param 1
private abbrev P : Expr := .sort .zero
private def Li (u : Level) (a : Expr) := Expr.app (.const 200 [u]) a
def flatMapType : Expr := .pi (.sort (.succ u)) (.pi (.sort (.succ v))
  (.pi (.pi (.bvar 1) (Li v (.bvar 1))) (.pi (Li u (.bvar 2)) (Li v (.bvar 2)))))
def toByteArrayType : Expr := .pi LB BA
def type : Expr := .pi chars BA
def value : Expr := .lam chars (.app (.const 392 []) (apps (.const 399 [.zero,.zero])
  [charType,B,.const 373 [],.bvar 0]))
def name : ConLeche.Name := ConLeche.listName.str "utf8Encode"
def point : Point := ⟨363,name,0,type,.definition value⟩

def proofType : Expr := .pi chars (valid (encode (.bvar 0)))
def proofName : ConLeche.Name := ConLeche.stringOfListName.str "_proof_1"
def proxy := witnessPointOf 397 proofName proofType
def proof := thmPointOf 396 397 proofName proofType

structure Slots (G : Context) : Prop where
  list : G.1.constType 200 1 ListStringSlots.formerType 0
  char : G.1.constType 201 0 (.sort L) 0
  bytes : G.1.constType 203 0 (.sort L) 0
  u8 : G.1.constType 284 0 (.sort L) 0
  encoder : G.1.constType 373 0 StringWitnessUtf8Char.type 0
  flat : G.1.constType 399 2 flatMapType 0
  fold : G.1.constType 392 0 toByteArrayType 0

structure Validation (G : Context) : Prop where
  list : G.1.constType 200 1 ListStringSlots.formerType 0
  char : G.1.constType 201 0 (.sort L) 0
  encoded : G.1.constType 363 0 type 0
  valid : G.1.constType 204 0 (.pi BA P) 0

private def x := Expr.fvar 0 chars

local macro "lv" : tactic => `(tactic|
  (repeat' first
  | exact .linsts_skip _ _ rfl rfl
  | exact .lget_last [] _ _ rfl
  | exact .lget_last [Level.zero] _ _ rfl
  | apply LInstS.linsts_pi <;> try rfl
  | apply LInstS.linsts_const <;> try rfl
  | apply LInstS.linsts_sort <;> try rfl
  | apply LInstS.linsts_app <;> try rfl
  | refine LInstAS.linstas_snoc [] [] _ _ _ (.linstas_nil _) ?_
  | apply LInstLS.linstls_succ
  | apply LInstLS.linstls_param
  | exact .lget_prev [Level.zero] .zero .zero 0 (by decide) (.lget_last [] _ _ rfl)))

local macro "app0" "(" f:term "," x:term ")" : term => `(appCheck $f $x rfl (by decide) ⟨rfl,rfl⟩)

section
variable {G : Context}

theorem typeChars (li : G.1.constType 200 1 ListStringSlots.formerType 0)
    (ch : G.1.constType 201 0 (.sort L) 0) : Core.Check G.1 G.2 chars (.sort L) := by
  have f : Core.Check G.1 G.2 (.const 200 [.zero]) (.pi (.sort L) (.sort L)) :=
    baseFull (.check_const _ _ 0 _ _ _ rfl li (by unfold ListStringSlots.formerType ListStringSlots.v; lv) ⟨rfl,rfl⟩)
  exact app0(f,fixedConst ch rfl rfl rfl)

theorem formed (s : Slots G) : HasSort G type L :=
  ⟨_,piCheck (Γ := G) (A := chars) (B := BA) (typeChars s.list s.char)
    (fixedConst s.bytes rfl rfl rfl) (.limax_same _) rfl,.inl rfl⟩

private def flatAt := Expr.pi (.sort L) (.pi (.sort L)
  (.pi (.pi (.bvar 1) (Li .zero (.bvar 1))) (.pi (Li .zero (.bvar 2)) (Li .zero (.bvar 2)))))

theorem checked (s : Slots G) : Core.Check G.1 G.2 value type := by
  have f : Core.Check G.1 G.2 (.const 399 [.zero,.zero]) flatAt :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.flat (by unfold flatMapType flatAt Li v u; lv) ⟨rfl,rfl⟩)
  have tx : Core.Check G.1 G.2 x chars := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have a₁ := app0(f,fixedConst s.char rfl rfl rfl)
  have a₂ := app0(a₁,fixedConst s.u8 rfl rfl rfl)
  have a₃ := app0(a₂,fixedConst s.encoder rfl rfl rfl)
  have a₄ := app0(a₃,tx)
  have out := app0(fixedConst s.fold rfl rfl rfl,a₄)
  exact lamCheck (Γ := G) (D := chars) (T := BA) (d := 0)
    (b := .app (.const 392 []) (apps (.const 399 [.zero,.zero]) [charType,B,.const 373 [],.bvar 0]))
    (typeChars s.list s.char) out (by decide) ⟨rfl,rfl⟩ (by simp [agrees,BA]) (by decide)

theorem step {auth : Point → Prop} (s : Slots G) (fresh : Fresh G 363) (matched : auth point) :
    PointStep auth G point (publishPoint G point) := by
  refine .admit fresh matched ⟨rfl,rfl,by decide⟩ L (formed s) ?_ (fun _ h => nomatch h)
  intro body h
  have eq : value = body := Option.some.inj h
  subst body
  exact ⟨⟨rfl,rfl,by decide⟩,type,checked s,.inl rfl⟩

theorem proofFormed (s : Validation G) : HasSort G proofType .zero := by
  have tx : Core.Check G.1 G.2 x chars := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have n : Core.Check G.1 G.2 (encode x) BA := app0(fixedConst s.encoded rfl rfl rfl,tx)
  have q : Core.Check G.1 G.2 (valid (encode x)) P := app0(fixedConst s.valid rfl rfl rfl,n)
  exact ⟨_,piAt (d := 0) (Γ := G) (typeChars s.list s.char) q (.limax_zero_r _)
    (by decide) (by decide) rfl (by decide),.inl rfl⟩

theorem proxyStep {auth : Point → Prop} (s : Validation G) (f : Fresh G 397) (a : auth proxy) :
    PointStep auth G proxy (publishPoint G proxy) :=
  witnessStepOf ⟨rfl,rfl,by decide⟩ (proofFormed s) f a

theorem proofStep {auth : Point → Prop} (s : Validation G) (r : G.1.constType 397 0 proofType 0)
    (f : Fresh G 396) (a : auth proof) : PointStep auth G proof (publishPoint G proof) :=
  thmStepOf ⟨rfl,rfl,by decide⟩ (proofFormed s) r f a

end

private def ref : Reserved.History := fun i =>
  let A := ConLeche.Name.str .anonymous
  match i with
  | 200 => some ConLeche.listName
  | 201 => some ConLeche.charName
  | 203 => some (A "ByteArray")
  | 204 => some ((A "ByteArray").str "IsValidUTF8")
  | 284 => some (A "UInt8")
  | 363 => some name
  | 373 => some StringWitnessUtf8Char.name
  | 392 => some (ConLeche.listName.str "toByteArray")
  | 399 => some (ConLeche.listName.str "flatMap")
  | _ => none

theorem matched : Reserved.pointMatches ref point = true ∧ Reserved.pointMatches ref proof = true := by decide

end VLean.TermAdmission.StringWitnessEncode
