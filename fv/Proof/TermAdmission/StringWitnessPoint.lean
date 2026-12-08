/- The final String.ofList declaration and string rows over its real
dependency slots. This is a suffix certificate, not an admitted history
from empty. The history must still authenticate all earlier dependencies. -/
import Proof.TermAdmission.NatAddWitnessCases
import Proof.TermAdmission.NatWitnessOfNat

set_option autoImplicit false
namespace VLean.TermAdmission.StringWitness
open Core Core.Admission Core.Families
open Core.Recursive (baseFull)
open Core.Families.Example (appCheck piCheck bind agrees)
open EqualityElimination (lamCheck)
open NatAddWitnessCases (fixedConst)
open ConLeche (stringName stringOfListName charName listName Name)

private abbrev L : Level := .succ .zero
private abbrev lParam : Level := .succ (.param 0)

def charType : Expr := .const 201 []
def stringType : Expr := .const 202 []
def bytes : Expr := .const 203 []
def chars : Expr := .app (.const 200 [.zero]) charType
def valid (v : Expr) : Expr := .app (.const 204 []) v
def encode (x : Expr) : Expr := .app (.const 206 []) x
def encoded (x : Expr) : Expr := .app (.const 207 []) x
def ofBytes (v h : Expr) : Expr := .app (.app (.const 205 []) v) h

def ofListType : Expr := .pi chars stringType
def ofListBody : Expr := .lam chars (ofBytes (encode (.bvar 0)) (encoded (.bvar 0)))
def ofListPoint : Point := ⟨208,stringOfListName,0,ofListType,.definition ofListBody⟩

structure Slots (G : Context) : Prop where
  list : G.1.constType 200 1 (.pi (.sort lParam) (.sort lParam)) 0
  char : G.1.constType 201 0 (.sort L) 0
  string : G.1.constType 202 0 (.sort L) 0
  ctor : G.1.constType 205 0 (.pi bytes (.pi (valid (.bvar 0)) stringType)) 0
  encodeType : G.1.constType 206 0 (.pi chars bytes) 0
  proof : G.1.constType 207 0 (.pi chars (valid (encode (.bvar 0)))) 0

private theorem typeChars {G : Context} (s : Slots G) : Core.Check G.1 G.2 chars (.sort L) := by
  have level : LInstLS lParam [.zero] L :=
    .linstls_succ _ _ _ (.linstls_param _ _ _ (.lget_last [] _ _ rfl))
  have sort : LInstS (.sort lParam) [.zero] (.sort L) := .linsts_sort _ _ _ rfl level
  have read : Core.Check G.1 G.2 (.const 200 [.zero]) (.pi (.sort L) (.sort L)) :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.list (.linsts_pi _ _ _ _ _ rfl sort sort) ⟨rfl,rfl⟩)
  exact appCheck (Γ := G) (B := .sort L) read (fixedConst s.char rfl rfl rfl) rfl (by decide) ⟨rfl,rfl⟩

theorem formed {G : Context} (s : Slots G) : HasSort G ofListType L :=
  ⟨_,piCheck (Γ := G) (B := stringType) (typeChars s) (fixedConst s.string rfl rfl rfl)
    (.limax_same _) rfl,.inl rfl⟩

theorem checked {G : Context} (s : Slots G) : Core.Check G.1 G.2 ofListBody ofListType := by
  let xs := Expr.fvar 0 chars
  have x : Core.Check G.1 G.2 xs chars := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have body : Core.Check G.1 G.2 (encode xs) bytes :=
    appCheck (Γ := G) (B := bytes) (fixedConst s.encodeType rfl rfl rfl) x rfl (by decide) ⟨rfl,rfl⟩
  have fact : Core.Check G.1 G.2 (encoded xs) (valid (encode xs)) :=
    appCheck (Γ := G) (B := valid (encode (.bvar 0))) (fixedConst s.proof rfl rfl rfl) x
      rfl (by decide) ⟨rfl,rfl⟩
  have ctor := appCheck (Γ := G) (B := .pi (valid (.bvar 0)) stringType)
    (fixedConst s.ctor rfl rfl rfl) body rfl (by decide) ⟨rfl,rfl⟩
  have result : Core.Check G.1 G.2 (ofBytes (encode xs) (encoded xs)) stringType :=
    appCheck (Γ := G) (B := stringType) ctor fact rfl (by decide) ⟨rfl,rfl⟩
  exact lamCheck (Γ := G) (d := 0) (D := chars) (b := ofBytes (encode (.bvar 0)) (encoded (.bvar 0)))
    (typeChars s) result (by decide) ⟨rfl,rfl⟩ (by simp [agrees,stringType]) (by decide)

theorem ofListStep {G : Context} {prior : List Declaration} (s : Slots G)
    (fresh : Fresh G 208)
    (matchOk : Reserved.pointMatches (canonical prior) ofListPoint = true) :
    PointStep (fun p => p.name ∈ Reserved.protectedNames → Reserved.pointMatches (canonical prior) p = true)
      G ofListPoint (publishPoint G ofListPoint) := by
  refine .admit fresh (fun _ => matchOk) ⟨rfl,rfl,by decide⟩ L (formed s) ?_ (fun _ h => nomatch h)
  intro body h
  obtain rfl : ofListBody = body := Option.some.inj h
  exact ⟨⟨rfl,rfl,by decide⟩,_,checked s,.inl rfl⟩

private def reference : Reserved.History := fun i =>
  match i with
  | 200 => some listName
  | 201 => some charName
  | 202 => some stringName
  | 203 => some (.str .anonymous "ByteArray")
  | 204 => some (.str (.str .anonymous "ByteArray") "IsValidUTF8")
  | 205 => some (stringName.str "ofByteArray")
  | 206 => some (listName.str "utf8Encode")
  | 207 => some (stringOfListName.str "_proof_1")
  | _ => none

set_option maxRecDepth 100000 in
theorem matchReference : Reserved.pointMatches reference ofListPoint = true := by decide

structure LiteralSlots (G : Context) : Prop where
  nat : Core.NatSlots G.1
  string : G.1.stringAddress 202 = some .stringType
  stringTy : G.1.constType 202 0 (.sort L) 0
  ofList : stringConstant G.1 208 .ofList 0 0
  char : stringConstant G.1 201 .charType 0 0
  nil : stringConstant G.1 209 .listNil 1 0
  cons : stringConstant G.1 210 .listCons 1 0
  ofNat : stringConstant G.1 211 .charOfNat 0 0

theorem LiteralSlots.support {G : Context} (s : LiteralSlots G) : StringSlots G.1 :=
  ⟨s.nat,⟨_,_,s.ofList⟩,⟨_,_,s.nil⟩,⟨_,_,s.cons⟩,⟨_,_,s.ofNat⟩⟩

def nilChars : Expr := .app (.const 209 [.zero]) charType
def lambdaChars : Expr := apps (.const 210 [.zero])
  [charType,.app (.const 211 []) (.natLit 'λ'.toNat),nilChars]
def expanded : Expr := .app (.const 208 []) lambdaChars

theorem lambdaChecks {G : Context} (s : LiteralSlots G) : Core.Check G.1 G.2 (.strLit "λ") stringType :=
  baseFull (.check_string _ 202 0 _ s.string s.stringTy s.support ⟨rfl,rfl⟩)

theorem lambdaInfers {G : Context} (s : LiteralSlots G) : Core.Infer G.1 G.2 (.strLit "λ") stringType :=
  baseFull (.infer_string _ 202 0 _ s.string s.stringTy s.support ⟨rfl,rfl⟩)

theorem lambdaExpands {G : Context} (s : LiteralSlots G) :
    Core.Recursive.StringExpansion (Core.Recursive.Full G.1 G.2) "λ" expanded := by
  have nil : StringList G.1 "λ" 1 nilChars := .string_list_nil 1 209 201 0 0 rfl s.nil s.char
  have cons : StringList G.1 "λ" 0 lambdaChars :=
    .string_list_cons 0 210 201 211 0 0 0 _ 'λ' nil s.cons s.char s.ofNat rfl
  exact baseFull (.string_expand _ _ _ 208 0 cons s.ofList (lambdaChecks s))

theorem lambdaEqual {G : Context} (s : LiteralSlots G) :
    Core.DefEq G.1 G.2 (.strLit "λ") expanded true :=
  baseFull (.defeq_string _ 208 0 lambdaChars expanded expanded true true (lambdaExpands s)
    s.ofList (.inl rfl) (fun h => (h rfl).elim) ⟨rfl,rfl,.inr rfl⟩)

end VLean.TermAdmission.StringWitness
