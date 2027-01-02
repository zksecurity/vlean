import Proof.EndToEnd.Readback.Reserved.Points.Walk
import Proof.K.Point.Binding

/-! A point bound to a setup node passes the reserved check of its name.

`checkPoint` compares the preimage of a declaration node with the reserved
record of a name: the kind, the arity, the type and the published body. When it
succeeds, any point bound to this node with this name passes
`Reserved.pointMatches`, in every history that knows the slots mentioned by its
type and body. -/

set_option autoImplicit false
namespace VLean.EndToEnd.ReservedPoints
open Swirl K J0 Core.Admission
open K.Expressions (blocks blocks_of_absorb readDigest)
open CoreSoundness (term)
open TermAdmission (References)
open Pins (declarationAt declaration_limbs)
open K.Point (Binding)

/-- The reserved record that `Reserved.pointMatches` selects for a name. -/
def identity (name : ConLeche.Name) : Option Reserved.PointIdentity :=
  match Reserved.record name with
  | some (.axiomDecl cv) => some (.axiomRecord cv)
  | some (.thmDecl cv _) => some (.theoremRecord cv)
  | some (.defnDecl cv rhs _) => some (.definitionRecord cv rhs)
  | some (.opaqueDecl cv rhs) => some (.opaqueRecord cv rhs)
  | some _ => none
  | none => Reserved.generatedPoints.lookup name

def matchesHeader (names : NameTable) (name : ConLeche.Name) (arity t : Nat)
    (cv : ConLeche.ConstantVal) : Bool :=
  decide (name = cv.name) && Nat.beq arity cv.levelParams.length &&
    matchesExpr names cv.levelParams cv.type t

def checkRecord (names : NameTable) (name : ConLeche.Name) (kind arity t : Nat) :
    List Nat → Reserved.PointIdentity → Bool
  | [], .axiomRecord cv => Nat.beq kind 48 && matchesHeader names name arity t cv
  | [], .theoremRecord cv => Nat.beq kind 50 && matchesHeader names name arity t cv
  | [b], .definitionRecord cv e => Nat.beq kind 49 && matchesHeader names name arity t cv &&
      matchesExpr names cv.levelParams e b
  | [b], .opaqueRecord cv e => Nat.beq kind 51 && matchesHeader names name arity t cv &&
      matchesExpr names cv.levelParams e b
  | _, _ => false

def checkPoint (names : NameTable) (n : Nat) (name : ConLeche.Name) : Bool :=
  match opening n with
  | some (h :: _ :: t :: tail) =>
    match declarationAt h, identity name with
    | some (kind, arity), some id => checkRecord names name kind arity t tail id
    | _, _ => false
  | _ => false

attribute [local irreducible] declarationAt opening

/-- Every slot mentioned by the type and by the published body satisfies `P`. -/
def Mentions (P : Nat → Prop) (q : Point) : Prop :=
  References P q.type ∧ ∀ e ∈ K.Point.bodies q.value, References P e

private theorem matches_record {h : Reserved.History} {q : Point} {id : Reserved.PointIdentity}
    (found : identity q.name = some id)
    (ok : match (motive := Reserved.PointIdentity → PointValue → Prop) id, q.value with
      | .axiomRecord cv, .axiomDecl | .theoremRecord cv, .theoremDecl _ =>
        Reserved.matchesType h ⟨q.index, q.name, q.type⟩ q.universes cv = true
      | .definitionRecord cv rhs, .definition v | .opaqueRecord cv rhs, .opaqueDecl v =>
        Reserved.matchesType h ⟨q.index, q.name, q.type⟩ q.universes cv = true ∧
          Reserved.namedTerm h cv.levelParams v = rhs
      | _, _ => False) : Reserved.pointMatches h q = true := by
  obtain ⟨index, name, universes, type, value⟩ := q
  unfold identity at found
  unfold Reserved.pointMatches
  dsimp only at found ok ⊢
  split at found
  · next hit => cases found; cases value <;> simp_all
  · next hit => cases found; cases value <;> simp_all
  · next hit => cases found; cases value <;> simp_all
  · next hit => cases found; cases value <;> simp_all
  · cases found
  · next hit =>
    simp only [hit, Reserved.generatedPointMatches, found]
    cases id <;> cases value <;> simp_all

variable {arena : Nat → Vector F 8} {params : Array F} {log : J0.Log}
  {slot : J0.Digest → Nat} {name : Nat → ConLeche.Name} {names : NameTable} {q : Point} {n : Nat}

/-- The preimage of a declaration node determines the fields of a bound point. -/
private theorem opened_point (replay : ExportCore.SetupReplay arena params log) (good : ¬J0.Bad log)
    {refs : Expressions.References} {h l t kind arity : Nat} {tail : List Nat}
    (binding : Binding log refs (arena n).toList q)
    (found : opening n = some (h :: l :: t :: tail)) (head : declarationAt h = some (kind, arity)) :
    (K.Point.tag q.value).val = kind ∧ q.universes = arity ∧
      q.type = readDigest log refs (arena t).toList ∧
      K.Point.bodies q.value = tail.map fun i => readDigest log refs (arena i).toList := by
  obtain ⟨ar, label, ty, rest, opened, universes, type, bodies⟩ := binding.fields
  have same := (blocks_of_absorb good opened).symm.trans (opening_blocks replay good found)
  simp only [List.map_cons, List.cons.injEq] at same
  obtain ⟨first, _, rfl, rfl⟩ := same
  obtain ⟨tag, scalar⟩ := declaration_limbs replay head
  rw [← first] at tag scalar
  exact ⟨tag, universes.trans scalar, type, by rw [bodies, List.map_map]; rfl⟩

/-- **The reserved check follows from the check of the setup node.** The terms
of the point mention only slots of the table. -/
theorem matches_of_check (replay : ExportCore.SetupReplay arena params log) (good : ¬J0.Bad log)
    (labels : ∀ i c, (i, c) ∈ names → name (slot (arena i).toList) = c)
    (checked : checkPoint names n q.name = true)
    (binding : Binding log (Judgment.references log slot) (arena n).toList q) :
    Mentions (Listed arena slot names) q ∧
      ∀ h : Reserved.History, Mentions (fun i => h i = some (name i)) q →
        Reserved.pointMatches h q = true := by
  unfold checkPoint at checked
  split at checked
  case h_2 => cases checked
  case h_1 h l t tail found =>
    split at checked
    case h_2 => cases checked
    case h_1 kind arity id head record =>
      obtain ⟨tag, universes, type, bodies⟩ := opened_point replay good binding found head
      have header {cv : ConLeche.ConstantVal}
          (ok : matchesHeader names q.name arity t cv = true) :
          References (Listed arena slot names) q.type ∧ ∀ h : Reserved.History,
            References (fun i => h i = some (name i)) q.type →
              Reserved.matchesType h ⟨q.index, q.name, q.type⟩ q.universes cv = true := by
        obtain ⟨front, ty⟩ := Bool.and_eq_true_iff.mp ok
        obtain ⟨same, size⟩ := Bool.and_eq_true_iff.mp front
        constructor
        · obtain ⟨e, reads, inside, _⟩ := matchesExpr_reads replay good (fun _ => none) labels ty
          rw [type, reads.eq]
          exact inside
        · intro h known
          obtain ⟨e, reads, _, eq⟩ := matchesExpr_reads replay good h labels ty
          rw [type, reads.eq] at known
          have translated : Reserved.namedTerm h cv.levelParams q.type = cv.type := by
            rw [type, reads.eq]
            exact eq known
          simp only [Reserved.matchesType, translated, universes,
            Nat.eq_of_beq_eq_true size, of_decide_eq_true same, beq_self_eq_true, Bool.and_self]
      have body {b : Nat} {ps : List ConLeche.Name} {v : VLean.Expr} {e : ConLeche.Expr}
          (at_ : v = readDigest log (Judgment.references log slot) (arena b).toList)
          (ok : matchesExpr names ps e b = true) :
          References (Listed arena slot names) v ∧ ∀ h : Reserved.History,
            References (fun i => h i = some (name i)) v → Reserved.namedTerm h ps v = e := by
        constructor
        · obtain ⟨x, reads, inside, _⟩ := matchesExpr_reads replay good (fun _ => none) labels ok
          rw [at_, reads.eq]
          exact inside
        · intro h known
          obtain ⟨x, reads, _, eq⟩ := matchesExpr_reads replay good h labels ok
          rw [at_, reads.eq] at known ⊢
          exact eq known
      unfold checkRecord at checked
      split at checked
      case h_5 => cases checked
      · obtain ⟨is, ok⟩ := Bool.and_eq_true_iff.mp checked
        obtain rfl := Nat.eq_of_beq_eq_true is
        obtain ⟨inside, ty⟩ := header ok
        cases value : q.value <;> rw [value] at tag bodies <;>
          try exact absurd tag (by simp only [K.Point.tag]; decide)
        refine ⟨⟨inside, by rw [value]; exact nofun⟩, fun h known => matches_record record ?_⟩
        rw [value]
        exact ty h known.1
      · obtain ⟨is, ok⟩ := Bool.and_eq_true_iff.mp checked
        obtain rfl := Nat.eq_of_beq_eq_true is
        obtain ⟨inside, ty⟩ := header ok
        cases value : q.value <;> rw [value] at tag bodies <;>
          try exact absurd tag (by simp only [K.Point.tag]; decide)
        refine ⟨⟨inside, by rw [value]; exact nofun⟩, fun h known => matches_record record ?_⟩
        rw [value]
        exact ty h known.1
      all_goals
        obtain ⟨front, last⟩ := Bool.and_eq_true_iff.mp checked
        obtain ⟨is, ok⟩ := Bool.and_eq_true_iff.mp front
        obtain rfl := Nat.eq_of_beq_eq_true is
        obtain ⟨inside, ty⟩ := header ok
        cases value : q.value <;> rw [value] at tag bodies <;>
          try exact absurd tag (by simp only [K.Point.tag]; decide)
        obtain ⟨within, term⟩ := body (List.cons.inj bodies).1 last
        refine ⟨⟨inside, by rw [value]; simpa [K.Point.bodies] using within⟩,
          fun h known => matches_record record ?_⟩
        rw [value]
        exact ⟨ty h known.1, term h (known.2 _ (by rw [value]; exact List.mem_singleton_self _))⟩

end VLean.EndToEnd.ReservedPoints
