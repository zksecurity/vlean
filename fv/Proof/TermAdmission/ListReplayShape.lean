import Proof.Families.ListExample
import Proof.TermAdmission.NaturalReuse
import Proof.TermAdmission.NaturalGeneral
import Proof.TermAdmission.HistoryNames
import Proof.Families.SingleEntries

set_option autoImplicit false
namespace VLean.TermAdmission.ReservedListShape
open Core Core.Admission Core.Families CoreSoundness
open ConLeche (listName listNilName listConsName)

/-- The reserved reader's local names: the former's own index reads as List. -/
def localNames (h : Reserved.History) (m : Member) : Reserved.History :=
  fun i => if i = m.former.index then some listName else h i

/-- The reserved level parameter list of the List identity. -/
def formal : ConLeche.Name := .str .anonymous "u"

private theorem matchFields {h : Reserved.History} {b : Block} {m : Member}
    (single : b.members = [m]) (name : m.former.name = listName)
    (matched : Reserved.blockMatches h b = true) :
    ∃ nil cons, m.ctors = [nil,cons] ∧ b.numUniverses = 1 ∧ b.numParams = 1 ∧
      nil.name = listNilName ∧ cons.name = listConsName ∧
      Reserved.namedTerm (localNames h m) [formal] m.former.type =
        .forallE (.sort (.succ (.param formal))) (.sort (.succ (.param formal))) ∧
      Reserved.namedTerm (localNames h m) [formal] nil.type =
        .forallE (.sort (.succ (.param formal)))
          (.app (.const listName [.param formal]) (.bvar 0)) ∧
      Reserved.namedTerm (localNames h m) [formal] cons.type =
        .forallE (.sort (.succ (.param formal))) (.forallE (.bvar 0)
          (.forallE (.app (.const listName [.param formal]) (.bvar 1))
            (.app (.const listName [.param formal]) (.bvar 2)))) := by
  have record : Reserved.familyRecord listName = some
      ⟨[formal],1,(listName,.forallE (.sort (.succ (.param formal))) (.sort (.succ (.param formal)))),
        [(listNilName,.forallE (.sort (.succ (.param formal)))
            (.app (.const listName [.param formal]) (.bvar 0))),
         (listConsName,.forallE (.sort (.succ (.param formal))) (.forallE (.bvar 0)
            (.forallE (.app (.const listName [.param formal]) (.bvar 1))
              (.app (.const listName [.param formal]) (.bvar 2)))))]⟩ := by
    rfl
  simp [Reserved.blockMatches,single,name,record,Reserved.matchesType] at matched
  have two : m.ctors.length = 2 := matched.1.2.symm
  have nonempty : m.ctors ≠ [] := fun nil => by simp [nil] at two
  obtain ⟨x,xs,r⟩ := List.exists_cons_of_ne_nil nonempty
  have one : xs.length = 1 := by rw [r] at two; simpa using two
  obtain ⟨y,ry⟩ := List.length_eq_one_iff.mp one
  subst xs
  have xMatch := matched.2 x _ _ (by rw [r]; exact .head _)
  have yMatch := matched.2 y _ _ (by rw [r]; exact .tail _ (.head _))
  exact ⟨x,y,r,matched.1.1.2.1,matched.1.1.1.symm,xMatch.1.1,yMatch.1.1,matched.1.1.2.2,xMatch.2,yMatch.2⟩


private theorem levelParamRead {n : Names} (hn : n.levelParam = fun i => [formal][i]?.getD .anonymous)
    {l : Level} (h : level n l = .param formal) : l = .param 0 := by
  cases l with
  | param i =>
    simp only [level,hn] at h
    have := ConLeche.Level.param.inj h
    cases i with
    | zero => rfl
    | succ i => simp at this; exact absurd this.symm (by decide)
  | _ => simp [level] at h

private theorem succRead {n : Names} (hn : n.levelParam = fun i => [formal][i]?.getD .anonymous)
    {l : Level} (h : level n l = .succ (.param formal)) : l = .succ (.param 0) := by
  cases l with
  | succ a => exact congrArg Level.succ (levelParamRead hn (ConLeche.Level.succ.inj h))
  | _ => simp [level] at h


def nilTypeAt (f : Nat) : Expr :=
  .pi (.sort (.succ (.param 0))) (.app (.const f [.param 0]) (.bvar 0))
def consTypeAt (f : Nat) : Expr :=
  .pi (.sort (.succ (.param 0))) (.pi (.bvar 0)
    (.pi (.app (.const f [.param 0]) (.bvar 1)) (.app (.const f [.param 0]) (.bvar 2))))

theorem nilTypeAtReference : nilTypeAt 0 = Example.ListFamily.nilDeclType := rfl
theorem consTypeAtReference : consTypeAt 0 = Example.ListFamily.consDeclType := rfl

/-- The raw member of an authenticated List block, up to its own indices. -/
structure ListIdentity (b : Block) (m : Member) (nil cons : Constructor) : Prop where
  ctors : m.ctors = [nil,cons]
  universes : b.numUniverses = 1
  params : b.numParams = 1
  nilName : nil.name = listNilName
  consName : cons.name = listConsName
  former : m.former.type = Example.ListFamily.formerType
  nilType : nil.type = nilTypeAt m.former.index
  consType : cons.type = consTypeAt m.former.index

theorem listIdentity {prior b m}
    (one : b.members = [m]) (name : m.former.name = listName)
    (new : NewNames prior (.family b))
    (matched : Reserved.blockMatches (canonical prior) b = true) :
    ∃ nil cons, ListIdentity b m nil cons := by
  obtain ⟨nil,cons,ctors,u,p,nn,cn,ft,nt,ct⟩ := matchFields one name matched
  have noOld (i : Nat) (hit : canonical prior i = some listName) : False := by
    obtain ⟨d,hd,hk⟩ := List.mem_flatMap.mp (canonicalEntry hit)
    exact new _ (List.mem_map_of_mem (formerEntry one)) _ hd _ hk name
  let L := localNames (canonical prior) m
  have raw (e : Expr)
      (read : Reserved.namedTerm L [formal] e = .const listName [.param formal]) :
      e = .const m.former.index [.param 0] := by
    cases e <;> try contradiction
    case const c ls =>
      obtain ⟨key,lvs⟩ := ConLeche.Expr.const.inj read
      have lvs' : ls = [.param 0] := by
        cases ls with
        | nil => simp at lvs
        | cons l t =>
          simp only [List.map_cons,List.cons.injEq] at lvs
          have tn : t = [] := List.map_eq_nil_iff.mp lvs.2
          rw [tn,levelParamRead rfl lvs.1]
      rw [lvs']
      by_cases same : c = m.former.index
      · rw [same]
      · change ((L c).getD .anonymous) = listName at key
        simp only [L,localNames,ite_eq_right same] at key
        cases h : canonical prior c with
        | none => rw [h] at key; contradiction
        | some a =>
          rw [h] at key
          exact (noOld c (h.trans (congrArg some key))).elim
  have bvar (e : Expr) (i : Nat) (read : Reserved.namedTerm L [formal] e = .bvar i) : e = .bvar i := by
    cases e <;> try contradiction
    case bvar j => exact congrArg Expr.bvar (ConLeche.Expr.bvar.inj read)
  have sortRead (e : Expr) (read : Reserved.namedTerm L [formal] e = .sort (.succ (.param formal))) :
      e = .sort (.succ (.param 0)) := by
    cases e <;> try contradiction
    case sort k => exact congrArg Expr.sort (succRead rfl (ConLeche.Expr.sort.inj read))
  have listApp (e : Expr) (i : Nat)
      (read : Reserved.namedTerm L [formal] e = .app (.const listName [.param formal]) (.bvar i)) :
      e = .app (.const m.former.index [.param 0]) (.bvar i) := by
    cases e <;> try contradiction
    case app f x =>
      obtain ⟨hf,hx⟩ := ConLeche.Expr.app.inj read
      rw [raw f hf,bvar x i hx]
  refine ⟨nil,cons,ctors,u,p,nn,cn,?_,?_,?_⟩
  · generalize h : m.former.type = e at ft ⊢
    cases e <;> try contradiction
    case pi a d =>
      obtain ⟨ha,hd⟩ := ConLeche.Expr.forallE.inj ft
      rw [sortRead a ha,sortRead d hd]; rfl
  · generalize h : nil.type = e at nt ⊢
    cases e <;> try contradiction
    case pi a d =>
      obtain ⟨ha,hd⟩ := ConLeche.Expr.forallE.inj nt
      rw [sortRead a ha,listApp d 0 hd]; rfl
  · generalize h : cons.type = e at ct ⊢
    cases e <;> try contradiction
    case pi a d =>
      obtain ⟨ha,hd⟩ := ConLeche.Expr.forallE.inj ct
      rw [sortRead a ha]
      cases d <;> try contradiction
      case pi x y =>
        obtain ⟨hx,hy⟩ := ConLeche.Expr.forallE.inj hd
        rw [bvar x 0 hx]
        cases y <;> try contradiction
        case pi z w =>
          obtain ⟨hz,hw⟩ := ConLeche.Expr.forallE.inj hy
          rw [listApp z 1 hz,listApp w 2 hw]; rfl

end VLean.TermAdmission.ReservedListShape
