import Proof.Families.ListExample
import Proof.TermAdmission.NaturalReuse
import Proof.TermAdmission.NaturalGeneral
import Proof.TermAdmission.HistoryNames
import Proof.Families.SingleEntries
import Proof.Families.ExampleTyping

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

theorem spineConst {c : Nat} {us : List Level} {h : Expr} {xs : List Expr}
    (sp : Spine (.const c us) h xs) : xs = [] ∧ h = .const c us := by
  cases sp with
  | spine_head => exact ⟨rfl,rfl⟩

theorem spineAppConst {c : Nat} {us : List Level} {x h : Expr} {xs : List Expr}
    (sp : Spine (.app (.const c us) x) h xs) : xs = [x] ∧ h = .const c us := by
  cases sp with
  | spine_head _ nope => exact (nope _ _ rfl).elim
  | spine_app _ _ _ _ fn =>
    obtain ⟨rfl,rfl⟩ := spineConst fn
    exact ⟨rfl,rfl⟩

private theorem noPrefix {Γ : Context} {c : Nat} {us : List Level} {x : Expr}
    (notRec : Γ.1.kind c ≠ .recursorSlot) {e : Expr}
    (shape : e = .const c us ∨ e = .app (.const c us) x) {w : RecursorRows.Row}
    (p : RecursorRows.Prefix Γ.1 Γ.2 e w) : False := by
  obtain ⟨kind,_,sp,_⟩ := p
  rcases shape with rfl | rfl
  · have := (spineConst sp).1
    simp at this
  · obtain ⟨_,eq⟩ := spineAppConst sp
    obtain ⟨rfl,_⟩ := Expr.const.inj eq
    exact notRec kind

private theorem noFire {c : Nat} {us : List Level} {x : Expr} {e : Expr}
    (shape : e = .const c us ∨ e = .app (.const c us) x) {w : QuotientRows.Row} {vs : List Level} {n : Nat}
    (hn : 1 ≤ n) {out : Expr} {red : Expr → Expr → Prop}
    (fire : QuotientRows.Fire red w vs n e out) : False := by
  obtain ⟨sp,len,args,_⟩ := fire
  rcases shape with rfl | rfl
  · rw [(spineConst sp).1] at args; simp at args
  · rw [(spineAppConst sp).1] at args
    have := congrArg List.length args
    simp at this
    omega

/-- A constant without a stored value that is not a recursor, applied to one
argument and instantiated at some universe, is stuck. -/
theorem noAppConstRed {Γ : Context} {c : Nat} {us : List Level} {x : Expr}
    (cons : us ≠ []) (noValue : ∀ v p, ¬ Γ.1.constValue c v p) (notRec : Γ.1.kind c ≠ .recursorSlot)
    {e out : Expr} (shape : e = .const c us ∨ e = .app (.const c us) x)
    (step : Core.Red Γ.1 Γ.2 e out) : False := by
  have h : Recursive.Full Γ.1 Γ.2 (.red e out) := step
  clear step
  generalize he : Core.Recursive.Fact.red e out = fact at h
  induction h generalizing e out with
  | step _ row _ ih =>
    cases he
    have shape' := shape
    rcases shape with rfl | rfl
    · cases row with
      | core row =>
        cases row with
        | reduce r => cases r
        | base row =>
          cases row with
          | red_trans _ _ _ read _ _ => exact ih _ read shape' rfl
          | red_delta _ _ _ _ _ _ _ _ _ _ value _ _ _ => exact noValue _ _ value
      | iota row => cases row <;> (first | exact noPrefix notRec shape' ‹_›)
      | lift row =>
        cases row with
        | red_quot_lift _ _ _ _ _ _ _ _ _ _ fire _ _ => exact noFire shape' (by decide) fire
      | ind row =>
        cases row with
        | red_quot_ind _ _ _ _ _ _ _ _ fire _ => exact noFire shape' (by decide) fire
    · cases row with
      | core row =>
        cases row with
        | reduce r => cases r
        | base row =>
          cases row with
          | red_trans _ _ _ read _ _ => exact ih _ read shape' rfl
          | red_app _ _ _ s _ => exact ih _ s (.inl rfl) rfl
          | red_nat_succ_lit => exact cons rfl
      | iota row => cases row <;> (first | exact noPrefix notRec shape' ‹_›)
      | lift row =>
        cases row with
        | red_quot_lift _ _ _ _ _ _ _ _ _ _ fire _ _ => exact noFire shape' (by decide) fire
      | ind row =>
        cases row with
        | red_quot_ind _ _ _ _ _ _ _ _ fire _ => exact noFire shape' (by decide) fire
private theorem noPiSpine {a b : Expr} {c : Nat} {us : List Level} {xs : List Expr}
    (h : Spine (.pi a b) (.const c us) xs) : False := by cases h

theorem noPiRed {Γ : Context} {a b out : Expr} (step : Core.Red Γ.1 Γ.2 (.pi a b) out) : False := by
  have h : Recursive.Full Γ.1 Γ.2 (.red (.pi a b) out) := step
  clear step
  generalize he : Core.Recursive.Fact.red (.pi a b) out = fact at h
  induction h generalizing out with
  | step _ row _ ih =>
    cases he
    cases row with
    | core row =>
      cases row with
      | reduce r => cases r
      | base row => cases row with | red_trans _ _ _ read _ _ => exact ih _ read rfl
    | iota row => cases row <;> (first | exact noPiSpine (by assumption : RecursorRows.Prefix _ _ _ _).2.2.1)
    | lift row => cases row with | red_quot_lift _ _ _ _ _ _ _ _ _ _ fire _ _ => exact noPiSpine fire.1
    | ind row => cases row with | red_quot_ind _ _ _ _ _ _ _ _ fire _ => exact noPiSpine fire.1

theorem stripsSort {ann : Nat → Option Nat} {l : Level} {out : Expr} (h : Strips ann (.sort l) out) :
    out = .sort l := by
  cases h with
  | keep => rfl
  | wrapper sp => cases sp

theorem stripsFvar {ann : Nat → Option Nat} {d : Nat} {t out : Expr} (h : Strips ann (.fvar d t) out) :
    out = .fvar d t := by
  cases h with
  | keep => rfl
  | wrapper sp => cases sp

theorem stripsApp {ann : Nat → Option Nat} {c : Nat} {us : List Level} {x out : Expr}
    (h : Strips ann (.app (.const c us) x) out) (plain : ann c ≠ some 1) :
    out = .app (.const c us) x := by
  cases h with
  | keep => rfl
  | wrapper sp arity _ =>
    obtain ⟨args,eq⟩ := spineAppConst sp
    obtain ⟨rfl,rfl⟩ := Expr.const.inj eq
    rw [args] at arity
    exact (plain arity).elim

open Core.Families.Example (plug) in
theorem plugId (xs : List Expr) (e : Expr) (k : Nat) (h : e.lbr ≤ k) : plug xs k e = e := by
  induction e generalizing k with
  | bvar i =>
    have lt : i < k := by simp [Expr.lbr] at h; omega
    simp [plug,lt]
  | app a b iha ihb =>
    simp only [Expr.lbr,Nat.max_le] at h
    simp [plug,iha _ h.1,ihb _ h.2]
  | lam a b iha ihb =>
    simp only [Expr.lbr,Nat.max_le] at h
    simp [plug,iha _ h.1,ihb (k+1) (by omega)]
  | pi a b iha ihb =>
    simp only [Expr.lbr,Nat.max_le] at h
    simp [plug,iha _ h.1,ihb (k+1) (by omega)]
  | letE a v b iha ihv ihb =>
    simp only [Expr.lbr,Nat.max_le] at h
    simp [plug,iha _ h.1,ihv _ h.2.1,ihb (k+1) (by omega)]
  | proj c i a ih =>
    simp only [Expr.lbr] at h
    simp [plug,ih _ h]
  | _ => rfl

open Core.Families.Example (plug) in
/-- Instantiation is the function `plug`. -/
theorem instPlug {e : Expr} {xs : List Expr} {k : Nat} {out : Expr} (h : Inst e xs k out) :
    out = plug xs k e := by
  induction h with
  | inst_skip e s k scope bound => exact (plugId s e k bound).symm
  | inst_var i x s k scope cutoff inside entry =>
    have := lookupExpr entry
    have lt : ¬ i < k := by omega
    simp [plug,lt,List.getD_eq_getElem?_getD,this]
  | inst_proj _ _ _ _ _ _ _ _ ih => rw [ih]; rfl
  | inst_app _ _ _ _ _ _ _ _ _ iha ihb => rw [iha,ihb]; rfl
  | inst_lam _ _ _ _ _ _ _ _ _ iha ihb => rw [iha,ihb]; rfl
  | inst_pi _ _ _ _ _ _ _ _ _ iha ihb => rw [iha,ihb]; rfl
  | inst_let _ _ _ _ _ _ _ _ _ _ _ _ iha ihv ihb => rw [iha,ihv,ihb]; rfl

theorem lgetSingle {w u : Level} {i : Nat} (h : LGet [w] i u) : i = 0 ∧ u = w := by
  generalize e : [w] = xs at h
  cases h with
  | lget_last p x i len =>
    have := List.append_eq_singleton_iff.mp e.symm
    rcases this with ⟨rfl,h⟩ | ⟨rfl,h⟩
    · simp at h; obtain ⟨_,rfl⟩ := h; simp at len; exact ⟨len.symm ▸ rfl,rfl⟩
    · simp at h
  | lget_prev p x tail i before entry =>
    have := List.append_eq_singleton_iff.mp e.symm
    rcases this with ⟨rfl,h⟩ | ⟨rfl,h⟩
    · simp at h; subst h
      generalize e2 : ([] : List Level) = ys at entry
      cases entry <;> simp at e2
    · simp at h

theorem linstParam {w u : Level} (h : LInstL (.param 0) [w] u) : u = w := by
  cases h with
  | linstl_skip _ _ closed => simp [lpb] at closed
  | linstl_param _ _ _ lookup => exact (lgetSingle lookup).2

theorem linstSucc {w u : Level} (h : LInstL (.succ (.param 0)) [w] u) : u = .succ w := by
  cases h with
  | linstl_skip _ _ closed => simp [lpb] at closed
  | linstl_succ _ a' _ child => rw [linstParam child]

theorem linstSortSucc {w : Level} {out : Expr} (h : LInst (.sort (.succ (.param 0))) [w] out) :
    out = .sort (.succ w) := by
  cases h with
  | linst_skip _ _ _ params => simp [exprLpb,lpb] at params
  | linst_sort _ v _ _ subst => rw [linstSucc subst]

theorem linstaSingle {w : Level} {ws : List Level} (h : LInstA [.param 0] [w] ws) : ws = [w] := by
  generalize e : [Level.param 0] = vs at h
  cases h with
  | linsta_nil => simp at e
  | linsta_snoc p q _ u v pre entry =>
    rcases List.append_eq_singleton_iff.mp e.symm with ⟨rfl,h⟩ | ⟨rfl,h⟩
    · simp at h; obtain ⟨_,rfl⟩ := h
      rw [NaturalGeneral.linstaNil pre,linstParam entry]; rfl
    · simp at h

theorem linstConstParam {c : Nat} {w : Level} {out : Expr} (h : LInst (.const c [.param 0]) [w] out) :
    out = .const c [w] := by
  cases h with
  | linst_skip _ _ _ params => simp [exprLpb,lpb] at params
  | linst_const _ _ ws _ _ subst => rw [linstaSingle subst]

theorem linstBvar {i : Nat} {us : List Level} {out : Expr} (h : LInst (.bvar i) us out) : out = .bvar i := by
  cases h with
  | linst_skip => rfl

theorem linstFormer {w : Level} {out : Expr}
    (h : LInst (.pi (.sort (.succ (.param 0))) (.sort (.succ (.param 0)))) [w] out) :
    out = .pi (.sort (.succ w)) (.sort (.succ w)) := by
  cases h with
  | linst_skip _ _ _ params => simp [exprLpb,lpb] at params
  | linst_pi _ _ _ _ _ _ a b => rw [linstSortSucc a,linstSortSucc b]

theorem linstNil {f : Nat} {w : Level} {out : Expr}
    (h : LInst (nilTypeAt f) [w] out) :
    out = .pi (.sort (.succ w)) (.app (.const f [w]) (.bvar 0)) := by
  cases h with
  | linst_skip _ _ _ params => simp [nilTypeAt,exprLpb,lpb] at params
  | linst_pi _ _ _ _ _ _ a b =>
    rw [linstSortSucc a]
    cases b with
    | linst_skip _ _ _ params => simp [exprLpb,lpb] at params
    | linst_app _ _ _ _ _ _ fa fb => rw [linstConstParam fa,linstBvar fb]

theorem linstCons {f : Nat} {w : Level} {out : Expr}
    (h : LInst (consTypeAt f) [w] out) :
    out = .pi (.sort (.succ w)) (.pi (.bvar 0)
      (.pi (.app (.const f [w]) (.bvar 1)) (.app (.const f [w]) (.bvar 2)))) := by
  cases h with
  | linst_skip _ _ _ params => simp [consTypeAt,exprLpb,lpb] at params
  | linst_pi _ _ _ _ _ _ a b =>
    rw [linstSortSucc a]
    cases b with
    | linst_skip _ _ _ params => simp [exprLpb,lpb] at params
    | linst_pi _ _ _ _ _ _ a2 b2 =>
      rw [linstBvar a2]
      cases b2 with
      | linst_skip _ _ _ params => simp [exprLpb,lpb] at params
      | linst_pi _ _ _ _ _ _ a3 b3 =>
        cases a3 with
        | linst_skip _ _ _ params => simp [exprLpb,lpb] at params
        | linst_app _ _ _ _ _ _ fa fb =>
          cases b3 with
          | linst_skip _ _ _ params => simp [exprLpb,lpb] at params
          | linst_app _ _ _ _ _ _ ga gb =>
            rw [linstConstParam fa,linstBvar fb,linstConstParam ga,linstBvar gb]

end VLean.TermAdmission.ReservedListShape
