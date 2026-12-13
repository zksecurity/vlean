import Proof.Families.ListExample
import Proof.TermAdmission.NaturalReuse
import Proof.TermAdmission.NaturalGeneral
import Proof.TermAdmission.HistoryNames
import Proof.Families.SingleEntries
import Proof.Families.ExampleTyping
import Proof.Families.NormalizedFormer
import Proof.TermAdmission.NaturalGeneralSyntax
import Proof.TermAdmission.EqualityReuse

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace VLean.TermAdmission.ReservedListShape
open Core Core.Admission Core.Families CoreSoundness
open ConLeche (listName listNilName listConsName)
open NaturalGeneral (closePiRaw closeLamRaw)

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
  | inst_app_skip_fn a b b' s k bound child ih => simp [plug, plugId s a k bound, ih]
  | inst_app_skip_arg a b a' s k child bound ih => simp [plug, plugId s b k bound, ih]
  | inst_lam_skip_domain a b b' s k bound child ih => simp [plug, plugId s a k bound, ih]
  | inst_pi_skip_domain a b b' s k bound child ih => simp [plug, plugId s a k bound, ih]
  | inst_proj _ _ _ _ _ _ _ ih => rw [ih]; rfl
  | inst_app _ _ _ _ _ _ _ _ iha ihb => rw [iha,ihb]; rfl
  | inst_lam _ _ _ _ _ _ _ _ iha ihb => rw [iha,ihb]; rfl
  | inst_pi _ _ _ _ _ _ _ _ iha ihb => rw [iha,ihb]; rfl
  | inst_let _ _ _ _ _ _ _ _ _ _ _ iha ihv ihb => rw [iha,ihv,ihb]; rfl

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

open Core.Families.Example (plug) in
/-- The former `Sort (w+1) → Sort (w+1)` opens one parameter, then ends in a sort. -/
theorem opensFormer {ann : Nat → Option Nat} {Γ : Context} {w r : Level} {xs ds : List Expr} {z : Expr}
    (h : Opens ann Γ false 0 (.pi (.sort (.succ w)) (.sort (.succ w))) xs ds z)
    (reach : Reduces Γ z (.sort r)) :
    ∃ d, xs = [.fvar d (.sort (.succ w))] ∧ ds = [.sort (.succ w)] ∧ z = .sort (.succ w) := by
  cases h with
  | nil =>
    rcases reach with h | h
    · cases h
    · exact (noPiRed h).elim
  | pi head stripped _ _ _ _ _ inst tail =>
    rcases head with h | ⟨_,red⟩
    · obtain ⟨rfl,rfl⟩ := Expr.pi.inj h
      rw [stripsSort (stripped rfl)] at inst ⊢
      rw [instPlug inst] at tail
      obtain ⟨rfl,rfl,rfl⟩ := NaturalGeneral.opensSort tail
      exact ⟨_,rfl,rfl,rfl⟩
    · exact (noPiRed red).elim

/-- The raw nil telescope under one shared parameter. -/
theorem opensNil {ann : Nat → Option Nat} {Γ : Context} {f : Nat} {w : Level} {xs ds : List Expr} {z : Expr}
    (h : Opens ann Γ true 1 (.pi (.sort (.succ w)) (.app (.const f [w]) (.bvar 0))) xs ds z) :
    ∃ d X, xs = [.fvar d X] ∧ ds = [.sort (.succ w)] ∧ z = .app (.const f [w]) (.fvar d X) := by
  cases h with
  | pi head stripped annotation _ _ _ _ inst tail =>
    rcases head with h | ⟨bad,_⟩
    · obtain ⟨rfl,rfl⟩ := Expr.pi.inj h
      rw [instPlug inst] at tail
      cases tail with
      | nil => exact ⟨_,_,rfl,rfl,rfl⟩
      | pi head2 =>
        rcases head2 with h | ⟨bad,_⟩
        · cases h
        · cases bad
    · cases bad

/-- The raw cons telescope under one shared parameter: the head has the
parameter as its type, the tail the family at the parameter. -/
theorem opensCons {ann : Nat → Option Nat} {Γ : Context} {f : Nat} {w : Level} {xs ds : List Expr} {z : Expr}
    (h : Opens ann Γ true 1 (.pi (.sort (.succ w)) (.pi (.bvar 0)
      (.pi (.app (.const f [w]) (.bvar 1)) (.app (.const f [w]) (.bvar 2))))) xs ds z)
    (plain : ann f ≠ some 1) (ends : z.isPi = false) :
    ∃ d X d2 d3, xs = [.fvar d X, .fvar d2 (.fvar d X), .fvar d3 (.app (.const f [w]) (.fvar d X))] ∧
      ds = [.sort (.succ w), .fvar d X, .app (.const f [w]) (.fvar d X)] ∧
      z = .app (.const f [w]) (.fvar d X) := by
  cases h with
  | pi head stripped annotation _ _ _ _ inst tail =>
    rcases head with h | ⟨bad,_⟩
    · obtain ⟨rfl,rfl⟩ := Expr.pi.inj h
      rw [instPlug inst] at tail
      simp [Core.Families.Example.plug] at tail
      cases tail with
      | nil => simp [Expr.isPi] at ends
      | pi head2 stripped2 _ _ _ _ _ inst2 tail2 =>
        rcases head2 with h | ⟨bad,_⟩
        · obtain ⟨rfl,rfl⟩ := Expr.pi.inj h
          rw [stripsFvar (stripped2 rfl)] at inst2 ⊢
          rw [instPlug inst2] at tail2
          simp [Core.Families.Example.plug] at tail2
          cases tail2 with
          | nil => simp [Expr.isPi] at ends
          | pi head3 stripped3 _ _ _ _ _ inst3 tail3 =>
            rcases head3 with h | ⟨bad,_⟩
            · obtain ⟨rfl,rfl⟩ := Expr.pi.inj h
              rw [stripsApp (stripped3 rfl) plain] at inst3 ⊢
              rw [instPlug inst3] at tail3
              simp [Core.Families.Example.plug] at tail3
              cases tail3 with
              | nil => exact ⟨_,_,_,_,rfl,rfl,rfl⟩
              | pi head4 =>
                rcases head4 with h | ⟨bad,_⟩
                · cases h
                · cases bad
            · cases bad
        · cases bad
    · cases bad


/-! The closed terms of the List family at arbitrary indices. -/

def tySort : Expr := .sort (.succ (.param 1))
def famAt (f : Nat) : Expr := .const f [.param 1]
def motT (f : Nat) : Expr := .pi (.app (famAt f) (.bvar 0)) (.sort (.param 0))
def nilMinorT (n : Nat) : Expr := .app (.bvar 0) (.app (.const n [.param 1]) (.bvar 1))
def consMinorT (f c : Nat) : Expr :=
  .pi (.bvar 2) (.pi (.app (famAt f) (.bvar 3)) (.pi (.app (.bvar 3) (.bvar 0))
    (.app (.bvar 4) (.app (.app (.app (.const c [.param 1]) (.bvar 5)) (.bvar 2)) (.bvar 1)))))

/-- The List recursor type at arbitrary indices. -/
def recTypeAt (f n c : Nat) : Expr :=
  .pi tySort (.pi (motT f) (.pi (nilMinorT n) (.pi (consMinorT f c)
    (.pi (.app (famAt f) (.bvar 3)) (.app (.bvar 3) (.bvar 0))))))

def nilRhsAt (f n c : Nat) : Expr :=
  .lam tySort (.lam (motT f) (.lam (nilMinorT n) (.lam (consMinorT f c) (.bvar 1))))

def consRhsAt (f n c r : Nat) : Expr :=
  .lam tySort (.lam (motT f) (.lam (nilMinorT n) (.lam (consMinorT f c)
    (.lam (.bvar 3) (.lam (.app (famAt f) (.bvar 4))
      (.app (.app (.app (.bvar 2) (.bvar 1)) (.bvar 0))
        (.app (.app (.app (.app (.app (.const r [.param 0,.param 1]) (.bvar 5)) (.bvar 4)) (.bvar 3)) (.bvar 2))
          (.bvar 0))))))))

theorem recTypeAtReference : recTypeAt 0 1 2 = Example.ListFamily.recursorType := rfl
theorem nilRhsAtReference : nilRhsAt 0 1 2 = Example.ListFamily.nilBody := rfl
theorem consRhsAtReference : consRhsAt 0 1 2 3 = Example.ListFamily.consBody := rfl


/-! The opened locals of the certificate, at arbitrary depths. -/

def aV (dA : Nat) : Expr := .fvar dA tySort
def motV (f dA mD : Nat) : Expr := .fvar mD (.pi (.app (famAt f) (aV dA)) (.sort (.param 0)))
def nilV (f n dA mD nD : Nat) : Expr :=
  .fvar nD (.app (motV f dA mD) (.app (.const n [.param 1]) (aV dA)))
def headV (dA hD : Nat) : Expr := .fvar hD (aV dA)
def tailV (f dA tD : Nat) : Expr := .fvar tD (.app (famAt f) (aV dA))
def ihV (f dA mD tD iD : Nat) : Expr := .fvar iD (.app (motV f dA mD) (tailV f dA tD))
def consTy (f c dA mD hD tD iD : Nat) : Expr :=
  closePiRaw [headV dA hD,tailV f dA tD,ihV f dA mD tD iD]
    (.app (motV f dA mD) (.app (.app (.app (.const c [.param 1]) (aV dA)) (headV dA hD)) (tailV f dA tD)))
def consV (f c dA mD cD hD tD iD : Nat) : Expr := .fvar cD (consTy f c dA mD hD tD iD)
def majV (f dA jD : Nat) : Expr := .fvar jD (.app (famAt f) (aV dA))

theorem recClose (f n c dA mD nD cD jD hD tD iD : Nat)
    (h1 : dA < mD) (h2 : mD < nD) (h3 : nD < cD) (h4 : cD < jD) (h5 : cD < hD) (h6 : hD < tD) (h7 : tD < iD) :
    closePiRaw [aV dA,motV f dA mD,nilV f n dA mD nD,consV f c dA mD cD hD tD iD,majV f dA jD]
      (.app (motV f dA mD) (majV f dA jD)) = recTypeAt f n c := by
  have e1 : dA ≠ mD := by omega
  have e2 : dA ≠ nD := by omega
  have e3 : dA ≠ cD := by omega
  have e4 : dA ≠ jD := by omega
  have e5 : mD ≠ nD := by omega
  have e6 : mD ≠ cD := by omega
  have e7 : mD ≠ jD := by omega
  have e8 : nD ≠ cD := by omega
  have e9 : nD ≠ jD := by omega
  have e10 : cD ≠ jD := by omega
  have e11 : dA ≠ hD := by omega
  have e12 : dA ≠ tD := by omega
  have e13 : dA ≠ iD := by omega
  have e14 : mD ≠ hD := by omega
  have e15 : mD ≠ tD := by omega
  have e16 : mD ≠ iD := by omega
  have e17 : hD ≠ tD := by omega
  have e18 : hD ≠ iD := by omega
  have e19 : tD ≠ iD := by omega
  simp [closePiRaw,abstractLocal,aV,motV,nilV,consV,majV,consTy,headV,tailV,ihV,apps,recTypeAt,motT,nilMinorT,
    consMinorT,tySort,famAt,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18,e19,
    Ne.symm e1,Ne.symm e2,Ne.symm e3,Ne.symm e4,Ne.symm e5,Ne.symm e6,Ne.symm e7,Ne.symm e8,Ne.symm e9,
    Ne.symm e10,Ne.symm e11,Ne.symm e12,Ne.symm e13,Ne.symm e14,Ne.symm e15,Ne.symm e16,Ne.symm e17,
    Ne.symm e18,Ne.symm e19]


theorem nilClose (f n c dA mD nD cD hD tD iD : Nat)
    (h1 : dA < mD) (h2 : mD < nD) (h3 : nD < cD) (h5 : cD < hD) (h6 : hD < tD) (h7 : tD < iD) :
    closeLamRaw [aV dA,motV f dA mD,nilV f n dA mD nD,consV f c dA mD cD hD tD iD]
      (nilV f n dA mD nD) = nilRhsAt f n c := by
  have e1 : dA ≠ mD := by omega
  have e2 : dA ≠ nD := by omega
  have e3 : dA ≠ cD := by omega
  have e5 : mD ≠ nD := by omega
  have e6 : mD ≠ cD := by omega
  have e8 : nD ≠ cD := by omega
  have e11 : dA ≠ hD := by omega
  have e12 : dA ≠ tD := by omega
  have e13 : dA ≠ iD := by omega
  have e14 : mD ≠ hD := by omega
  have e15 : mD ≠ tD := by omega
  have e16 : mD ≠ iD := by omega
  have e17 : hD ≠ tD := by omega
  have e18 : hD ≠ iD := by omega
  have e19 : tD ≠ iD := by omega
  simp [closeLamRaw,closePiRaw,abstractLocal,aV,motV,nilV,consV,consTy,headV,tailV,ihV,nilRhsAt,motT,nilMinorT,
    consMinorT,tySort,famAt,e1,e2,e3,e5,e6,e8,e11,e12,e13,e14,e15,e16,e17,e18,e19,
    Ne.symm e1,Ne.symm e2,Ne.symm e3,Ne.symm e5,Ne.symm e6,Ne.symm e8,Ne.symm e11,Ne.symm e12,Ne.symm e13,
    Ne.symm e14,Ne.symm e15,Ne.symm e16,Ne.symm e17,Ne.symm e18,Ne.symm e19]

theorem consClose (f n c r dA mD nD cD hD tD iD : Nat)
    (h1 : dA < mD) (h2 : mD < nD) (h3 : nD < cD) (h5 : cD < hD) (h6 : hD < tD) (h7 : tD < iD) :
    closeLamRaw [aV dA,motV f dA mD,nilV f n dA mD nD,consV f c dA mD cD hD tD iD,headV dA hD,tailV f dA tD]
      (.app (.app (.app (consV f c dA mD cD hD tD iD) (headV dA hD)) (tailV f dA tD))
        (.app (apps (.const r [.param 0,.param 1])
          [aV dA,motV f dA mD,nilV f n dA mD nD,consV f c dA mD cD hD tD iD]) (tailV f dA tD))) =
      consRhsAt f n c r := by
  have e1 : dA ≠ mD := by omega
  have e2 : dA ≠ nD := by omega
  have e3 : dA ≠ cD := by omega
  have e5 : mD ≠ nD := by omega
  have e6 : mD ≠ cD := by omega
  have e8 : nD ≠ cD := by omega
  have e11 : dA ≠ hD := by omega
  have e12 : dA ≠ tD := by omega
  have e13 : dA ≠ iD := by omega
  have e14 : mD ≠ hD := by omega
  have e15 : mD ≠ tD := by omega
  have e16 : mD ≠ iD := by omega
  have e17 : hD ≠ tD := by omega
  have e18 : hD ≠ iD := by omega
  have e19 : tD ≠ iD := by omega
  have e20 : nD ≠ hD := by omega
  have e21 : nD ≠ tD := by omega
  have e22 : nD ≠ iD := by omega
  have e23 : cD ≠ tD := by omega
  have e24 : cD ≠ iD := by omega
  have e25 : cD ≠ hD := by omega
  simp [closeLamRaw,closePiRaw,abstractLocal,apps,aV,motV,nilV,consV,consTy,headV,tailV,ihV,consRhsAt,motT,
    nilMinorT,consMinorT,tySort,famAt,e1,e2,e3,e5,e6,e8,e11,e12,e13,e14,e15,e16,e17,e18,e19,e20,e21,e22,e23,e24,e25,Ne.symm e25,
    Ne.symm e1,Ne.symm e2,Ne.symm e3,Ne.symm e5,Ne.symm e6,Ne.symm e8,Ne.symm e11,Ne.symm e12,Ne.symm e13,
    Ne.symm e14,Ne.symm e15,Ne.symm e16,Ne.symm e17,Ne.symm e18,Ne.symm e19,Ne.symm e20,Ne.symm e21,
    Ne.symm e22,Ne.symm e23,Ne.symm e24]


theorem occursApp {c : Nat} {us vs : List Level} {x : Expr}
    (h : Occurs (.app (.const c us) x) [.const c vs] false) : False := by
  generalize hb : false = b at h
  cases h with
  | occurs_leaf _ _ leaf => simp [occurrenceLeaf] at leaf
  | occurs_app _ _ _ left right first second =>
    have : left = false := by
      cases left with
      | false => rfl
      | true => simp at hb
    subst this
    exact NaturalGeneral.occursSelf first

theorem occursFvar {d : Nat} {t : Expr} {block : List Expr} (h : Occurs (.fvar d t) block true) : False := by
  generalize hb : true = b at h
  cases h
  all_goals simp_all [occurrenceLeaf]

theorem appsAppConst {c : Nat} {us : List Level} {a a' : Expr} {is : List Expr}
    (h : apps (.const c us) (a :: is) = .app (.const c us) a') : is = [] ∧ a = a' := by
  rcases List.eq_nil_or_concat is with rfl | ⟨xs,y,rfl⟩
  · simp only [apps,List.foldl_cons,List.foldl_nil] at h
    exact ⟨rfl,(Expr.app.inj h).2⟩
  · simp only [apps,List.foldl_cons,List.concat_eq_append,List.foldl_append,List.foldl_nil] at h
    obtain ⟨h1,_⟩ := Expr.app.inj h
    have := (NaturalGeneral.appsConst (f := .app (.const c us) a) (xs := xs) h1)
    obtain ⟨_,eq⟩ := this
    cases eq

theorem opensStuck {ann : Nat → Option Nat} {Γ : Context} {p f : Nat} {us : List Level} {x : Expr}
    {xs ds : List Expr} {z : Expr} (cons : us ≠ []) (noValue : ∀ v q, ¬ Γ.1.constValue f v q)
    (notRec : Γ.1.kind f ≠ .recursorSlot)
    (h : Opens ann Γ false p (.app (.const f us) x) xs ds z) :
    xs = [] ∧ ds = [] ∧ z = .app (.const f us) x := by
  cases h with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | pi head =>
    rcases head with h | ⟨_,red⟩
    · cases h
    · exact (noAppConstRed cons noValue notRec (.inr rfl) red).elim


theorem snocInj {α : Type _} {xs ys : List α} {x y : α} (h : xs ++ [x] = ys ++ [y]) :
    xs = ys ∧ x = y := by
  obtain ⟨h1,h2⟩ := List.append_inj' h rfl
  exact ⟨h1,List.singleton_inj.mp h2⟩

/-- A single field whose type is a local has no hypothesis and no call. -/
theorem recFieldsHead {ann : Nat → Option Nat} {ΓF : Context} {b : Block} {m : Member}
    {params : List Expr} {minDepth : Nat} {motive recApplied x : Expr} {a : Nat} {t : Expr}
    {hs cs ws rs : List Expr} {flag : Bool}
    (h : RecursiveFields ann ΓF b m params minDepth motive recApplied [x] [.fvar a t] hs cs ws rs flag) :
    hs = [] ∧ cs = [] := by
  generalize ef : [x] = fs at h
  generalize ed : [Expr.fvar a t] = ds at h
  cases h with
  | nil => simp at ef
  | plain fields domains hyps calls walked recursiveFields x' domain _ step absent =>
    obtain ⟨hf,_⟩ := snocInj (show fields ++ [x'] = [] ++ [x] from ef.symm)
    obtain ⟨hd,_⟩ := snocInj (show domains ++ [domain] = [] ++ [Expr.fvar a t] from ed.symm)
    subst hf; subst hd
    exact NaturalGeneral.RecursiveFields.noFields step
  | erased fields domains hyps calls walked recursiveFields args argumentDomains x' domain terminal cursor _ step view absent =>
    obtain ⟨_,hd⟩ := snocInj (show domains ++ [domain] = [] ++ [Expr.fvar a t] from ed.symm)
    subst hd
    exact (occursFvar view.occurs).elim
  | recursive fields domains hyps calls walked recursiveFields args argumentDomains indices
      x' domain terminal cursor hypType call hypDepth _ step view target _ hyp recur =>
    obtain ⟨_,hd⟩ := snocInj (show domains ++ [domain] = [] ++ [Expr.fvar a t] from ed.symm)
    subst hd
    exact (occursFvar view.occurs).elim

/-- The two fields of the cons telescope: a plain head and a recursive tail. -/
theorem recFieldsCons {ann : Nat → Option Nat} {ΓF : Context} {b : Block} {m : Member}
    {A : Expr} {minDepth : Nat} {motive recApplied x1 x2 : Expr} {a : Nat} {t : Expr}
    {f : Nat} {us : List Level} {hs cs ws rs : List Expr} {flag : Bool}
    (fam : recursiveFamily b m = .const f us) (cons : us ≠ [])
    (noValue : ∀ v q, ¬ ΓF.1.constValue f v q) (notRec : ΓF.1.kind f ≠ .recursorSlot)
    (h : RecursiveFields ann ΓF b m [A] minDepth motive recApplied [x1,x2]
      [.fvar a t,.app (.const f us) A] hs cs ws rs flag) :
    ∃ hd, hs = [.fvar hd (.app motive x2)] ∧ cs = [.app recApplied x2] := by
  generalize ef : [x1,x2] = fs at h
  generalize ed : [Expr.fvar a t,Expr.app (.const f us) A] = ds at h
  have reduces {u v : Expr} (r : Reduces ΓF u v) (s : u = .app (.const f us) A) : v = u := by
    rcases r with r | r
    · exact r.symm
    · exact (noAppConstRed cons noValue notRec (.inr s) r).elim
  cases h with
  | nil => simp at ef
  | plain fields domains hyps calls walked recursiveFields x' domain _ step absent =>
    obtain ⟨_,hd⟩ := snocInj (show domains ++ [domain] = [Expr.fvar a t] ++ [Expr.app (.const f us) A] from ed.symm)
    subst hd
    rw [fam] at absent
    exact (occursApp absent).elim
  | erased fields domains hyps calls walked recursiveFields args argumentDomains x' domain terminal cursor _ step view absent =>
    obtain ⟨_,hd⟩ := snocInj (show domains ++ [domain] = [Expr.fvar a t] ++ [Expr.app (.const f us) A] from ed.symm)
    subst hd
    obtain ⟨_,_,rfl⟩ := opensStuck cons noValue notRec view.opens
    rw [reduces view.reduces rfl,fam] at absent
    exact (occursApp absent).elim
  | recursive fields domains hyps calls walked recursiveFields args argumentDomains indices
      x' domain terminal cursor hypType call hypDepth _ step view target _ hyp recur =>
    obtain ⟨hf,hx⟩ := snocInj (show fields ++ [x'] = [x1] ++ [x2] from ef.symm)
    obtain ⟨hd,hdd⟩ := snocInj (show domains ++ [domain] = [Expr.fvar a t] ++ [Expr.app (.const f us) A] from ed.symm)
    subst hf; subst hd; subst hx; subst hdd
    obtain ⟨rfl,_,rfl⟩ := opensStuck cons noValue notRec view.opens
    rw [reduces view.reduces rfl,fam] at target
    have target' : apps (.const f us) (A :: indices) = .app (.const f us) A := target.symm
    obtain ⟨rfl,_⟩ := appsAppConst target'
    obtain ⟨rfl,rfl⟩ := recFieldsHead step
    rw [NaturalGeneral.ClosePi.raw hyp,NaturalGeneral.CloseLam.raw recur]
    exact ⟨hypDepth,rfl,rfl⟩


private theorem positiveAtZero (u : Level) : positive u = decide (0 < value (fun _ => 0) u) := by
  induction u with
  | zero => rfl
  | param => rfl
  | succ a ih => simp [positive,value]
  | max a b ih kh =>
    have eq : 0 < max (value (fun _ => 0) a) (value (fun _ => 0) b) ↔
      0 < value (fun _ => 0) a ∨ 0 < value (fun _ => 0) b := by omega
    simp [positive,value,ih,kh,eq,Bool.decide_or]
  | imax a b ih kh =>
    by_cases zero : value (fun _ => 0) b = 0
    · simp [positive,value,kh,zero]
    · have h : 0 < value (fun _ => 0) b := Nat.pos_of_ne_zero zero
      have pos : 0 < max (value (fun _ => 0) a) (value (fun _ => 0) b) := by omega
      simp [positive,value,kh,zero,h,pos]

/-- A block level that agrees with a successor level is positive. -/
theorem positiveOfSucc {k : Nat} {l : Level} (same : BlockLevel (.succ (.param k)) l) : positive l = true := by
  have h := BlockLevel.eval same ⟨fun _ => .anonymous,fun _ => .anonymous⟩ (fun _ => 0)
  rw [readLevel,readLevel] at h
  simp only [value] at h
  rw [positiveAtZero]
  simp only [decide_eq_true_eq]
  omega

theorem listShape {roles : Roles} {ann : Nat → Option Nat} {before : Context} {b : Block} {m : Member}
    {nil cons : Constructor}
    (family : RecursiveMember roles ann before b m) (ident : ListIdentity b m nil cons)
    (plain : ann m.former.index ≠ some 1)
    (noValue : ∀ v q, ¬ before.1.constValue m.former.index v q)
    (notRec : (withTypes before b roles b.formers).1.kind m.former.index ≠ .recursorSlot) :
    b.large = true ∧ m.isK = false ∧ m.numIndices = 0 ∧ nil.numFields = 0 ∧ cons.numFields = 2 ∧
      m.recursor.type = recTypeAt m.former.index nil.index cons.index ∧
      nil.rhs = nilRhsAt m.former.index nil.index cons.index ∧
      cons.rhs = consRhsAt m.former.index nil.index cons.index m.recursor.index := by
  obtain ⟨result,l,ps,is,pds,ids,minors,motiveDepth,majorDepth,shifted,terminal,motiveType,erasure,recursion,
    opening,elim,nm,ne,nr,_,constructors,rec⟩ := family.shape
  have uni : universes b.numUniverses b.large.toNat = [.param b.large.toNat] := by
    simp [universes,ident.universes]
  have shift := opening.shift
  rw [ident.former,uni] at shift
  have shiftEq := linstFormer shift
  have tele := opening.telescope
  rw [shiftEq] at tele
  obtain ⟨dA,hps,_,hterm⟩ := opensFormer tele opening.resultSort
  have indices : is = [] := by
    have len := congrArg List.length hps
    simp only [List.length_append,List.length_singleton,opening.paramCount,ident.params] at len
    exact List.eq_nil_of_length_eq_zero (by omega)
  subst indices
  have hps' : ps = [.fvar dA (.sort (.succ (.param b.large.toNat)))] := by simpa using hps
  subst hps'
  have resultEq : result = .succ (.param b.large.toNat) := by
    have r := opening.resultSort
    rw [hterm] at r
    rcases r with r | r
    · exact (Expr.sort.inj r).symm
    · exact (Core.Examples.Inversion.noSort r).elim
  have large : b.large = true := by
    rw [elim.large]
    have pos : positive l = true := positiveOfSucc (resultEq ▸ opening.sameLevel)
    simp [pos]
  have k : b.large.toNat = 1 := by simp [large]
  simp only [k] at constructors rec opening
  have numIdx : m.numIndices = 0 := by simpa using opening.indexCount.symm
  have fam : recursiveFamily b m = .const m.former.index [.param 1] := by
    simp [recursiveFamily,universes,ident.universes,k]
  have motEq : motiveType = .pi (.app (.const m.former.index [.param 1]) (.fvar dA (.sort (.succ (.param 1)))))
      (.sort (.param 0)) := by
    have h := NaturalGeneral.ClosePi.raw rec.motiveShape
    simpa [closePiRaw,apps,fam,large] using h
  subst motEq
  have two : m.ctors.length = 2 := by rw [ident.ctors]; rfl
  obtain ⟨mN,mC,rfl⟩ : ∃ a c, minors = [a,c] := by
    match minors, nm.trans two with
    | [a,c], _ => exact ⟨a,c,rfl⟩
  obtain ⟨eN,eC,rfl⟩ : ∃ a c, erasure = [a,c] := by
    match erasure, ne.trans two with
    | [a,c], _ => exact ⟨a,c,rfl⟩
  obtain ⟨rN,rC,rfl⟩ : ∃ a c, recursion = [a,c] := by
    match recursion, nr.trans two with
    | [a,c], _ => exact ⟨a,c,rfl⟩
  have certN := constructors 0 nil mN eN rN (by simp [ident.ctors]) rfl rfl rfl
  have certC := constructors 1 cons mC eC rC (by simp [ident.ctors]) rfl rfl rfl
  clear constructors
  have uni1 : universes b.numUniverses b.large.toNat = [.param 1] := by rw [uni,k]
  have notPi (x : List Expr) : (apps (recursiveFamily b m) x).isPi = false :=
    appsNotPi (by rw [fam]; rfl) x
  -- nil
  obtain ⟨_,shN,fieldsN,pdsN,domsN,riN,hypsN,callsN,walkedN,rfN,mnDepth,mnType,sortsN,openN,_,fieldsRN,_,minorN,_⟩ :=
    certN
  have shiftN := openN.shift
  rw [ident.nilType,uni1] at shiftN
  have shEqN := linstNil shiftN
  have teleN := openN.telescope
  rw [shEqN] at teleN
  obtain ⟨dN,XN,hxsN,_,_⟩ := opensNil teleN
  have fieldsNeq : fieldsN = [] := by
    have := congrArg List.length hxsN
    simp at this
    exact this
  subst fieldsNeq
  obtain ⟨rfl,rfl⟩ := NaturalGeneral.RecursiveFields.noFields fieldsRN
  have riNeq : riN = [] := List.eq_nil_of_length_eq_zero (openN.indexCount.trans numIdx)
  subst riNeq
  have nilFields : nil.numFields = 0 := by simpa using openN.fieldCount.symm
  have mNeq := minorN.localExpr
  have mnTypeEq := NaturalGeneral.ClosePi.raw minorN.typeShape
  have nilRhsRaw := NaturalGeneral.CloseLam.raw minorN.equationBody
  subst mNeq
  have mnTypeEq' : mnType = .app (motV m.former.index dA motiveDepth)
      (.app (.const nil.index [.param 1]) (aV dA)) := by
    rw [mnTypeEq]
    simp [closePiRaw,apps,uni1,motV,aV,tySort,famAt]
  subst mnTypeEq'
  -- cons
  obtain ⟨_,shC,fieldsC,pdsC,domsC,riC,hypsC,callsC,walkedC,rfC,mcDepth,mcType,sortsC,openC,_,fieldsRC,_,minorC,_⟩ :=
    certC
  have shiftC := openC.shift
  rw [ident.consType,uni1] at shiftC
  have shEqC := linstCons shiftC
  have teleC := openC.telescope
  rw [shEqC] at teleC
  obtain ⟨dC1,XC,dh,dt,hxsC,hdsC,hzC⟩ := opensCons teleC plain (notPi _)
  simp only [List.singleton_append,List.cons.injEq] at hxsC
  obtain ⟨⟨rfl,rfl⟩,hfC⟩ := hxsC
  subst hfC
  obtain ⟨x0,rfl⟩ : ∃ x, pdsC = [x] := List.length_eq_one_iff.mp openC.paramCount
  simp only [List.singleton_append,List.cons.injEq] at hdsC
  obtain ⟨_,hdC⟩ := hdsC
  subst hdC
  have consFields : cons.numFields = 2 := by simpa using openC.fieldCount.symm
  have riCeq : riC = [] := List.eq_nil_of_length_eq_zero (openC.indexCount.trans numIdx)
  subst riCeq
  obtain ⟨iD,hhyps,hcalls⟩ := recFieldsCons (ΓF := withTypes before b roles b.formers) (A := .fvar dA (.sort (.succ (.param 1)))) fam (by simp)
    (fun v q h => noValue v q h) notRec fieldsRC
  subst hhyps; subst hcalls
  have mCeq := minorC.localExpr
  have mcTypeEq := NaturalGeneral.ClosePi.raw minorC.typeShape
  have consRhsRaw := NaturalGeneral.CloseLam.raw minorC.equationBody
  subst mCeq
  have uni2 : universes (b.numUniverses + b.large.toNat) 0 = [.param 0,.param 1] := by
    rw [ident.universes,k]; rfl
  simp only [uni1,uni2] at mcTypeEq consRhsRaw
  have mcTypeEq' : mcType = consTy m.former.index cons.index dA motiveDepth dh dt iD := by
    rw [mcTypeEq]; rfl
  subst mcTypeEq'
  simp only [fam] at rec
  have order : LocalsAfter [aV dA,motV m.former.index dA motiveDepth,
      nilV m.former.index nil.index dA motiveDepth mnDepth,
      consV m.former.index cons.index dA motiveDepth mcDepth dh dt iD,
      majV m.former.index dA majorDepth] 0 := rec.localOrder
  obtain ⟨_,_,e1,o1,_,order⟩ := NaturalGeneral.LocalsAfter.snoc (p := [aV dA,motV m.former.index dA motiveDepth,
      nilV m.former.index nil.index dA motiveDepth mnDepth,
      consV m.former.index cons.index dA motiveDepth mcDepth dh dt iD]) order
  obtain ⟨_,_,e2,o2,_,order⟩ := NaturalGeneral.LocalsAfter.snoc (p := [aV dA,motV m.former.index dA motiveDepth,
      nilV m.former.index nil.index dA motiveDepth mnDepth]) order
  obtain ⟨_,_,e3,o3,_,order⟩ := NaturalGeneral.LocalsAfter.snoc (p := [aV dA,motV m.former.index dA motiveDepth]) order
  obtain ⟨_,_,e4,o4,_,_⟩ := NaturalGeneral.LocalsAfter.snoc (p := [aV dA]) order
  have fieldOrder : LocalsAfter [headV dA dh,tailV m.former.index dA dt]
      (arrayFvb [aV dA,motV m.former.index dA motiveDepth,
      nilV m.former.index nil.index dA motiveDepth mnDepth,
      consV m.former.index cons.index dA motiveDepth mcDepth dh dt iD]) := openC.fieldOrder
  obtain ⟨_,_,e5,o5,l5,fieldOrder⟩ := NaturalGeneral.LocalsAfter.snoc (p := [headV dA dh]) fieldOrder
  obtain ⟨_,_,e6,o6,l6,_⟩ := NaturalGeneral.LocalsAfter.snoc (p := []) fieldOrder
  have hypOrder : LocalsAfter [ihV m.former.index dA motiveDepth dt iD]
      (max (arrayFvb [headV dA dh,tailV m.former.index dA dt])
        (arrayFvb [aV dA,motV m.former.index dA motiveDepth,
      nilV m.former.index nil.index dA motiveDepth mnDepth,
      consV m.former.index cons.index dA motiveDepth mcDepth dh dt iD])) := minorC.orderedHyps
  obtain ⟨_,_,e7,o7,l7,_⟩ := NaturalGeneral.LocalsAfter.snoc (p := []) hypOrder
  cases e1; cases e2; cases e3; cases e4; cases e5; cases e6; cases e7
  simp only [arrayFvb,Expr.fvb,List.foldr_cons,List.foldr_nil,aV,motV,nilV,consV,majV,headV,tailV,ihV]
    at o1 o2 o3 o4 o5 l5 o6 l6 o7 l7
  have h1 : dA < motiveDepth := by omega
  have h2 : motiveDepth < mnDepth := by omega
  have h3 : mnDepth < mcDepth := by omega
  have h4 : mcDepth < majorDepth := by omega
  have h5 : mcDepth < dh := by omega
  have h6 : dh < dt := by omega
  have h7 : dt < iD := by omega
  refine ⟨large,?_,numIdx,nilFields,consFields,?_,?_,?_⟩
  · rw [elim.isK]; simp [ident.ctors]
  · have raw := NaturalGeneral.ClosePi.raw rec.typeShape
    rw [raw]
    exact recClose _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7
  · rw [nilRhsRaw]
    exact nilClose m.former.index nil.index cons.index dA motiveDepth mnDepth mcDepth dh dt iD h1 h2 h3 h5 h6 h7
  · rw [consRhsRaw]
    exact consClose m.former.index nil.index cons.index m.recursor.index dA motiveDepth mnDepth mcDepth dh dt iD
      h1 h2 h3 h5 h6 h7

theorem formerKind {before : Context} {roles : Roles} {b : Block} {m : Member} (one : b.members = [m]) :
    (withTypes before b roles b.formers).1.kind m.former.index ≠ .recursorSlot := by
  simp [withTypes,entriesSingle one,memberEntries,Entry.kind]

/-- Everything an installed List block fixes after translation. -/
structure ListCode (b : Block) (m : Member) (nil cons : Constructor) (n : Names) : Prop where
  large : b.large = true
  noIndices : m.numIndices = 0
  noK : m.isK = false
  nilFields : nil.numFields = 0
  consFields : cons.numFields = 2
  recType : (m.recursor.translate n b.recFormals).type =
    (Example.ListFamily.member.recursor.translate Example.ListFamily.names
      Example.ListFamily.block.recFormals).type
  rules : m.ctors.map (blockRule b n) =
    Example.ListFamily.member.ctors.map (blockRule Example.ListFamily.block Example.ListFamily.names)

theorem listCodeOfShape {b : Block} {m : Member} {nil cons : Constructor} {n : Names}
    (one : b.members = [m]) (ident : ListIdentity b m nil cons)
    (large : b.large = true) (noIndices : m.numIndices = 0) (noK : m.isK = false)
    (nilFields : nil.numFields = 0) (consFields : cons.numFields = 2)
    (recType : m.recursor.type = recTypeAt m.former.index nil.index cons.index)
    (nilRhs : nil.rhs = nilRhsAt m.former.index nil.index cons.index)
    (consRhs : cons.rhs = consRhsAt m.former.index nil.index cons.index m.recursor.index)
    (name : m.former.name = listName) (recName : m.recursor.name = m.former.name.str "rec")
    (named : ∀ e ∈ b.entries, n.constant e.constant.index = e.constant.name) :
    ListCode b m nil cons n := by
  have mAt : (m,0) ∈ b.members.zipIdx :=
    List.mk_mem_zipIdx_iff_getElem?.mpr (by rw [one]; rfl)
  have fMem : (⟨m.former,.former 0,b.numUniverses⟩ : Entry) ∈ b.entries := formerEntry one
  have cMem (j : Nat) (k : Constructor) (atJ : m.ctors[j]? = some k) :
      (⟨k.toConstant,.ctor 0 j,b.numUniverses⟩ : Entry) ∈ b.entries :=
    List.mem_append_left _ (List.mem_append_right _ (ctorEntryAt one atJ))
  have rMem : (⟨m.recursor,.recursor 0,b.numUniverses+b.large.toNat⟩ : Entry) ∈ b.entries := recEntry one
  have fN : n.constant m.former.index = listName := (named _ fMem).trans name
  have zN : n.constant nil.index = listNilName :=
    (named _ (cMem 0 nil (by rw [ident.ctors]; rfl))).trans ident.nilName
  have sN : n.constant cons.index = listConsName :=
    (named _ (cMem 1 cons (by rw [ident.ctors]; rfl))).trans ident.consName
  have rN : n.constant m.recursor.index = listName.str "rec" := by
    rw [named _ rMem,recName,name]
  have formals : b.recFormals = Example.ListFamily.block.recFormals := by
    simp [Block.recFormals,large,ident.universes]; rfl
  refine ⟨large,noIndices,noK,nilFields,consFields,?_,?_⟩
  · simp only [Constant.translate,formals,recType]
    simp [recTypeAt,term,declarationNames,fN,zN,sN,rN,famAt,motT,nilMinorT,consMinorT,tySort]
    rfl
  · rw [ident.ctors]
    simp only [List.map_cons,List.map_nil,blockRule,formals,nilRhs,consRhs,nilFields,consFields,zN,sN]
    simp [nilRhsAt,consRhsAt,term,declarationNames,fN,zN,sN,rN,famAt,motT,nilMinorT,consMinorT,tySort,apps]
    rfl


/-- The raw syntax a recursive List certificate fixes, at the block's own indices. -/
structure ListRaw (b : Block) (m : Member) (nil cons : Constructor) : Prop where
  large : b.large = true
  noIndices : m.numIndices = 0
  noK : m.isK = false
  nilFields : nil.numFields = 0
  consFields : cons.numFields = 2
  recType : m.recursor.type = recTypeAt m.former.index nil.index cons.index
  nilRhs : nil.rhs = nilRhsAt m.former.index nil.index cons.index
  consRhs : cons.rhs = consRhsAt m.former.index nil.index cons.index m.recursor.index

/-- An authenticated List block admitted by any family arm has the installed List shape. -/
theorem listRawOfStep {prior Γ Δ b m}
    (step : FamilyStep (Reserved.roles (canonical prior)) (Reserved.annotations (canonical prior)) Γ b Δ)
    (isRec : b.recursive = true) (member : m ∈ b.members) (name : m.former.name = listName)
    (new : NewNames prior (.family b))
    (matched : Reserved.blockMatches (canonical prior) b = true)
    (plain : Reserved.annotations (canonical prior) m.former.index ≠ some 1)
    (noValue : ∀ v q, ¬ (withColumns Γ b (Reserved.roles (canonical prior))).1.constValue
      m.former.index v q) :
    b.members = [m] ∧ m.recursor.name = m.former.name.str "rec" ∧
      ∃ nil cons, ListIdentity b m nil cons ∧ ListRaw b m nil cons := by
  cases step with
  | nonrecursive _ family _ _ _ _ _ => exact Bool.noConfusion (isRec.symm.trans family.nonrecursive)
  | empty _ family _ _ _ _ => exact Bool.noConfusion (isRec.symm.trans family.nonrecursive)
  | direct _ family _ _ _ _ => exact Bool.noConfusion (isRec.symm.trans family.nonrecursive)
  | «mutual» _ family _ _ _ _ _ => exact (ReservedEquality.blockMatchNotSeveral matched family.several).elim
  | directRecursive member' family idx decl recName types =>
    have same := List.mem_singleton.mp (family.single ▸ member)
    subst member'
    obtain ⟨nil,cons,ident⟩ := listIdentity family.single name new matched
    have := family.noParams
    rw [ident.params] at this
    exact absurd this (by decide)
  | recursive member' family idx decl recName types bodies =>
    have same := List.mem_singleton.mp (family.single ▸ member)
    subst member'
    obtain ⟨nil,cons,ident⟩ := listIdentity family.single name new matched
    obtain ⟨large,noK,indices,nf,cf,rt,nr,cr⟩ := listShape family ident plain noValue (formerKind family.single)
    exact ⟨family.single,recName,nil,cons,ident,⟨large,indices,noK,nf,cf,rt,nr,cr⟩⟩

theorem ListRaw.code {b : Block} {m : Member} {nil cons : Constructor} {n : Names}
    (one : b.members = [m]) (ident : ListIdentity b m nil cons) (raw : ListRaw b m nil cons)
    (name : m.former.name = listName) (recName : m.recursor.name = m.former.name.str "rec")
    (named : ∀ e ∈ b.entries, n.constant e.constant.index = e.constant.name) :
    ListCode b m nil cons n :=
  listCodeOfShape one ident raw.large raw.noIndices raw.noK raw.nilFields raw.consFields raw.recType
    raw.nilRhs raw.consRhs name recName named


/-- The installed shape of an authenticated List block, after translation under
names that agree with the declared names. -/
theorem listCodeOfStep {prior Γ Δ b m n}
    (step : FamilyStep (Reserved.roles (canonical prior)) (Reserved.annotations (canonical prior)) Γ b Δ)
    (isRec : b.recursive = true) (member : m ∈ b.members) (name : m.former.name = listName)
    (new : NewNames prior (.family b))
    (matched : Reserved.blockMatches (canonical prior) b = true)
    (plain : Reserved.annotations (canonical prior) m.former.index ≠ some 1)
    (noValue : ∀ v q, ¬ (withColumns Γ b (Reserved.roles (canonical prior))).1.constValue
      m.former.index v q)
    (named : ∀ e ∈ b.entries, n.constant e.constant.index = e.constant.name) :
    ∃ nil cons, ListIdentity b m nil cons ∧ ListRaw b m nil cons ∧ ListCode b m nil cons n := by
  obtain ⟨one,recName,nil,cons,ident,raw⟩ := listRawOfStep step isRec member name new matched plain noValue
  exact ⟨nil,cons,ident,raw,raw.code one ident name recName named⟩

end VLean.TermAdmission.ReservedListShape
