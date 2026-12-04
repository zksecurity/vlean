import Proof.AdmissionSoundness.FieldOccurrence
import Proof.CoreSoundness.UniverseSubstitution
import ConLeche.Kernel.Inductives.RecCheck

set_option autoImplicit false
namespace VLean.AdmissionSoundness
open VLean.Core VLean.CoreSoundness VLean.AdmissionRules

private theorem appendOpening {vs : List ConLeche.Expr} {t rest : ConLeche.Expr}
    {ds : List ConLeche.Expr} (opened : ConLeche.instPisWith vs t = some rest)
    (domains : ConLeche.targetPiDomsWith vs t = some ds) (xs : List ConLeche.Expr) :
    ConLeche.instPisWith (vs ++ xs) t = ConLeche.instPisWith xs rest ∧
    ConLeche.targetPiDomsWith (vs ++ xs) t =
      (ConLeche.targetPiDomsWith xs rest).map (ds ++ ·) := by
  induction vs generalizing t ds with
  | nil =>
    obtain rfl := Option.some.inj opened
    obtain rfl := Option.some.inj domains
    simp
  | cons v vs ih =>
    cases t <;> try contradiction
    case forallE a body =>
      obtain ⟨ds',hds,rfl⟩ := Option.map_eq_some_iff.mp domains
      have ⟨tail,doms⟩ := ih opened hds
      refine ⟨tail,?_⟩
      change Option.map (a :: ·) (ConLeche.targetPiDomsWith (vs ++ xs) (body.instantiate1 v)) = _
      rw [doms]
      cases ConLeche.targetPiDomsWith xs rest <;> rfl

-- For raw = 1 every snoc row opens a syntactic Pi. Read its declared
-- domain A separately from the chosen variable annotation X: the row may
-- use DefEq to relate them. Both the ordered domains and terminal survive.
theorem rawOpening {s : Store} {j : Inputs s} {reserved buses} (v : s.Valid j reserved buses)
    (providers : OpenRows s j) (decode : ∀ e xs k out, j.inst e xs k out → Inst e xs k out)
    {t block params xs ds result rank : Cell} (read : j.available (.openTele t block params 1 xs ds result rank))
    (names : Names) (index : Nat → Nat) :
    ConLeche.instPisWith ((s.terms xs).map (term names index)) (term names index (s.term t)) =
      some (term names index (s.term result)) ∧
    ConLeche.targetPiDomsWith ((s.terms xs).map (term names index)) (term names index (s.term t)) =
      some ((s.terms ds).map (term names index)) := by
  generalize he : (s.terms xs).length = n
  induction n using Nat.strongRecOn generalizing xs ds result rank with
  | ind n ih =>
    cases providers _ _ _ _ _ _ _ read <;> expose_names
    case open_tele_nil =>
      rw [nilArray v (xs := xs) (by apply ‹s.allStored .exprArray _›; simp) (by assumption),
        nilArray v (xs := ds) (by apply ‹s.allStored .exprArray _›; simp) (by assumption)]
      exact ⟨rfl,rfl⟩
    case open_tele_snoc =>
      have arr (a) (ha : a ∈ [p,xs,nil,args,block,params,ds,previousDomains]) :=
        ‹s.allStored .exprArray _› a ha
      have extend (a prev x : Cell) (mem : a ∈ [p,xs,nil,args,block,params,ds,previousDomains])
          (snoc : (s.exprArray a).snoc = 1) (hp : (s.exprArray a).prev = prev) (hx : (s.exprArray a).entry = x) :
          s.terms a = s.terms prev ++ [s.term x] := by rw [snocArray v (arr a mem) snoc,hp,hx]
      have hxs := extend xs p x (by simp) (by assumption) (by assumption) (by assumption)
      have hds := extend ds previousDomains A (by simp) (by assumption) (by assumption) (by assumption)
      have one := extend args nil x (by simp) (by assumption) (by assumption) (by assumption)
      rw [nilArray v (arr nil (by simp)) (by assumption),List.nil_append] at one
      rw [hxs,List.length_append,List.length_singleton] at he
      obtain ⟨op,dom⟩ := ih _ (by omega : (s.terms p).length < n) ‹j.read (.openTele ..)›.1 rfl
      have more := appendOpening op dom [term names index (s.term x)]
      have piShape := (v.expressions pi (by apply ‹s.allStored .expr _›; simp)).1
      simp only [Store.exprView,‹(s.expr pi).kind = 6›,‹(s.expr pi).x = A›,‹(s.expr pi).y = body›] at piShape
      rw [‹(1 : Cell) = 1 → cursor = pi› rfl, piShape.2.2] at more
      have inst := decode _ _ _ _ ‹j.read (.inst body args 0 result)›.2
      rw [one] at inst
      have step := instOne inst names index
      simpa [hxs,hds,term,ConLeche.instPisWith,ConLeche.targetPiDomsWith,step] using more

private theorem familyArity {s : Store} {j : Inputs s} {reserved buses} (v : s.Valid j reserved buses)
    {f : FamilyContext} {pubs : List Publication} (row : Admission s j pubs)
    (out : (⟨1,.free,.familyContext f⟩ : Publication) ∈ pubs) :
    (s.universes f.shifted).length = (s.slot f.ind).u.val := by
  cases row <;> simp [MemberPublication.outputs] at out
  case adm_family =>
    expose_names
    subst f
    rw [‹family = _›]
    exact (v.levelArrays shifted (by apply ‹s.allStored .levelArray _›; simp)).2.1.symm.trans
      (congrArg Fin.val ‹(s.levelArray shifted).len = (s.slot c).u›)

-- Each published constructor type, at its shifted instance, opens at the
-- exact parameters and fields to its member applied to the same parameters.
-- The two domain lists are read from this constructor's own OpenTele row.
set_option maxHeartbeats 1500000 in
theorem publishedCtorOpening {s : Store} {j : Inputs s} {reserved buses} (v : s.Valid j reserved buses)
    (providers : OpenRows s j) (decode : ∀ e xs k out, j.inst e xs k out → Inst e xs k out)
    (universes : ∀ e us out, j.linst e us out → LInst e us out)
    {pubs : List Publication} (row : InductiveFamily s j pubs) {k np nf rank : Cell}
    (hit : (⟨1,.free,.ctorData k np nf rank⟩ : Publication) ∈ pubs)
    (n : Names) (index : Nat → Nat) (inj : Function.Injective n.constant) (ps : List ConLeche.Name)
    (nd : ps.Nodup) (arity : ps.length = (s.slot k).u.val)
    (contexts : ∀ f, j.available (.familyContext f) → ∃ pubs, Admission s j pubs ∧
      (⟨1,.free,.familyContext f⟩ : Publication) ∈ pubs) :
    ∃ (f : FamilyContext) (fields pd fd : Cell) (slot : Nat) (vs : List Level) (tail : List Expr),
      j.available (.familyContext f) ∧ (s.terms f.block)[f.i.val]? = some (.const slot vs) ∧
      (s.terms f.params).length = np.val ∧ (s.terms fields).length = nf.val ∧
      (s.terms pd).length = np.val ∧ tail.length = f.indexCount.val ∧
      let args := (s.terms f.params ++ s.terms fields).map (term n index)
      let us := (s.universes f.shifted).map (level n)
      let t := (term (declarationNames n ps) id (s.term (s.slot k).ty)).instantiateLevelParams ps us
      ConLeche.instPisWith args t = some (ConLeche.Expr.mkAppN (.const (n.constant slot) us)
        ((s.terms f.params ++ tail).map (term n index))) ∧
      ConLeche.targetPiDomsWith args t = some ((s.terms pd ++ s.terms fd).map (term n index)) := by
  cases row <;> simp [MemberPublication.outputs] at hit
  case family_ctor =>
    expose_names
    obtain ⟨rfl,rfl,rfl,rfl⟩ := hit
    have arr (a) (ha : a ∈ [block,params,pre,fields,fullFields,resultIndices,fullResultIndices,hyps,calls,
        minorBinders,rhsBinders,ctors,minors,rhses,recEntries,motives,paramDomains,domains,fullDomains]) :=
      v.exprArrays a (‹s.allStored .exprArray _› _ ha)
    have ⟨op,dom⟩ := rawOpening v providers decode ‹j.read (.openTele kShifted block params 1 fullFields fullDomains result premise3Rank)›.1 n index
    have inst := universes _ _ _ ‹j.read (.lInst (s.slot k).ty shifted kShifted)›.2
    have ⟨slot,vs,tail,atSlot,count,head,children,_⟩ := recursiveTarget n inj index ‹j.read (.indApp result block i shifted params nidx)›.2
    have body := ConLeche.Expr.mkAppN_getApp (term n index (s.term result))
    rw [head,children] at body
    have shiftedArity : (s.universes shifted).length = ps.length := by
      obtain ⟨_,member,out⟩ := contexts family ‹j.read (.familyContext family)›.1
      have h := familyArity v member out
      rw [arity,‹(s.slot k).u = (s.slot c).u›]
      simpa [‹family = _›] using h
    have ty := plainView n index ps _ nd shiftedArity inst
    rw [concatList ‹j.read (.concat params fields fullFields)›.2,ty,← body] at op
    rw [concatList ‹j.read (.concat params fields fullFields)›.2,
      concatList ‹j.read (.concat paramDomains domains fullDomains)›.2,ty] at dom
    refine ⟨family,fields,paramDomains,domains,slot,vs,tail,‹j.read (.familyContext _)›.1,?_⟩
    rw [‹family = _›]
    exact ⟨atSlot,(arr params (by simp)).2.1.symm,(arr fields (by simp)).2.1.symm,
      (arr paramDomains (by simp)).2.1.symm.trans (congrArg Fin.val ‹(s.exprArray paramDomains).len = _›),
      count,op,dom⟩

end VLean.AdmissionSoundness
