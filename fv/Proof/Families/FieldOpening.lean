import ConLeche.Model.Inductives.GenOutFit1
import Proof.Families.Binders
import ConLeche.Model.Inductives.ContFrameRead
import ConLeche.Verify.TeleOpen

set_option autoImplicit false
namespace VLean.TermAdmission
open ConLeche (Name)
open ConLeche.Model

private theorem eraseInstantiation (v : ConLeche.Expr) (e : ConLeche.Expr) (k : Nat) :
    (e.instantiate1 v k).eraseFVarTys = e.eraseFVarTys.instantiate1 v.eraseFVarTys k := by
  induction e generalizing k <;> simp_all [ConLeche.Expr.instantiate1,ConLeche.Expr.eraseFVarTys,ConLeche.Expr.replaceFVars]
  case bvar i =>
    by_cases h : i = k <;> by_cases lt : i > k <;> simp [h,lt,ConLeche.Expr.replaceFVars]

theorem eraseApplication (f : ConLeche.Expr) (xs : List ConLeche.Expr) :
    (ConLeche.Expr.mkAppN f xs).eraseFVarTys = ConLeche.Expr.mkAppN f.eraseFVarTys (xs.map ConLeche.Expr.eraseFVarTys) := by
  induction xs generalizing f with
  | nil => rfl
  | cons a xs ih => exact ih (.app f a)

private theorem eraseClosed {e : ConLeche.Expr} (h : e.hasFvar = false) : e.eraseFVarTys = e := by
  induction e <;> simp_all [ConLeche.Expr.hasFvar,ConLeche.Expr.eraseFVarTys,ConLeche.Expr.replaceFVars]

-- Opening the original closed constructor at unannotated variables computes
-- the same field domains and terminal, with every variable annotation erased.
private theorem eraseOpening {as : List ConLeche.Expr} {e t : ConLeche.Expr} {ds : List ConLeche.Expr}
    (op : ConLeche.instPisWith as e = some t) (dom : ConLeche.targetPiDomsWith as e = some ds) :
    ConLeche.instPisWith (as.map ConLeche.Expr.eraseFVarTys) e.eraseFVarTys = some t.eraseFVarTys ∧
    ConLeche.targetPiDomsWith (as.map ConLeche.Expr.eraseFVarTys) e.eraseFVarTys = some (ds.map ConLeche.Expr.eraseFVarTys) := by
  induction as generalizing e ds with
  | nil => simpa [ConLeche.instPisWith,ConLeche.targetPiDomsWith] using
      And.intro (congrArg (some ∘ ConLeche.Expr.eraseFVarTys) (Option.some.inj op)) (congrArg (some ∘ List.map ConLeche.Expr.eraseFVarTys) (Option.some.inj dom))
  | cons a as ih =>
    cases e <;> try contradiction
    case forallE d b =>
      obtain ⟨ds',h,rfl⟩ := Option.map_eq_some_iff.mp dom
      obtain ⟨hop,hds⟩ := ih op h
      rw [eraseInstantiation] at hop hds
      change _ ∧ Option.map (d.eraseFVarTys :: ·) _ = _
      exact ⟨hop,congrArg (Option.map (d.eraseFVarTys :: ·)) hds⟩

private theorem splitOpen {ps fs : List ConLeche.Expr} {e t : ConLeche.Expr} {pd fd : List ConLeche.Expr}
    (lp : ps.length = pd.length) (op : ConLeche.instPisWith (ps ++ fs) e = some t)
    (dom : ConLeche.targetPiDomsWith (ps ++ fs) e = some (pd ++ fd)) :
    ∃ b, ConLeche.instPisWith ps e = some b ∧ ConLeche.instPisWith fs b = some t ∧
      ConLeche.targetPiDomsWith fs b = some fd := by
  induction ps generalizing e pd with
  | nil =>
    obtain rfl : pd = [] := List.length_eq_zero_iff.mp lp.symm
    exact ⟨e,rfl,op,dom⟩
  | cons x ps ih =>
    cases pd with
    | nil => contradiction
    | cons a pd =>
      cases e <;> try contradiction
      case forallE d b =>
        obtain ⟨ds,h,he⟩ := Option.map_eq_some_iff.mp dom
        obtain ⟨rfl,rfl⟩ := List.cons.inj he
        exact ih (by simpa using lp) op h

-- A constant applied solely to earlier parameters cannot have been
-- introduced by instantiating the new field variable.
private def StableAt (d : Nat) (e : ConLeche.Expr) : Prop :=
  ∀ (body ty : ConLeche.Expr) (k : Nat), body.instantiate1 (.fvar d ty) k = e → body = e

private theorem spineStable (n : Name) (us : List ConLeche.Level) (p d : Nat) (le : p ≤ d) :
    StableAt d (ConLeche.Expr.mkAppN (.const n us) (ConLeche.nestPhs p)) := by
  have const : StableAt d (.const n us) := by
    intro body ty k h
    cases body <;> simp_all [ConLeche.Expr.instantiate1]
    case bvar i => by_cases hi : i = k <;> by_cases lt : i > k <;> simp_all
  have var (i : Nat) (lt : i < d) : StableAt d (.fvar i (.sort .zero)) := by
    intro body ty k h
    cases body <;> simp_all [ConLeche.Expr.instantiate1]
    case bvar j => by_cases hj : j = k <;> by_cases hlt : j > k <;> simp_all <;> omega
  have app {a b : ConLeche.Expr} (ha : StableAt d a) (hb : StableAt d b) : StableAt d (.app a b) := by
    intro body ty k h
    cases body <;> simp_all [ConLeche.Expr.instantiate1]
    case bvar i => by_cases hi : i = k <;> by_cases lt : i > k <;> simp_all
    case app f x => exact ⟨ha _ _ _ h.1,hb _ _ _ h.2⟩
  suffices ∀ xs : List ConLeche.Expr, (∀ x ∈ xs, StableAt d x) → ∀ f, StableAt d f → StableAt d (ConLeche.Expr.mkAppN f xs) by
    apply this _ _ _ const
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    exact var i (Nat.lt_of_lt_of_le (List.mem_range.mp hi) le)
  intro xs
  induction xs with
  | nil => exact fun _ _ h => h
  | cons a xs ih =>
    intro h f hf
    exact ih (fun x hx => h _ (List.mem_cons_of_mem _ hx)) _ (app hf (h _ List.mem_cons_self))

-- Opening one binder cannot introduce an application node. A stable prefix
-- of the result application was already present before that binder.
private theorem suffixBeforeOpen {d : Nat} {ty head : ConLeche.Expr} (fixed : StableAt d head)
    {e : ConLeche.Expr} {indices : List ConLeche.Expr} {k : Nat}
    (after : e.instantiate1 (.fvar d ty) k = head.mkAppN indices) :
    ∃ before, e = head.mkAppN before ∧ before.map (fun x => x.instantiate1 (.fvar d ty) k) = indices := by
  suffices go : ∀ xs : List ConLeche.Expr, ∀ e : ConLeche.Expr,
      e.instantiate1 (.fvar d ty) k = head.mkAppN xs.reverse →
      ∃ ys, e = head.mkAppN ys ∧ ys.map (fun x => x.instantiate1 (.fvar d ty) k) = xs.reverse by
    simpa using go indices.reverse e (by simpa using after)
  intro xs
  induction xs with
  | nil => exact fun e h => ⟨[],fixed e ty k h,rfl⟩
  | cons x xs ih =>
    intro e h
    rw [List.reverse_cons,ConLeche.Expr.mkAppN_append_one] at h
    cases e <;> try contradiction
    case bvar i =>
      by_cases eq : i = k <;> by_cases lt : i > k <;> simp_all [ConLeche.Expr.instantiate1]
    case app a b =>
      obtain ⟨fa,xb⟩ := ConLeche.Expr.app.inj h
      obtain ⟨ys,rfl,size⟩ := ih a fa
      exact ⟨ys ++ [b],(ConLeche.Expr.mkAppN_append_one ..).symm,by simp [size,xb]⟩

private theorem stripFieldIndices {fs ds indices : List ConLeche.Expr} {e : ConLeche.Expr} {us : List ConLeche.Level} {n : Name}
    {p : Nat} {fieldMembers indexMembers : List Name} (vars : ∀ x ∈ fs, ∃ d a, p ≤ d ∧ x = .fvar d a)
    (op : ConLeche.instPisWith fs e = some (ConLeche.Expr.mkAppN (.const n us) (ConLeche.nestPhs p ++ indices)))
    (dom : ConLeche.targetPiDomsWith fs e = some ds) (clear : ∀ a ∈ ds, a.nestOcc fieldMembers 0 0 = false)
    (clearIx : ∀ a ∈ indices, a.nestOcc indexMembers 0 0 = false) :
    ∃ raw rawIndices, e.stripPis fs.length =
        some (raw,ConLeche.Expr.mkAppN (.const n us) (ConLeche.nestPhs p ++ rawIndices)) ∧
      rawIndices.length = indices.length ∧ (∀ a ∈ raw, a.nestOcc fieldMembers 0 0 = false) ∧
      ∀ a ∈ rawIndices, a.nestOcc indexMembers 0 0 = false := by
  induction fs generalizing e ds with
  | nil => exact ⟨[],indices,congrArg (fun r => some ([],r)) (Option.some.inj op),rfl,by simp,clearIx⟩
  | cons x fs ih =>
    obtain ⟨d,a,le,rfl⟩ := vars x List.mem_cons_self
    cases e <;> try contradiction
    case forallE D B =>
      obtain ⟨tail,ht,rfl⟩ := Option.map_eq_some_iff.mp dom
      obtain ⟨raw,openedIndices,h,idxCount,hn,hiClear⟩ := ih (fun z hz => vars _ (List.mem_cons_of_mem _ hz)) op ht
        (fun z hz => clear z (List.mem_cons_of_mem _ hz))
      have strip := ConLeche.Verify.stripPis_instantiate1_fvar_isSome_rev fs.length (e := B) 0 (by rw [h]; rfl)
      obtain ⟨⟨bs,rest⟩,hr⟩ := Option.isSome_iff_exists.mp strip
      have ⟨body,fields⟩ := ConLeche.Expr.stripPis_instantiate1_eq _ 0 hr h
      have terminal : rest.instantiate1 (.fvar d a) (0+fs.length) =
          (ConLeche.Expr.mkAppN (.const n us) (ConLeche.nestPhs p)).mkAppN openedIndices := by
        rw [← body,mkAppN_append_spine]
      obtain ⟨rawIndices,shape,inst⟩ := suffixBeforeOpen (spineStable n us p d le) terminal
      have count : (rawIndices.map (fun x => x.instantiate1 (.fvar d a) (0+fs.length))).length =
          openedIndices.length := congrArg List.length inst
      refine ⟨D :: bs,rawIndices,?_,(List.length_map ..).symm.trans (count.trans idxCount),?_,?_⟩
      · simp only [List.length_cons,ConLeche.Expr.stripPis,hr,shape,mkAppN_append_spine]
        rfl
      · intro A mem
        rcases List.mem_cons.mp mem with rfl | m
        · exact clear _ List.mem_cons_self
        · obtain ⟨i,ix⟩ := List.getElem?_of_mem m
          have len := ConLeche.Expr.stripPis_length _ hr
          have len' := ConLeche.Expr.stripPis_length _ h
          have lt : i < raw.length := by have := (List.getElem?_eq_some_iff.mp ix).1; omega
          have hfield := fields i A raw[i] ix (List.getElem?_eq_getElem lt)
          have absent := hn _ (List.getElem_mem lt)
          rw [hfield] at absent
          cases yes : A.nestOcc fieldMembers 0 0 with
          | false => rfl
          | true => have bad := nestOcc_instantiate1_mono (v := .fvar d a) A (0+i) yes
                    rw [absent] at bad; contradiction

      · intro index ha
        have inOpened : index.instantiate1 (.fvar d a) (0+fs.length) ∈ openedIndices := by
          rw [← inst]
          exact List.mem_map_of_mem ha
        have zero := hiClear _ inOpened
        cases seen : index.nestOcc indexMembers 0 0 with
        | false => rfl
        | true => rw [nestOcc_instantiate1_mono (v := .fvar d a) index (0+fs.length) seen] at zero; contradiction

theorem occursAfterErase (names : List Name) (e : ConLeche.Expr) :
    e.eraseFVarTys.nestOcc names 0 0 = e.nestOcc names 0 0 := by
  induction e <;> simp_all [ConLeche.Expr.eraseFVarTys,ConLeche.Expr.replaceFVars,ConLeche.Expr.nestOcc]

open VLean.CoreSoundness
-- Retain the same renumbering in the constructor opening and in the
-- checked field domains. The free variables carry canonical annotations
-- when con-leche opens the stored constructor.
def FieldOpeningAt (n : Names) (index : Nat → Nat) (params fs fd : List VLean.Expr)
    (B : ConLeche.Expr) : Prop :=
  let tr := fun e => (term n index e).eraseFVarTys
  (∀ i x, (params ++ fs)[i]? = some x → tr x = .fvar i (.sort .zero)) ∧
  ConLeche.targetPiDomsWith (fs.map tr) B = some (fd.map tr)

-- Recover raw constructor fields and result indices. The translated open
-- rows may have used nonconsecutive local depths and carried annotations.
theorem indexedOpeningWith (n : Names) (params fs pd fd indices : List VLean.Expr)
    (ordered : OrderedBinders (params ++ fs)) (lp : params.length = pd.length)
    (T : ConLeche.Expr) (noFvars : T.hasFvar = false) (parent : Name) (us : List ConLeche.Level) (fieldMembers indexMembers : List Name)
    (read : ∀ index : Nat → Nat, Function.Injective index →
      let tr := term n index
      ConLeche.instPisWith ((params ++ fs).map tr) T =
        some (ConLeche.Expr.mkAppN (.const parent us) ((params ++ indices).map tr)) ∧
      ConLeche.targetPiDomsWith ((params ++ fs).map tr) T = some ((pd ++ fd).map tr) ∧
      (∀ a ∈ fd, (tr a).nestOcc fieldMembers 0 0 = false) ∧
      ∀ a ∈ indices, (tr a).nestOcc indexMembers 0 0 = false) :
    ∃ B raw rawIndices, ConLeche.instPisWith (ConLeche.nestPhs params.length) T = some B ∧
      B.stripPis fs.length =
        some (raw,ConLeche.Expr.mkAppN (.const parent us) (ConLeche.nestPhs params.length ++ rawIndices)) ∧
      rawIndices.length = indices.length ∧
      (∀ d ∈ raw, d.nestOcc fieldMembers 0 0 = false) ∧
      (∀ i ∈ rawIndices, i.nestOcc indexMembers 0 0 = false) ∧
      ∃ index, Function.Injective index ∧ FieldOpeningAt n index params fs fd B := by
  obtain ⟨index,_,inj,_,loc⟩ := consecutiveBinders n ordered
  let erase := fun x => (term n index x).eraseFVarTys
  have vars (i : Nat) (x : VLean.Expr) (get : (params ++ fs)[i]? = some x) :
      erase x = .fvar i (.sort .zero) := by
    obtain ⟨k,a,rfl,h,_⟩ := loc i x get
    change ConLeche.Expr.fvar (index k) (.sort .zero) = _
    rw [h]
  have pre : params.map erase = ConLeche.nestPhs params.length := by
    apply List.ext_getElem
    · simp [ConLeche.nestPhs]
    · intro i hi _
      have lt : i < params.length := by simpa using hi
      simp only [List.getElem_map,ConLeche.nestPhs,List.getElem_range]
      exact vars i _ (by rw [List.getElem?_append_left lt,List.getElem?_eq_getElem lt])
  have later : ∀ x ∈ fs.map erase, ∃ d a, params.length ≤ d ∧ x = .fvar d a := by
    intro x hx
    obtain ⟨y,mem,rfl⟩ := List.mem_map.mp hx
    obtain ⟨i,get⟩ := List.getElem?_of_mem mem
    exact ⟨_,_,Nat.le_add_right _ _,vars (params.length+i) y (by rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]; exact get)⟩
  obtain ⟨op,dom,clear,clearIx⟩ := read index inj
  obtain ⟨op,dom⟩ := eraseOpening op dom
  rw [eraseClosed noFvars,eraseApplication,List.map_map,List.map_map] at op
  rw [eraseClosed noFvars,List.map_map,List.map_map] at dom
  change ConLeche.instPisWith ((params ++ fs).map erase) T =
    some (ConLeche.Expr.mkAppN (.const parent us) ((params ++ indices).map erase)) at op
  simp only [List.map_append,pre] at op
  change ConLeche.targetPiDomsWith ((params ++ fs).map erase) T = some ((pd ++ fd).map erase) at dom
  simp only [List.map_append,pre] at dom
  obtain ⟨B,hp,hf,hd⟩ := splitOpen (by simpa [ConLeche.nestPhs] using lp) op dom
  have noField (d : ConLeche.Expr) (mem : d ∈ fd.map erase) : d.nestOcc fieldMembers 0 0 = false := by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
    exact (occursAfterErase fieldMembers _).trans (clear x hx)
  have noIndex (d : ConLeche.Expr) (mem : d ∈ indices.map erase) : d.nestOcc indexMembers 0 0 = false := by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
    exact (occursAfterErase indexMembers _).trans (clearIx x hx)
  obtain ⟨raw,rawIndices,result,len,absent,absentIx⟩ := stripFieldIndices later hf hd noField noIndex
  exact ⟨B,raw,rawIndices,hp,by simpa only [List.length_map] using result,len.trans (List.length_map ..),absent,absentIx,index,inj,vars,hd⟩

theorem indexedOpening (n : Names) (params fs pd fd indices : List VLean.Expr)
    (ordered : OrderedBinders (params ++ fs)) (lp : params.length = pd.length)
    (T : ConLeche.Expr) (noFvars : T.hasFvar = false) (parent : Name) (us : List ConLeche.Level) (members : List Name)
    (read : ∀ index : Nat → Nat, Function.Injective index →
      let tr := term n index
      ConLeche.instPisWith ((params ++ fs).map tr) T =
        some (ConLeche.Expr.mkAppN (.const parent us) ((params ++ indices).map tr)) ∧
      ConLeche.targetPiDomsWith ((params ++ fs).map tr) T = some ((pd ++ fd).map tr) ∧
      (∀ a ∈ fd, (tr a).nestOcc members 0 0 = false) ∧
      ∀ a ∈ indices, (tr a).nestOcc members 0 0 = false) :
    ∃ B raw rawIndices, ConLeche.instPisWith (ConLeche.nestPhs params.length) T = some B ∧
      B.stripPis fs.length =
        some (raw,ConLeche.Expr.mkAppN (.const parent us) (ConLeche.nestPhs params.length ++ rawIndices)) ∧
      rawIndices.length = indices.length ∧
      (∀ d ∈ raw, d.nestOcc members 0 0 = false) ∧
      (∀ i ∈ rawIndices, i.nestOcc members 0 0 = false) ∧
      ∃ index, Function.Injective index ∧ FieldOpeningAt n index params fs fd B :=
  indexedOpeningWith n params fs pd fd indices ordered lp T noFvars parent us members members read

-- Read the field telescope after the canonical parameter opening used by
-- nestCanonCrest. Only field variables are substituted after this point,
-- so an index-free return cannot acquire a parameter or its family head here.
theorem indexFreeOpening (n : Names) (params fs pd fd : List VLean.Expr)
    (ordered : OrderedBinders (params ++ fs)) (lp : params.length = pd.length)
    (T : ConLeche.Expr) (noFvars : T.hasFvar = false) (parent : Name) (us : List ConLeche.Level) (members : List Name)
    (read : ∀ index : Nat → Nat, Function.Injective index →
      let tr := term n index
      ConLeche.instPisWith ((params ++ fs).map tr) T =
        some (ConLeche.Expr.mkAppN (.const parent us) (params.map tr)) ∧
      ConLeche.targetPiDomsWith ((params ++ fs).map tr) T = some ((pd ++ fd).map tr) ∧
      ∀ a ∈ fd, (tr a).nestOcc members 0 0 = false) :
    ∃ B raw, ConLeche.instPisWith (ConLeche.nestPhs params.length) T = some B ∧
      B.stripPis fs.length = some (raw,ConLeche.Expr.mkAppN (.const parent us) (ConLeche.nestPhs params.length)) ∧
      (∀ d ∈ raw, d.nestOcc members 0 0 = false) ∧
      ∃ index, Function.Injective index ∧ FieldOpeningAt n index params fs fd B := by
  have full (index : Nat → Nat) (inj : Function.Injective index) := read index inj
  obtain ⟨B,raw,is,opened,read,len,clear,_,index,inj,fields⟩ :=
    indexedOpening n params fs pd fd [] ordered lp T noFvars parent us members (by
      intro index inj
      obtain ⟨op,dom,clear⟩ := full index inj
      exact ⟨by simpa using op,dom,clear,by simp⟩)
  have nil : is = [] := List.length_eq_zero_iff.mp len
  exact ⟨B,raw,opened,by simpa [nil] using read,clear,index,inj,fields⟩

end VLean.TermAdmission
