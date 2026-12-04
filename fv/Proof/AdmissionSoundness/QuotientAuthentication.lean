import Proof.AdmissionSoundness.QuotientProviders
import Proof.AdmissionSoundness.DeclarationObservations

set_option autoImplicit false
namespace VLean.AdmissionSoundness.QuotientPackage
open VLean.Core VLean.CoreSoundness VLean.AdmissionRules

-- Translation only consults the three names actually used by the templates.
theorem translateTemplate (n : Names) (e q mk : Nat) (he : n.constant e = ConLeche.eqName)
    (hq : n.constant q = ConLeche.quotName) (hm : n.constant mk = ConLeche.quotMkName) (k : Part) :
    term (declarationNames n (pin k).toConstantVal.levelParams) id (template e q mk k) =
      (pin k).toConstantVal.type := by
  cases k <;> repeat' first
    | rfl
    | exact congrArg (fun x => ConLeche.Expr.const x _) he
    | exact congrArg (fun x => ConLeche.Expr.const x _) hq
    | exact congrArg (fun x => ConLeche.Expr.const x _) hm
    | apply congr (congrArg ConLeche.Expr.forallE _) _ 
    | apply congr (congrArg ConLeche.Expr.app _) _

private theorem matchingKey (_s : Store) {i : Cell} :
    Fin.ofNat 2013265921 i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)

private theorem templateRefs (e q mk : Cell) (k : Part) :
    References [e,q,mk] (template e.val q.val mk.val k) := by
  cases k <;> repeat' first
    | exact True.intro
    | exact ⟨e,by simp,rfl⟩
    | exact ⟨q,by simp,rfl⟩
    | exact ⟨mk,by simp,rfl⟩
    | apply And.intro

private theorem bothReferences {a b out : List Cell}
    (f : ∀ i ∈ a, i ∈ b → i ∈ out) {e : Expr}
    (left : References a e) (right : References b e) : References out e := by
  induction e <;> simp_all [References]
  case const =>
    obtain ⟨i,hi,rfl⟩ := left
    obtain ⟨i',hi',eq⟩ := right
    exact ⟨i,f i hi (Fin.ext eq ▸ hi'),rfl⟩

private theorem earlierInOrder {s : Store} {slot : Part → Cell} {order pre post : List Part}
    {k x : Part} (complete : order.Perm [.former,.ctor,.lift,.ind])
    (sorted : order.Pairwise (fun a b => (s.slot (slot a)).rank.val ≤ (s.slot (slot b)).rank.val))
    (layout : order = pre ++ k :: post) (lt : (s.slot (slot x)).rank.val < (s.slot (slot k)).rank.val) :
    x ∈ pre := by
  have all := complete.mem_iff.mpr (show x ∈ [.former,.ctor,.lift,.ind] by cases x <;> simp)
  rw [layout,List.mem_append,List.mem_cons] at all
  rcases all with h | rfl | h
  · exact h
  · exact (Nat.lt_irrefl _ lt).elim
  · have le := (List.pairwise_cons.mp (List.pairwise_append.mp (layout ▸ sorted)).2.1).1 _ h
    omega

set_option maxHeartbeats 1300000 in
theorem authenticated {s : Store} {j : Inputs s} {eq slot names base order reserved buses}
    (tr : CheckedPackage s j eq slot names base order reserved buses) (k : Part) :
    s.term (s.slot (slot k)).ty = template eq.val (slot .former).val (slot .ctor).val k ∧
    ∀ pre post, order = pre ++ k :: post →
      (decoded s names (slot k) k).constsResolve (prefixEnv base pre) := by
  obtain ⟨all,scope,checks⟩ := tr.slots
  have reads p := quotientReads p (slot p) (tr.kinds p) (tr.rows p).1.choose_spec
  have obs p := quotientFields p (slot p) (tr.kinds p) (tr.rows p).1.choose_spec
  obtain ⟨_,_,t,r,hc,lt⟩ := obs k
  obtain ⟨rRange,check⟩ := checks k t r hc lt
  have ref := checkedRefs check
  let address := fun c : Nat => (s.slot (Fin.ofNat _ c)).address
  have atSlot (i : Cell) : address i.val = (s.slot i).address := congrArg (fun x => (s.slot x).address) (matchingKey s (i := i))
  have he := (atSlot eq).trans tr.equality.2.1
  have hf := (atSlot (slot .former)).trans (reads .former).2.1
  have hm := (atSlot (slot .ctor)).trans (reads .ctor).2.1
  have templateValue : Value.ofTerm address (template eq.val (slot .former).val (slot .ctor).val k) =
      typeValue k := by
    cases k <;> repeat' first
      | rfl
      | exact congrArg (fun x => Value.constant x _) he
      | exact congrArg (fun x => Value.constant x _) hf
      | exact congrArg (fun x => Value.constant x _) hm
      | apply congr (congrArg Value.pi _) _
      | apply congr (congrArg Value.app _) _
  have closed : (template eq.val (slot .former).val (slot .ctor).val k).fvb = 0 := by cases k <;> rfl
  have raw := recoverSlots (ref := address)
    (all := all.filter (fun i => (s.slot i).rank.val < r.val)) (expected := [eq,slot .former,slot .ctor])
    (a := s.term (s.slot (slot k)).ty) (b := template eq.val (slot .former).val (slot .ctor).val k)
    (fun i hi x hx same => by
      have stored := (scope i).mp (List.mem_filter.mp hi).1
      rw [atSlot,atSlot] at same
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl | rfl
      · have atEq := eqAddressHeader _ tr.equality.2.1
        have atI := eqAddressHeader _ (same.trans tr.equality.2.1)
        exact tr.valid.publicNamesUnique _ _ stored tr.equality.1 atI.2 atEq.2 (atI.1.trans atEq.1.symm)
      · exact roleOwner tr stored (quotientAddressKind _ .former (same.trans (reads .former).2.1))
      · exact roleOwner tr stored (quotientAddressKind _ .ctor (same.trans (reads .ctor).2.1)))
    ref (templateRefs _ _ _ k) closed ((reads k).1.trans templateValue.symm)
  refine ⟨raw,?_⟩
  intro pre post layout
  have rk := earlierRank rRange (rangedPublication (tr.rows k).1.choose_spec) lt
  have refs : References (eq :: pre.map slot) (s.term (s.slot (slot k)).ty) := by
    apply bothReferences (b := [eq,slot .former,slot .ctor]) _ ref (raw ▸ templateRefs _ _ _ k)
    intro i hi hx
    have earlier : (s.slot i).rank.val < (s.slot (slot k)).rank.val :=
      Nat.lt_trans (of_decide_eq_true (List.mem_filter.mp hi).2) rk
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact List.mem_cons_self
    all_goals exact List.mem_cons_of_mem _ (List.mem_map_of_mem (earlierInOrder tr.complete tr.ranked layout earlier))
  apply resolvesAt _ _ _ refs (raw ▸ closed)
  intro i hi
  rcases List.mem_cons.mp hi with hEq | rest
  · subst i
    rw [show (declarationNames names (pin k).toConstantVal.levelParams).constant eq.val =
      names.constant eq.val from rfl,tr.equality.2.2.1,prefixEq]
    exact tr.equality.2.2.2
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp rest
    rw [show (declarationNames names (pin k).toConstantVal.levelParams).constant (slot x).val =
      names.constant (slot x).val from rfl,tr.maps,prefixPin,ite_eq_left hx]
    rfl

-- Supply the semantic installer's prefix obligations from the decoded Check,
-- the authenticated expression, and the two public-slot AIR properties.
theorem installerInputs {s : Store} {j : Inputs s} {eq slot names base order reserved buses}
    (tr : CheckedPackage s j eq slot names base order reserved buses) : RankedPackage s j slot names base order where
  complete := tr.complete
  ranked := tr.ranked
  kinds := tr.kinds
  rows := tr.rows
  maps := tr.maps
  fresh := tr.fresh
  binds k _ _ := by
    unfold decoded
    rw [(authenticated tr k).1]
    exact translateTemplate _ _ _ _ tr.equality.2.2.1 (tr.maps .former) (tr.maps .ctor) k
  eqPrefix := tr.equality.2.2.2
  mkProvider mk q role _ fact := by
    have actual := typedOwner tr .ctor role fact
    exact ⟨actual.1,actual.2.2.2⟩
  resolves pre k post layout := (authenticated tr k).2 pre post layout

end VLean.AdmissionSoundness.QuotientPackage
