import Proof.AdmissionSoundness.QuotientProviders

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

private theorem eqOwner {s : Store} {j : Inputs s} {eq slot names base order hash addrHash reserved buses}
    (tr : CheckedPackage s j eq slot names base order hash addrHash reserved buses) {i : Cell}
    (stored : s.stored .slot i) (addr : (s.slot i).address = rustEqAddress) : i = eq := by
  have found := eqSlotOpening tr stored addr
  have pin := eqSlotOpening tr tr.equality.1 tr.equality.2.1
  exact tr.valid.publicNamesUnique i eq stored tr.equality.1 found.2.1 pin.2.1 (found.1.trans pin.1.symm)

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

private theorem templateKey {s : Store} {eq q mk : Cell}
    (he : (s.slot eq).address = rustEqAddress) (hq : (s.slot q).address = rustAddress .former)
    (hm : (s.slot mk).address = rustAddress .ctor) (k : Part) :
    addressed s (template eq.val q.val mk.val k) =
      template (addressNumber rustEqAddress) (addressNumber (rustAddress .former))
        (addressNumber (rustAddress .ctor)) k := by
  let f (c : Nat) := addressNumber (s.slot (Fin.ofNat _ c)).address
  have move : addressed s (template eq.val q.val mk.val k) = template (f eq.val) (f q.val) (f mk.val) k := by
    cases k <;> rfl
  rw [move]; simp only [f,matchingKey s,he,hq,hm]

set_option maxHeartbeats 1300000 in
theorem authenticated {s : Store} {j : Inputs s} {eq slot names base order hash addrHash reserved buses}
    (tr : CheckedPackage s j eq slot names base order hash addrHash reserved buses) (k : Part) :
    s.term (s.slot (slot k)).ty = template eq.val (slot .former).val (slot .ctor).val k ∧
    ∀ pre post, order = pre ++ k :: post →
      (decoded s names (slot k) k).constsResolve (prefixEnv base pre) := by
  obtain ⟨all,scope,checks⟩ := tr.slots
  have reads p := quotientReads p (slot p) (tr.kinds p) (tr.rows p).1.choose_spec
  have addr (p : Part) := (reads p).2.1.trans (tr.pins p).2
  obtain ⟨_,_,t,r,hc,lt⟩ := quotientFields k (slot k) (tr.kinds k) (tr.rows k).1.choose_spec
  obtain ⟨rRange,check⟩ := checks k t r hc lt
  have ref := checkedRefs check
  have eAddr := tr.equality.2.1
  have m : (template (addressNumber rustEqAddress) (addressNumber (rustAddress .former))
      (addressNumber (rustAddress .ctor)) k,rustType k) ∈ fixtures :=
    List.mem_map_of_mem (by cases k <;> simp)
  have key := hashMatches tr.hashes ((tr.pins k).1 ▸ (reads k).1) m
  rw [← templateKey eAddr (addr .former) (addr .ctor) k] at key
  have closed : (s.term (s.slot (slot k)).ty).fvb = 0 := by
    change mapSlots _ _ = mapSlots _ _ at key
    have eq := congrArg Expr.fvb key
    simp only [mapSlotsFvb] at eq
    rw [eq]; cases k <;> rfl
  have raw := recoverSlots (all := all.filter (fun i => (s.slot i).rank.val < r.val))
    (expected := [eq,slot .former,slot .ctor]) (tag := fun c => addressNumber (s.slot (Fin.ofNat _ c)).address)
    (a := s.term (s.slot (slot k)).ty) (b := template eq.val (slot .former).val (slot .ctor).val k)
    (fun i hi x hx eqAddr => by
      have stored := (scope i).mp (List.mem_filter.mp hi).1
      rw [matchingKey s,matchingKey s] at eqAddr
      have h := addressNumber_injective eqAddr
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact eqOwner tr stored (h.trans eAddr)
      · exact roleOwner tr stored (quotientSlotKind tr stored .former (h.trans (addr .former)))
      · exact roleOwner tr stored (quotientSlotKind tr stored .ctor (h.trans (addr .ctor))))
    ref (templateRefs _ _ _ k) closed key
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
  apply resolvesAt _ _ _ refs closed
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
theorem installerInputs {s : Store} {j : Inputs s} {eq slot names base order hash addrHash reserved buses}
    (tr : CheckedPackage s j eq slot names base order hash addrHash reserved buses) : RankedPackage s j slot names base order where
  complete := tr.complete
  ranked := tr.ranked
  kinds := tr.kinds
  rows := tr.rows
  maps := tr.maps
  fresh := tr.fresh
  typePins k := (tr.pins k).1
  binds k _ _ := by
    unfold decoded
    rw [(authenticated tr k).1]
    exact translateTemplate _ _ _ _ tr.equality.2.2.1 (tr.maps .former) (tr.maps .ctor) k
  eqPrefix e _ _ addr _ _ := by
    obtain ⟨stored,atSlot⟩ := tr.addresses _ _ addr
    have same := eqOwner tr stored (atSlot.symm.trans tr.eqPin)
    subst e
    rw [tr.equality.2.2.1]
    exact ⟨rfl,tr.equality.2.2.2⟩
  mkProvider mk q role _ fact := by
    have actual := typedOwner tr .ctor role fact
    exact ⟨actual.1,actual.2.2.2⟩
  resolves pre k post layout := (authenticated tr k).2 pre post layout

end VLean.AdmissionSoundness.QuotientPackage
