import Proof.EndToEnd.Joins.Boundary
import Proof.J.Solution

/-! The invariant of an authenticated join follows from the invariant of its
actual recursively checked children. Links supply the base case. -/

set_option autoImplicit false
namespace VLean.EndToEnd
open Swirl hiding Child
open J0.Encoding (logOf unpackRoots)
open JoinFrame

private def joinPins (s : Setup) : J0.Pins :=
  ⟨(s.pin .K).cache.toList, (s.pin .K).preHash.toList,
    (s.pin .L).cache.toList, (s.pin .L).preHash.toList⟩

private theorem joinPins_sized (s : Setup) : (joinPins s).Sized := by
  simp [joinPins, J0.Pins.Sized]

private theorem joinSetup_sized (pub : Public) : pub.joinSetup.Sized := by
  simp [Public.joinSetup, J0.Setup.Sized]

private theorem zero_publicValues (s : Setup) (r : J0.Roots) :
    J.publicValues s.pin .zero r = J0.publicValues (joinPins s) r := by
  simp [J.publicValues, J0.publicValues, J.Depth.profile, J0.Pins.profile, joinPins,
    Pin.values, List.append_assoc]

/-- A matching cache and pre-hash rule out an unknown child. For a checked
child, injectivity identifies the key whose witness was extracted. -/
private theorem checkedSource {cs : Circuits} {s : Setup} {parent k : Kind}
    {x : Export} (distinct : Function.Injective (fun k => (s.pin k).preHash))
    (allowed : k ∈ childKeys parent)
    (compat : ChildCompatible cs s parent (s.pin k).cache x)
    (preHash : x.source.preHash s = (s.pin k).preHash) :
    x.source = .checked k := by
  cases hs : x.source with
  | checked actual =>
    rw [hs] at preHash
    have same : actual = k := distinct preHash
    rw [same]
  | other h =>
    rw [ChildCompatible, hs] at compat
    exact (compat.2 k allowed ⟨rfl, by simpa [hs, Source.preHash] using preHash⟩).elim

private theorem linkStatement_of_authenticated {kernel : OracleCircuit} {s : Setup}
    {x : Export} {c : J0.Child} (distinct : Function.Injective (fun k => (s.pin k).preHash))
    (compat : ChildCompatible (recursiveKeys kernel) s .J0 (s.pin .L).cache x)
    (frame : ChildFrame s .zero x c) (auth : J0.Authenticated (joinPins s) c) :
    LinkStatement s x c.roots := by
  obtain ⟨cache, hc, hcache⟩ := frame.cache
  refine ⟨checkedSource distinct (by simp [childKeys]) compat ?_, ?_, ?_, frame.sized.2.1⟩
  · exact Vector.toList_inj.mp (frame.preHash.symm.trans auth.2.2)
  · rw [hc, Vector.toList_inj.mp (hcache.symm.trans auth.2.1)]
  · rw [frame.values, auth.1]
    simp [childTail, joinPins, Pin.values, List.append_assoc]

private def PreservesJoin (pub : Public) (p : Equiv.Perm Block) (seen : Finset Block)
    (valid : J0.Digest → Prop) (out : Export) : Prop :=
  ∀ (d : J.Depth) (r : Roots), out.source = .checked d.key →
    out.cache = some (pub.setup.pin d.dag).cache →
    out.publicValues = J.publicValues pub.setup.pin d (unpackRoots r) →
    J0.Holds (logOf p seen) valid (unpackRoots r)

private theorem child_of_authenticated {kernel : OracleCircuit} {pub : Public}
    {p : Equiv.Perm Block} {seen : Finset Block} {valid : J0.Digest → Prop}
    {d e : J.Depth} {x : Export} {c : J0.Child}
    (distinct : Function.Injective (fun k => (pub.setup.pin k).preHash))
    (compat : ChildCompatible (recursiveKeys kernel) pub.setup d.key (pub.setup.pin d.dag).cache x)
    (frame : ChildFrame pub.setup d x c) (allowed : e ∈ d.children)
    (auth : J.Authenticated pub.setup.pin e c)
    (ih : PreservesJoin pub p seen valid x) : J0.Holds (logOf p seen) valid c.roots := by
  have key := J.Depth.key_of_mem allowed
  have mem : e.key ∈ childKeys d.key := by
    rw [key]
    cases d with
    | zero => simp [J.Depth.children] at allowed
    | one | two => simp [J.Depth.key, J.Depth.dag, childKeys]
  have source : x.source = .checked e.key := checkedSource distinct mem
    (key ▸ compat : ChildCompatible (recursiveKeys kernel) pub.setup d.key
      (pub.setup.pin e.key).cache x)
    (Vector.toList_inj.mp (frame.preHash.symm.trans auth.preHash))
  obtain ⟨cache, hc, hcache⟩ := frame.cache
  have cacheEq : x.cache = some (pub.setup.pin e.dag).cache := by
    rw [hc, Vector.toList_inj.mp (hcache.symm.trans auth.cache)]
  let r := J0.Encoding.packRoots c.roots frame.sized.2.1
  have roots : unpackRoots r = c.roots := J0.Encoding.unpack_packRoots _ _
  rw [← roots]
  apply ih e r source cacheEq
  have tail : childTail d = 43 := by
    cases d with
    | zero => simp [J.Depth.children] at allowed
    | one | two => rfl
  rw [frame.values, auth.keyValues, roots, tail, J.publicValues]
  rfl

private theorem parentPreserves {kernel : OracleCircuit} {pub : Public}
    {p : Equiv.Perm Block} {seen : Finset Block} {valid : J0.Digest → Prop}
    (params0 : pub.setup.params .J0 = pub.joinSetup.params)
    (paramsJ : pub.setup.params .J = pub.joinSetup.params)
    (distinct : Function.Injective (fun k => (pub.setup.pin k).preHash))
    (setup : pub.joinSetup.Logged (logOf p seen)) (good : ¬J0.Bad (logOf p seen))
    (links : LinksPreserve kernel pub p seen valid)
    {d : J.Depth} {r : Roots} {w : Witness} {x : Export} {y : Option Export}
    (parent : ParentChecked p seen (recursiveKeys kernel) pub d.key (pub.setup.pin d.dag).cache
      w (x :: y.toList))
    (pvs : w.publicValues = J.publicValues pub.setup.pin d (unpackRoots r))
    (children : ∀ z ∈ x :: y.toList,
      (∃ t, TreeChecked p seen (recursiveKeys kernel) pub t z) ∧ PreservesJoin pub p seen valid z) :
    J0.Holds (logOf p seen) valid (unpackRoots r) := by
  have arities : ∀ z ∈ x :: y.toList, z.publicValues.map Array.size =
      66 :: 16 :: List.replicate (childTail d) 0 := by
    intro z hz
    obtain ⟨⟨t, checked⟩, _⟩ := children z hz
    exact childArities checked (parent.compatible z hz)
  obtain ⟨a, b, stock, sa, sb, frames, limit, stockOK, sat⟩ := parentBoundary parent arities
  rw [pvs] at sat
  by_cases zero : d = .zero
  · subst d
    rw [zero_publicValues] at sat
    change Sat J0.Generated.circuit (pub.setup.params .J0) _ _ _ _ at sat
    rw [params0] at sat
    have accepted : J0.Accepted pub.joinSetup (logOf p seen) (joinPins pub.setup) a b
        (unpackRoots r) w.heights w.traces stock :=
      ⟨joinSetup_sized pub, joinPins_sized pub.setup, sa, sb, J0.Encoding.unpackRoots_sized r,
        limit, stockOK, sat⟩
    have sound := J0.soundness _ _ _ _ _ _ _ _ _ valid setup accepted (by
      intro c hc auth
      obtain ⟨z, hz, frame⟩ := frames c hc
      obtain ⟨⟨t, checked⟩, _⟩ := children z hz
      exact links t z c.roots checked
        (linkStatement_of_authenticated distinct (parent.compatible z hz) frame auth))
    exact (sound.resolve_left good).1
  · have key : d.key = .J := by cases d <;> simp_all [J.Depth.key]
    have circuit : joinCircuit d = J.Generated.recursiveCircuit := by
      cases d <;> simp_all [joinCircuit]
    rw [key, paramsJ, circuit] at sat
    rw [circuit] at limit
    have accepted : J.Accepted pub.joinSetup (logOf p seen) pub.setup.pin d a b
        (unpackRoots r) w.heights w.traces stock :=
      ⟨joinSetup_sized pub, sa, sb, J0.Encoding.unpackRoots_sized r, limit, stockOK, sat⟩
    have sound := J.soundness _ _ _ _ _ _ _ _ _ _ valid setup accepted (by
      intro c hc e he auth
      obtain ⟨z, hz, frame⟩ := frames c hc
      exact child_of_authenticated distinct (parent.compatible z hz) frame he auth
        (children z hz).2)
    exact (sound.resolve_left good).1

private theorem treePreserves {kernel : OracleCircuit} {pub : Public} {p : Equiv.Perm Block}
    {seen : Finset Block} {valid : J0.Digest → Prop}
    (params0 : pub.setup.params .J0 = pub.joinSetup.params)
    (paramsJ : pub.setup.params .J = pub.joinSetup.params)
    (distinct : Function.Injective (fun k => (pub.setup.pin k).preHash))
    (setup : pub.joinSetup.Logged (logOf p seen)) (good : ¬J0.Bad (logOf p seen))
    (links : LinksPreserve kernel pub p seen valid)
    {t : Tree} {out : Export} (checked : TreeChecked p seen (recursiveKeys kernel) pub t out) :
    PreservesJoin pub p seen valid out := by
  induction checked with
  | other =>
    intro d r hs
    cases hs
  | kernel =>
    intro d r hs
    cases d <;> cases hs
  | @unary key cache w t x child parent ih =>
    intro d r hs hc hv
    change Source.checked key = Source.checked d.key at hs
    cases Source.checked.inj hs
    change some cache = some (pub.setup.pin d.dag).cache at hc
    cases Option.some.inj hc
    exact parentPreserves params0 paramsJ distinct setup good links (y := none) parent hv
      (by simpa using And.intro (Exists.intro t child) ih)
  | @binary key cache w a b x y join left right parent ihLeft ihRight =>
    intro d r hs hc hv
    change Source.checked key = Source.checked d.key at hs
    cases Source.checked.inj hs
    change some cache = some (pub.setup.pin d.dag).cache at hc
    cases Option.some.inj hc
    apply parentPreserves params0 paramsJ distinct setup good links (y := some y) parent hv
    intro z hz
    simp only [Option.toList_some, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact ⟨⟨a, left⟩, ihLeft⟩
    · exact ⟨⟨b, right⟩, ihRight⟩

theorem joinsPreserve_of_linksPreserve {kernel : Swirl.OracleCircuit} {pub : Public}
    {p : Equiv.Perm Block} {seen : Finset Block} {valid : J0.Digest → Prop}
    (params0 : pub.setup.params .J0 = pub.joinSetup.params)
    (paramsJ : pub.setup.params .J = pub.joinSetup.params)
    (distinct : Function.Injective (fun k => (pub.setup.pin k).preHash))
    (setup : pub.joinSetup.Logged (J0.Encoding.logOf p seen))
    (good : ¬J0.Bad (J0.Encoding.logOf p seen))
    (links : LinksPreserve kernel pub p seen valid) :
    JoinsPreserve (recursiveKeys kernel) pub p seen valid := by
  intro t out r profile rest checked pvs root empty
  obtain ⟨d, source, cache, keys⟩ := (J.rootProfile_iff pub.setup out profile).mp root
  have arities := exportedArities (by cases d <;> decide : d.key ≠ .K)
    (treeMatches checked source)
  have len := congrArg List.length arities
  rw [pvs] at len
  have tailLen : rest.length = 43 := by
    cases d <;> simpa [J.Depth.key] using len
  have tail : rest = List.replicate 43 #[] := by
    rw [← tailLen]
    exact List.eq_replicate_length.mpr (fun x hx => Array.isEmpty_iff.mp
      (List.all_eq_true.mp empty x hx))
  apply treePreserves params0 paramsJ distinct setup good links checked d r source cache
  rw [pvs, tail, J.publicValues, unpackValues, ← keys, Array.toArray_toList]
  rfl

end VLean.EndToEnd
