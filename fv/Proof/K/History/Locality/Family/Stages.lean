import Proof.K.History.Locality.Family

/-! A closed set that retains all the stored terms of a block stays closed
when the block's columns and provisional types are installed. -/
set_option autoImplicit false
namespace VLean.K.History.Locality.Stages
open Core Core.Families
open CoreSoundness.Locality (Closed ImplicitPin Kept)
open Closure (MemberKept entryMember)

variable {K : Nat → Prop} {Γ Δ : Context} {roles : Roles} {b : Block}

theorem agreeTypes (ag : Agreement Γ.1 Γ.2 Δ.1 Δ.2 K) (es : List Entry) :
    Agreement (withTypes Γ b roles es).1 (withTypes Γ b roles es).2
      (withTypes Δ b roles es).1 (withTypes Δ b roles es).2 K where
  kind c k := congrArg (Option.getD _) (ag.kind c k)
  natOpClass c k := congrArg (Option.getD _) (ag.natOpClass c k)
  eliminator c k := congrArg (Option.getD _) (ag.eliminator c k)
  eagerReduce c k := congrArg (Option.getD _) (ag.eagerReduce c k)
  natAddress c k := congrArg (Option.getD _) (ag.natAddress c k)
  natCtorAddress c k := congrArg (Option.getD _) (ag.natCtorAddress c k)
  boolCtorAddress c k := congrArg (Option.getD _) (ag.boolCtorAddress c k)
  stringAddress c k := congrArg (Option.getD _) (ag.stringAddress c k)
  quotAddress c k := congrArg (Option.getD _) (ag.quotAddress c k)
  slotType c k := congrArg (Option.getD _) (ag.slotType c k)
  slotPrivate c k := congrArg (Option.getD _) (ag.slotPrivate c k)
  universeCount c k := congrArg (Option.getD _) (ag.universeCount c k)
  isInd c k := congrArg (Option.getD _) (ag.isInd c k)
  exprPrivate := ag.exprPrivate
  constType c n e p k h := h.imp_left (ag.constType c n e p k)
  constValue := ag.constValue
  recData := ag.recData
  ctorOf := ag.ctorOf
  indData := ag.indData
  ctorData := ag.ctorData
  recK := ag.recK
  recItem := ag.recItem

theorem agreeColumns (ag : Agreement Γ.1 Γ.2 Δ.1 Δ.2 K) :
    Agreement (withColumns Γ b roles).1 (withColumns Γ b roles).2
      (withColumns Δ b roles).1 (withColumns Δ b roles).2 K :=
  { agreeTypes (b := b) (roles := roles) ag [] with constType := ag.constType }

/-- The block changes the address observations of its own slots only. -/
theorem pinBefore (inside : ∀ e ∈ b.entries, K e.constant.index) {es : List Entry} {c n : Nat}
    (pin : ImplicitPin (withTypes Γ b roles es).1 c n) : K c ∨ ImplicitPin Γ.1 c n := by
  cases hit : b.entries.find? (fun e => e.constant.index == c) with
  | some e =>
    have eq : e.constant.index = c := by simpa using List.find?_some hit
    exact .inl (eq ▸ inside e (List.mem_of_find?_eq_some hit))
  | none => exact .inr (by simpa only [ImplicitPin, withTypes, hit, Option.map_none, Option.getD_none] using pin)

theorem closedTypes (closed : Closed Γ.1 Γ.2 K) (inside : ∀ e ∈ b.entries, K e.constant.index)
    {es : List Entry} (types : ∀ e ∈ es, K e.constant.index ∧ Kept K e.constant.type) :
    Closed (withTypes Γ b roles es).1 (withTypes Γ b roles es).2 K where
  type c n t q k h := h.elim (closed.type c n t q k) fun ⟨e, mem, _, _, same⟩ => same ▸ (types e mem).2
  value := closed.value
  pinned c n t q pin h := (pinBefore inside pin).elim id fun pin =>
    h.elim (closed.pinned c n t q pin) fun ⟨e, mem, same, _, _⟩ => same ▸ (types e mem).1
  family := closed.family
  rhs := closed.rhs

theorem closedColumns (closed : Closed Γ.1 Γ.2 K) (inside : ∀ e ∈ b.entries, K e.constant.index) :
    Closed (withColumns Γ b roles).1 (withColumns Γ b roles).2 K where
  type := closed.type
  value := closed.value
  pinned c n t q pin h := (pinBefore (es := []) (Γ := Γ) (roles := roles) inside pin).elim id
    fun pin => closed.pinned c n t q pin h
  family := closed.family
  rhs := closed.rhs

theorem of_base (base : Transfer K Γ Δ) (inside : EntriesKept K b)
    (kept : ∀ m ∈ b.members, MemberKept K m) :
    Stages K roles (withColumns Γ b roles) (withColumns Δ b roles) b := by
  have types : ∀ e ∈ b.entries, K e.constant.index ∧ Kept K e.constant.type := by
    intro e mem
    refine ⟨inside e mem, ?_⟩
    obtain ⟨m, hm, eq | eq | ⟨c, hc, eq⟩⟩ := entryMember mem
    · exact eq ▸ (kept m hm).former
    · exact eq ▸ (kept m hm).recursor
    · rw [eq]; exact ((kept m hm).ctors c hc).1
  have closed := closedColumns (roles := roles) base.closed inside
  have agree := agreeColumns (b := b) (roles := roles) base.agree
  exact ⟨⟨closed, agree⟩,
    ⟨closedTypes closed inside fun e mem =>
      types e (List.mem_append_left _ (List.mem_append_left _ mem)), agreeTypes agree _⟩,
    ⟨closedTypes closed inside types, agreeTypes agree _⟩⟩

end VLean.K.History.Locality.Stages
