import Lean
open Lean Elab Term

-- Keep a genuine index and construct the projection accepted by the kernel.
set_option inductive.autoPromoteIndices false in
inductive IndexedBox : Prop → Type where
  | mk (p : Prop) : IndexedBox p

elab "fieldOf " x:term : term => do
  return .proj ``IndexedBox 0 (← elabTerm x none)

def indexedField (p : Prop) (x : IndexedBox p) : Prop := fieldOf x
theorem indexedBeta (p : Prop) (h : p) : fieldOf (IndexedBox.mk p) := h

theorem indexedInfer (p : Prop) (x : IndexedBox p) (h k : fieldOf x) : h = k := Eq.refl h

theorem orBeta (p : Prop) (h : p) :
    Or.rec (a := p) (b := p) (motive := fun _ => p) id id (.inl h) = h :=
  Eq.refl h

theorem existsBeta (p : Prop) (h : p) :
    Exists.rec (motive := fun _ => p) (fun (_ : p) (_ : p) => h)
      (Exists.intro (p := fun _ : p => p) h h) = h :=
  Eq.refl h

theorem andBeta (p : Prop) (h : p) :
    And.rec (motive := fun _ => Prop) (fun (_ _ : p) => p) (And.intro h h) := h

theorem leBeta (n m : Nat) (h : n.le m) (p : Prop) (hp : p) :
    @Nat.le.rec n (fun _ _ => p) hp (fun {_} _ _ => hp) (m + 1) (Nat.le.step h) = hp :=
  Eq.refl hp

theorem quotientBeta (p : Prop) (a : p) (r : p → p → Prop) :
    Quot.lift (fun _ : p => p) (fun _ _ _ => rfl) (Quot.mk r a) := a

theorem sigmaEta {α : Type} {β : α → Type} (x : Sigma β) :
    Sigma.mk x.1 x.2 = x := Eq.refl x

-- In normal mode L and R convert with an open m; eager evaluation forces K.
abbrev K : Nat := Nat.pow (nat_lit 2) (nat_lit 4294967296)
abbrev L (m : Nat) := Nat.succ (Nat.add K m)
abbrev R (m : Nat) := Nat.add K (Nat.succ m)

theorem lambdaConversion (m : Nat) (F : Nat → Type) (x : F (L m)) :
    (fun (_ : Prop) => (fun t : F (R m) => t) x) = (fun (_ : Prop) => x) :=
  Eq.refl (fun (_ : Prop) => x)

theorem etaConversion (m : Nat) (F : Nat → Type) (f : Prop → F (L m)) :
    (fun p => (fun t : F (R m) => t) (f p)) = f :=
  Eq.refl f

theorem quotientConversion (m : Nat) (F : Nat → Prop) (x : F (L m))
    (r : F (R m) → F (R m) → Prop) (q : Prop) (h : q) :
    Quot.lift (fun _ : F (R m) => q) (fun _ _ _ => rfl) (@Quot.mk (F (R m)) r x) := h

theorem indexConversion (m : Nat) (p : Prop) (h : p) :
    @Nat.le.rec
      (Nat.add K m)
      (fun _ _ => p) h (fun {_} _ _ => h)
      (R m)
      (Nat.le.step (@Nat.le.refl (Nat.add K m))) = h :=
  Eq.refl h

theorem parameterConversion (m : Nat) (F : Nat → Prop) (x : F (L m)) (p : Prop) (h : p) :
    @Or.rec (F (R m)) p (fun _ => p) (fun _ => h) id (@Or.inl (F (L m)) p x) = h :=
  Eq.refl h

theorem fieldConversion (m : Nat) (F : Nat → Prop) (x : F (L m)) (p : Prop) (h : p) :
    @Or.rec (F (R m)) p (fun _ => p) (fun _ => h) id (@Or.inl (F (R m)) p x) = h :=
  Eq.refl h

def literalK (n : Nat) :
    @Eq.rec Nat n (fun _ _ => Type) Nat n (Eq.refl n) := n

abbrev PairAlias.{u,v} (α : Type u) (β : Type v) := Prod α β

theorem universeEta.{u,v} (α : Type (max u v)) (x : PairAlias α Nat) :
    @Prod.mk.{max v u,0} α Nat x.1 x.2 = x := Eq.refl x

theorem universeIota.{u,v} (α : Sort (max u v)) (p : α → Prop) (x : α) (h : p x) :
    @Exists.rec.{max u v} α p (fun _ => p x) (fun _ _ => h)
      (@Exists.intro.{max v u} α p x h) = h := Eq.refl h

theorem positiveLift (x : Nat) :
    Quot.lift (fun n : Nat => n) (fun _ _ e => e) (Quot.mk Eq x) = x := Eq.refl x
