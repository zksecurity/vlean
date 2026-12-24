import Proof.K.Nested.Replace.Lookups

set_option autoImplicit false
namespace VLean.K.Nested.Replace
open Swirl Expressions CoreSoundness
open Judgment.Application (Store)
open Judgment.Normal (Active)
open LevelNorm (need)
open Shift (readTerm readTerms)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

noncomputable def Operation.apply (op : Operation) (names : Names) (d : Decoders)
    (traces : List (Option Trace)) (r : Frame) (t : ConLeche.Expr) : ConLeche.Expr :=
  match op with
  | .const xs us holes => ConLeche.targetAbs (readNames names d traces (cell r.cur xs))
      (readLevels names d (cell r.cur us)) (readTerms names d traces (cell r.cur holes)) t
  | .apps xs us b n => t.replaceApps
      (ConLeche.nestCanonSub (readNames names d traces (cell r.cur xs))
        (readLevels names d (cell r.cur us)) (cell r.cur n).val)
      (cell r.cur b).val (cell r.cur n).val

noncomputable def Operation.hole (op : Operation) (names : Names) (d : Decoders)
    (traces : List (Option Trace)) (r : Frame) (t : ConLeche.Expr) : Option ConLeche.Expr :=
  match op with
  | .const .. => none
  | .apps xs us b n => t.appHole?
      (ConLeche.nestCanonSub (readNames names d traces (cell r.cur xs))
        (readLevels names d (cell r.cur us)) (cell r.cur n).val)
      (cell r.cur b).val (cell r.cur n).val

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {r : Frame} {op : Operation} {names : Names}

local notation "atC" => cell r.cur
local notation "tr" => readTerm names d traces
local notation "walk" => op.apply names d traces r

def Children (op : Operation) (names : Names) (d : Decoders) (traces : List (Option Trace))
    (params : Array F) (events : List Event) (r : Frame) (e : Nat) : Prop :=
  ∀ old new : Nat,
    sizeOf (readTerm names d traces (cell r.cur old)) < sizeOf (readTerm names d traces (cell r.cur e)) →
    ((op.bus, (c old :: op.args new).map (total params r)), (1 : F)) ∈ events →
    readTerm names d traces (cell r.cur new) =
      op.apply names d traces r (readTerm names d traces (cell r.cur old))

theorem leaf_of_live (store : Store key params pvs heights traces events d)
    {sel e : Nat} {tag : F} (kind : tag = 0 ∨ tag = 1 ∨ tag = 2)
    (live : Active params events (leaf op sel e tag) r) :
    tr (atC e) = walk (tr (atC e)) := by
  obtain ⟨row, value, ht, _, _, _⟩ := Apps.expr_at store live (start := e) (by simp [leaf, member])
  rcases kind with h | h | h <;> subst tag
  · have tag := live.poly (e := c (e+1)) (by simp [leaf, member, node])
    simp only [total] at tag
    cases op <;> simp [readTerm, value, construct, ht, tag, term, Operation.apply,
        ConLeche.targetAbs, ConLeche.Expr.replaceApps]
  · have tag := live.column (col := e+1) (rhs := k 1) (by simp [leaf, member, node])
    cases op <;> simp [readTerm, value, construct, ht, tag, total, term, Operation.apply,
      ConLeche.targetAbs, ConLeche.Expr.replaceApps]
  · have tag := live.column (col := e+1) (rhs := k 2) (by simp [leaf, member, node])
    cases op <;> simp [readTerm, value, construct, ht, tag, total, term, Operation.apply,
      ConLeche.targetAbs, ConLeche.Expr.replaceApps]

theorem literal_of_live (store : Store key params pvs heights traces events d)
    {sel e result : Nat} (live : Active params events (literal op sel e result) r) :
    tr (atC e) = walk (tr (atC e)) := by
  obtain ⟨row, value, ht, _, _, _⟩ := Apps.expr_at store live (start := e) (by simp [literal, member])
  have tags := Apps.literal_tag live (kind := e+1) (result := result) (fun _ hp => hp)
  rcases tags with tag | tag <;> cases op <;>
    simp [readTerm, value, construct, ht, tag, term, Operation.apply,
      Core.Primitive.Literal.expr, ConLeche.targetAbs, ConLeche.Expr.replaceApps]

private theorem child_of_live {sel e out : Nat} {tag : F}
    {children : List (Nat × Nat)} {extra : List Interaction}
    (live : Active params events (compound op sel e out tag children extra) r)
    (rec : Children op names d traces params events r e) {old new : Nat}
    (mem : (old,new) ∈ children) (smaller : sizeOf (tr (atC old)) < sizeOf (tr (atC e))) :
    tr (atC new) = walk (tr (atC old)) :=
  rec old new smaller (live.request (by
    simp only [compound, member]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_append_left _ (List.mem_map_of_mem mem)))))

theorem binary_of_live (store : Store key params pvs heights traces events d)
    {sel e out a b a' b' : Nat} {tag : F} {extra : List Interaction}
    (kind : tag = 4 ∨ tag = 5 ∨ tag = 6)
    (live : Active params events (compound op sel e out tag [(a,a'), (b,b')] extra) r)
    (rec : Children op names d traces params events r e)
    (miss : tag = 4 → op.hole names d traces r (tr (atC e)) = none) :
    tr (atC out) = walk (tr (atC e)) := by
  have st := live.column (col := e+1) (rhs := k tag) (by
    rcases kind with h | h | h <;> subst tag <;> simp [compound, member, node])
  have dt := live.column (col := out+1) (rhs := k tag) (by
    rcases kind with h | h | h <;> subst tag <;> simp [compound, member, node])
  rcases kind with h | h | h <;> subst tag
  all_goals
    obtain ⟨row, value, ht, hx, hy, _⟩ := Apps.expr_at store live (start := e) (by simp [compound, member])
    obtain ⟨row', value', ht', hx', hy', _⟩ := Apps.expr_at store live (start := out) (by simp [compound, member])
    have xa := live.column (col := e+2) (rhs := c a) (by simp [compound, member, node])
    have xb := live.column (col := e+3) (rhs := c b) (by simp [compound, member, node])
    have ya := live.column (col := out+2) (rhs := c a') (by simp [compound, member, node])
    have yb := live.column (col := out+3) (rhs := c b') (by simp [compound, member, node])
    simp [construct, ht, hx, hy, st, xa, xb, total] at value
    simp [construct, ht', hx', hy', dt, ya, yb, total] at value'
    have one := child_of_live live rec (old := a) (new := a') (by simp)
      (by simp +arith [readTerm, value, term])
    have two := child_of_live live rec (old := b) (new := b') (by simp)
      (by simp +arith [readTerm, value, term])
    simp only [readTerm] at one two miss ⊢
    rw [value] at miss
    rw [value, value']
    simp only [term] at miss ⊢
    cases op <;> simp_all only [Operation.apply, Operation.hole, ConLeche.targetAbs,
      ConLeche.Expr.replaceApps, Option.getD_none]

theorem let_of_live (store : Store key params pvs heights traces events d)
    {sel e out a b body a' b' body' : Nat}
    (live : Active params events (compound op sel e out 7 [(a,a'), (b,b'), (body,body')]) r)
    (rec : Children op names d traces params events r e) :
    tr (atC out) = walk (tr (atC e)) := by
  obtain ⟨row, value, ht, hx, hy, hz⟩ := Apps.expr_at store live (start := e) (by simp [compound, member])
  obtain ⟨row', value', ht', hx', hy', hz'⟩ := Apps.expr_at store live (start := out) (by simp [compound, member])
  have st := live.column (col := e+1) (rhs := k 7) (by simp [compound, member, node])
  have dt := live.column (col := out+1) (rhs := k 7) (by simp [compound, member, node])
  have xa := live.column (col := e+2) (rhs := c a) (by simp [compound, member, node])
  have xb := live.column (col := e+3) (rhs := c b) (by simp [compound, member, node])
  have xc := live.column (col := e+4) (rhs := c body) (by simp [compound, member, node])
  have ya := live.column (col := out+2) (rhs := c a') (by simp [compound, member, node])
  have yb := live.column (col := out+3) (rhs := c b') (by simp [compound, member, node])
  have yc := live.column (col := out+4) (rhs := c body') (by simp [compound, member, node])
  simp [construct, ht, hx, hy, hz, st, xa, xb, xc, total] at value
  simp [construct, ht', hx', hy', hz', dt, ya, yb, yc, total] at value'
  have one := child_of_live live rec (old := a) (new := a') (by simp)
    (by simp +arith [readTerm, value, term])
  have two := child_of_live live rec (old := b) (new := b') (by simp)
    (by simp +arith [readTerm, value, term])
  have three := child_of_live live rec (old := body) (new := body') (by simp)
    (by simp +arith [readTerm, value, term])
  simp only [readTerm] at one two three ⊢
  cases op <;> simp [value, value', term, Operation.apply, ConLeche.targetAbs,
    ConLeche.Expr.replaceApps, one, two, three]

theorem proj_of_live (store : Store key params pvs heights traces events d)
    {sel e out a a' : Nat}
    (live : Active params events (compound op sel e out 8 [(a,a')]) r)
    (rec : Children op names d traces params events r e) :
    tr (atC out) = walk (tr (atC e)) := by
  obtain ⟨row, value, ht, hx, hy, hz⟩ := Apps.expr_at store live (start := e) (by simp [compound, member])
  obtain ⟨row', value', ht', hx', hy', hz'⟩ := Apps.expr_at store live (start := out) (by simp [compound, member])
  have st := live.column (col := e+1) (rhs := k 8) (by simp [compound, member, node])
  have dt := live.column (col := out+1) (rhs := k 8) (by simp [compound, member, node])
  have xa := live.column (col := e+4) (rhs := c a) (by simp [compound, member, node])
  have ya := live.column (col := out+4) (rhs := c a') (by simp [compound, member, node])
  have owner := live.column (col := out+2) (rhs := c (e+2)) (by simp [compound, member, node])
  have index := live.column (col := out+3) (rhs := c (e+3)) (by simp [compound, member, node])
  simp [construct, ht, hx, hy, hz, st, xa, total] at value
  simp [construct, ht', hx', hy', hz', dt, ya, owner, index, total] at value'
  have one := child_of_live live rec (old := a) (new := a') (by simp)
    (by simp +arith [readTerm, value, term])
  simp only [readTerm] at one ⊢
  cases op <;> simp [value, value', term, Operation.apply, ConLeche.targetAbs,
    ConLeche.Expr.replaceApps, one]

end VLean.K.Nested.Replace
