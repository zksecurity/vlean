import Proof.K.Judgment.Application.Stores

/-! The expression store admits a free variable only over a closed type
whose free variables come before it. Hence every stored term is well scoped
(`TermScoped`), whatever row reads it. The substitution of one variable
raises the bound on free variables by at most that variable. -/

set_option autoImplicit false
namespace VLean.K.Family.Tele
open Swirl Expressions Core
open Judgment.Application (Store)
open Stores (ReadAt)

local notation "c" => Swirl.Expr.cur

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders}

set_option maxHeartbeats 1000000 in
theorem scoped_at (store : Store key params pvs heights traces events d) {arity : Fin 4}
    {trace : Trace} {j : Nat} {id : F} {fields : List F}
    (found : ReadAt traces (Stores.Store.expr arity) trace j id fields) :
    TermScoped (fun _ => True) (readExpr d traces id) := by
  induction rank : id.val using Nat.strong_induction_on generalizing arity trace j id fields with
  | ind _ ih =>
    let a := (frameAt trace #[] j).cur
    have checked := store.expressions
    have batch := store.batch
    have h := batch.checkedRow checked found
    have step := (batch.interpret_row checked store.agrees found).1
    have child {x : F} {start : Nat} (lt : x.val < id.val)
        (sent : ((3, x :: L.cols a start 8), (1 : F)) ∈ events) :
        TermScoped (fun _ => True) (readExpr d traces x) := by
      obtain ⟨_, _, _, found⟩ := batch.lookupExpr sent
      exact ih _ (rank ▸ lt) found rfl
    rw [step]
    fin_cases arity
    · have kind : (cell a 9).val = 0 := congrArg Fin.val h.kind0
      simp [construct, ← show a = (frameAt trace #[] j).cur from rfl, kind, TermScoped]
    · rcases h.kind1 with tag | tag | tag <;>
        simp [construct, tag, Core.Primitive.Literal.expr, TermScoped]
    · rcases h.kind2 with fvar | const | binary
      · have on := h.gate1.1 fvar
        obtain ⟨descent, sent⟩ := batch.childAt checked found h (gate := c 25)
          (col := 11) (start := 30) (lo := 28) (hi := 29) (by decide)
          (requirements_subset (by decide)) on
        have kind : (cell a 9).val = 1 := congrArg Fin.val fvar
        have attributes := batch.unit_attributes checked store.agrees sent
        have closed : cell a 34 = 0 := h.equalAt (gate := 25) (rhs := .lit 0) (by decide) on
        have bound := (Arrays.entry_bounds batch checked sent).2
        have diff := h.splitAt (gate := c 25) (value := .add (c 10) (.mul (c 35) (.lit (-1))))
          (lo := 38) (hi := 39) (by decide) on
        have le := le28 bound diff (right := cell a 10) (by simp only [total, a]; grind)
        simp only [construct, ← show a = (frameAt trace #[] j).cur from rfl, kind, TermScoped]
        refine ⟨trivial, attributes.1.trans (congrArg Fin.val closed), ?_, child descent sent⟩
        exact attributes.2.1.trans_le le
      · have kind : (cell a 9).val = 3 := congrArg Fin.val const
        simp [construct, ← show a = (frameAt trace #[] j).cur from rfl, kind, TermScoped]
      · have on := (h.binaryGates binary).1
        obtain ⟨dx, sx⟩ := batch.childAt checked found h (gate := binaryGate)
          (col := 10) (start := 124) (lo := 120) (hi := 121) (by decide)
          (requirements_subset (by decide)) on
        obtain ⟨dy, sy⟩ := batch.childAt checked found h (gate := binaryGate)
          (col := 11) (start := 132) (lo := 122) (hi := 123) (by decide)
          (requirements_subset (by decide)) on
        have x := child dx sx
        have y := child dy sy
        rcases binary with tag | tag | tag
        · have kind : (cell a 9).val = 4 := congrArg Fin.val tag
          simp only [construct, ← show a = (frameAt trace #[] j).cur from rfl, kind, TermScoped]
          exact ⟨x, y⟩
        · have kind : (cell a 9).val = 5 := congrArg Fin.val tag
          simp only [construct, ← show a = (frameAt trace #[] j).cur from rfl, kind, TermScoped]
          exact ⟨x, y⟩
        · have kind : (cell a 9).val = 6 := congrArg Fin.val tag
          simp only [construct, ← show a = (frameAt trace #[] j).cur from rfl, kind, TermScoped]
          exact ⟨x, y⟩
    · rcases h.kind3 with letE | proj
      · have on := h.gate7.1 letE
        obtain ⟨dx, sx⟩ := batch.childAt checked found h (gate := c 25)
          (col := 10) (start := 30) (lo := 26) (hi := 27) (by decide)
          (requirements_subset (by decide)) on
        obtain ⟨dy, sy⟩ := batch.childAt checked found h (gate := c 25)
          (col := 11) (start := 38) (lo := 28) (hi := 29) (by decide)
          (requirements_subset (by decide)) on
        obtain ⟨dz, sz⟩ := batch.childAt checked found h (gate := c 25)
          (col := 12) (start := 48) (lo := 46) (hi := 47) (by decide)
          (requirements_subset (by decide)) on
        have kind : (cell a 9).val = 7 := congrArg Fin.val letE
        simp only [construct, ← show a = (frameAt trace #[] j).cur from rfl, kind, TermScoped]
        exact ⟨child dx sx, child dy sy, child dz sz⟩
      · obtain ⟨dz, sz⟩ := batch.childAt checked found h (gate := c 84)
          (col := 12) (start := 112) (lo := 110) (hi := 111) (by decide)
          (requirements_subset (by decide)) (h.gate8.1 proj)
        have kind : (cell a 9).val = 8 := congrArg Fin.val proj
        simp only [construct, ← show a = (frameAt trace #[] j).cur from rfl, kind, TermScoped]
        exact child dz sz

/-- Every expression that a row reads is well scoped. -/
theorem scoped_of_request (store : Store key params pvs heights traces events d) {id : F}
    {fields : List F} (sent : ((3, id :: fields), (1 : F)) ∈ events) :
    TermScoped (fun _ => True) (readExpr d traces id) := by
  obtain ⟨_, _, _, found⟩ := store.batch.lookupExpr sent
  exact scoped_at store found

/-! ### Free variables of a substitution -/

theorem get_fvb {xs : List Expr} {i : Nat} {x : Expr} (get : Get xs i x) : x ∈ xs := by
  induction get with
  | get_last p x i len => simp
  | get_prev p x tail i before entry ih => exact List.mem_append_left _ ih

theorem inst_fvb {e out : Expr} {s : List Expr} {k bound : Nat} (inst : Inst e s k out)
    (entries : ∀ x ∈ s, x.fvb ≤ bound) (source : e.fvb ≤ bound) : out.fvb ≤ bound := by
  induction inst with
  | inst_skip => exact source
  | inst_var i x s k _ _ _ entry => exact entries x (get_fvb entry)
  | inst_proj _ _ _ _ _ _ _ ih => exact ih entries source
  | inst_app _ _ _ _ _ _ _ _ x y | inst_lam _ _ _ _ _ _ _ _ x y | inst_pi _ _ _ _ _ _ _ _ x y =>
    simp only [Expr.fvb, Nat.max_le] at source ⊢
    exact ⟨x entries source.1, y entries source.2⟩
  | inst_let _ _ _ _ _ _ _ _ _ _ _ x y z =>
    simp only [Expr.fvb, Nat.max_le] at source ⊢
    grind
  | inst_app_skip_fn _ _ _ _ _ _ _ y | inst_lam_skip_domain _ _ _ _ _ _ _ y
  | inst_pi_skip_domain _ _ _ _ _ _ _ y =>
    simp only [Expr.fvb, Nat.max_le] at source ⊢
    exact ⟨source.1, y entries source.2⟩
  | inst_app_skip_arg _ _ _ _ _ _ _ x =>
    simp only [Expr.fvb, Nat.max_le] at source ⊢
    exact ⟨by apply_assumption <;> first | exact entries | exact source.1, source.2⟩

end VLean.K.Family.Tele
