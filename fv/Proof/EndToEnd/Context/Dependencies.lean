import Proof.EndToEnd.Encoder
import Batteries.Tactic.OpenPrivate

/-! The resolver's dependency edges, read off the syntax. The resolver
collects names into accumulators. These relations say which names it finds:
the constants and projected structures a term addresses, the pins behind
its literals, the constructors and right-hand sides of recursor rules, and
the quotient pins. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Encoder
open ConLeche

open private insertName stringPins exprDeps infoDeps declDeps from Proof.EndToEnd.Encoder

/-- A term refers to the constants and projected structures it addresses,
and to the pinned names behind its literals. A natural literal pins `Nat`.
A string literal pins the constants its unfolding uses. Free variables are
not inspected. -/
inductive Refers : Expr → Name → Prop
  | const (n : Name) (us : List Level) : Refers (.const n us) n
  | projStruct (n : Name) (i : Nat) (e : Expr) : Refers (.proj n i e) n
  | projBody {n : Name} {i : Nat} {e : Expr} {m : Name} : Refers e m → Refers (.proj n i e) m
  | appFn {f a : Expr} {m : Name} : Refers f m → Refers (.app f a) m
  | appArg {f a : Expr} {m : Name} : Refers a m → Refers (.app f a) m
  | lamType {t b : Expr} {m : Name} : Refers t m → Refers (.lam t b) m
  | lamBody {t b : Expr} {m : Name} : Refers b m → Refers (.lam t b) m
  | piType {t b : Expr} {m : Name} : Refers t m → Refers (.forallE t b) m
  | piBody {t b : Expr} {m : Name} : Refers b m → Refers (.forallE t b) m
  | letType {t v b : Expr} {m : Name} : Refers t m → Refers (.letE t v b) m
  | letValue {t v b : Expr} {m : Name} : Refers v m → Refers (.letE t v b) m
  | letBody {t v b : Expr} {m : Name} : Refers b m → Refers (.letE t v b) m
  | natLit (k : Nat) : Refers (.lit (.natVal k)) natName
  | strLit (s : String) {m : Name} :
      m ∈ [stringName, stringOfListName, listNilName, listConsName, charName, charOfNatName,
        natName] → Refers (.lit (.strVal s)) m

/-- A block record refers to names through its type. A recursor also refers
to the constructor and the right-hand side of each of its rules. -/
inductive InfoRefers : ConstantInfo → Name → Prop
  | type {c : ConstantInfo} {m : Name} : Refers c.toConstantVal.type m → InfoRefers c m
  | ruleCtor {cv : ConstantVal} {major pre : Nat} {k : Bool} {rules : List RecRule}
      {r : RecRule} : r ∈ rules → InfoRefers (.recInfo cv major pre k rules) r.ctor
  | ruleRhs {cv : ConstantVal} {major pre : Nat} {k : Bool} {rules : List RecRule}
      {r : RecRule} {m : Name} : r ∈ rules → Refers r.rhs m →
      InfoRefers (.recInfo cv major pre k rules) m

/-- The dependency edges out of a declaration. An axiom or a theorem depends
on its type alone. A definition or an opaque constant depends on its type
and its body. A quotient record depends on its type and on `Eq`, and
`Quot.lift` also on `Quot.mk`. An inductive block depends on what its
records refer to outside the block. -/
inductive DependsOn : Declaration → Name → Prop
  | axiomType {cv : ConstantVal} {m : Name} : Refers cv.type m → DependsOn (.axiomDecl cv) m
  | thmType {cv : ConstantVal} {value : Expr} {m : Name} :
      Refers cv.type m → DependsOn (.thmDecl cv value) m
  | defnType {cv : ConstantVal} {value : Expr} {hint : ReducibilityHint} {m : Name} :
      Refers cv.type m → DependsOn (.defnDecl cv value hint) m
  | defnValue {cv : ConstantVal} {value : Expr} {hint : ReducibilityHint} {m : Name} :
      Refers value m → DependsOn (.defnDecl cv value hint) m
  | opaqueType {cv : ConstantVal} {value : Expr} {m : Name} :
      Refers cv.type m → DependsOn (.opaqueDecl cv value) m
  | opaqueValue {cv : ConstantVal} {value : Expr} {m : Name} :
      Refers value m → DependsOn (.opaqueDecl cv value) m
  | quotType {kind : QuotKind} {cv : ConstantVal} {m : Name} :
      Refers cv.type m → DependsOn (.quotDecl kind cv) m
  | quotEq (kind : QuotKind) (cv : ConstantVal) : DependsOn (.quotDecl kind cv) eqName
  | quotMk (cv : ConstantVal) : DependsOn (.quotDecl .lift cv) quotMkName
  | block {cs : List ConstantInfo} {np : Nat} {c : ConstantInfo} {m : Name} :
      c ∈ cs → InfoRefers c m → m ∉ cs.map (·.name) → DependsOn (.indDecl cs np) m

theorem mem_insertName {names : List Name} {name m : Name} :
    m ∈ insertName names name ↔ m = name ∨ m ∈ names := by
  unfold insertName
  split
  · rename_i present
    constructor
    · exact Or.inr
    · rintro (rfl | old)
      · simpa using present
      · exact old
  · exact List.mem_cons

theorem mem_foldl_insertName {pins : List Name} :
    ∀ {names : List Name} {m : Name}, m ∈ pins.foldl insertName names ↔ m ∈ names ∨ m ∈ pins := by
  induction pins with
  | nil => intro names m; simp
  | cons p pins ih =>
    intro names m
    rw [List.foldl_cons, ih, mem_insertName, List.mem_cons]
    constructor
    · rintro ((rfl | old) | rest)
      exacts [Or.inr (Or.inl rfl), Or.inl old, Or.inr (Or.inr rest)]
    · rintro (old | rfl | rest)
      exacts [Or.inl (Or.inr old), Or.inl (Or.inl rfl), Or.inr rest]

/-- The accumulator only grows. -/
theorem subset_exprDeps (e : Expr) :
    ∀ {names : List Name} {m : Name}, m ∈ names → m ∈ exprDeps names e := by
  induction e with
  | bvar i => intro names m old; exact old
  | fvar idx type _ => intro names m old; exact old
  | sort u => intro names m old; exact old
  | const n us => intro names m old; exact mem_insertName.mpr (Or.inr old)
  | app f a ihf iha => intro names m old; exact iha (ihf old)
  | lam t b iht ihb => intro names m old; exact ihb (iht old)
  | forallE t b iht ihb => intro names m old; exact ihb (iht old)
  | letE t v b iht ihv ihb => intro names m old; exact ihb (ihv (iht old))
  | lit l =>
    intro names m old
    cases l with
    | natVal k => exact mem_insertName.mpr (Or.inr old)
    | strVal s => exact mem_foldl_insertName.mpr (Or.inl old)
  | proj n i e ih => intro names m old; exact ih (mem_insertName.mpr (Or.inr old))

private theorem refers_of_mem_exprDeps (e : Expr) :
    ∀ {names : List Name} {m : Name}, m ∈ exprDeps names e → m ∈ names ∨ Refers e m := by
  induction e with
  | bvar i => intro names m h; exact Or.inl h
  | fvar idx type _ => intro names m h; exact Or.inl h
  | sort u => intro names m h; exact Or.inl h
  | const n us =>
    intro names m h
    rcases mem_insertName.mp h with rfl | old
    exacts [Or.inr (.const _ us), Or.inl old]
  | app f a ihf iha =>
    intro names m h
    rcases iha h with h | h
    · exact (ihf h).imp_right .appFn
    · exact Or.inr (.appArg h)
  | lam t b iht ihb =>
    intro names m h
    rcases ihb h with h | h
    · exact (iht h).imp_right .lamType
    · exact Or.inr (.lamBody h)
  | forallE t b iht ihb =>
    intro names m h
    rcases ihb h with h | h
    · exact (iht h).imp_right .piType
    · exact Or.inr (.piBody h)
  | letE t v b iht ihv ihb =>
    intro names m h
    rcases ihb h with h | h
    · rcases ihv h with h | h
      · exact (iht h).imp_right .letType
      · exact Or.inr (.letValue h)
    · exact Or.inr (.letBody h)
  | lit l =>
    intro names m h
    cases l with
    | natVal k =>
      rcases mem_insertName.mp h with rfl | old
      exacts [Or.inr (.natLit k), Or.inl old]
    | strVal s => exact (mem_foldl_insertName.mp h).imp_right (.strLit s)
  | proj n i e ih =>
    intro names m h
    rcases ih h with h | h
    · rcases mem_insertName.mp h with rfl | old
      exacts [Or.inr (.projStruct _ i e), Or.inl old]
    · exact Or.inr (.projBody h)

private theorem mem_exprDeps_of_refers {e : Expr} {m : Name} (refers : Refers e m) :
    ∀ {names : List Name}, m ∈ exprDeps names e := by
  induction refers with
  | const n us => intro names; exact mem_insertName.mpr (Or.inl rfl)
  | projStruct n i e => intro names; exact subset_exprDeps e (mem_insertName.mpr (Or.inl rfl))
  | projBody _ ih => intro names; exact ih
  | @appFn f a m _ ih => intro names; exact subset_exprDeps a ih
  | appArg _ ih => intro names; exact ih
  | @lamType t b m _ ih => intro names; exact subset_exprDeps b ih
  | lamBody _ ih => intro names; exact ih
  | @piType t b m _ ih => intro names; exact subset_exprDeps b ih
  | piBody _ ih => intro names; exact ih
  | @letType t v b m _ ih => intro names; exact subset_exprDeps b (subset_exprDeps v ih)
  | @letValue t v b m _ ih => intro names; exact subset_exprDeps b ih
  | letBody _ ih => intro names; exact ih
  | natLit k => intro names; exact mem_insertName.mpr (Or.inl rfl)
  | strLit s pin => intro names; exact mem_foldl_insertName.mpr (Or.inr pin)

/-- The resolver collects exactly the names a term refers to. -/
theorem mem_exprDeps {e : Expr} {names : List Name} {m : Name} :
    m ∈ exprDeps names e ↔ m ∈ names ∨ Refers e m :=
  ⟨refers_of_mem_exprDeps e, fun h => h.elim (subset_exprDeps e) fun r => mem_exprDeps_of_refers r⟩

private theorem mem_foldl_rules {rules : List RecRule} :
    ∀ {names : List Name} {m : Name},
      m ∈ rules.foldl (fun deps r => exprDeps (insertName deps r.ctor) r.rhs) names ↔
        m ∈ names ∨ ∃ r ∈ rules, m = r.ctor ∨ Refers r.rhs m := by
  induction rules with
  | nil => intro names m; simp
  | cons r rules ih =>
    intro names m
    rw [List.foldl_cons, ih, mem_exprDeps, mem_insertName]
    constructor
    · rintro (((ctor | old) | rhs) | ⟨r', mem, hit⟩)
      · exact Or.inr ⟨r, List.mem_cons_self .., Or.inl ctor⟩
      · exact Or.inl old
      · exact Or.inr ⟨r, List.mem_cons_self .., Or.inr rhs⟩
      · exact Or.inr ⟨r', List.mem_cons_of_mem _ mem, hit⟩
    · rintro (old | ⟨r', mem, hit⟩)
      · exact Or.inl (Or.inl (Or.inr old))
      · rcases List.mem_cons.mp mem with rfl | mem
        · exact Or.inl (hit.elim (fun ctor => Or.inl (Or.inl ctor)) Or.inr)
        · exact Or.inr ⟨r', mem, hit⟩

private theorem infoRefers_iff {c : ConstantInfo} {m : Name} :
    InfoRefers c m ↔ Refers c.toConstantVal.type m ∨
      ∃ cv major pre k rules, c = .recInfo cv major pre k rules ∧
        ∃ r ∈ rules, m = r.ctor ∨ Refers r.rhs m := by
  constructor
  · intro h
    cases h with
    | type refers => exact Or.inl refers
    | ruleCtor mem => exact Or.inr ⟨_, _, _, _, _, rfl, _, mem, Or.inl rfl⟩
    | ruleRhs mem refers => exact Or.inr ⟨_, _, _, _, _, rfl, _, mem, Or.inr refers⟩
  · rintro (refers | ⟨cv, major, pre, k, rules, rfl, r, mem, rfl | refers⟩)
    exacts [.type refers, .ruleCtor mem, .ruleRhs mem refers]

/-- The resolver collects exactly the names a block record refers to. -/
theorem mem_infoDeps {c : ConstantInfo} {names : List Name} {m : Name} :
    m ∈ infoDeps names c ↔ m ∈ names ∨ InfoRefers c m := by
  rw [infoRefers_iff]
  cases c with
  | recInfo cv major pre k rules =>
    show m ∈ rules.foldl _ (exprDeps names cv.type) ↔ _
    rw [mem_foldl_rules, mem_exprDeps]
    constructor
    · rintro ((old | type) | rule)
      exacts [Or.inl old, Or.inr (Or.inl type), Or.inr (Or.inr ⟨_, _, _, _, _, rfl, rule⟩)]
    · rintro (old | type | ⟨_, _, _, _, _, eq, rule⟩)
      · exact Or.inl (Or.inl old)
      · exact Or.inl (Or.inr type)
      · cases eq
        exact Or.inr rule
  | _ =>
    show m ∈ exprDeps names _ ↔ _
    rw [mem_exprDeps]
    constructor
    · rintro (old | type)
      exacts [Or.inl old, Or.inr (Or.inl type)]
    · rintro (old | type | ⟨_, _, _, _, _, eq, _⟩)
      · exact Or.inl old
      · exact Or.inr type
      · cases eq

private theorem mem_foldl_infoDeps {cs : List ConstantInfo} :
    ∀ {names : List Name} {m : Name},
      m ∈ cs.foldl infoDeps names ↔ m ∈ names ∨ ∃ c ∈ cs, InfoRefers c m := by
  induction cs with
  | nil => intro names m; simp
  | cons c cs ih =>
    intro names m
    rw [List.foldl_cons, ih, mem_infoDeps]
    constructor
    · rintro ((old | here) | ⟨c', mem, hit⟩)
      · exact Or.inl old
      · exact Or.inr ⟨c, List.mem_cons_self .., here⟩
      · exact Or.inr ⟨c', List.mem_cons_of_mem _ mem, hit⟩
    · rintro (old | ⟨c', mem, hit⟩)
      · exact Or.inl (Or.inl old)
      · rcases List.mem_cons.mp mem with rfl | mem
        · exact Or.inl (Or.inr hit)
        · exact Or.inr ⟨c', mem, hit⟩

/-- The resolver's dependency list of a declaration is exactly its edge relation. -/
theorem mem_declDeps {d : Declaration} {m : Name} : m ∈ declDeps d ↔ DependsOn d m := by
  cases d with
  | axiomDecl cv =>
    show m ∈ exprDeps [] cv.type ↔ _
    rw [mem_exprDeps]
    constructor
    · rintro (none | type)
      · cases none
      · exact .axiomType type
    · intro h
      cases h with
      | axiomType type => exact Or.inr type
  | thmDecl cv value =>
    show m ∈ exprDeps [] cv.type ↔ _
    rw [mem_exprDeps]
    constructor
    · rintro (none | type)
      · cases none
      · exact .thmType type
    · intro h
      cases h with
      | thmType type => exact Or.inr type
  | defnDecl cv value hint =>
    show m ∈ exprDeps (exprDeps [] cv.type) value ↔ _
    rw [mem_exprDeps, mem_exprDeps]
    constructor
    · rintro ((none | type) | body)
      · cases none
      · exact .defnType type
      · exact .defnValue body
    · intro h
      cases h with
      | defnType type => exact Or.inl (Or.inr type)
      | defnValue body => exact Or.inr body
  | opaqueDecl cv value =>
    show m ∈ exprDeps (exprDeps [] cv.type) value ↔ _
    rw [mem_exprDeps, mem_exprDeps]
    constructor
    · rintro ((none | type) | body)
      · cases none
      · exact .opaqueType type
      · exact .opaqueValue body
    · intro h
      cases h with
      | opaqueType type => exact Or.inl (Or.inr type)
      | opaqueValue body => exact Or.inr body
  | quotDecl kind cv =>
    have lift : m ∈ exprDeps [eqName, quotMkName] cv.type ↔ DependsOn (.quotDecl .lift cv) m := by
      rw [mem_exprDeps]
      constructor
      · rintro (pin | type)
        · rcases List.mem_cons.mp pin with rfl | pin
          · exact .quotEq _ cv
          · obtain rfl := List.mem_singleton.mp pin
            exact .quotMk cv
        · exact .quotType type
      · intro h
        cases h with
        | quotType type => exact Or.inr type
        | quotEq => exact Or.inl (List.mem_cons_self ..)
        | quotMk => exact Or.inl (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))
    have other : kind ≠ .lift →
        (m ∈ exprDeps [eqName] cv.type ↔ DependsOn (.quotDecl kind cv) m) := by
      intro notLift
      rw [mem_exprDeps]
      constructor
      · rintro (pin | type)
        · obtain rfl := List.mem_singleton.mp pin
          exact .quotEq kind cv
        · exact .quotType type
      · intro h
        cases h with
        | quotType type => exact Or.inr type
        | quotEq => exact Or.inl (List.mem_singleton.mpr rfl)
        | quotMk => exact absurd rfl notLift
    cases kind with
    | lift => exact lift
    | type => exact other (by decide)
    | ctor => exact other (by decide)
    | ind => exact other (by decide)
    | sound => exact other (by decide)
  | indDecl cs np =>
    show m ∈ (cs.foldl infoDeps []).filter (fun n => !(cs.map (·.name)).contains n) ↔ _
    rw [List.mem_filter, mem_foldl_infoDeps]
    constructor
    · rintro ⟨none | ⟨c, mem, refers⟩, outside⟩
      · cases none
      · exact .block mem refers (by simpa using outside)
    · intro h
      cases h with
      | block mem refers outside => exact ⟨Or.inr ⟨_, mem, refers⟩, by simpa using outside⟩

end VLean.EndToEnd.Encoder
