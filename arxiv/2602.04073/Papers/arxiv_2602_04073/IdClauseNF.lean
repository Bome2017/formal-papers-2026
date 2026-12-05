module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander W. Kocurek, James Walsh, Yale
   Weiss, "Incompleteness in Quantified Conditional Logic", arXiv:2602.04073,
   https://arxiv.org/abs/2602.04073. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2602_04073.ExactCardModelK

/-!
# Identity Normal Form Clauses for Ordering Model $\mathcal{K}$

Defines the clause and normal-form syntax (`IdClause`, `IdNF`) and propositional/identity
elimination combinators (`neg`, `or`, `substVar`, `exVarIds`) used to eliminate quantifiers from
`>`-free $\mathcal{L}_=$-formulas over $\mathcal{K}$.

## Main declarations

* `Papers.arxiv_2602_04073.IdClause`, `Papers.arxiv_2602_04073.IdNF`: clause and normal-form
  representations at $-\infty$, $-1$, and intermediate worlds $k < -1$.
* `Papers.arxiv_2602_04073.IdNF.neg`, `IdNF.or`, `eval_exVarIds`: propositional connectives and
  identity-only existential elimination.

## Source correspondence

* Supporting machinery for Claim 10 (`\label{new-into-dnf}`, `arXiv:2602.04073v1`, `main.tex`
  lines 1352–1370).
-/

public section

namespace Papers.arxiv_2602_04073

/-- Disjunctive normal form clause tracking equalities, inequalities, $F$-literals, and exact
cardinalities of $\neg F$. -/
structure IdClause where
  /-- Required variable equalities `x = y`. -/
  eqs : List (ℕ × ℕ)
  /-- Required variable inequalities `x ≠ y`. -/
  neqs : List (ℕ × ℕ)
  /-- Variables required to satisfy $F(x)$. -/
  posF : List ℕ
  /-- Variables required to fail $F(y)$. -/
  negF : List ℕ
  /-- Exact cardinalities of $\neg F$ required to equal $k$. -/
  posCards : List ℕ
  /-- Exact cardinalities of $\neg F$ excluded at $k$. -/
  negCards : List ℕ

/-- Tripartite normal form partitioning clauses for $-\infty$, $-1$, and intermediate worlds
$k < -1$. -/
structure IdNF where
  /-- Clauses active at $-\infty$. -/
  botCs : List IdClause
  /-- Clauses active at $-1$. -/
  topCs : List IdClause
  /-- Clauses active at intermediate worlds $k < -1$. -/
  midCs : List IdClause

/-- Evaluates the equality and disequality part of an `IdClause` under `g`. -/
def IdClause.evalIds (c : IdClause) (g : VarAssignment NegInt) : Prop :=
  (∀ p ∈ c.eqs, g p.1 = g p.2) ∧ (∀ p ∈ c.neqs, g p.1 ≠ g p.2)

/-- Evaluates a full `IdClause` at an intermediate negative integer `k < -1` under `g`. -/
def IdClause.evalMid (c : IdClause) (k : NegInt) (g : VarAssignment NegInt) : Prop :=
  c.evalIds g ∧ (∀ x ∈ c.posF, g x ≤ k) ∧ (∀ y ∈ c.negF, ¬ g y ≤ k) ∧
    (∀ m ∈ c.posCards, k = ofNatNeg m) ∧ (∀ m ∈ c.negCards, k ≠ ofNatNeg m)

/-- Evaluates an `IdNF` at world `w` and assignment `g` in $\mathcal{K}$. -/
def IdNF.eval (nf : IdNF) (w : ModelKWorld) (g : VarAssignment NegInt) : Prop :=
  WithBot.recBotCoe (∃ c ∈ nf.botCs, c.evalIds g)
    (fun k ↦ if k = negOne then ∃ c ∈ nf.topCs, c.evalIds g else ∃ c ∈ nf.midCs, c.evalMid k g) w

/-- Positivity invariant requiring all cardinality counts in `c` to be $\ge 1$. -/
def IdClause.AllPos (c : IdClause) : Prop :=
  (∀ m ∈ c.posCards, 1 ≤ m) ∧ (∀ m ∈ c.negCards, 1 ≤ m)

private def andIdClause (c₁ c₂ : IdClause) : IdClause :=
  ⟨c₁.eqs ++ c₂.eqs, c₁.neqs ++ c₂.neqs, c₁.posF ++ c₂.posF, c₁.negF ++ c₂.negF,
    c₁.posCards ++ c₂.posCards, c₁.negCards ++ c₂.negCards⟩

private def andIdClauses (cs₁ cs₂ : List IdClause) : List IdClause :=
  cs₁.flatMap fun c₁ ↦ cs₂.map fun c₂ ↦ andIdClause c₁ c₂

private theorem allPos_andIdClauses {cs₁ cs₂ : List IdClause}
    (h₁ : ∀ c ∈ cs₁, c.AllPos) (h₂ : ∀ c ∈ cs₂, c.AllPos) :
    ∀ c ∈ andIdClauses cs₁ cs₂, c.AllPos := by
  intro c hc; rcases List.mem_flatMap.mp hc with ⟨c₁, hc₁, hc'⟩
  rcases List.mem_map.mp hc' with ⟨c₂, hc₂, rfl⟩
  exact ⟨fun m hm ↦ (List.mem_append.mp hm).elim ((h₁ c₁ hc₁).1 m) ((h₂ c₂ hc₂).1 m),
    fun m hm ↦ (List.mem_append.mp hm).elim ((h₁ c₁ hc₁).2 m) ((h₂ c₂ hc₂).2 m)⟩

private theorem evalIds_andIdClauses {cs₁ cs₂ : List IdClause} {g : VarAssignment NegInt} :
    (∃ c ∈ andIdClauses cs₁ cs₂, c.evalIds g) ↔
      (∃ c ∈ cs₁, c.evalIds g) ∧ (∃ c ∈ cs₂, c.evalIds g) := by
  simp only [andIdClauses, List.mem_flatMap, List.mem_map, andIdClause, IdClause.evalIds]
  constructor
  · rintro ⟨_, ⟨c₁, hc₁, c₂, hc₂, rfl⟩, he, hne⟩
    exact ⟨⟨c₁, hc₁, fun p hp ↦ he p (List.mem_append_left _ hp),
        fun p hp ↦ hne p (List.mem_append_left _ hp)⟩,
      ⟨c₂, hc₂, fun p hp ↦ he p (List.mem_append_right _ hp),
        fun p hp ↦ hne p (List.mem_append_right _ hp)⟩⟩
  · rintro ⟨⟨c₁, hc₁, he₁, hne₁⟩, ⟨c₂, hc₂, he₂, hne₂⟩⟩
    exact ⟨andIdClause c₁ c₂, ⟨c₁, hc₁, c₂, hc₂, rfl⟩,
      fun p hp ↦ (List.mem_append.mp hp).elim (he₁ p) (he₂ p),
      fun p hp ↦ (List.mem_append.mp hp).elim (hne₁ p) (hne₂ p)⟩

private theorem evalMid_andIdClauses {cs₁ cs₂ : List IdClause} {k : NegInt}
    {g : VarAssignment NegInt} :
    (∃ c ∈ andIdClauses cs₁ cs₂, c.evalMid k g) ↔
      (∃ c ∈ cs₁, c.evalMid k g) ∧ (∃ c ∈ cs₂, c.evalMid k g) := by
  simp only [andIdClauses, List.mem_flatMap, List.mem_map, andIdClause, IdClause.evalMid,
    IdClause.evalIds]
  constructor
  · rintro ⟨_, ⟨c₁, hc₁, c₂, hc₂, rfl⟩, ⟨he, hne⟩, hp, hn, hpc, hnc⟩
    exact ⟨⟨c₁, hc₁, ⟨fun p h ↦ he p (List.mem_append_left _ h),
          fun p h ↦ hne p (List.mem_append_left _ h)⟩,
        fun x h ↦ hp x (List.mem_append_left _ h), fun y h ↦ hn y (List.mem_append_left _ h),
        fun m h ↦ hpc m (List.mem_append_left _ h), fun m h ↦ hnc m (List.mem_append_left _ h)⟩,
      ⟨c₂, hc₂, ⟨fun p h ↦ he p (List.mem_append_right _ h),
          fun p h ↦ hne p (List.mem_append_right _ h)⟩,
        fun x h ↦ hp x (List.mem_append_right _ h), fun y h ↦ hn y (List.mem_append_right _ h),
        fun m h ↦ hpc m (List.mem_append_right _ h), fun m h ↦ hnc m (List.mem_append_right _ h)⟩⟩
  · rintro ⟨⟨c₁, hc₁, ⟨he₁, hne₁⟩, hp₁, hn₁, hpc₁, hnc₁⟩,
        ⟨c₂, hc₂, ⟨he₂, hne₂⟩, hp₂, hn₂, hpc₂, hnc₂⟩⟩
    exact ⟨andIdClause c₁ c₂, ⟨c₁, hc₁, c₂, hc₂, rfl⟩,
      ⟨fun p h ↦ (List.mem_append.mp h).elim (he₁ p) (he₂ p),
       fun p h ↦ (List.mem_append.mp h).elim (hne₁ p) (hne₂ p)⟩,
      fun x h ↦ (List.mem_append.mp h).elim (hp₁ x) (hp₂ x),
      fun y h ↦ (List.mem_append.mp h).elim (hn₁ y) (hn₂ y),
      fun m h ↦ (List.mem_append.mp h).elim (hpc₁ m) (hpc₂ m),
      fun m h ↦ (List.mem_append.mp h).elim (hnc₁ m) (hnc₂ m)⟩

/-- Empty clause with no constraints. -/
def emptyIdClause : IdClause := ⟨[], [], [], [], [], []⟩

private def negIdClauseIds (c : IdClause) : List IdClause :=
  (c.eqs.map fun p ↦ ⟨[], [p], [], [], [], []⟩) ++ (c.neqs.map fun p ↦ ⟨[p], [], [], [], [], []⟩)

private def negIdClauseMid (c : IdClause) : List IdClause :=
  negIdClauseIds c ++ (c.posF.map fun x ↦ ⟨[], [], [], [x], [], []⟩) ++
  (c.negF.map fun y ↦ ⟨[], [], [y], [], [], []⟩) ++
  (c.posCards.map fun m ↦ ⟨[], [], [], [], [], [m]⟩) ++
  (c.negCards.map fun m ↦ ⟨[], [], [], [], [m], []⟩)

private theorem allPos_negIdClauseIds (c : IdClause) : ∀ d ∈ negIdClauseIds c, d.AllPos := by
  intro d hd; simp only [negIdClauseIds, List.mem_append, List.mem_map] at hd
  rcases hd with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp [IdClause.AllPos]

private theorem allPos_negIdClauseMid {c : IdClause} (hc : c.AllPos) :
    ∀ d ∈ negIdClauseMid c, d.AllPos := by
  intro d hd; simp only [negIdClauseMid, List.mem_append, List.mem_map] at hd
  rcases hd with (((h | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨m, hm, rfl⟩) | ⟨m, hm, rfl⟩
  · exact allPos_negIdClauseIds c d h
  · simp [IdClause.AllPos]
  · simp [IdClause.AllPos]
  · simp [IdClause.AllPos, hc.1 m hm]
  · simp [IdClause.AllPos, hc.2 m hm]

private theorem evalIds_negIdClauseIds {c : IdClause} {g : VarAssignment NegInt} :
    (∃ d ∈ negIdClauseIds c, d.evalIds g) ↔ ¬ c.evalIds g := by
  simp only [negIdClauseIds, List.mem_append, List.mem_map, IdClause.evalIds]; constructor
  · rintro ⟨_, (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩), he, hne⟩ ⟨hc₁, hc₂⟩
    · exact hne p List.mem_cons_self (hc₁ p hp)
    · exact hc₂ p hp (he p List.mem_cons_self)
  · intro h; rw [not_and_or] at h; rcases h with h₁ | h₂
    · push Not at h₁; rcases h₁ with ⟨p, hp, hpne⟩
      exact ⟨⟨[], [p], [], [], [], []⟩, Or.inl ⟨p, hp, rfl⟩, by simp, by simpa using hpne⟩
    · push Not at h₂; rcases h₂ with ⟨p, hp, hpeq⟩
      exact ⟨⟨[p], [], [], [], [], []⟩, Or.inr ⟨p, hp, rfl⟩, by simpa using hpeq, by simp⟩

private theorem evalMid_negIdClauseMid {c : IdClause} {k : NegInt} {g : VarAssignment NegInt} :
    (∃ d ∈ negIdClauseMid c, d.evalMid k g) ↔ ¬ c.evalMid k g := by
  simp only [negIdClauseMid, negIdClauseIds, List.mem_append, List.mem_map, IdClause.evalMid,
    IdClause.evalIds]; constructor
  · rintro ⟨d, hmem, ⟨he, hne⟩, hp, hn, hpc, hnc⟩ ⟨⟨hc₁, hc₂⟩, hpf, hnf, hpcs, hncs⟩
    rcases hmem with ((((⟨p, hp', rfl⟩ | ⟨p, hp', rfl⟩) | ⟨x, hx, rfl⟩) | ⟨y, hy, rfl⟩) |
        ⟨m, hm, rfl⟩) | ⟨m, hm, rfl⟩
    · exact hne p List.mem_cons_self (hc₁ p hp')
    · exact hc₂ p hp' (he p List.mem_cons_self)
    · exact hn x List.mem_cons_self (hpf x hx)
    · exact hnf y hy (hp y List.mem_cons_self)
    · exact hnc m List.mem_cons_self (hpcs m hm)
    · exact hncs m hm (hpc m List.mem_cons_self)
  · intro h; rcases not_and_or.mp h with hid | hrest
    · rcases not_and_or.mp hid with h₁ | h₂
      · push Not at h₁; rcases h₁ with ⟨p, hp, hne⟩
        exact ⟨⟨[], [p], [], [], [], []⟩, Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨p, hp, rfl⟩)))),
          ⟨by simp, fun _ hmem ↦ (List.mem_singleton.mp hmem) ▸ hne⟩,
          by simp, by simp, by simp, by simp⟩
      · push Not at h₂; rcases h₂ with ⟨p, hp, heq⟩
        exact ⟨⟨[p], [], [], [], [], []⟩, Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨p, hp, rfl⟩)))),
          ⟨fun _ hmem ↦ (List.mem_singleton.mp hmem) ▸ heq, by simp⟩,
          by simp, by simp, by simp, by simp⟩
    · rcases not_and_or.mp hrest with hpf | hrest
      · push Not at hpf; rcases hpf with ⟨x, hx, hlt⟩
        exact ⟨⟨[], [], [], [x], [], []⟩, Or.inl (Or.inl (Or.inl (Or.inr ⟨x, hx, rfl⟩))),
          by simp, by simp, fun _ hmem ↦ (List.mem_singleton.mp hmem) ▸ not_le.mpr hlt,
          by simp, by simp⟩
      · rcases not_and_or.mp hrest with hnf | hrest
        · push Not at hnf; rcases hnf with ⟨y, hy, hle⟩
          exact ⟨⟨[], [], [y], [], [], []⟩, Or.inl (Or.inl (Or.inr ⟨y, hy, rfl⟩)),
            by simp, fun _ hmem ↦ (List.mem_singleton.mp hmem) ▸ hle, by simp, by simp, by simp⟩
        · rcases not_and_or.mp hrest with hpc | hnc
          · push Not at hpc; rcases hpc with ⟨m, hm, hne⟩
            exact ⟨⟨[], [], [], [], [], [m]⟩, Or.inl (Or.inr ⟨m, hm, rfl⟩),
              by simp, by simp, by simp, by simp,
              fun _ hmem ↦ (List.mem_singleton.mp hmem) ▸ hne⟩
          · push Not at hnc; rcases hnc with ⟨m, hm, heq⟩
            exact ⟨⟨[], [], [], [], [m], []⟩, Or.inr ⟨m, hm, rfl⟩,
              by simp, by simp, by simp, fun _ hmem ↦ (List.mem_singleton.mp hmem) ▸ heq,
              by simp⟩

/-- Boolean negation of a list of identity-only clauses as a disjunctive clause list. -/
def negClausesIds (cs : List IdClause) : List IdClause :=
  cs.foldr (fun c acc ↦ andIdClauses (negIdClauseIds c) acc) [emptyIdClause]

/-- Boolean negation of a list of intermediate-world clauses as a disjunctive clause list. -/
def negClausesMid (cs : List IdClause) : List IdClause :=
  cs.foldr (fun c acc ↦ andIdClauses (negIdClauseMid c) acc) [emptyIdClause]

theorem allPos_negClausesIds (cs : List IdClause) : ∀ c ∈ negClausesIds cs, c.AllPos := by
  induction cs with
  | nil => simp [negClausesIds, emptyIdClause, IdClause.AllPos]
  | cons c cs ih => exact allPos_andIdClauses (allPos_negIdClauseIds c) ih

theorem allPos_negClausesMid {cs : List IdClause} (hcs : ∀ c ∈ cs, c.AllPos) :
    ∀ c ∈ negClausesMid cs, c.AllPos := by
  induction cs with
  | nil => simp [negClausesMid, emptyIdClause, IdClause.AllPos]
  | cons c cs ih =>
      exact allPos_andIdClauses (allPos_negIdClauseMid (hcs c List.mem_cons_self))
        (ih fun c' hc' ↦ hcs c' (List.mem_cons_of_mem _ hc'))

private theorem evalIds_negClausesIds (cs : List IdClause) (g : VarAssignment NegInt) :
    (∃ c ∈ negClausesIds cs, c.evalIds g) ↔ ¬ ∃ c ∈ cs, c.evalIds g := by
  induction cs with
  | nil => simp [negClausesIds, emptyIdClause, IdClause.evalIds]
  | cons c cs ih =>
      change (∃ x ∈ andIdClauses (negIdClauseIds c) (negClausesIds cs), x.evalIds g) ↔ _
      rw [evalIds_andIdClauses, evalIds_negIdClauseIds, ih]; simp [not_or]

private theorem evalMid_negClausesMid (cs : List IdClause) (k : NegInt) (g : VarAssignment NegInt) :
    (∃ c ∈ negClausesMid cs, c.evalMid k g) ↔ ¬ ∃ c ∈ cs, c.evalMid k g := by
  induction cs with
  | nil => simp [negClausesMid, emptyIdClause, IdClause.evalMid, IdClause.evalIds]
  | cons c cs ih =>
      change (∃ x ∈ andIdClauses (negIdClauseMid c) (negClausesMid cs), x.evalMid k g) ↔ _
      rw [evalMid_andIdClauses, evalMid_negIdClauseMid, ih]; simp [not_or]

/-- Boolean negation of an `IdNF`. -/
def IdNF.neg (nf : IdNF) : IdNF :=
  ⟨negClausesIds nf.botCs, negClausesIds nf.topCs, negClausesMid nf.midCs⟩

theorem IdNF.eval_neg (nf : IdNF) (w : ModelKWorld) (g : VarAssignment NegInt) :
    nf.neg.eval w g ↔ ¬ nf.eval w g := by
  cases w using WithBot.recBotCoe with
  | bot => exact evalIds_negClausesIds nf.botCs g
  | coe k =>
      dsimp [IdNF.eval, IdNF.neg]; split_ifs
      · exact evalIds_negClausesIds nf.topCs g
      · exact evalMid_negClausesMid nf.midCs k g

/-- Disjunction of two `IdNF`s. -/
def IdNF.or (nf₁ nf₂ : IdNF) : IdNF :=
  ⟨nf₁.botCs ++ nf₂.botCs, nf₁.topCs ++ nf₂.topCs, nf₁.midCs ++ nf₂.midCs⟩

theorem IdNF.eval_or (nf₁ nf₂ : IdNF) (w : ModelKWorld) (g : VarAssignment NegInt) :
    (nf₁.or nf₂).eval w g ↔ nf₁.eval w g ∨ nf₂.eval w g := by
  cases w using WithBot.recBotCoe with
  | bot => simp [IdNF.eval, IdNF.or, or_and_right, exists_or]
  | coe k => dsimp [IdNF.eval, IdNF.or]; split_ifs <;> simp [or_and_right, exists_or]

/-- Replaces variable `x` with `y` inside a variable pair. -/
def substPair (x y : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  (if p.1 = x then y else p.1, if p.2 = x then y else p.2)

/-- Substitutes `y` for variable `x` throughout an `IdClause`. -/
def IdClause.substVar (x y : ℕ) (c : IdClause) : IdClause :=
  ⟨c.eqs.map (substPair x y), c.neqs.map (substPair x y),
    c.posF.map (fun u ↦ if u = x then y else u), c.negF.map (fun u ↦ if u = x then y else u),
    c.posCards, c.negCards⟩

theorem IdClause.evalIds_substVar {x y : ℕ} {c : IdClause} {g : VarAssignment NegInt}
    (hxy : g x = g y) : (c.substVar x y).evalIds g ↔ c.evalIds g := by
  simp only [IdClause.substVar, IdClause.evalIds, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, substPair]
  refine and_congr (forall₂_congr fun p _ ↦ ?_) (forall₂_congr fun p _ ↦ ?_) <;>
    (by_cases h1 : p.1 = x <;> by_cases h2 : p.2 = x <;> simp [h1, h2, hxy])

theorem IdClause.evalMid_substVar {x y : ℕ} {c : IdClause} {k : NegInt}
    {g : VarAssignment NegInt} (hxy : g x = g y) :
    (c.substVar x y).evalMid k g ↔ c.evalMid k g := by
  rw [IdClause.evalMid, IdClause.evalMid, IdClause.evalIds_substVar hxy]
  simp only [IdClause.substVar, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  have h1 : (∀ u ∈ c.posF, g (if u = x then y else u) ≤ k) ↔ ∀ u ∈ c.posF, g u ≤ k :=
    forall₂_congr fun u _ ↦ by split_ifs with h <;> simp [h, hxy]
  have h2 : (∀ u ∈ c.negF, ¬ g (if u = x then y else u) ≤ k) ↔ ∀ u ∈ c.negF, ¬ g u ≤ k :=
    forall₂_congr fun u _ ↦ by split_ifs with h <;> simp [h, hxy]
  rw [h1, h2]

/-- Searches `ps` for a partner variable `y ≠ x` equated to `x`. -/
def findEqPartner (x : ℕ) : List (ℕ × ℕ) → Option ℕ
  | [] => none
  | (u, v) :: ps =>
      if u = x ∧ v ≠ x then some v else if v = x ∧ u ≠ x then some u else findEqPartner x ps

theorem findEqPartner_some {x y : ℕ} {ps : List (ℕ × ℕ)}
    (h : findEqPartner x ps = some y) : y ≠ x ∧ ((x, y) ∈ ps ∨ (y, x) ∈ ps) := by
  induction ps with
  | nil => simp [findEqPartner] at h
  | cons p ps ih =>
      rcases p with ⟨u, v⟩; dsimp [findEqPartner] at h; split_ifs at h with h1 h2
      · cases h; exact ⟨h1.2, Or.inl (by simp [h1.1])⟩
      · cases h; exact ⟨h2.2, Or.inr (by simp [h2.1])⟩
      · rcases ih h with ⟨hne, hm⟩
        exact ⟨hne, hm.imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)⟩

theorem findEqPartner_none {x : ℕ} {ps : List (ℕ × ℕ)} (h : findEqPartner x ps = none) :
    ∀ p ∈ ps, (p.1 = x → p.2 = x) ∧ (p.2 = x → p.1 = x) := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
      rcases p with ⟨u, v⟩; dsimp [findEqPartner] at h; split_ifs at h with h1 h2
      intro q hq; rcases List.mem_cons.mp hq with rfl | hq'
      · exact ⟨fun hu ↦ by by_contra hv; exact h1 ⟨hu, hv⟩,
          fun hv ↦ by by_contra hu; exact h2 ⟨hv, hu⟩⟩
      · exact ih h q hq'

/-- Filters out variable pairs containing `x`. -/
def dropVarPairs (x : ℕ) (ps : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  ps.filter fun p ↦ decide (p.1 ≠ x) && decide (p.2 ≠ x)

/-- Lists all variables `u ≠ x` forced to be distinct from `x` in `ps`. -/
def neqPartners (x : ℕ) (ps : List (ℕ × ℕ)) : List ℕ :=
  ps.filterMap fun p ↦ if p.1 = x ∧ p.2 ≠ x then some p.2
    else if p.2 = x ∧ p.1 ≠ x then some p.1 else none

theorem mem_neqPartners_iff {x u : ℕ} {ps : List (ℕ × ℕ)} :
    u ∈ neqPartners x ps ↔ u ≠ x ∧ ((x, u) ∈ ps ∨ (u, x) ∈ ps) := by
  simp only [neqPartners, List.mem_filterMap]; constructor
  · rintro ⟨⟨a, b⟩, hab, hs⟩; split_ifs at hs with h1 h2
    · cases hs; exact ⟨h1.2, Or.inl (h1.1 ▸ hab)⟩
    · cases hs; exact ⟨h2.2, Or.inr (h2.1 ▸ hab)⟩
  · rintro ⟨hne, hmem | hmem⟩
    · exact ⟨(x, u), hmem, by simp [hne]⟩
    · refine ⟨(u, x), hmem, ?_⟩; simp [hne]

theorem evalIds_dropVar {x : ℕ} {c : IdClause} {g : VarAssignment NegInt} {a : NegInt}
    (hnone : findEqPartner x c.eqs = none) (hself : ∀ p ∈ c.neqs, p.1 ≠ p.2) :
    c.evalIds (Function.update g x a) ↔
      (∀ p ∈ dropVarPairs x c.eqs, g p.1 = g p.2) ∧
        (∀ p ∈ dropVarPairs x c.neqs, g p.1 ≠ g p.2) ∧
        (∀ u ∈ neqPartners x c.neqs, a ≠ g u) := by
  have heqs := findEqPartner_none hnone
  simp only [IdClause.evalIds, dropVarPairs, List.mem_filter, Bool.and_eq_true,
    decide_eq_true_eq, mem_neqPartners_iff]; constructor
  · rintro ⟨he, hne⟩; refine ⟨fun p ⟨hp, h1, h2⟩ ↦ ?_, fun p ⟨hp, h1, h2⟩ ↦ ?_, ?_⟩
    · simpa [Function.update_of_ne h1, Function.update_of_ne h2] using he p hp
    · simpa [Function.update_of_ne h1, Function.update_of_ne h2] using hne p hp
    · rintro u ⟨hux, hmem | hmem⟩
      · simpa [Function.update_of_ne hux] using hne (x, u) hmem
      · simpa [Function.update_of_ne hux] using (hne (u, x) hmem).symm
  · rintro ⟨he, hne, hpart⟩; refine ⟨fun ⟨u, v⟩ huv ↦ ?_, fun ⟨u, v⟩ huv ↦ ?_⟩
    · by_cases hux : u = x
      · subst u; rw [(heqs _ huv).1 rfl]
      · by_cases hvx : v = x
        · subst v; rw [(heqs _ huv).2 rfl]
        · simpa [Function.update_of_ne hux, Function.update_of_ne hvx] using he _ ⟨huv, hux, hvx⟩
    · by_cases hux : u = x
      · have hvx : v ≠ x := hux ▸ (hself _ huv).symm
        subst u; simpa [Function.update_of_ne hvx] using hpart v ⟨hvx, Or.inl huv⟩
      · by_cases hvx : v = x
        · subst v; simpa [Function.update_of_ne hux] using (hpart u ⟨hux, Or.inr huv⟩).symm
        · simpa [Function.update_of_ne hux, Function.update_of_ne hvx] using hne _ ⟨huv, hux, hvx⟩

theorem exists_ne_finset_negInt (S : Finset NegInt) : ∃ a : NegInt, a ∉ S := by
  by_cases hne : S.Nonempty
  · refine ⟨predNeg (S.min' hne), fun hmem ↦ not_lt_of_ge (Finset.min'_le S _ hmem) (predNeg_lt _)⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hne; subst hne; exact ⟨negOne, by simp⟩

theorem exists_le_and_ne_finset_negInt (k : NegInt) (S : Finset NegInt) :
    ∃ a : NegInt, a ≤ k ∧ a ∉ S := by
  let lo := if hne : S.Nonempty then min k (S.min' hne) else k
  refine ⟨predNeg lo, le_trans (predNeg_lt lo).le ?_, fun hmem ↦ ?_⟩
  · dsimp [lo]; split_ifs; exacts [min_le_left _ _, le_rfl]
  · have hne : S.Nonempty := ⟨_, hmem⟩
    have hlt : predNeg lo < S.min' hne := by
      dsimp [lo]; simp only [hne, ↓reduceDIte]
      exact lt_of_lt_of_le (predNeg_lt _) (min_le_right _ _)
    exact not_lt_of_ge (Finset.min'_le S _ hmem) hlt

theorem exists_gt_and_not_mem_iff (k : NegInt) (_hk : k < negOne)
    (R : Finset NegInt) (hR : ∀ a ∈ R, ¬ a ≤ k) :
    (∃ a : NegInt, ¬ a ≤ k ∧ a ∉ R) ↔ R.card ≠ (-1 - k.1).toNat := by
  classical
  let U := negIntTailFinset k
  have hU_mem : ∀ a : NegInt, a ∈ U ↔ ¬ a ≤ k := mem_negIntTailFinset_iff k
  have hU_card : U.card = (-1 - k.1).toNat := card_negIntTailFinset k
  have hRU : R ⊆ U := fun a ha ↦ (hU_mem a).mpr (hR a ha)
  constructor
  · rintro ⟨a, ha_gt, ha_not⟩ hcard
    have haU : a ∈ U := (hU_mem a).mpr ha_gt
    rw [← Finset.eq_of_subset_of_card_le hRU (by omega)] at haU; exact ha_not haU
  · intro hne
    have hlt : R.card < U.card := lt_of_le_of_ne (Finset.card_le_card hRU) (hU_card ▸ hne)
    rcases Finset.exists_mem_notMem_of_card_lt_card hlt with ⟨a, haU, haR⟩
    exact ⟨a, (hU_mem a).mp haU, haR⟩

theorem card_eq_toNat_iff_ofNatNeg (k : NegInt) {m : ℕ} (hm : 1 ≤ m) :
    m = (-1 - k.1).toNat ↔ k = ofNatNeg m := by
  constructor
  · intro h; ext; simp only [ofNatNeg_val]; omega
  · rintro rfl; simp only [ofNatNeg_val]; omega

/-- Eliminates existential quantifier $\exists x$ over an identity-only clause `c`. -/
def exVarIds (x : ℕ) (c : IdClause) : List IdClause :=
  if c.neqs.any fun p ↦ decide (p.1 = p.2) then []
  else match findEqPartner x c.eqs with
    | some y => [c.substVar x y]
    | none => [⟨dropVarPairs x c.eqs, dropVarPairs x c.neqs, [], [], [], []⟩]

theorem allPos_exVarIds {x : ℕ} {c : IdClause} (hc : c.AllPos) :
    ∀ d ∈ exVarIds x c, d.AllPos := by
  intro d hd; dsimp only [exVarIds] at hd; split_ifs at hd
  · nomatch hd
  · cases h : findEqPartner x c.eqs with
    | some y => rw [h] at hd; rcases List.mem_singleton.mp hd with rfl; exact hc
    | none => rw [h] at hd; rcases List.mem_singleton.mp hd with rfl; simp [IdClause.AllPos]

theorem substPair_ne {x y : ℕ} (hyx : y ≠ x) (p : ℕ × ℕ) :
    (substPair x y p).1 ≠ x ∧ (substPair x y p).2 ≠ x := by
  simp only [substPair]; constructor <;> split_ifs <;> simp [*]

theorem eval_exVarIds {x : ℕ} {c : IdClause} {g : VarAssignment NegInt} :
    (∃ d ∈ exVarIds x c, d.evalIds g) ↔ ∃ a : NegInt, c.evalIds (Function.update g x a) := by
  classical
  dsimp only [exVarIds]; split_ifs with hself
  · simp only [List.any_eq_true, decide_eq_true_eq] at hself
    rcases hself with ⟨⟨u, v⟩, huv, heq⟩
    simp only [List.not_mem_nil, false_and, exists_false, false_iff, not_exists]
    exact fun a h ↦ h.2 (u, v) huv (congrArg (Function.update g x a) heq)
  · simp only [List.any_eq_true, decide_eq_true_eq, not_exists, not_and] at hself
    cases h : findEqPartner x c.eqs with
    | some y =>
        rcases findEqPartner_some h with ⟨hyx, hmem⟩
        simp only [List.mem_singleton, exists_eq_left]
        have hup : ∀ (a : NegInt) (p : ℕ × ℕ),
            (Function.update g x a (substPair x y p).1 = Function.update g x a (substPair x y p).2 ↔
              g (substPair x y p).1 = g (substPair x y p).2) := fun a p ↦ by
          have hn := substPair_ne hyx p
          simp [Function.update_of_ne hn.1, Function.update_of_ne hn.2]
        constructor
        · intro hsub; refine ⟨g y, ?_⟩
          have hxy : Function.update g x (g y) x = Function.update g x (g y) y := by
            simp [Function.update_of_ne hyx]
          refine (IdClause.evalIds_substVar hxy).mp ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩
          · rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
            exact (hup (g y) q).mpr (hsub.1 _ (List.mem_map_of_mem hq))
          · rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
            exact (hup (g y) q).not.mpr (hsub.2 _ (List.mem_map_of_mem hq))
        · rintro ⟨a, ha⟩
          have hxy : Function.update g x a x = Function.update g x a y := by
            rcases hmem with hmem | hmem
            · exact ha.1 (x, y) hmem
            · exact (ha.1 (y, x) hmem).symm
          have hsub := (IdClause.evalIds_substVar hxy).mpr ha
          refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩
          · rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
            exact (hup a q).mp (hsub.1 _ (List.mem_map_of_mem hq))
          · rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
            exact (hup a q).not.mp (hsub.2 _ (List.mem_map_of_mem hq))
    | none =>
        have hself' : ∀ p ∈ c.neqs, p.1 ≠ p.2 := fun p hp h ↦ hself p hp h
        simp only [List.mem_singleton, exists_eq_left, IdClause.evalIds]; constructor
        · rintro ⟨he, hne⟩
          rcases exists_ne_finset_negInt ((neqPartners x c.neqs).toFinset.image g) with ⟨a, ha⟩
          refine ⟨a, (evalIds_dropVar h hself').mpr ⟨he, hne, fun u hu heq ↦ ?_⟩⟩
          exact ha (Finset.mem_image.mpr ⟨u, List.mem_toFinset.mpr hu, heq.symm⟩)
        · rintro ⟨a, ha⟩; have h' := (evalIds_dropVar h hself').mp ha; exact ⟨h'.1, h'.2.1⟩

theorem IdClause.evalIds_def (c : IdClause) (g : VarAssignment NegInt) :
    c.evalIds g = ((∀ p ∈ c.eqs, g p.1 = g p.2) ∧ ∀ p ∈ c.neqs, g p.1 ≠ g p.2) := by rfl

theorem IdClause.evalMid_def (c : IdClause) (k : NegInt) (g : VarAssignment NegInt) :
    c.evalMid k g = (c.evalIds g ∧ (∀ x ∈ c.posF, g x ≤ k) ∧ (∀ y ∈ c.negF, ¬ g y ≤ k) ∧
      (∀ m ∈ c.posCards, k = ofNatNeg m) ∧ (∀ m ∈ c.negCards, k ≠ ofNatNeg m)) := by rfl

theorem IdNF.eval_bot (nf : IdNF) (g : VarAssignment NegInt) :
    nf.eval (⊥ : ModelKWorld) g = (∃ c ∈ nf.botCs, c.evalIds g) := by rfl

theorem IdNF.eval_coe (nf : IdNF) (k : NegInt) (g : VarAssignment NegInt) :
    nf.eval (k : WithBot NegInt) g =
      (if k = negOne then ∃ c ∈ nf.topCs, c.evalIds g
        else ∃ c ∈ nf.midCs, c.evalMid k g) := by rfl

theorem IdClause.allPos_def (c : IdClause) :
    c.AllPos = ((∀ m ∈ c.posCards, 1 ≤ m) ∧ ∀ m ∈ c.negCards, 1 ≤ m) := by rfl

theorem IdClause.allPos_of_cards_eq {c₁ c₂ : IdClause} (h₁ : c₁.posCards = c₂.posCards)
    (h₂ : c₁.negCards = c₂.negCards) (hc : c₁.AllPos) : c₂.AllPos := by
  simp only [IdClause.allPos_def] at hc ⊢; rw [← h₁, ← h₂]; exact hc

theorem emptyIdClause_def : emptyIdClause = ⟨[], [], [], [], [], []⟩ := by rfl

theorem substPair_def (x y : ℕ) (p : ℕ × ℕ) :
    substPair x y p = (if p.1 = x then y else p.1, if p.2 = x then y else p.2) := by rfl

theorem IdClause.substVar_def (x y : ℕ) (c : IdClause) :
    c.substVar x y = ⟨c.eqs.map (substPair x y), c.neqs.map (substPair x y),
      c.posF.map (fun u ↦ if u = x then y else u),
      c.negF.map (fun u ↦ if u = x then y else u), c.posCards, c.negCards⟩ := by rfl

theorem IdNF.neg_def (nf : IdNF) :
    nf.neg = ⟨negClausesIds nf.botCs, negClausesIds nf.topCs, negClausesMid nf.midCs⟩ := by rfl

theorem IdNF.or_def (nf₁ nf₂ : IdNF) :
    nf₁.or nf₂ =
      ⟨nf₁.botCs ++ nf₂.botCs, nf₁.topCs ++ nf₂.topCs, nf₁.midCs ++ nf₂.midCs⟩ := by rfl

end Papers.arxiv_2602_04073
