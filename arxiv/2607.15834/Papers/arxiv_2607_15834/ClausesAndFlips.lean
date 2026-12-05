module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcel Crasmaru, "Two-Thread Coverage MCTS
   for SAT and XSAT", arXiv:2607.15834, https://arxiv.org/abs/2607.15834. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BooleanFunction.Literal
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import Mathlib.Algebra.Field.ZMod

/-!
# Boolean Clauses, Incremental Negativity, and Hypercube Flipping Paths

This module formalizes the foundational objects and identities of Section 2 and the polarity-start
definitions of Section 3 of Marcel Crasmaru, *Two-Thread Coverage MCTS for SAT and XSAT*
(`arXiv:2607.15834`) under standard Lean axioms:

1. **Assignments and polarity starts**: Boolean assignments `Fin n → Bool`, the all-true and
   all-false starting assignments `allTrueAssign` and `allFalseAssign`, the bitwise complement
   involution `complAssign`, their antipodal Hamming-distance sum identity, and the `{0, 1}` value
   bridge for `BooleanFunction.Literal`.
2. **Disjunctive OR and parity XOR clauses**: polymorphic `Clause n` (`orClause` and `xorClause`)
   over `BooleanFunction.Literal n`, variable sets `Clause.vars`, distinct-variable and unit-clause
   predicates `Clause.HasDistinctVars` and `Clause.IsUnit`, clause evaluation `Clause.eval`, Boolean
   and propositional negativity `Clause.isNegative` and `Clause.IsNegative`, true/false literal
   counters `Clause.trueLitCount` and `Clause.falseLitCount`, the $O(1)$ negativity
   characterizations for OR and XOR clauses, and non-occurrence update invariance.
3. **Formulas and negative-clause counts**: conjunctive `Formula n` over mixed OR/XOR clauses,
   satisfaction `Formula.Satisfies`, satisfiability `Formula.IsSatisfiable`, the negative-clause
   count `Formula.negCount` and its index-finset cardinality equivalence, and the zero-negativity
   satisfaction equivalence.
4. **Variable flipping and hypercube walks**: single-coordinate flips `flipVar`, sequential flip
   lists `applyFlips`, parity-folded assignments `parityFoldAssign`, the odd-multiplicity Hamming
   distance formula, bidirectional walk-to-flips translations on `SimpleGraph.hypercubeGraph n`,
   and canonical duplicate-free shortest flip sequences `diffFlips`.
5. **Worked three-variable example**: the seven-clause 3-SAT formula `workedExampleFormula` with
   unique satisfying assignment `(0, 0, 0)`, its three-step trajectory `workedExampleFlips` from
   `allTrueAssign 3` tracking the unique negative clause at each step, and the zero-flip antipodal
   payoff from `complAssign (allTrueAssign 3)`.

## Main declarations

* `Papers.arxiv_2607_15834.allTrueAssign`, `Papers.arxiv_2607_15834.allFalseAssign`,
  `Papers.arxiv_2607_15834.complAssign`: starting polarity assignments and bitwise complement.
* `Papers.arxiv_2607_15834.Clause`, `Papers.arxiv_2607_15834.Clause.eval`,
  `Papers.arxiv_2607_15834.Clause.IsNegative`, `Papers.arxiv_2607_15834.Clause.falseLitCount`:
  OR and XOR clauses, negativity predicates, and incremental false-literal counters.
* `Papers.arxiv_2607_15834.orClause_isNegative_iff`,
  `Papers.arxiv_2607_15834.orClause_isNegative_iff_falseLitCount`,
  `Papers.arxiv_2607_15834.xorClause_isNegative_iff_zmod_sum`,
  `Papers.arxiv_2607_15834.xorClause_isNegative_iff_even_trueLitCount`,
  `Papers.arxiv_2607_15834.xorClause_isNegative_iff_falseLitCount_mod_two`: negativity criteria
  for OR and XOR clauses.
* `Papers.arxiv_2607_15834.Formula`, `Papers.arxiv_2607_15834.Formula.Satisfies`,
  `Papers.arxiv_2607_15834.Formula.IsSatisfiable`, `Papers.arxiv_2607_15834.Formula.negCount`,
  `Papers.arxiv_2607_15834.satisfies_iff_negCount_eq_zero`: mixed OR/XOR formulas and the
  negative-clause characterization of satisfaction.
* `Papers.arxiv_2607_15834.flipVar`, `Papers.arxiv_2607_15834.applyFlips`,
  `Papers.arxiv_2607_15834.parityFoldAssign`,
  `Papers.arxiv_2607_15834.applyFlips_eq_parityFoldAssign`,
  `Papers.arxiv_2607_15834.hammingDist_applyFlips_eq_card_odd`,
  `Papers.arxiv_2607_15834.walkOfFlips`, `Papers.arxiv_2607_15834.flipsOfWalk`,
  `Papers.arxiv_2607_15834.exists_nodup_flips_eq_and_length_eq_hammingDist`: variable flips,
  parity folding, odd-multiplicity Hamming distance, and hypercube graph walks.
* `Papers.arxiv_2607_15834.workedExampleFormula`,
  `Papers.arxiv_2607_15834.workedExampleFormula_satisfies_iff`,
  `Papers.arxiv_2607_15834.workedExampleFlips`: worked three-flip 3-SAT trajectory.

## Source correspondence

* `\label{sec:preliminaries}` (Subsection 2.1, Formulas and clauses): `toNat_literal_eval_mk_true`,
  `toNat_literal_eval_mk_false`, `Clause`, `Clause.lits`,
  `Clause.vars`, `Clause.HasDistinctVars`, `Clause.IsUnit`, `Clause.eval`, `Clause.isNegative`,
  `Clause.IsNegative`, `Clause.falseLitCount`, `Clause.trueLitCount`, `Formula`, `Formula.eval`,
  `Formula.Satisfies`, `Formula.IsSatisfiable`, `Formula.negCount`.
* `\label{eq:orNeg}`: `orClause_isNegative_iff`, `orClause_isNegative_iff_getElem`,
  `orClause_isNegative_iff_falseLitCount`, `orClause_isNegative_iff_trueLitCount`.
* `\label{eq:xorNeg}`: `xorClause_isNegative_iff_zmod_sum`,
  `xorClause_isNegative_iff_fin_zmod_sum`, `xorClause_isNegative_iff_even_trueLitCount`,
  `xorClause_isNegative_iff_falseLitCount_mod_two`.
* `\label{prop:satIffZero}`: `satisfies_iff_negCount_eq_zero`,
  `isSatisfiable_iff_exists_negCount_eq_zero`.
* `\label{sec:preliminaries}` (Subsection 2.2, Variable flipping and worked example): `flipVar`,
  `applyFlips`, `parityFoldAssign`, `applyFlips_eq_parityFoldAssign`,
  `hammingDist_applyFlips_eq_card_odd`, `walkOfFlips`, `flipsOfWalk`,
  `exists_nodup_flips_eq_and_length_eq_hammingDist`, `workedExampleFormula`,
  `workedExampleFormula_satisfies_iff`, `workedExampleFlips`.
* `\label{sec:coverage}` (polarity starts and bitwise complement): `allTrueAssign`,
  `allFalseAssign`, `complAssign`, `hammingDist_add_hammingDist_complAssign`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_15834

/-! ### 1. Assignments, polarity starts, and literal `{0, 1}` bridges -/

section Assignments

/-- The all-true Boolean assignment $\mathbf{1} \in \{0, 1\}^n$ mapping every coordinate to
`true`. -/
def allTrueAssign (n : ℕ) : Fin n → Bool :=
  fun _ ↦ true

/-- Definitional unfolding of `allTrueAssign`. -/
lemma allTrueAssign_def (n : ℕ) : allTrueAssign n = fun _ ↦ true :=
  rfl

/-- Evaluating `allTrueAssign n` at any coordinate returns `true`. -/
@[simp, grind =]
lemma allTrueAssign_apply {n : ℕ} (i : Fin n) : allTrueAssign n i = true :=
  rfl

/-- The all-false Boolean assignment $\mathbf{0} \in \{0, 1\}^n$ mapping every coordinate to
`false`. -/
def allFalseAssign (n : ℕ) : Fin n → Bool :=
  fun _ ↦ false

/-- Definitional unfolding of `allFalseAssign`. -/
lemma allFalseAssign_def (n : ℕ) : allFalseAssign n = fun _ ↦ false :=
  rfl

/-- Evaluating `allFalseAssign n` at any coordinate returns `false`. -/
@[simp, grind =]
lemma allFalseAssign_apply {n : ℕ} (i : Fin n) : allFalseAssign n i = false :=
  rfl

/-- Bitwise complement $\bar{\sigma}$ of an assignment $\sigma : \mathrm{Fin}\,n \to \mathrm{Bool}$,
negating every coordinate. -/
def complAssign {n : ℕ} (σ : Fin n → Bool) : Fin n → Bool :=
  fun i ↦ !σ i

/-- Definitional unfolding of `complAssign`. -/
lemma complAssign_def {n : ℕ} (σ : Fin n → Bool) : complAssign σ = fun i ↦ !σ i :=
  rfl

/-- Evaluating `complAssign σ` at coordinate `i` negates `σ i`. -/
@[simp, grind =]
lemma complAssign_apply {n : ℕ} (σ : Fin n → Bool) (i : Fin n) : complAssign σ i = !σ i :=
  rfl

/-- Bitwise complementation of assignments is idempotent up to two applications. -/
@[simp, grind =]
lemma complAssign_complAssign {n : ℕ} (σ : Fin n → Bool) : complAssign (complAssign σ) = σ := by
  ext i
  simp

/-- The bitwise complement of `allTrueAssign n` is `allFalseAssign n`. -/
@[simp, grind =]
lemma complAssign_allTrueAssign (n : ℕ) : complAssign (allTrueAssign n) = allFalseAssign n := by
  ext i
  simp

/-- The bitwise complement of `allFalseAssign n` is `allTrueAssign n`. -/
@[simp, grind =]
lemma complAssign_allFalseAssign (n : ℕ) : complAssign (allFalseAssign n) = allTrueAssign n := by
  ext i
  simp

/-- `complAssign` is an involution on `Fin n → Bool`. -/
lemma complAssign_involutive (n : ℕ) : Function.Involutive (complAssign (n := n)) :=
  complAssign_complAssign

/-- `complAssign` is a bijection on `Fin n → Bool`. -/
lemma complAssign_bijective (n : ℕ) : Function.Bijective (complAssign (n := n)) :=
  (complAssign_involutive n).bijective

/-- For any assignments `σ, τ : Fin n → Bool`, the Hamming distances from `σ` and from
`complAssign σ` to `τ` sum to `n`. -/
lemma hammingDist_add_hammingDist_complAssign {n : ℕ} (σ τ : Fin n → Bool) :
    hammingDist σ τ + hammingDist (complAssign σ) τ = n := by
  simpa [complAssign_def] using SimpleGraph.hammingDist_add_hammingDist_not σ τ

/-- Any assignment `σ : Fin n → Bool` is at Hamming distance `n` from its bitwise complement. -/
@[simp, grind =]
lemma hammingDist_complAssign_self {n : ℕ} (σ : Fin n → Bool) :
    hammingDist σ (complAssign σ) = n := by
  have h := hammingDist_add_hammingDist_complAssign σ (complAssign σ)
  simpa using h

/-- `allTrueAssign n` and `allFalseAssign n` are at Hamming distance `n`. -/
@[simp, grind =]
lemma hammingDist_allTrueAssign_allFalseAssign (n : ℕ) :
    hammingDist (allTrueAssign n) (allFalseAssign n) = n := by
  rw [← complAssign_allTrueAssign, hammingDist_complAssign_self]

/-- In `{0, 1}` coordinates (`Bool.toNat`), the positive literal `⟨i, true⟩` evaluates to
`(σ i).toNat`. -/
lemma toNat_literal_eval_mk_true {n : ℕ} (i : Fin n) (σ : Fin n → Bool) :
    ((BooleanFunction.Literal.mk i true).eval σ).toNat = (σ i).toNat := by
  simp

/-- In `{0, 1}` coordinates (`Bool.toNat`), the negative literal `⟨i, false⟩` evaluates to
`1 - (σ i).toNat`. -/
lemma toNat_literal_eval_mk_false {n : ℕ} (i : Fin n) (σ : Fin n → Bool) :
    ((BooleanFunction.Literal.mk i false).eval σ).toNat = 1 - (σ i).toNat := by
  rw [BooleanFunction.Literal.eval_mk_false]
  cases σ i <;> rfl

/-- Evaluating any literal `l` on `complAssign σ` negates `l.eval σ`. -/
@[simp, grind =]
lemma literal_eval_complAssign {n : ℕ} (l : BooleanFunction.Literal n) (σ : Fin n → Bool) :
    l.eval (complAssign σ) = !l.eval σ := by
  rcases l with ⟨i, _ | _⟩ <;> simp

end Assignments

/-! ### 2. OR and XOR clauses, negativity, and incremental false-literal counts -/

section Clauses

/-- A Boolean clause over $n$ variables: either a disjunctive OR clause
$C^\vee_{\ell_1, \dots, \ell_k}$ or a parity XOR clause $C^\oplus_{\ell_1, \dots, \ell_k}$ over an
ordered list of literals. -/
inductive Clause (n : ℕ) : Type where
  /-- Disjunctive OR clause $\ell_1 \vee \dots \vee \ell_k$. -/
  | orClause (lits : List (BooleanFunction.Literal n))
  /-- Parity XOR clause $\ell_1 \oplus \dots \oplus \ell_k$. -/
  | xorClause (lits : List (BooleanFunction.Literal n))

/-- Decidable equality on `Clause n`. -/
instance instDecidableEqClause {n : ℕ} : DecidableEq (Clause n)
  | .orClause l₁, .orClause l₂ =>
    if h : l₁ = l₂ then isTrue (h ▸ rfl) else isFalse fun heq ↦ h (by injection heq)
  | .xorClause l₁, .xorClause l₂ =>
    if h : l₁ = l₂ then isTrue (h ▸ rfl) else isFalse fun heq ↦ h (by injection heq)
  | .orClause _, .xorClause _ => isFalse nofun
  | .xorClause _, .orClause _ => isFalse nofun

namespace Clause

/-- Underlying list of literals of a clause. -/
def lits {n : ℕ} : Clause n → List (BooleanFunction.Literal n)
  | .orClause ls => ls
  | .xorClause ls => ls

/-- Definitional unfolding of `Clause.lits`. -/
lemma lits_def {n : ℕ} (c : Clause n) :
    c.lits = match c with | .orClause ls => ls | .xorClause ls => ls :=
  rfl

/-- Literal list of `Clause.orClause`. -/
@[simp, grind =]
lemma lits_orClause {n : ℕ} (ls : List (BooleanFunction.Literal n)) :
    (Clause.orClause ls).lits = ls :=
  rfl

/-- Literal list of `Clause.xorClause`. -/
@[simp, grind =]
lemma lits_xorClause {n : ℕ} (ls : List (BooleanFunction.Literal n)) :
    (Clause.xorClause ls).lits = ls :=
  rfl

/-- Finite set of variable indices occurring in `c`. -/
def vars {n : ℕ} (c : Clause n) : Finset (Fin n) :=
  (c.lits.map BooleanFunction.Literal.var).toFinset

/-- Definitional unfolding of `Clause.vars`. -/
lemma vars_def {n : ℕ} (c : Clause n) :
    c.vars = (c.lits.map BooleanFunction.Literal.var).toFinset :=
  rfl

/-- Membership of a variable index in `c.vars`. -/
@[simp, grind =]
lemma mem_vars_iff {n : ℕ} {c : Clause n} {x : Fin n} :
    x ∈ c.vars ↔ ∃ l ∈ c.lits, l.var = x := by
  simp [vars]

/-- Predicate asserting that no variable index appears more than once in `c.lits`. -/
def HasDistinctVars {n : ℕ} (c : Clause n) : Prop :=
  (c.lits.map BooleanFunction.Literal.var).Nodup

/-- Definitional unfolding of `Clause.HasDistinctVars`. -/
lemma hasDistinctVars_def {n : ℕ} (c : Clause n) :
    c.HasDistinctVars = (c.lits.map BooleanFunction.Literal.var).Nodup :=
  rfl

/-- Equivalence characterization of `Clause.HasDistinctVars`. -/
@[simp, grind =]
lemma hasDistinctVars_iff {n : ℕ} (c : Clause n) :
    c.HasDistinctVars ↔ (c.lits.map BooleanFunction.Literal.var).Nodup :=
  Iff.rfl

/-- Predicate asserting that `c` is a unit clause (contains exactly one literal). -/
def IsUnit {n : ℕ} (c : Clause n) : Prop :=
  c.lits.length = 1

/-- Definitional unfolding of `Clause.IsUnit`. -/
lemma isUnit_def {n : ℕ} (c : Clause n) : c.IsUnit = (c.lits.length = 1) :=
  rfl

/-- Equivalence characterization of `Clause.IsUnit`. -/
@[simp, grind =]
lemma isUnit_iff {n : ℕ} (c : Clause n) : c.IsUnit ↔ c.lits.length = 1 :=
  Iff.rfl

/-- A clause is a unit clause if and only if it is a singleton OR clause or a singleton XOR
clause. -/
lemma isUnit_iff_exists_singleton {n : ℕ} (c : Clause n) :
    c.IsUnit ↔ ∃ l : BooleanFunction.Literal n, c = .orClause [l] ∨ c = .xorClause [l] := by
  rcases c with ls | ls <;> simp [IsUnit, List.length_eq_one_iff]

/-- Every unit clause automatically has distinct variables. -/
lemma hasDistinctVars_of_isUnit {n : ℕ} {c : Clause n} (hu : c.IsUnit) :
    c.HasDistinctVars := by
  rcases (isUnit_iff_exists_singleton c).mp hu with ⟨l, rfl | rfl⟩ <;> simp

/-- Evaluates a clause `c` under a Boolean assignment `σ : Fin n → Bool`. -/
def eval {n : ℕ} (c : Clause n) (σ : Fin n → Bool) : Bool :=
  match c with
  | .orClause ls => ls.any (fun l ↦ l.eval σ)
  | .xorClause ls => ls.foldr (fun l acc ↦ bne (l.eval σ) acc) false

/-- Definitional unfolding of `Clause.eval`. -/
lemma eval_def {n : ℕ} (c : Clause n) (σ : Fin n → Bool) :
    c.eval σ =
      match c with
      | .orClause ls => ls.any (fun l ↦ l.eval σ)
      | .xorClause ls => ls.foldr (fun l acc ↦ bne (l.eval σ) acc) false :=
  rfl

/-- Evaluating an OR clause returns `true` iff at least one literal evaluates to `true`. -/
@[simp, grind =]
lemma eval_orClause {n : ℕ} (ls : List (BooleanFunction.Literal n)) (σ : Fin n → Bool) :
    (Clause.orClause ls).eval σ = ls.any (fun l ↦ l.eval σ) :=
  rfl

/-- Evaluating an XOR clause folds Boolean `bne` over the literal evaluations. -/
@[simp, grind =]
lemma eval_xorClause {n : ℕ} (ls : List (BooleanFunction.Literal n)) (σ : Fin n → Bool) :
    (Clause.xorClause ls).eval σ = ls.foldr (fun l acc ↦ bne (l.eval σ) acc) false :=
  rfl

/-- A singleton OR clause `[l]` evaluates identically to `l`. -/
lemma eval_orClause_singleton {n : ℕ} (l : BooleanFunction.Literal n) (σ : Fin n → Bool) :
    (Clause.orClause [l]).eval σ = l.eval σ := by
  simp

/-- A singleton XOR clause `[l]` evaluates identically to `l`. -/
lemma eval_xorClause_singleton {n : ℕ} (l : BooleanFunction.Literal n) (σ : Fin n → Bool) :
    (Clause.xorClause [l]).eval σ = l.eval σ := by
  simp

/-- Boolean negativity test on a clause (`!c.eval σ`). -/
def isNegative {n : ℕ} (c : Clause n) (σ : Fin n → Bool) : Bool :=
  !c.eval σ

/-- Definitional unfolding of `Clause.isNegative`. -/
lemma isNegative_def {n : ℕ} (c : Clause n) (σ : Fin n → Bool) :
    c.isNegative σ = !c.eval σ :=
  rfl

/-- Propositional negativity predicate: `c` is negative under `σ` when `c.eval σ = false`. -/
def IsNegative {n : ℕ} (c : Clause n) (σ : Fin n → Bool) : Prop :=
  c.eval σ = false

/-- Definitional unfolding of `Clause.IsNegative`. -/
lemma isNegative_prop_def {n : ℕ} (c : Clause n) (σ : Fin n → Bool) :
    c.IsNegative σ = (c.eval σ = false) :=
  rfl

/-- `c.isNegative σ = true` holds if and only if `c.IsNegative σ`. -/
@[simp, grind =]
lemma isNegative_eq_true_iff {n : ℕ} (c : Clause n) (σ : Fin n → Bool) :
    c.isNegative σ = true ↔ c.IsNegative σ := by
  simp [isNegative, IsNegative]

/-- `c.isNegative σ = false` holds if and only if `c.eval σ = true`. -/
@[simp, grind =]
lemma isNegative_eq_false_iff {n : ℕ} (c : Clause n) (σ : Fin n → Bool) :
    c.isNegative σ = false ↔ c.eval σ = true := by
  simp [isNegative]

/-- `c` is not negative under `σ` if and only if `c.eval σ = true`. -/
@[simp, grind =]
lemma not_isNegative_iff {n : ℕ} (c : Clause n) (σ : Fin n → Bool) :
    ¬c.IsNegative σ ↔ c.eval σ = true := by
  simp [IsNegative]

/-- Number of literals in `c.lits` that evaluate to `false` under `σ`. -/
def falseLitCount {n : ℕ} (c : Clause n) (σ : Fin n → Bool) : ℕ :=
  c.lits.countP (fun l ↦ !l.eval σ)

/-- Definitional unfolding of `Clause.falseLitCount`. -/
lemma falseLitCount_def {n : ℕ} (c : Clause n) (σ : Fin n → Bool) :
    c.falseLitCount σ = c.lits.countP (fun l ↦ !l.eval σ) :=
  rfl

/-- Number of literals in `c.lits` that evaluate to `true` under `σ`. -/
def trueLitCount {n : ℕ} (c : Clause n) (σ : Fin n → Bool) : ℕ :=
  c.lits.countP (fun l ↦ l.eval σ)

/-- Definitional unfolding of `Clause.trueLitCount`. -/
lemma trueLitCount_def {n : ℕ} (c : Clause n) (σ : Fin n → Bool) :
    c.trueLitCount σ = c.lits.countP (fun l ↦ l.eval σ) :=
  rfl

/-- Partition of `c.lits.length` into true and false literal counts under `σ`. -/
lemma trueLitCount_add_falseLitCount {n : ℕ} (c : Clause n) (σ : Fin n → Bool) :
    c.trueLitCount σ + c.falseLitCount σ = c.lits.length := by
  rw [trueLitCount, falseLitCount]
  induction c.lits with
  | nil => rfl
  | cons l ls ih =>
    rw [List.countP_cons, List.countP_cons, List.length_cons]
    cases l.eval σ <;> simp only [Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte] <;> omega

/-- `c.falseLitCount σ` never exceeds `c.lits.length`. -/
lemma falseLitCount_le_length {n : ℕ} (c : Clause n) (σ : Fin n → Bool) :
    c.falseLitCount σ ≤ c.lits.length :=
  List.countP_le_length

/-- `c.trueLitCount σ` never exceeds `c.lits.length`. -/
lemma trueLitCount_le_length {n : ℕ} (c : Clause n) (σ : Fin n → Bool) :
    c.trueLitCount σ ≤ c.lits.length :=
  List.countP_le_length

/-- Updating a variable not occurring in `c` leaves `c.eval` unchanged. -/
lemma eval_update_of_notMem_vars {n : ℕ} {c : Clause n} {x : Fin n} (hx : x ∉ c.vars)
    (σ : Fin n → Bool) (b : Bool) :
    c.eval (Function.update σ x b) = c.eval σ := by
  have hlit : ∀ l ∈ c.lits, l.eval (Function.update σ x b) = l.eval σ := by
    intro l hl
    have hne : l.var ≠ x := fun hvar ↦ hx (mem_vars_iff.mpr ⟨l, hl, hvar⟩)
    simp [BooleanFunction.Literal.eval_def, Function.update_of_ne hne]
  rcases c with ls | ls
  · simp only [eval_orClause]
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true]
    exact exists_congr fun l ↦ and_congr_right fun hl ↦ by rw [hlit l hl]
  · simp only [eval_xorClause]
    suffices ∀ ms : List (BooleanFunction.Literal n),
        (∀ l ∈ ms, l.eval (Function.update σ x b) = l.eval σ) →
        ms.foldr (fun l acc ↦ bne (l.eval (Function.update σ x b)) acc) false =
          ms.foldr (fun l acc ↦ bne (l.eval σ) acc) false from
      this ls hlit
    intro ms hms
    induction ms with
    | nil => rfl
    | cons m ms ih =>
      simp only [List.foldr_cons, hms m List.mem_cons_self,
        ih (fun l hl ↦ hms l (List.mem_cons_of_mem m hl))]

/-- Updating a variable not occurring in `c` leaves `c.falseLitCount` unchanged. -/
lemma falseLitCount_update_of_notMem_vars {n : ℕ} {c : Clause n} {x : Fin n} (hx : x ∉ c.vars)
    (σ : Fin n → Bool) (b : Bool) :
    c.falseLitCount (Function.update σ x b) = c.falseLitCount σ := by
  rw [falseLitCount, falseLitCount]
  refine List.countP_congr fun l hl ↦ ?_
  have hne : l.var ≠ x := fun hvar ↦ hx (mem_vars_iff.mpr ⟨l, hl, hvar⟩)
  simp [BooleanFunction.Literal.eval_def, Function.update_of_ne hne]

/-- Updating a variable not occurring in `c` leaves `c.trueLitCount` unchanged. -/
lemma trueLitCount_update_of_notMem_vars {n : ℕ} {c : Clause n} {x : Fin n} (hx : x ∉ c.vars)
    (σ : Fin n → Bool) (b : Bool) :
    c.trueLitCount (Function.update σ x b) = c.trueLitCount σ := by
  rw [trueLitCount, trueLitCount]
  refine List.countP_congr fun l hl ↦ ?_
  have hne : l.var ≠ x := fun hvar ↦ hx (mem_vars_iff.mpr ⟨l, hl, hvar⟩)
  simp [BooleanFunction.Literal.eval_def, Function.update_of_ne hne]

end Clause

/-- Decidability of `Clause.HasDistinctVars`. -/
instance instDecidableHasDistinctVarsClause {n : ℕ} (c : Clause n) :
    Decidable c.HasDistinctVars :=
  inferInstanceAs (Decidable (c.lits.map BooleanFunction.Literal.var).Nodup)

/-- Decidability of `Clause.IsUnit`. -/
instance instDecidableIsUnitClause {n : ℕ} (c : Clause n) : Decidable c.IsUnit :=
  inferInstanceAs (Decidable (c.lits.length = 1))

/-- Decidability of `Clause.IsNegative`. -/
instance instDecidableIsNegativeClause {n : ℕ} (c : Clause n) (σ : Fin n → Bool) :
    Decidable (c.IsNegative σ) :=
  inferInstanceAs (Decidable (c.eval σ = false))

/-- An OR clause is negative under `σ` if and only if every literal in `lits` evaluates to
`false` under `σ`. -/
theorem orClause_isNegative_iff {n : ℕ} (lits : List (BooleanFunction.Literal n))
    (σ : Fin n → Bool) :
    (Clause.orClause lits).IsNegative σ ↔ ∀ l ∈ lits, l.eval σ = false := by
  simp [Clause.IsNegative]

/-- Indexed negativity criterion for an OR clause: `Clause.orClause lits` is negative under `σ`
if and only if `(lits[j]).eval σ = false` for every index `j : Fin lits.length`. -/
theorem orClause_isNegative_iff_getElem {n : ℕ} (lits : List (BooleanFunction.Literal n))
    (σ : Fin n → Bool) :
    (Clause.orClause lits).IsNegative σ ↔ ∀ j : Fin lits.length, (lits[j]).eval σ = false := by
  rw [orClause_isNegative_iff]
  exact ⟨fun h j ↦ h lits[j] (List.getElem_mem j.isLt),
    fun h l hl ↦ by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl
      exact h ⟨j, hj⟩⟩

/-- Counter criterion for OR negativity: `Clause.orClause lits` is negative under `σ` if and only
if its false-literal count equals `lits.length`. -/
theorem orClause_isNegative_iff_falseLitCount {n : ℕ} (lits : List (BooleanFunction.Literal n))
    (σ : Fin n → Bool) :
    (Clause.orClause lits).IsNegative σ ↔
      (Clause.orClause lits).falseLitCount σ = lits.length := by
  rw [orClause_isNegative_iff, Clause.falseLitCount, Clause.lits_orClause, List.countP_eq_length]
  simp

/-- Counter criterion for OR negativity via `Clause.trueLitCount`: `Clause.orClause lits` is
negative under `σ` if and only if its true-literal count is `0`. -/
theorem orClause_isNegative_iff_trueLitCount {n : ℕ} (lits : List (BooleanFunction.Literal n))
    (σ : Fin n → Bool) :
    (Clause.orClause lits).IsNegative σ ↔ (Clause.orClause lits).trueLitCount σ = 0 := by
  have hsum := (Clause.orClause lits).trueLitCount_add_falseLitCount σ
  rw [Clause.lits_orClause] at hsum
  rw [orClause_isNegative_iff_falseLitCount]
  omega

private lemma foldr_bne_eq_false_iff_mod_two {n : ℕ} (lits : List (BooleanFunction.Literal n))
    (σ : Fin n → Bool) :
    lits.foldr (fun l acc ↦ bne (l.eval σ) acc) false = false ↔
      lits.countP (fun l ↦ l.eval σ) % 2 = 0 := by
  induction lits with
  | nil => simp
  | cons l ls ih =>
    have hnot :
        ls.foldr (fun l acc ↦ bne (l.eval σ) acc) false = true ↔
          ls.countP (fun l ↦ l.eval σ) % 2 = 1 := by
      cases hb : ls.foldr (fun l acc ↦ bne (l.eval σ) acc) false
      · simp only [Bool.false_eq_true, false_iff]
        have h0 := ih.mp hb
        omega
      · simp only [true_iff]
        have h0 := mt ih.mpr (by simp [hb])
        omega
    rw [List.foldr_cons, List.countP_cons]
    cases hl : l.eval σ
    · simp only [Bool.false_bne, Bool.false_eq_true, ↓reduceIte, add_zero]
      exact ih
    · simp only [Bool.true_bne, ↓reduceIte, Bool.not_eq_false']
      rw [hnot]
      omega

private lemma zmod_two_sum_map_eval_eq_cast_countP {n : ℕ}
    (lits : List (BooleanFunction.Literal n)) (σ : Fin n → Bool) :
    (lits.map (fun l ↦ if l.eval σ = true then (1 : ZMod 2) else 0)).sum =
      (lits.countP (fun l ↦ l.eval σ) : ZMod 2) := by
  induction lits with
  | nil => simp
  | cons l ls ih =>
    rw [List.map_cons, List.sum_cons, List.countP_cons, ih]
    cases l.eval σ
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_add, add_zero]
    · simp only [↓reduceIte, Nat.cast_add, Nat.cast_one, add_comm]

private lemma fin_sum_getElem_eq_list_sum_map {α M : Type*} [AddCommMonoid M] (L : List α)
    (f : α → M) :
    (∑ j : Fin L.length, f L[j]) = (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a as ih =>
    rw [List.map_cons, List.sum_cons, ← ih]
    exact Fin.sum_univ_succ fun j ↦ f (a :: as)[j]

/-- An XOR clause is negative under `σ` if and only if it has an even number of true literals
under `σ`. -/
theorem xorClause_isNegative_iff_even_trueLitCount {n : ℕ}
    (lits : List (BooleanFunction.Literal n)) (σ : Fin n → Bool) :
    (Clause.xorClause lits).IsNegative σ ↔ Even ((Clause.xorClause lits).trueLitCount σ) := by
  rw [Clause.IsNegative, Clause.eval_xorClause, foldr_bne_eq_false_iff_mod_two,
    Clause.trueLitCount, Clause.lits_xorClause, Nat.even_iff]

/-- An XOR clause evaluates to `true` under `σ` if and only if it has an odd number of true
literals under `σ`. -/
theorem xorClause_eval_eq_true_iff_odd_trueLitCount {n : ℕ}
    (lits : List (BooleanFunction.Literal n)) (σ : Fin n → Bool) :
    (Clause.xorClause lits).eval σ = true ↔ Odd ((Clause.xorClause lits).trueLitCount σ) := by
  rw [← Clause.not_isNegative_iff, xorClause_isNegative_iff_even_trueLitCount,
    Nat.not_even_iff_odd]

/-- Counter criterion for XOR negativity: `Clause.xorClause lits` is negative under `σ` if and
only if its false-literal count has the same parity as `lits.length`. -/
theorem xorClause_isNegative_iff_falseLitCount_mod_two {n : ℕ}
    (lits : List (BooleanFunction.Literal n)) (σ : Fin n → Bool) :
    (Clause.xorClause lits).IsNegative σ ↔
      (Clause.xorClause lits).falseLitCount σ % 2 = lits.length % 2 := by
  have hsum := (Clause.xorClause lits).trueLitCount_add_falseLitCount σ
  rw [Clause.lits_xorClause] at hsum
  rw [xorClause_isNegative_iff_even_trueLitCount, Nat.even_iff]
  omega

/-- Algebraic parity criterion over `ZMod 2`: `Clause.xorClause lits` is negative under `σ` if
and only if the sum in `ZMod 2` of its `{0, 1}` literal values vanishes. -/
theorem xorClause_isNegative_iff_zmod_sum {n : ℕ} (lits : List (BooleanFunction.Literal n))
    (σ : Fin n → Bool) :
    (Clause.xorClause lits).IsNegative σ ↔
      (lits.map (fun l ↦ if l.eval σ = true then (1 : ZMod 2) else 0)).sum = 0 := by
  rw [xorClause_isNegative_iff_even_trueLitCount, zmod_two_sum_map_eval_eq_cast_countP,
    Clause.trueLitCount, Clause.lits_xorClause, ZMod.natCast_eq_zero_iff_even]

/-- Indexed `ZMod 2` parity criterion: `Clause.xorClause lits` is negative under `σ` if and only
if $\sum_{j=0}^{k-1} |\ell_j|_\sigma = 0$ in `ZMod 2`. -/
theorem xorClause_isNegative_iff_fin_zmod_sum {n : ℕ} (lits : List (BooleanFunction.Literal n))
    (σ : Fin n → Bool) :
    (Clause.xorClause lits).IsNegative σ ↔
      (∑ j : Fin lits.length, if (lits[j]).eval σ = true then (1 : ZMod 2) else 0) = 0 := by
  rw [fin_sum_getElem_eq_list_sum_map lits
    (fun l ↦ if l.eval σ = true then (1 : ZMod 2) else 0), xorClause_isNegative_iff_zmod_sum]

end Clauses

/-! ### 3. Formulas, negative-clause count, and zero-negativity satisfaction -/

section Formulas

/-- A mixed OR/XOR Boolean formula on $n$ variables, represented as a conjunction of a list of
clauses. -/
@[ext]
structure Formula (n : ℕ) : Type where
  /-- Ordered list of conjunctive clauses forming the formula. -/
  clauses : List (Clause n)

/-- Decidable equality on `Formula n`. -/
instance instDecidableEqFormula {n : ℕ} : DecidableEq (Formula n)
  | ⟨c₁⟩, ⟨c₂⟩ =>
    if h : c₁ = c₂ then isTrue (h ▸ rfl) else isFalse fun heq ↦ h (congrArg Formula.clauses heq)

namespace Formula

/-- Boolean evaluation of a formula `F` under `σ`: `true` iff every clause evaluates to `true`. -/
def eval {n : ℕ} (F : Formula n) (σ : Fin n → Bool) : Bool :=
  F.clauses.all (fun c ↦ c.eval σ)

/-- Definitional unfolding of `Formula.eval`. -/
lemma eval_def {n : ℕ} (F : Formula n) (σ : Fin n → Bool) :
    F.eval σ = F.clauses.all (fun c ↦ c.eval σ) :=
  rfl

/-- An assignment `σ` satisfies `F` when every clause in `F.clauses` evaluates to `true`. -/
def Satisfies {n : ℕ} (F : Formula n) (σ : Fin n → Bool) : Prop :=
  ∀ c ∈ F.clauses, c.eval σ = true

/-- Definitional unfolding of `Formula.Satisfies`. -/
lemma satisfies_def {n : ℕ} (F : Formula n) (σ : Fin n → Bool) :
    F.Satisfies σ = ∀ c ∈ F.clauses, c.eval σ = true :=
  rfl

/-- Equivalence characterization of `Formula.Satisfies`. -/
@[simp, grind =]
lemma satisfies_iff {n : ℕ} (F : Formula n) (σ : Fin n → Bool) :
    F.Satisfies σ ↔ ∀ c ∈ F.clauses, c.eval σ = true :=
  Iff.rfl

/-- `F.eval σ = true` holds if and only if `F.Satisfies σ`. -/
@[simp, grind =]
lemma eval_eq_true_iff_satisfies {n : ℕ} (F : Formula n) (σ : Fin n → Bool) :
    F.eval σ = true ↔ F.Satisfies σ := by
  simp [eval, Satisfies]

/-- A formula `F` is satisfiable if there exists an assignment `σ : Fin n → Bool` satisfying `F`. -/
def IsSatisfiable {n : ℕ} (F : Formula n) : Prop :=
  ∃ σ : Fin n → Bool, F.Satisfies σ

/-- Definitional unfolding of `Formula.IsSatisfiable`. -/
lemma isSatisfiable_def {n : ℕ} (F : Formula n) :
    F.IsSatisfiable = ∃ σ : Fin n → Bool, F.Satisfies σ :=
  rfl

/-- Equivalence characterization of `Formula.IsSatisfiable`. -/
@[simp, grind =]
lemma isSatisfiable_iff {n : ℕ} (F : Formula n) :
    F.IsSatisfiable ↔ ∃ σ : Fin n → Bool, F.Satisfies σ :=
  Iff.rfl

/-- Number $\mathrm{neg}(F, \sigma)$ of clauses of `F` that are negative under `σ`. -/
def negCount {n : ℕ} (F : Formula n) (σ : Fin n → Bool) : ℕ :=
  F.clauses.countP (fun c ↦ c.isNegative σ)

/-- Definitional unfolding of `Formula.negCount`. -/
lemma negCount_def {n : ℕ} (F : Formula n) (σ : Fin n → Bool) :
    F.negCount σ = F.clauses.countP (fun c ↦ c.isNegative σ) :=
  rfl

/-- `F.negCount σ` never exceeds the total number of clauses `F.clauses.length`. -/
lemma negCount_le_length {n : ℕ} (F : Formula n) (σ : Fin n → Bool) :
    F.negCount σ ≤ F.clauses.length :=
  List.countP_le_length

private lemma list_sum_ite_eq_countP {α : Type*} (L : List α) (p : α → Bool) :
    (L.map (fun a ↦ if p a = true then 1 else 0)).sum = L.countP p := by
  induction L with
  | nil => simp
  | cons a as ih =>
    cases ha : p a <;> simp [ha, ih, add_comm]

/-- Equivalence between `F.negCount σ` and the cardinality of the finset of negative-clause
indices in `Fin F.clauses.length`. -/
lemma card_filter_isNegative_eq_negCount {n : ℕ} (F : Formula n) (σ : Fin n → Bool) :
    (Finset.univ.filter (fun idx : Fin F.clauses.length ↦ (F.clauses[idx]).IsNegative σ)).card =
      F.negCount σ := by
  rw [Finset.card_filter]
  have hcongr :
      (∑ idx : Fin F.clauses.length, if (F.clauses[idx]).IsNegative σ then 1 else 0) =
        ∑ idx : Fin F.clauses.length,
          if (F.clauses[idx]).isNegative σ = true then 1 else 0 := by
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    simp
  rw [hcongr, fin_sum_getElem_eq_list_sum_map F.clauses
    (fun c ↦ if c.isNegative σ = true then 1 else 0), list_sum_ite_eq_countP, negCount]

end Formula

/-- Decidability of `Formula.Satisfies`. -/
instance instDecidableSatisfiesFormula {n : ℕ} (F : Formula n) (σ : Fin n → Bool) :
    Decidable (F.Satisfies σ) :=
  inferInstanceAs (Decidable (∀ c ∈ F.clauses, c.eval σ = true))

/-- Decidability of `Formula.IsSatisfiable` over the finite hypercube `Fin n → Bool`. -/
instance instDecidableIsSatisfiableFormula {n : ℕ} (F : Formula n) :
    Decidable F.IsSatisfiable :=
  inferInstanceAs (Decidable (∃ σ : Fin n → Bool, F.Satisfies σ))

/-- A formula `F` is satisfied by an assignment `σ` if and only if its negative-clause count
`F.negCount σ` is zero. -/
theorem satisfies_iff_negCount_eq_zero {n : ℕ} (F : Formula n) (σ : Fin n → Bool) :
    F.Satisfies σ ↔ F.negCount σ = 0 := by
  rw [Formula.satisfies_iff, Formula.negCount, List.countP_eq_zero]
  simp

/-- A formula `F` is satisfiable if and only if there exists an assignment `σ` with
`F.negCount σ = 0`. -/
theorem isSatisfiable_iff_exists_negCount_eq_zero {n : ℕ} (F : Formula n) :
    F.IsSatisfiable ↔ ∃ σ : Fin n → Bool, F.negCount σ = 0 := by
  simp only [Formula.isSatisfiable_iff, satisfies_iff_negCount_eq_zero]

end Formulas

/-! ### 4. Variable flipping, parity folding, and hypercube graph walks -/

section Flipping

/-- Flips variable `i` in assignment `σ`, sending `σ` to $\sigma \oplus e_i$. -/
def flipVar {n : ℕ} (σ : Fin n → Bool) (i : Fin n) : Fin n → Bool :=
  Function.update σ i (!σ i)

/-- Definitional unfolding of `flipVar`. -/
lemma flipVar_def {n : ℕ} (σ : Fin n → Bool) (i : Fin n) :
    flipVar σ i = Function.update σ i (!σ i) :=
  rfl

/-- Evaluating `flipVar σ i` at the flipped coordinate `i` negates `σ i`. -/
@[simp, grind =]
lemma flipVar_same {n : ℕ} (σ : Fin n → Bool) (i : Fin n) : flipVar σ i i = !σ i := by
  simp [flipVar]

/-- Evaluating `flipVar σ i` at any coordinate `j ≠ i` leaves `σ j` unchanged. -/
lemma flipVar_of_ne {n : ℕ} (σ : Fin n → Bool) {i j : Fin n} (h : j ≠ i) :
    flipVar σ i j = σ j := by
  rw [flipVar, Function.update_of_ne h]

/-- Explicit coordinatewise formula for `flipVar σ i j`. -/
lemma flipVar_apply {n : ℕ} (σ : Fin n → Bool) (i j : Fin n) :
    flipVar σ i j = if j = i then !σ i else σ j := by
  split_ifs with h
  · subst h; simp
  · exact flipVar_of_ne σ h

/-- Flipping the same variable twice restores the original assignment. -/
@[simp, grind =]
lemma flipVar_flipVar {n : ℕ} (σ : Fin n → Bool) (i : Fin n) :
    flipVar (flipVar σ i) i = σ := by
  ext j
  by_cases h : j = i
  · subst h; simp
  · simp [flipVar_of_ne _ h]

/-- Single-variable flips at any two coordinates commute. -/
lemma flipVar_comm {n : ℕ} (σ : Fin n → Bool) (i j : Fin n) :
    flipVar (flipVar σ i) j = flipVar (flipVar σ j) i := by
  ext k
  by_cases hki : k = i <;> by_cases hkj : k = j
  · subst hki; subst hkj; rfl
  · subst hki; rw [flipVar_of_ne _ hkj, flipVar_same, flipVar_same, flipVar_of_ne _ hkj]
  · subst hkj; rw [flipVar_same, flipVar_of_ne _ hki, flipVar_of_ne _ hki, flipVar_same]
  · rw [flipVar_of_ne _ hkj, flipVar_of_ne _ hki, flipVar_of_ne _ hki, flipVar_of_ne _ hkj]

/-- Bitwise complementation commutes with flipping any coordinate `i`. -/
@[simp, grind =]
lemma complAssign_flipVar {n : ℕ} (σ : Fin n → Bool) (i : Fin n) :
    complAssign (flipVar σ i) = flipVar (complAssign σ) i := by
  ext j
  by_cases h : j = i
  · subst h; simp
  · simp [flipVar_of_ne _ h]

/-- Flipping a literal's own variable negates its Boolean evaluation. -/
@[simp, grind =]
lemma literal_eval_flipVar_self {n : ℕ} (l : BooleanFunction.Literal n) (σ : Fin n → Bool) :
    l.eval (flipVar σ l.var) = !l.eval σ := by
  rcases l with ⟨i, _ | _⟩ <;> simp

/-- Flipping any variable distinct from `l.var` leaves `l.eval` unchanged. -/
lemma literal_eval_flipVar_of_var_ne {n : ℕ} (l : BooleanFunction.Literal n) (σ : Fin n → Bool)
    {i : Fin n} (h : l.var ≠ i) :
    l.eval (flipVar σ i) = l.eval σ := by
  simp [BooleanFunction.Literal.eval_def, flipVar_of_ne σ h]

/-- Flipping a variable not occurring in `c.vars` preserves `c.eval`. -/
lemma Clause.eval_flipVar_of_notMem_vars {n : ℕ} {c : Clause n} {x : Fin n} (hx : x ∉ c.vars)
    (σ : Fin n → Bool) :
    c.eval (flipVar σ x) = c.eval σ :=
  c.eval_update_of_notMem_vars hx σ (!σ x)

/-- Flipping a variable not occurring in `c.vars` preserves `c.falseLitCount`. -/
lemma Clause.falseLitCount_flipVar_of_notMem_vars {n : ℕ} {c : Clause n} {x : Fin n}
    (hx : x ∉ c.vars) (σ : Fin n → Bool) :
    c.falseLitCount (flipVar σ x) = c.falseLitCount σ :=
  c.falseLitCount_update_of_notMem_vars hx σ (!σ x)

/-- Flipping a variable not occurring in `c.vars` preserves `c.trueLitCount`. -/
lemma Clause.trueLitCount_flipVar_of_notMem_vars {n : ℕ} {c : Clause n} {x : Fin n}
    (hx : x ∉ c.vars) (σ : Fin n → Bool) :
    c.trueLitCount (flipVar σ x) = c.trueLitCount σ :=
  c.trueLitCount_update_of_notMem_vars hx σ (!σ x)

private lemma countP_false_flipVar_of_nodup {n : ℕ} {lits : List (BooleanFunction.Literal n)}
    {l : BooleanFunction.Literal n} (hnodup : (lits.map BooleanFunction.Literal.var).Nodup)
    (hl : l ∈ lits) (σ : Fin n → Bool) :
    lits.countP (fun m ↦ !m.eval (flipVar σ l.var)) + (if l.eval σ = false then 1 else 0) =
      lits.countP (fun m ↦ !m.eval σ) + (if l.eval σ = true then 1 else 0) := by
  induction lits with
  | nil => cases hl
  | cons a as ih =>
    rw [List.map_cons, List.nodup_cons] at hnodup
    rcases hnodup with ⟨ha_notMem, has_nodup⟩
    rcases List.mem_cons.mp hl with rfl | hl_as
    · have hcongr :
          as.countP (fun m ↦ !m.eval (flipVar σ l.var)) = as.countP (fun m ↦ !m.eval σ) := by
        refine List.countP_congr fun m hm ↦ ?_
        have hne : m.var ≠ l.var := fun heq ↦
          ha_notMem (heq ▸ List.mem_map.mpr ⟨m, hm, rfl⟩)
        rw [literal_eval_flipVar_of_var_ne m σ hne]
      rw [List.countP_cons, List.countP_cons, literal_eval_flipVar_self, hcongr]
      cases hleval : l.eval σ <;> simp
    · have hne : a.var ≠ l.var := fun heq ↦
        ha_notMem (heq ▸ List.mem_map.mpr ⟨l, hl_as, rfl⟩)
      have hrec := ih has_nodup hl_as
      simp only [List.countP_cons, literal_eval_flipVar_of_var_ne a σ hne]
      omega

/-- In a clause with distinct variables, flipping the variable of a false literal `l ∈ c.lits`
decrements `c.falseLitCount` by `1`. -/
lemma Clause.falseLitCount_flipVar_of_eval_eq_false {n : ℕ} {c : Clause n}
    {l : BooleanFunction.Literal n} (hd : c.HasDistinctVars) (hl : l ∈ c.lits)
    {σ : Fin n → Bool} (hf : l.eval σ = false) :
    c.falseLitCount (flipVar σ l.var) + 1 = c.falseLitCount σ := by
  have h := countP_false_flipVar_of_nodup hd hl σ
  simp only [Clause.falseLitCount, hf, reduceCtorEq, ↓reduceIte, add_zero] at h ⊢
  exact h

/-- In a clause with distinct variables, flipping the variable of a true literal `l ∈ c.lits`
increments `c.falseLitCount` by `1`. -/
lemma Clause.falseLitCount_flipVar_of_eval_eq_true {n : ℕ} {c : Clause n}
    {l : BooleanFunction.Literal n} (hd : c.HasDistinctVars) (hl : l ∈ c.lits)
    {σ : Fin n → Bool} (ht : l.eval σ = true) :
    c.falseLitCount (flipVar σ l.var) = c.falseLitCount σ + 1 := by
  have h := countP_false_flipVar_of_nodup hd hl σ
  simp only [Clause.falseLitCount, ht, Bool.true_eq_false, ↓reduceIte, add_zero] at h ⊢
  exact h

/-- Every assignment `σ` is adjacent to `flipVar σ i` in `SimpleGraph.hypercubeGraph n`. -/
lemma hypercubeGraph_adj_flipVar {n : ℕ} (σ : Fin n → Bool) (i : Fin n) :
    (SimpleGraph.hypercubeGraph n).Adj σ (flipVar σ i) :=
  SimpleGraph.hypercubeGraph_adj_iff_exists_update_not.mpr ⟨i, rfl⟩

/-- Two assignments are adjacent in `SimpleGraph.hypercubeGraph n` if and only if the second is
obtained from the first by flipping a single variable. -/
lemma hypercubeGraph_adj_iff_exists_flipVar {n : ℕ} {σ τ : Fin n → Bool} :
    (SimpleGraph.hypercubeGraph n).Adj σ τ ↔ ∃ i : Fin n, τ = flipVar σ i :=
  SimpleGraph.hypercubeGraph_adj_iff_exists_update_not

/-- Flipping a single variable moves to an assignment at Hamming distance `1`. -/
@[simp, grind =]
lemma hammingDist_flipVar_self {n : ℕ} (σ : Fin n → Bool) (i : Fin n) :
    hammingDist σ (flipVar σ i) = 1 :=
  SimpleGraph.hypercubeGraph_adj_iff_hammingDist_eq_one.mp (hypercubeGraph_adj_flipVar σ i)

/-- Symmetric form of `hammingDist_flipVar_self`. -/
@[simp, grind =]
lemma hammingDist_self_flipVar {n : ℕ} (σ : Fin n → Bool) (i : Fin n) :
    hammingDist (flipVar σ i) σ = 1 := by
  rw [hammingDist_comm, hammingDist_flipVar_self]

/-- Flipping a coordinate `i` where `σ i ≠ τ i` strictly decreases the Hamming distance to `τ` by
`1`. -/
lemma hammingDist_flipVar_of_ne {n : ℕ} {σ τ : Fin n → Bool} {i : Fin n} (h : σ i ≠ τ i) :
    hammingDist (flipVar σ i) τ + 1 = hammingDist σ τ := by
  have hfilter :
      (Finset.univ.filter fun j : Fin n ↦ flipVar σ i j ≠ τ j) =
        (Finset.univ.filter fun j : Fin n ↦ σ j ≠ τ j).erase i := by
    ext j
    by_cases hji : j = i
    · subst hji
      cases hσ : σ j <;> cases hτ : τ j <;> simp_all
    · simp [flipVar_of_ne σ hji, hji]
  have hi : i ∈ Finset.univ.filter (fun j : Fin n ↦ σ j ≠ τ j) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩
  rw [hammingDist, hammingDist, hfilter]
  exact Finset.card_erase_add_one hi

/-- Flipping a coordinate `i` where `σ i = τ i` increases the Hamming distance to `τ` by `1`. -/
lemma hammingDist_flipVar_of_eq {n : ℕ} {σ τ : Fin n → Bool} {i : Fin n} (h : σ i = τ i) :
    hammingDist (flipVar σ i) τ = hammingDist σ τ + 1 := by
  have hne : flipVar σ i i ≠ τ i := by
    rw [flipVar_same, ← h]
    exact Bool.not_ne_self (σ i)
  have hstep := hammingDist_flipVar_of_ne hne
  rw [flipVar_flipVar] at hstep
  omega

/-- Applies a sequence of variable flips `flips : List (Fin n)` sequentially from left to right
starting at `σ`. -/
def applyFlips {n : ℕ} (σ : Fin n → Bool) (flips : List (Fin n)) : Fin n → Bool :=
  flips.foldl flipVar σ

/-- Definitional unfolding of `applyFlips`. -/
lemma applyFlips_def {n : ℕ} (σ : Fin n → Bool) (flips : List (Fin n)) :
    applyFlips σ flips = flips.foldl flipVar σ :=
  rfl

/-- Applying the empty flip list leaves `σ` unchanged. -/
@[simp, grind =]
lemma applyFlips_nil {n : ℕ} (σ : Fin n → Bool) : applyFlips σ [] = σ :=
  rfl

/-- Applying `i :: flips` flips `i` first and then applies `flips`. -/
@[simp, grind =]
lemma applyFlips_cons {n : ℕ} (σ : Fin n → Bool) (i : Fin n) (flips : List (Fin n)) :
    applyFlips σ (i :: flips) = applyFlips (flipVar σ i) flips :=
  rfl

/-- Applying a concatenated flip list `flips₁ ++ flips₂` composes the sequential updates. -/
@[simp, grind =]
lemma applyFlips_append {n : ℕ} (σ : Fin n → Bool) (flips₁ flips₂ : List (Fin n)) :
    applyFlips σ (flips₁ ++ flips₂) = applyFlips (applyFlips σ flips₁) flips₂ :=
  List.foldl_append

/-- Bitwise complementation commutes with applying any flip sequence `flips`. -/
@[simp, grind =]
lemma complAssign_applyFlips {n : ℕ} (σ : Fin n → Bool) (flips : List (Fin n)) :
    complAssign (applyFlips σ flips) = applyFlips (complAssign σ) flips := by
  induction flips generalizing σ with
  | nil => rfl
  | cons i fs ih =>
    rw [applyFlips_cons, applyFlips_cons, ← complAssign_flipVar, ih]

/-- Parity-folded assignment obtained from `σ` by toggling precisely those coordinates whose
multiplicity in `flips` is odd. -/
def parityFoldAssign {n : ℕ} (σ : Fin n → Bool) (flips : List (Fin n)) : Fin n → Bool :=
  fun i ↦ if Odd (flips.count i) then !σ i else σ i

/-- Definitional unfolding of `parityFoldAssign`. -/
lemma parityFoldAssign_def {n : ℕ} (σ : Fin n → Bool) (flips : List (Fin n)) :
    parityFoldAssign σ flips = fun i ↦ if Odd (flips.count i) then !σ i else σ i :=
  rfl

/-- Coordinatewise evaluation of `parityFoldAssign`. -/
@[simp, grind =]
lemma parityFoldAssign_apply {n : ℕ} (σ : Fin n → Bool) (flips : List (Fin n)) (i : Fin n) :
    parityFoldAssign σ flips i = if Odd (flips.count i) then !σ i else σ i :=
  rfl

/-- Sequential variable flipping coincides with simultaneous parity folding of flip
multiplicities. -/
theorem applyFlips_eq_parityFoldAssign {n : ℕ} (σ : Fin n → Bool) (flips : List (Fin n)) :
    applyFlips σ flips = parityFoldAssign σ flips := by
  induction flips generalizing σ with
  | nil =>
    ext j
    simp
  | cons i fs ih =>
    rw [applyFlips_cons, ih (flipVar σ i)]
    ext j
    simp only [parityFoldAssign_apply]
    by_cases hji : j = i
    · subst hji
      rw [List.count_cons_self, flipVar_same]
      by_cases hodd : Odd (fs.count j)
      · have hnot : ¬Odd (fs.count j + 1) := by
          rw [Nat.not_odd_iff_even]
          exact hodd.add_one
        simp [hodd, hnot]
      · have hodd' : Odd (fs.count j + 1) :=
          (Nat.not_odd_iff_even.mp hodd).add_one
        simp [hodd, hodd']
    · rw [List.count_cons_of_ne (Ne.symm hji), flipVar_of_ne σ hji]

/-- Coordinate `i` of `applyFlips σ flips` differs from `σ i` if and only if `i` appears an odd
number of times in `flips`. -/
theorem applyFlips_apply_ne_iff_odd_count {n : ℕ} (σ : Fin n → Bool) (flips : List (Fin n))
    (i : Fin n) :
    applyFlips σ flips i ≠ σ i ↔ Odd (flips.count i) := by
  rw [applyFlips_eq_parityFoldAssign, parityFoldAssign_apply]
  split_ifs with hodd
  · exact ⟨fun _ ↦ hodd, fun _ ↦ Bool.not_ne_self (σ i)⟩
  · exact ⟨fun h ↦ (h rfl).elim, fun h ↦ (hodd h).elim⟩

/-- Coordinate `i` of `applyFlips σ flips` agrees with `σ i` if and only if `i` appears an even
number of times in `flips`. -/
theorem applyFlips_apply_eq_iff_even_count {n : ℕ} (σ : Fin n → Bool) (flips : List (Fin n))
    (i : Fin n) :
    applyFlips σ flips i = σ i ↔ Even (flips.count i) := by
  rw [← not_iff_not, ← ne_eq, applyFlips_apply_ne_iff_odd_count, ← Nat.not_even_iff_odd]

/-- The Hamming distance between `σ` and `applyFlips σ flips` equals the number of variables
flipped an odd number of times in `flips`. -/
theorem hammingDist_applyFlips_eq_card_odd {n : ℕ} (σ : Fin n → Bool) (flips : List (Fin n)) :
    hammingDist σ (applyFlips σ flips) =
      (Finset.univ.filter (fun i : Fin n ↦ Odd (flips.count i))).card := by
  rw [hammingDist]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [ne_comm, applyFlips_apply_ne_iff_odd_count]

/-- When `flips` has no duplicate variables, `hammingDist σ (applyFlips σ flips)` equals
`flips.length`. -/
theorem hammingDist_applyFlips_eq_length_of_nodup {n : ℕ} (σ : Fin n → Bool)
    {flips : List (Fin n)} (hnodup : flips.Nodup) :
    hammingDist σ (applyFlips σ flips) = flips.length := by
  rw [hammingDist_applyFlips_eq_card_odd]
  have hfilter :
      Finset.univ.filter (fun i : Fin n ↦ Odd (flips.count i)) = flips.toFinset := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
    constructor
    · intro hodd
      rcases hodd with ⟨k, hk⟩
      exact List.count_pos_iff.mp (by omega)
    · intro hmem
      rw [List.count_eq_one_of_mem hnodup hmem]
      exact odd_one
  rw [hfilter, List.toFinset_card_of_nodup hnodup]

/-- The Hamming distance between `σ` and `applyFlips σ flips` is bounded above by the number of
distinct flipped variables `flips.toFinset.card`. -/
lemma hammingDist_applyFlips_le_card_toFinset {n : ℕ} (σ : Fin n → Bool) (flips : List (Fin n)) :
    hammingDist σ (applyFlips σ flips) ≤ flips.toFinset.card := by
  rw [hammingDist_applyFlips_eq_card_odd]
  refine Finset.card_le_card fun i hi ↦ ?_
  rw [Finset.mem_filter] at hi
  rcases hi.2 with ⟨k, hk⟩
  exact List.mem_toFinset.mpr (List.count_pos_iff.mp (by omega))

/-- The Hamming distance between `σ` and `applyFlips σ flips` never exceeds `flips.length`. -/
theorem hammingDist_applyFlips_le_length {n : ℕ} (σ : Fin n → Bool) (flips : List (Fin n)) :
    hammingDist σ (applyFlips σ flips) ≤ flips.length :=
  (hammingDist_applyFlips_le_card_toFinset σ flips).trans (List.toFinset_card_le flips)

/-- Canonical walk in `SimpleGraph.hypercubeGraph n` from `σ` to `applyFlips σ flips` induced by
a flip sequence `flips`. -/
def walkOfFlips {n : ℕ} (σ : Fin n → Bool) :
    (flips : List (Fin n)) → (SimpleGraph.hypercubeGraph n).Walk σ (applyFlips σ flips)
  | [] => .nil
  | i :: fs => .cons (hypercubeGraph_adj_flipVar σ i) (walkOfFlips (flipVar σ i) fs)

/-- The length of `walkOfFlips σ flips` equals `flips.length`. -/
@[simp, grind =]
lemma length_walkOfFlips {n : ℕ} (σ : Fin n → Bool) (flips : List (Fin n)) :
    (walkOfFlips σ flips).length = flips.length := by
  induction flips generalizing σ with
  | nil => rfl
  | cons i fs ih => simp [walkOfFlips, ih]

/-- The unique coordinate index flipped across an edge `hadj` of `SimpleGraph.hypercubeGraph n`. -/
def edgeFlipCoord {n : ℕ} {σ ρ : Fin n → Bool}
    (hadj : (SimpleGraph.hypercubeGraph n).Adj σ ρ) : Fin n :=
  have hcard : (Finset.univ.filter (fun i : Fin n ↦ σ i ≠ ρ i)).card = 1 :=
    SimpleGraph.hypercubeGraph_adj_iff_hammingDist_eq_one.mp hadj
  (Finset.univ.filter (fun i : Fin n ↦ σ i ≠ ρ i)).min' (Finset.card_pos.mp (by omega))

private lemma edgeFlipCoord_mem_filter {n : ℕ} {σ ρ : Fin n → Bool}
    (hadj : (SimpleGraph.hypercubeGraph n).Adj σ ρ) :
    edgeFlipCoord hadj ∈ Finset.univ.filter (fun i : Fin n ↦ σ i ≠ ρ i) := by
  dsimp only [edgeFlipCoord]
  exact Finset.min'_mem _ _

/-- Flipping `edgeFlipCoord hadj` in `σ` reaches the adjacent vertex `ρ`. -/
@[simp, grind =]
lemma flipVar_edgeFlipCoord {n : ℕ} {σ ρ : Fin n → Bool}
    (hadj : (SimpleGraph.hypercubeGraph n).Adj σ ρ) :
    flipVar σ (edgeFlipCoord hadj) = ρ := by
  obtain ⟨i, rfl⟩ := hypercubeGraph_adj_iff_exists_flipVar.mp hadj
  have hfilter : Finset.univ.filter (fun j : Fin n ↦ σ j ≠ flipVar σ i j) = {i} := by
    ext j
    by_cases hji : j = i
    · subst hji; simp
    · simp [flipVar_of_ne σ hji, hji]
  have hmem := edgeFlipCoord_mem_filter hadj
  rw [hfilter, Finset.mem_singleton] at hmem
  rw [hmem]

/-- `edgeFlipCoord` on the edge `hypercubeGraph_adj_flipVar σ i` recovers `i`. -/
@[simp, grind =]
lemma edgeFlipCoord_adj_flipVar {n : ℕ} (σ : Fin n → Bool) (i : Fin n) :
    edgeFlipCoord (hypercubeGraph_adj_flipVar σ i) = i := by
  have hfilter : Finset.univ.filter (fun j : Fin n ↦ σ j ≠ flipVar σ i j) = {i} := by
    ext j
    by_cases hji : j = i
    · subst hji; simp
    · simp [flipVar_of_ne σ hji, hji]
  have hmem := edgeFlipCoord_mem_filter (hypercubeGraph_adj_flipVar σ i)
  rwa [hfilter, Finset.mem_singleton] at hmem

/-- Extracts the ordered list of flipped coordinates along a walk `w` in
`SimpleGraph.hypercubeGraph n`. -/
def flipsOfWalk {n : ℕ} {σ τ : Fin n → Bool} :
    (SimpleGraph.hypercubeGraph n).Walk σ τ → List (Fin n)
  | .nil => []
  | .cons hadj w' => edgeFlipCoord hadj :: flipsOfWalk w'

/-- The extracted flip list `flipsOfWalk w` has the same length as the hypercube walk `w`. -/
@[simp, grind =]
lemma length_flipsOfWalk {n : ℕ} {σ τ : Fin n → Bool}
    (w : (SimpleGraph.hypercubeGraph n).Walk σ τ) :
    (flipsOfWalk w).length = w.length := by
  induction w with
  | nil => rfl
  | cons hadj w' ih => simp [flipsOfWalk, ih]

/-- Applying `flipsOfWalk w` starting at `σ` reaches the walk's terminal assignment `τ`. -/
@[simp, grind =]
lemma applyFlips_flipsOfWalk {n : ℕ} {σ τ : Fin n → Bool}
    (w : (SimpleGraph.hypercubeGraph n).Walk σ τ) :
    applyFlips σ (flipsOfWalk w) = τ := by
  induction w with
  | nil => rfl
  | cons hadj w' ih =>
    rw [flipsOfWalk, applyFlips_cons, flipVar_edgeFlipCoord hadj, ih]

/-- Along any walk `w` in `SimpleGraph.hypercubeGraph n` from `σ` to `τ`, the Hamming distance
`hammingDist σ τ` equals the number of variables flipped an odd number of times in
`flipsOfWalk w`. -/
theorem hammingDist_eq_card_odd_flipsOfWalk {n : ℕ} {σ τ : Fin n → Bool}
    (w : (SimpleGraph.hypercubeGraph n).Walk σ τ) :
    hammingDist σ τ =
      (Finset.univ.filter (fun i : Fin n ↦ Odd ((flipsOfWalk w).count i))).card := by
  conv_lhs => rw [← applyFlips_flipsOfWalk w]
  exact hammingDist_applyFlips_eq_card_odd σ (flipsOfWalk w)

/-- Round-trip identity: extracting flips from `walkOfFlips σ flips` recovers `flips`. -/
@[simp, grind =]
lemma flipsOfWalk_walkOfFlips {n : ℕ} (σ : Fin n → Bool) (flips : List (Fin n)) :
    flipsOfWalk (walkOfFlips σ flips) = flips := by
  induction flips generalizing σ with
  | nil => rfl
  | cons i fs ih => simp [walkOfFlips, flipsOfWalk, ih]

/-- Canonical sorted list of coordinates on which `σ` and `τ` differ. -/
def diffFlips {n : ℕ} (σ τ : Fin n → Bool) : List (Fin n) :=
  (Finset.univ.filter (fun i : Fin n ↦ σ i ≠ τ i)).sort (· ≤ ·)

/-- Definitional unfolding of `diffFlips`. -/
lemma diffFlips_def {n : ℕ} (σ τ : Fin n → Bool) :
    diffFlips σ τ = (Finset.univ.filter (fun i : Fin n ↦ σ i ≠ τ i)).sort (· ≤ ·) :=
  rfl

/-- `diffFlips σ τ` contains no duplicate coordinates. -/
lemma nodup_diffFlips {n : ℕ} (σ τ : Fin n → Bool) : (diffFlips σ τ).Nodup :=
  Finset.sort_nodup (r := (· ≤ ·)) _

/-- The length of `diffFlips σ τ` equals `hammingDist σ τ`. -/
@[simp, grind =]
lemma length_diffFlips {n : ℕ} (σ τ : Fin n → Bool) :
    (diffFlips σ τ).length = hammingDist σ τ :=
  Finset.length_sort (r := (· ≤ ·))

/-- Applying `diffFlips σ τ` to `σ` produces `τ`. -/
@[simp, grind =]
lemma applyFlips_diffFlips {n : ℕ} (σ τ : Fin n → Bool) :
    applyFlips σ (diffFlips σ τ) = τ := by
  rw [applyFlips_eq_parityFoldAssign]
  ext i
  simp only [parityFoldAssign_apply]
  have hmem_iff : i ∈ diffFlips σ τ ↔ σ i ≠ τ i := by
    simp [diffFlips]
  by_cases hne : σ i ≠ τ i
  · have hmem : i ∈ diffFlips σ τ := hmem_iff.mpr hne
    have hcount : (diffFlips σ τ).count i = 1 :=
      List.count_eq_one_of_mem (nodup_diffFlips σ τ) hmem
    simp only [hcount, odd_one, ↓reduceIte]
    cases hσ : σ i <;> cases hτ : τ i <;> simp_all
  · push Not at hne
    have hnotMem : i ∉ diffFlips σ τ := mt hmem_iff.mp (not_not.mpr hne)
    have hcount : (diffFlips σ τ).count i = 0 := List.count_eq_zero.mpr hnotMem
    simp [hcount, hne]

/-- Between any two assignments `σ, τ : Fin n → Bool`, there exists a duplicate-free flip list of
exact length `hammingDist σ τ` carrying `σ` to `τ`. -/
theorem exists_nodup_flips_eq_and_length_eq_hammingDist {n : ℕ} (σ τ : Fin n → Bool) :
    ∃ flips : List (Fin n),
      flips.Nodup ∧ flips.length = hammingDist σ τ ∧ applyFlips σ flips = τ :=
  ⟨diffFlips σ τ, nodup_diffFlips σ τ, length_diffFlips σ τ, applyFlips_diffFlips σ τ⟩

end Flipping

/-! ### 5. Worked example: a three-flip walk to SAT on $n = 3$ -/

section WorkedExample

/-- The seven-clause 3-SAT formula on three variables (`0, 1, 2 : Fin 3` for $x_1, x_2, x_3$)
consisting of every three-literal OR clause except $x_1 \vee x_2 \vee x_3$. -/
def workedExampleFormula : Formula 3 where
  clauses :=
    [ .orClause [⟨0, false⟩, ⟨1, true⟩, ⟨2, true⟩],
      .orClause [⟨0, true⟩, ⟨1, false⟩, ⟨2, true⟩],
      .orClause [⟨0, true⟩, ⟨1, true⟩, ⟨2, false⟩],
      .orClause [⟨0, false⟩, ⟨1, false⟩, ⟨2, true⟩],
      .orClause [⟨0, false⟩, ⟨1, true⟩, ⟨2, false⟩],
      .orClause [⟨0, true⟩, ⟨1, false⟩, ⟨2, false⟩],
      .orClause [⟨0, false⟩, ⟨1, false⟩, ⟨2, false⟩] ]

/-- Definitional unfolding of `workedExampleFormula`. -/
lemma workedExampleFormula_def :
    workedExampleFormula =
      ⟨[ .orClause [⟨0, false⟩, ⟨1, true⟩, ⟨2, true⟩],
         .orClause [⟨0, true⟩, ⟨1, false⟩, ⟨2, true⟩],
         .orClause [⟨0, true⟩, ⟨1, true⟩, ⟨2, false⟩],
         .orClause [⟨0, false⟩, ⟨1, false⟩, ⟨2, true⟩],
         .orClause [⟨0, false⟩, ⟨1, true⟩, ⟨2, false⟩],
         .orClause [⟨0, true⟩, ⟨1, false⟩, ⟨2, false⟩],
         .orClause [⟨0, false⟩, ⟨1, false⟩, ⟨2, false⟩] ]⟩ :=
  rfl

/-- `workedExampleFormula` is satisfied by an assignment `τ : Fin 3 → Bool` if and only if
`τ = allFalseAssign 3` (`(0, 0, 0)`). -/
theorem workedExampleFormula_satisfies_iff (τ : Fin 3 → Bool) :
    workedExampleFormula.Satisfies τ ↔ τ = allFalseAssign 3 := by
  constructor
  · intro hsat
    rw [Formula.satisfies_iff, workedExampleFormula_def] at hsat
    rcases List.forall_mem_cons.mp hsat with ⟨hc₁, hsat⟩
    rcases List.forall_mem_cons.mp hsat with ⟨hc₂, hsat⟩
    rcases List.forall_mem_cons.mp hsat with ⟨hc₃, hsat⟩
    rcases List.forall_mem_cons.mp hsat with ⟨hc₄, hsat⟩
    rcases List.forall_mem_cons.mp hsat with ⟨hc₅, hsat⟩
    rcases List.forall_mem_cons.mp hsat with ⟨hc₆, hsat⟩
    rcases List.forall_mem_cons.mp hsat with ⟨hc₇, -⟩
    cases h₀ : τ 0 <;> cases h₁ : τ 1 <;> cases h₂ : τ 2
    · ext i
      fin_cases i <;> assumption
    · simp [h₀, h₁, h₂] at hc₃
    · simp [h₀, h₁, h₂] at hc₂
    · simp [h₀, h₁, h₂] at hc₆
    · simp [h₀, h₁, h₂] at hc₁
    · simp [h₀, h₁, h₂] at hc₅
    · simp [h₀, h₁, h₂] at hc₄
    · simp [h₀, h₁, h₂] at hc₇
  · rintro rfl
    decide

/-- `workedExampleFormula` is satisfiable. -/
theorem workedExampleFormula_isSatisfiable : workedExampleFormula.IsSatisfiable :=
  ⟨allFalseAssign 3, (workedExampleFormula_satisfies_iff (allFalseAssign 3)).mpr rfl⟩

/-- Every non-satisfying assignment `τ ≠ allFalseAssign 3` falsifies exactly one clause of
`workedExampleFormula`. -/
theorem workedExampleFormula_negCount_of_ne_allFalseAssign {τ : Fin 3 → Bool}
    (hne : τ ≠ allFalseAssign 3) :
    workedExampleFormula.negCount τ = 1 := by
  have hrep : τ = fun i : Fin 3 ↦ if i = 0 then τ 0 else if i = 1 then τ 1 else τ 2 := by
    ext i
    fin_cases i <;> rfl
  rw [hrep] at hne ⊢
  generalize τ 0 = b₀, τ 1 = b₁, τ 2 = b₂ at hne ⊢
  cases b₀ <;> cases b₁ <;> cases b₂
  · exfalso
    apply hne
    ext i
    fin_cases i <;> decide
  all_goals decide

/-- The three-step flip sequence `[1, 0, 2]` (flipping $x_2$, then $x_1$, then $x_3$). -/
def workedExampleFlips : List (Fin 3) :=
  [1, 0, 2]

/-- Definitional unfolding of `workedExampleFlips`. -/
lemma workedExampleFlips_def : workedExampleFlips = [1, 0, 2] :=
  rfl

/-- At step 0 (`allTrueAssign 3`), `workedExampleFormula` has `negCount = 1` and its unique
negative clause is `¬x₁ ∨ ¬x₂ ∨ ¬x₃`. -/
theorem workedExample_step0 :
    workedExampleFormula.negCount (allTrueAssign 3) = 1 ∧
      workedExampleFormula.clauses.filter (fun c ↦ c.isNegative (allTrueAssign 3)) =
        [.orClause [⟨0, false⟩, ⟨1, false⟩, ⟨2, false⟩]] := by
  decide

/-- At step 1 (`flipVar (allTrueAssign 3) 1`), `workedExampleFormula` has `negCount = 1` and its
unique negative clause is `¬x₁ ∨ x₂ ∨ ¬x₃`. -/
theorem workedExample_step1 :
    workedExampleFormula.negCount (flipVar (allTrueAssign 3) 1) = 1 ∧
      workedExampleFormula.clauses.filter
          (fun c ↦ c.isNegative (flipVar (allTrueAssign 3) 1)) =
        [.orClause [⟨0, false⟩, ⟨1, true⟩, ⟨2, false⟩]] := by
  decide

/-- At step 2 (`flipVar (flipVar (allTrueAssign 3) 1) 0`), `workedExampleFormula` has
`negCount = 1` and its unique negative clause is `x₁ ∨ x₂ ∨ ¬x₃`. -/
theorem workedExample_step2 :
    workedExampleFormula.negCount (flipVar (flipVar (allTrueAssign 3) 1) 0) = 1 ∧
      workedExampleFormula.clauses.filter
          (fun c ↦ c.isNegative (flipVar (flipVar (allTrueAssign 3) 1) 0)) =
        [.orClause [⟨0, true⟩, ⟨1, true⟩, ⟨2, false⟩]] := by
  decide

/-- At step 3, applying `workedExampleFlips` to `allTrueAssign 3` reaches `allFalseAssign 3` with
`negCount = 0` and satisfies `workedExampleFormula`. -/
theorem workedExample_step3 :
    applyFlips (allTrueAssign 3) workedExampleFlips = allFalseAssign 3 ∧
      workedExampleFormula.negCount (applyFlips (allTrueAssign 3) workedExampleFlips) = 0 ∧
      workedExampleFormula.Satisfies (applyFlips (allTrueAssign 3) workedExampleFlips) := by
  refine ⟨?_, ?_, ?_⟩
  · ext i
    fin_cases i <;> decide
  · decide
  · decide

/-- Symmetry-breaking antipodal payoff on `workedExampleFormula`: `allTrueAssign 3` lies at
maximum Hamming distance `3` from the unique solution `allFalseAssign 3`, whereas the
complementary start `complAssign (allTrueAssign 3)` satisfies `workedExampleFormula` immediately at
Hamming distance `0`. -/
theorem workedExample_antipodal_payoff :
    hammingDist (allTrueAssign 3) (allFalseAssign 3) = 3 ∧
      workedExampleFormula.Satisfies (complAssign (allTrueAssign 3)) ∧
      hammingDist (complAssign (allTrueAssign 3)) (allFalseAssign 3) = 0 := by
  refine ⟨hammingDist_allTrueAssign_allFalseAssign 3, ?_, ?_⟩
  · rw [complAssign_allTrueAssign]
    exact (workedExampleFormula_satisfies_iff (allFalseAssign 3)).mpr rfl
  · simp

end WorkedExample

end Papers.arxiv_2607_15834
