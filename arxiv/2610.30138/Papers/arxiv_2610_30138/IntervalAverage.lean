module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio F. Alonso, Susana Montes, Susana
   Diaz-Vazquez, "On the formal definition of average function for interval data",
   arXiv:2610.30138 (v1), https://arxiv.org/abs/2610.30138v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_30138.Preliminaries
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Interval Bounds, Internality, Separable Sharpness, and Infimum/Supremum Averages

This module formalizes the remaining order-theoretic interval averaging theory from Section 4,
the non-separability remark and separable-operator sharpness examples from Section 5.1, and the
infimum/supremum average theory and cross-order failure counterexamples from Section 5.2 of
Alonso, Montes, and Diaz-Vazquez (`arXiv:2610.30138v1`) under standard Lean axioms.

## Main declarations

* **Section 4 — Finite tuple extrema, infimum/supremum operators, and internality**:
  `orderMin`, `orderMax`, `IsTupleInf`, `IsTupleSup`, `orderInf`, `orderSup`, `latticeInf`,
  `latticeSup`, `orderInf_latticeLe_eq_latticeInf`, `orderSup_latticeLe_eq_latticeSup`,
  `orderInf_eq_orderMin`, `orderSup_eq_orderMax`, `IsOrderInternal`,
  `not_isOrderInternal_constUnitInterval`, `isOrderInternal_iff_isIdempotent`.
* **Section 5.1 — Non-separability of lexicographic extrema and sharpness examples (Remark 2,
  Examples 1–3)**:
  `not_isSeparable_orderMin_lex1Le`, `not_isSeparable_orderMin_lex2Le`, `example1SepOp`,
  `example2aSepOp`, `example2bSepOp`, `example2cSepOp`, `example2cRepairedSepOp`,
  `example2dSepOp`, `example2dRepairedSepOp`,
  `example3_not_globally_valid_components`, `example3_paper_pair_reversal`,
  `example3RepairedSepOp`, `not_isOrderIncreasing_xuYagerLe_example3RepairedSepOp`.
* **Section 5.2 — Infimum and supremum averages and cross-order failures (Proposition 8,
  Examples 4–5)**:
  `isIntervalAverage_orderInf`, `isIntervalAverage_orderSup`, `isIntervalAverage_orderMin`,
  `isIntervalAverage_orderMax`, `isIntervalAverage_latticeInf`, `isIntervalAverage_latticeSup`,
  `not_isOrderIncreasing_latticeInf_alphaBetaLe`, `not_isIntervalAverage_latticeInf_alphaBetaLe`,
  `not_isOrderIncreasing_latticeSup_alphaBetaLe`, `not_isIntervalAverage_latticeSup_alphaBetaLe`.

## Source correspondence

From `251209_main_AveragesID.tex` (`arXiv:2610.30138v1`):

* Section 4 (lines 560–712):
  * Definitions 18–19 -> `orderMin`, `orderMax`, `orderMin_mem_and_le`,
    `orderMax_mem_and_ge`.
  * Incomparability witness for `[2, 5]` and `[3, 4]` -> `no_least_greatest_two_five_three_four`.
  * Definitions 20–21 -> `IsTupleInf`,
    `IsTupleSup`, `existsUnique_isTupleInf`, `existsUnique_isTupleSup`, `orderInf`, `orderSup`.
  * Propositions 2–3 -> `latticeInf`, `latticeSup`,
    `orderInf_latticeLe_eq_latticeInf`, `orderSup_latticeLe_eq_latticeSup`,
    `latticeInf_two_five_three_four`, `latticeSup_two_five_three_four`.
  * Remark 1 (lines 637–639) -> `orderInf_eq_orderMin`, `orderSup_eq_orderMax`.
  * Definition 22 and incomparability witness ->
    `IsOrderInternal`, `not_isOrderInternal_constUnitInterval`.
  * Proposition 4 (lines 675–711) -> `isOrderInternal_iff_isIdempotent`.
* Section 5.1 (lines 735–910):
  * Remark 2 (lines 737–747) -> `not_isSeparable_orderMin_lex1Le`,
    `not_isSeparable_orderMin_lex2Le`.
  * Example 1 -> `example1SepOp`, `isOrderIncreasing_example1SepOp`.
  * Example 2 -> `example2aSepOp`, `not_isOrderIncreasing_lex1Le_example2aSepOp`,
    `example2bSepOp`, `not_isOrderIncreasing_lex2Le_example2bSepOp`, `example2cSepOp`,
    `not_isOrderIncreasing_lex1Le_example2cSepOp`, `example2cRepairedSepOp`,
    `not_isOrderIncreasing_lex1Le_example2cRepairedSepOp`, `example2dSepOp`,
    `not_isOrderIncreasing_lex2Le_example2dSepOp`, `example2dRepairedSepOp`,
    `not_isOrderIncreasing_lex2Le_example2dRepairedSepOp`.
  * Example 3 -> `example3_not_globally_valid_components`, `example3_paper_pair_reversal`,
    `example3RepairedSepOp`, `not_isOrderIncreasing_xuYagerLe_example3RepairedSepOp`.
* Section 5.2 (lines 914–1042):
  * Proposition 8 and corollaries ->
    `isIntervalAverage_orderInf`, `isIntervalAverage_orderSup`, `isIntervalAverage_orderMin`,
    `isIntervalAverage_orderMax`, `isIntervalAverage_latticeInf`, `isIntervalAverage_latticeSup`.
  * Example 4 -> `not_isOrderIncreasing_latticeInf_alphaBetaLe`,
    `not_isIntervalAverage_latticeInf_alphaBetaLe`.
  * Example 5 -> `not_isOrderIncreasing_latticeSup_alphaBetaLe`,
    `not_isIntervalAverage_latticeSup_alphaBetaLe`.

## Formalization Notes

* Section 5.1, Example 2, paragraphs 3–4 (`arXiv:2610.30138v1`, lines 883–890): as binary maps on
  $\mathbb{R}^2$, the literal components $f(x, y) = -e^{-x}$ and $g(x, y) = e^x$ are independent of
  their second coordinate $y$ and therefore do not satisfy binary strict monotonicity
  `IsStrictOrderIncreasing (· < ·)` on `Fin 2 → ℝ` as defined in Definition 8
  (`not_isOrderIncreasing_lex1Le_example2cSepOp`, `not_isOrderIncreasing_lex2Le_example2dSepOp`).
  Replacing them with $f(x, y) = -e^{-(x + y)}, g(x, y) = e^{-(x + y)}$ (`example2cRepairedSepOp`)
  and $f'(x, y) = -e^{x + y}, g'(x, y) = e^{x + y}$ (`example2dRepairedSepOp`) yields globally
  well-defined separable operators on $\mathcal{L}(\mathbb{R})^2$ whose strictly increasing
  component satisfies `IsStrictOrderIncreasing (· < ·)` in both variables while the other component
  is strictly decreasing in both variables, failing $\preceq_{\mathrm{Lex1}}$- and
  $\preceq_{\mathrm{Lex2}}$-monotonicity on the exact input pairs $([0, 1], [0, 2])$ vs.
  $([0, 2], [0, 2])$ and $([-2, 0], [-2, 0])$ vs. $([-1, 0], [-2, 0])$
  (`not_isOrderIncreasing_lex1Le_example2cRepairedSepOp`,
  `not_isOrderIncreasing_lex2Le_example2dRepairedSepOp`). Documented in
  `README.md#formalization-notes`.
* Section 5.1, Example 3 (`arXiv:2610.30138v1`, lines 897–909): the literal component pair
  $f(x, y) = x + e^y$ and $g(x, y) = e^x + y$ does not globally define an interval operator
  $h : \mathcal{L}(\mathbb{R})^2 \to \mathcal{L}(\mathbb{R})$, because at $([0, 0], [2, 2])$ one
  has $f(0, 2) = e^2 > 3 = g(0, 2)$ (`example3_not_globally_valid_components`). On the paper's
  evaluated inputs $([-1, 3], [0, 0])$ and $([1, 2], [0, 0])$, those formulas yield $[0, e^3]$ and
  $[2, e^2]$ reversing $\preceq_{XY}$ (`example3_paper_pair_reversal`). Replacing the lower
  component with $f(x, y) = x + y$ (`example3RepairedSepOp`) yields a globally well-defined
  separable operator on $\mathcal{L}(\mathbb{R})^2$ with strictly increasing components that
  evaluates to $[-1, e^3]$ and $[1, e^2]$ on the exact same inputs and therefore establishes the
  claimed $\preceq_{XY}$-monotonicity failure
  (`not_isOrderIncreasing_xuYagerLe_example3RepairedSepOp`). Documented in
  `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2610_30138

/-! ### Section 4: Finite tuple extrema, infimum/supremum operators, and internality -/

private lemma exists_least_of_finset {X : Type*} (r : X → X → Prop) [IsLinearOrder X r]
    {s : Finset X} (hs : s.Nonempty) : ∃ m ∈ s, ∀ x ∈ s, r m x := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => exact ⟨a, Finset.mem_singleton_self a, fun x hx ↦ by
      rw [Finset.mem_singleton.mp hx]; exact refl_of r a⟩
  | cons a t hat ht ih =>
    rcases ih with ⟨m, hm, hmin⟩
    rcases total_of r a m with ham | hma
    · refine ⟨a, Finset.mem_cons_self a t, fun x hx ↦ ?_⟩
      rcases Finset.mem_cons.mp hx with hxa | hxt
      · rw [hxa]; exact refl_of r a
      · exact trans_of r ham (hmin x hxt)
    · refine ⟨m, Finset.mem_cons_of_mem hm, fun x hx ↦ ?_⟩
      rcases Finset.mem_cons.mp hx with hxa | hxt
      · rw [hxa]; exact hma
      · exact hmin x hxt

private lemma exists_greatest_of_finset {X : Type*} (r : X → X → Prop) [IsLinearOrder X r]
    {s : Finset X} (hs : s.Nonempty) : ∃ M ∈ s, ∀ x ∈ s, r x M := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => exact ⟨a, Finset.mem_singleton_self a, fun x hx ↦ by
      rw [Finset.mem_singleton.mp hx]; exact refl_of r a⟩
  | cons a t hat ht ih =>
    rcases ih with ⟨M, hM, hmax⟩
    rcases total_of r M a with hMa | haM
    · refine ⟨a, Finset.mem_cons_self a t, fun x hx ↦ ?_⟩
      rcases Finset.mem_cons.mp hx with hxa | hxt
      · rw [hxa]; exact refl_of r a
      · exact trans_of r (hmax x hxt) hMa
    · refine ⟨M, Finset.mem_cons_of_mem hM, fun x hx ↦ ?_⟩
      rcases Finset.mem_cons.mp hx with hxa | hxt
      · rw [hxa]; exact haM
      · exact hmax x hxt

/-- Existence of a least tuple entry under any total order `r`. -/
theorem exists_min_index_of_isLinearOrder {X : Type*} (r : X → X → Prop) [IsLinearOrder X r]
    {n : ℕ} [NeZero n] (a : Fin n → X) : ∃ j : Fin n, ∀ i : Fin n, r (a j) (a i) := by
  classical
  rcases exists_least_of_finset r (Finset.univ_nonempty.image a) with ⟨m, hm, hmin⟩
  rcases Finset.mem_image.mp hm with ⟨j, -, rfl⟩
  exact ⟨j, fun i ↦ hmin (a i) (Finset.mem_image_of_mem a (Finset.mem_univ i))⟩

/-- Existence of a greatest tuple entry under any total order `r`. -/
theorem exists_max_index_of_isLinearOrder {X : Type*} (r : X → X → Prop) [IsLinearOrder X r]
    {n : ℕ} [NeZero n] (a : Fin n → X) : ∃ j : Fin n, ∀ i : Fin n, r (a i) (a j) := by
  classical
  rcases exists_greatest_of_finset r (Finset.univ_nonempty.image a) with ⟨M, hM, hmax⟩
  rcases Finset.mem_image.mp hM with ⟨j, -, rfl⟩
  exact ⟨j, fun i ↦ hmax (a i) (Finset.mem_image_of_mem a (Finset.mem_univ i))⟩

/-- Minimum operator $\mathrm{Min}_\preceq : X^n \to X$ with respect to a total order `r`,
returning the unique tuple value `a j` satisfying `∀ i, r (a j) (a i)`. -/
noncomputable def orderMin {X : Type*} (r : X → X → Prop) [IsLinearOrder X r]
    {n : ℕ} [NeZero n] (a : Fin n → X) : X :=
  a (exists_min_index_of_isLinearOrder r a).choose
theorem orderMin_def {X : Type*} (r : X → X → Prop) [IsLinearOrder X r]
    {n : ℕ} [NeZero n] (a : Fin n → X) :
    orderMin r a = a (exists_min_index_of_isLinearOrder r a).choose := rfl

/-- `orderMin r a` is attained at some index `j` and bounds all entries `a i` from below. -/
theorem orderMin_mem_and_le {X : Type*} (r : X → X → Prop) [IsLinearOrder X r]
    {n : ℕ} [NeZero n] (a : Fin n → X) :
    (∃ j : Fin n, orderMin r a = a j) ∧ ∀ i : Fin n, r (orderMin r a) (a i) :=
  ⟨⟨_, rfl⟩, (exists_min_index_of_isLinearOrder r a).choose_spec⟩

/-- Uniqueness characterization of `orderMin r a`. -/
theorem orderMin_eq_iff {X : Type*} (r : X → X → Prop) [IsLinearOrder X r]
    {n : ℕ} [NeZero n] (a : Fin n → X) (m : X) :
    orderMin r a = m ↔ (∃ j : Fin n, a j = m) ∧ ∀ i : Fin n, r m (a i) := by
  rcases orderMin_mem_and_le r a with ⟨⟨j₀, hj₀⟩, hle⟩
  refine ⟨fun hm ↦ ⟨⟨j₀, hj₀.symm.trans hm⟩, hm ▸ hle⟩, fun ⟨⟨j, hj⟩, hm⟩ ↦ ?_⟩
  exact antisymm (hj ▸ hle j) (hj₀ ▸ hm j₀)

/-- Maximum operator $\mathrm{Max}_\preceq : X^n \to X$ with respect to a total order `r`,
returning the unique tuple value `a j` satisfying `∀ i, r (a i) (a j)`. -/
noncomputable def orderMax {X : Type*} (r : X → X → Prop) [IsLinearOrder X r]
    {n : ℕ} [NeZero n] (a : Fin n → X) : X :=
  a (exists_max_index_of_isLinearOrder r a).choose
theorem orderMax_def {X : Type*} (r : X → X → Prop) [IsLinearOrder X r]
    {n : ℕ} [NeZero n] (a : Fin n → X) :
    orderMax r a = a (exists_max_index_of_isLinearOrder r a).choose := rfl

/-- `orderMax r a` is attained at some index `j` and bounds all entries `a i` from above. -/
theorem orderMax_mem_and_ge {X : Type*} (r : X → X → Prop) [IsLinearOrder X r]
    {n : ℕ} [NeZero n] (a : Fin n → X) :
    (∃ j : Fin n, orderMax r a = a j) ∧ ∀ i : Fin n, r (a i) (orderMax r a) :=
  ⟨⟨_, rfl⟩, (exists_max_index_of_isLinearOrder r a).choose_spec⟩

/-- Uniqueness characterization of `orderMax r a`. -/
theorem orderMax_eq_iff {X : Type*} (r : X → X → Prop) [IsLinearOrder X r]
    {n : ℕ} [NeZero n] (a : Fin n → X) (M : X) :
    orderMax r a = M ↔ (∃ j : Fin n, a j = M) ∧ ∀ i : Fin n, r (a i) M := by
  rcases orderMax_mem_and_ge r a with ⟨⟨j₀, hj₀⟩, hge⟩
  refine ⟨fun hM ↦ ⟨⟨j₀, hj₀.symm.trans hM⟩, hM ▸ hge⟩, fun ⟨⟨j, hj⟩, hM⟩ ↦ ?_⟩
  exact antisymm (hj₀ ▸ hM j₀) (hj ▸ hge j)

/-- The pair of intervals `([2, 5], [3, 4])` admits neither a least nor a greatest entry among its
own members under `latticeLe`. -/
theorem no_least_greatest_two_five_three_four :
    let a : Fin 2 → NonemptyInterval ℝ := ![⟨(2, 5), by norm_num⟩, ⟨(3, 4), by norm_num⟩]
    (¬ ∃ j : Fin 2, ∀ i : Fin 2, latticeLe (a j) (a i)) ∧
      (¬ ∃ j : Fin 2, ∀ i : Fin 2, latticeLe (a i) (a j)) := by
  intro a
  refine ⟨?_, ?_⟩ <;> rintro ⟨j, hj⟩ <;> fin_cases j
  · have h := (hj 1).2; norm_num [a] at h
  · have h := (hj 0).1; norm_num [a] at h
  · have h := (hj 1).1; norm_num [a] at h
  · have h := (hj 0).2; norm_num [a] at h

/-- Greatest lower bound of a finite tuple `a : Fin n → X` with respect to `r`. -/
def IsTupleInf {X : Type*} {n : ℕ} (r : X → X → Prop) (a : Fin n → X) (m : X) : Prop :=
  (∀ i, r m (a i)) ∧ ∀ b, (∀ i, r b (a i)) → r b m
theorem isTupleInf_def {X : Type*} {n : ℕ} (r : X → X → Prop) (a : Fin n → X) (m : X) :
    IsTupleInf r a m = ((∀ i, r m (a i)) ∧ ∀ b, (∀ i, r b (a i)) → r b m) := rfl
@[simp, grind =] theorem isTupleInf_iff {X : Type*} {n : ℕ} {r : X → X → Prop}
    {a : Fin n → X} {m : X} :
    IsTupleInf r a m ↔ (∀ i, r m (a i)) ∧ ∀ b, (∀ i, r b (a i)) → r b m := Iff.rfl

/-- Least upper bound of a finite tuple `a : Fin n → X` with respect to `r`. -/
def IsTupleSup {X : Type*} {n : ℕ} (r : X → X → Prop) (a : Fin n → X) (s : X) : Prop :=
  (∀ i, r (a i) s) ∧ ∀ b, (∀ i, r (a i) b) → r s b
theorem isTupleSup_def {X : Type*} {n : ℕ} (r : X → X → Prop) (a : Fin n → X) (s : X) :
    IsTupleSup r a s = ((∀ i, r (a i) s) ∧ ∀ b, (∀ i, r (a i) b) → r s b) := rfl
@[simp, grind =] theorem isTupleSup_iff {X : Type*} {n : ℕ} {r : X → X → Prop}
    {a : Fin n → X} {s : X} :
    IsTupleSup r a s ↔ (∀ i, r (a i) s) ∧ ∀ b, (∀ i, r (a i) b) → r s b := Iff.rfl

/-- Uniqueness of tuple infima under a partial order. -/
theorem IsTupleInf.unique {X : Type*} {n : ℕ} {r : X → X → Prop} [IsPartialOrder X r]
    {a : Fin n → X} {m₁ m₂ : X} (h₁ : IsTupleInf r a m₁) (h₂ : IsTupleInf r a m₂) : m₁ = m₂ :=
  antisymm (h₂.2 m₁ h₁.1) (h₁.2 m₂ h₂.1)

/-- Uniqueness of tuple suprema under a partial order. -/
theorem IsTupleSup.unique {X : Type*} {n : ℕ} {r : X → X → Prop} [IsPartialOrder X r]
    {a : Fin n → X} {s₁ s₂ : X} (h₁ : IsTupleSup r a s₁) (h₂ : IsTupleSup r a s₂) : s₁ = s₂ :=
  antisymm (h₁.2 s₂ h₂.1) (h₂.2 s₁ h₁.1)

private lemma exists_isTupleInf_succ {X : Type*} (r : X → X → Prop) [InducesLattice r] :
    ∀ (k : ℕ) (a : Fin (k + 1) → X), ∃ m : X, IsTupleInf r a m
  | 0, a => ⟨a 0, fun i ↦ by rw [Fin.eq_zero i]; exact refl_of r (a 0), fun _ hb ↦ hb 0⟩
  | k + 1, a => by
    rcases exists_isTupleInf_succ r k (Fin.tail a) with ⟨m', hm'⟩
    rcases InducesLattice.exists_binInf (r := r) (a 0) m' with ⟨m, hm⟩
    exact ⟨m, Fin.cases hm.1 fun j ↦ trans_of r hm.2.1 (hm'.1 j),
      fun b hb ↦ hm.2.2 b (hb 0) (hm'.2 b fun j ↦ hb j.succ)⟩

private lemma exists_isTupleSup_succ {X : Type*} (r : X → X → Prop) [InducesLattice r] :
    ∀ (k : ℕ) (a : Fin (k + 1) → X), ∃ s : X, IsTupleSup r a s
  | 0, a => ⟨a 0, fun i ↦ by rw [Fin.eq_zero i]; exact refl_of r (a 0), fun _ hb ↦ hb 0⟩
  | k + 1, a => by
    rcases exists_isTupleSup_succ r k (Fin.tail a) with ⟨s', hs'⟩
    rcases InducesLattice.exists_binSup (r := r) (a 0) s' with ⟨s, hs⟩
    exact ⟨s, Fin.cases hs.1 fun j ↦ trans_of r (hs'.1 j) hs.2.1,
      fun b hb ↦ hs.2.2 b (hb 0) (hs'.2 b fun j ↦ hb j.succ)⟩

/-- Every nonempty finite tuple in a lattice-inducing order admits a unique infimum. -/
theorem existsUnique_isTupleInf {X : Type*} (r : X → X → Prop) [InducesLattice r]
    {n : ℕ} [NeZero n] (a : Fin n → X) : ∃! m : X, IsTupleInf r a m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  rcases exists_isTupleInf_succ r k a with ⟨m, hm⟩
  exact ⟨m, hm, fun _ hm' ↦ hm'.unique hm⟩

/-- Every nonempty finite tuple in a lattice-inducing order admits a unique supremum. -/
theorem existsUnique_isTupleSup {X : Type*} (r : X → X → Prop) [InducesLattice r]
    {n : ℕ} [NeZero n] (a : Fin n → X) : ∃! s : X, IsTupleSup r a s := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  rcases exists_isTupleSup_succ r k a with ⟨s, hs⟩
  exact ⟨s, hs, fun _ hs' ↦ hs'.unique hs⟩

/-- Tuple infimum operator $\mathrm{Inf}_\preceq : X^n \to X$ under any lattice-inducing order `r`.
-/
noncomputable def orderInf {X : Type*} (r : X → X → Prop) [InducesLattice r]
    {n : ℕ} [NeZero n] (a : Fin n → X) : X :=
  (existsUnique_isTupleInf r a).choose
theorem orderInf_def {X : Type*} (r : X → X → Prop) [InducesLattice r]
    {n : ℕ} [NeZero n] (a : Fin n → X) :
    orderInf r a = (existsUnique_isTupleInf r a).choose := rfl

/-- Defining universal property of `orderInf r a`. -/
theorem isTupleInf_orderInf {X : Type*} (r : X → X → Prop) [InducesLattice r]
    {n : ℕ} [NeZero n] (a : Fin n → X) : IsTupleInf r a (orderInf r a) :=
  (existsUnique_isTupleInf r a).choose_spec.1

/-- `orderInf r a` is a lower bound of every entry `a i`. -/
theorem orderInf_le {X : Type*} (r : X → X → Prop) [InducesLattice r]
    {n : ℕ} [NeZero n] (a : Fin n → X) (i : Fin n) : r (orderInf r a) (a i) :=
  (isTupleInf_orderInf r a).1 i

/-- Greatest-lower-bound universal property of `orderInf r a`. -/
theorem le_orderInf_iff {X : Type*} (r : X → X → Prop) [InducesLattice r]
    {n : ℕ} [NeZero n] {a : Fin n → X} {b : X} :
    r b (orderInf r a) ↔ ∀ i, r b (a i) :=
  ⟨fun hb i ↦ trans_of r hb (orderInf_le r a i), (isTupleInf_orderInf r a).2 b⟩

/-- Characterization of equality with `orderInf r a`. -/
theorem orderInf_eq_iff {X : Type*} (r : X → X → Prop) [InducesLattice r]
    {n : ℕ} [NeZero n] {a : Fin n → X} {m : X} :
    orderInf r a = m ↔ IsTupleInf r a m :=
  ⟨fun h ↦ h ▸ isTupleInf_orderInf r a, fun hm ↦ (isTupleInf_orderInf r a).unique hm⟩

@[simp] theorem orderInf_const {X : Type*} (r : X → X → Prop) [InducesLattice r]
    {n : ℕ} [NeZero n] (x : X) : orderInf r (fun _ : Fin n ↦ x) = x :=
  (orderInf_eq_iff r).mpr ⟨fun _ ↦ refl_of r x, fun _ hb ↦ hb 0⟩

/-- Tuple supremum operator $\mathrm{Sup}_\preceq : X^n \to X$ under any lattice-inducing order
`r`. -/
noncomputable def orderSup {X : Type*} (r : X → X → Prop) [InducesLattice r]
    {n : ℕ} [NeZero n] (a : Fin n → X) : X :=
  (existsUnique_isTupleSup r a).choose
theorem orderSup_def {X : Type*} (r : X → X → Prop) [InducesLattice r]
    {n : ℕ} [NeZero n] (a : Fin n → X) :
    orderSup r a = (existsUnique_isTupleSup r a).choose := rfl

/-- Defining universal property of `orderSup r a`. -/
theorem isTupleSup_orderSup {X : Type*} (r : X → X → Prop) [InducesLattice r]
    {n : ℕ} [NeZero n] (a : Fin n → X) : IsTupleSup r a (orderSup r a) :=
  (existsUnique_isTupleSup r a).choose_spec.1

/-- `orderSup r a` is an upper bound of every entry `a i`. -/
theorem le_orderSup {X : Type*} (r : X → X → Prop) [InducesLattice r]
    {n : ℕ} [NeZero n] (a : Fin n → X) (i : Fin n) : r (a i) (orderSup r a) :=
  (isTupleSup_orderSup r a).1 i

/-- Least-upper-bound universal property of `orderSup r a`. -/
theorem orderSup_le_iff {X : Type*} (r : X → X → Prop) [InducesLattice r]
    {n : ℕ} [NeZero n] {a : Fin n → X} {b : X} :
    r (orderSup r a) b ↔ ∀ i, r (a i) b :=
  ⟨fun hb i ↦ trans_of r (le_orderSup r a i) hb, (isTupleSup_orderSup r a).2 b⟩

/-- Characterization of equality with `orderSup r a`. -/
theorem orderSup_eq_iff {X : Type*} (r : X → X → Prop) [InducesLattice r]
    {n : ℕ} [NeZero n] {a : Fin n → X} {s : X} :
    orderSup r a = s ↔ IsTupleSup r a s :=
  ⟨fun h ↦ h ▸ isTupleSup_orderSup r a, fun hs ↦ (isTupleSup_orderSup r a).unique hs⟩

@[simp] theorem orderSup_const {X : Type*} (r : X → X → Prop) [InducesLattice r]
    {n : ℕ} [NeZero n] (x : X) : orderSup r (fun _ : Fin n ↦ x) = x :=
  (orderSup_eq_iff r).mpr ⟨fun _ ↦ refl_of r x, fun _ hb ↦ hb 0⟩

/-- Explicit componentwise lattice infimum $\mathrm{Inf}_{Lo}(a_1, \dots, a_n) =
[\min_i \underline{a}_i, \min_i \overline{a}_i]$. -/
def latticeInf {n : ℕ} [NeZero n] (a : Fin n → NonemptyInterval ℝ) : NonemptyInterval ℝ :=
  ⟨(realMin (fun i ↦ (a i).fst), realMin (fun i ↦ (a i).snd)), by
    simp only [realMin_def, Finset.le_inf'_iff]
    exact fun i _ ↦ (Finset.inf'_le (fun j ↦ (a j).fst) (Finset.mem_univ i)).trans
      (a i).fst_le_snd⟩
theorem latticeInf_def {n : ℕ} [NeZero n] (a : Fin n → NonemptyInterval ℝ) :
    (latticeInf a).fst = realMin (fun i ↦ (a i).fst) ∧
      (latticeInf a).snd = realMin (fun i ↦ (a i).snd) := ⟨rfl, rfl⟩
@[simp, grind =] theorem fst_latticeInf {n : ℕ} [NeZero n] (a : Fin n → NonemptyInterval ℝ) :
    (latticeInf a).fst = realMin (fun i ↦ (a i).fst) := rfl
@[simp, grind =] theorem snd_latticeInf {n : ℕ} [NeZero n] (a : Fin n → NonemptyInterval ℝ) :
    (latticeInf a).snd = realMin (fun i ↦ (a i).snd) := rfl

/-- Explicit componentwise lattice supremum $\mathrm{Sup}_{Lo}(a_1, \dots, a_n) =
[\max_i \underline{a}_i, \max_i \overline{a}_i]$. -/
def latticeSup {n : ℕ} [NeZero n] (a : Fin n → NonemptyInterval ℝ) : NonemptyInterval ℝ :=
  ⟨(realMax (fun i ↦ (a i).fst), realMax (fun i ↦ (a i).snd)), by
    simp only [realMax_def, Finset.sup'_le_iff]
    exact fun i _ ↦ (a i).fst_le_snd.trans
      (Finset.le_sup' (fun j ↦ (a j).snd) (Finset.mem_univ i))⟩
theorem latticeSup_def {n : ℕ} [NeZero n] (a : Fin n → NonemptyInterval ℝ) :
    (latticeSup a).fst = realMax (fun i ↦ (a i).fst) ∧
      (latticeSup a).snd = realMax (fun i ↦ (a i).snd) := ⟨rfl, rfl⟩
@[simp, grind =] theorem fst_latticeSup {n : ℕ} [NeZero n] (a : Fin n → NonemptyInterval ℝ) :
    (latticeSup a).fst = realMax (fun i ↦ (a i).fst) := rfl
@[simp, grind =] theorem snd_latticeSup {n : ℕ} [NeZero n] (a : Fin n → NonemptyInterval ℝ) :
    (latticeSup a).snd = realMax (fun i ↦ (a i).snd) := rfl

/-- `latticeInf` is separable with both component functions equal to `realMin`. -/
theorem isSeparableWith_latticeInf {n : ℕ} [NeZero n] :
    IsSeparableWith (latticeInf (n := n)) realMin realMin := fun _ ↦ ⟨rfl, rfl⟩

/-- `latticeSup` is separable with both component functions equal to `realMax`. -/
theorem isSeparableWith_latticeSup {n : ℕ} [NeZero n] :
    IsSeparableWith (latticeSup (n := n)) realMax realMax := fun _ ↦ ⟨rfl, rfl⟩

/-- Explicit endpoint formula for the infimum operator under `latticeLe`:
$\mathrm{Inf}_{Lo}(a_1, \dots, a_n) = [\min_i \underline{a}_i, \min_i \overline{a}_i]$. -/
theorem orderInf_latticeLe_eq_latticeInf {n : ℕ} [NeZero n] (a : Fin n → NonemptyInterval ℝ) :
    orderInf latticeLe a = latticeInf a := by
  rw [orderInf_eq_iff latticeLe, isTupleInf_iff]
  refine ⟨fun i ↦ ⟨Finset.inf'_le (fun j ↦ (a j).fst) (Finset.mem_univ i),
      Finset.inf'_le (fun j ↦ (a j).snd) (Finset.mem_univ i)⟩,
    fun b hb ↦ ⟨Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ (hb i).1,
      Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ (hb i).2⟩⟩

/-- Explicit endpoint formula for the supremum operator under `latticeLe`:
$\mathrm{Sup}_{Lo}(a_1, \dots, a_n) = [\max_i \underline{a}_i, \max_i \overline{a}_i]$. -/
theorem orderSup_latticeLe_eq_latticeSup {n : ℕ} [NeZero n] (a : Fin n → NonemptyInterval ℝ) :
    orderSup latticeLe a = latticeSup a := by
  rw [orderSup_eq_iff latticeLe, isTupleSup_iff]
  refine ⟨fun i ↦ ⟨Finset.le_sup' (fun j ↦ (a j).fst) (Finset.mem_univ i),
      Finset.le_sup' (fun j ↦ (a j).snd) (Finset.mem_univ i)⟩,
    fun b hb ↦ ⟨Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ (hb i).1,
      Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ (hb i).2⟩⟩

private lemma realMin_pair (x y : ℝ) : realMin ![x, y] = min x y := by
  rw [realMin_def]
  refine le_antisymm (le_min (Finset.inf'_le (![x, y] : Fin 2 → ℝ) (Finset.mem_univ 0))
    (Finset.inf'_le (![x, y] : Fin 2 → ℝ) (Finset.mem_univ 1))) ?_
  rw [Finset.le_inf'_iff]
  intro i _; fin_cases i <;> [exact min_le_left x y; exact min_le_right x y]

private lemma realMax_pair (x y : ℝ) : realMax ![x, y] = max x y := by
  rw [realMax_def]
  refine le_antisymm ?_ (max_le (Finset.le_sup' (![x, y] : Fin 2 → ℝ) (Finset.mem_univ 0))
    (Finset.le_sup' (![x, y] : Fin 2 → ℝ) (Finset.mem_univ 1)))
  rw [Finset.sup'_le_iff]
  intro i _; fin_cases i <;> [exact le_max_left x y; exact le_max_right x y]

/-- Benchmark calculation $\mathrm{Inf}_{Lo}([2, 5], [3, 4]) = [2, 4]$, which belongs to neither
input interval entry. -/
theorem latticeInf_two_five_three_four :
    let a : Fin 2 → NonemptyInterval ℝ := ![⟨(2, 5), by norm_num⟩, ⟨(3, 4), by norm_num⟩]
    latticeInf a = ⟨(2, 4), by norm_num⟩ ∧ ∀ i : Fin 2, latticeInf a ≠ a i := by
  intro a
  have heq : latticeInf a = ⟨(2, 4), by norm_num⟩ := by
    ext
    · change realMin ![(2 : ℝ), 3] = 2; rw [realMin_pair]; norm_num
    · change realMin ![(5 : ℝ), 4] = 4; rw [realMin_pair]; norm_num
  refine ⟨heq, fun i ↦ ?_⟩
  rw [heq]; fin_cases i <;> intro h
  · have hsnd := congrArg (fun t : NonemptyInterval ℝ ↦ t.snd) h; norm_num [a] at hsnd
  · have hfst := congrArg (fun t : NonemptyInterval ℝ ↦ t.fst) h; norm_num [a] at hfst

/-- Benchmark calculation $\mathrm{Sup}_{Lo}([2, 5], [3, 4]) = [3, 5]$, which belongs to neither
input interval entry. -/
theorem latticeSup_two_five_three_four :
    let a : Fin 2 → NonemptyInterval ℝ := ![⟨(2, 5), by norm_num⟩, ⟨(3, 4), by norm_num⟩]
    latticeSup a = ⟨(3, 5), by norm_num⟩ ∧ ∀ i : Fin 2, latticeSup a ≠ a i := by
  intro a
  have heq : latticeSup a = ⟨(3, 5), by norm_num⟩ := by
    ext
    · change realMax ![(2 : ℝ), 3] = 3; rw [realMax_pair]; norm_num
    · change realMax ![(5 : ℝ), 4] = 5; rw [realMax_pair]; norm_num
  refine ⟨heq, fun i ↦ ?_⟩
  rw [heq]; fin_cases i <;> intro h
  · have hfst := congrArg (fun t : NonemptyInterval ℝ ↦ t.fst) h; norm_num [a] at hfst
  · have hsnd := congrArg (fun t : NonemptyInterval ℝ ↦ t.snd) h; norm_num [a] at hsnd

/-- Under any total order `r`, the tuple infimum operator `orderInf r` coincides with `orderMin r`.
-/
theorem orderInf_eq_orderMin {X : Type*} (r : X → X → Prop) [IsLinearOrder X r]
    {n : ℕ} [NeZero n] (a : Fin n → X) : orderInf r a = orderMin r a := by
  rcases orderMin_mem_and_le r a with ⟨⟨j, hj⟩, hle⟩
  exact (orderInf_eq_iff r).mpr ⟨hle, fun b hb ↦ hj ▸ hb j⟩

/-- Under any total order `r`, the tuple supremum operator `orderSup r` coincides with `orderMax r`.
-/
theorem orderSup_eq_orderMax {X : Type*} (r : X → X → Prop) [IsLinearOrder X r]
    {n : ℕ} [NeZero n] (a : Fin n → X) : orderSup r a = orderMax r a := by
  rcases orderMax_mem_and_ge r a with ⟨⟨j, hj⟩, hge⟩
  exact (orderSup_eq_iff r).mpr ⟨hge, fun b hb ↦ hj ▸ hb j⟩

/-- An operator $h : X^n \to X$ is `r`-internal if $\mathrm{Inf}_r(a) \preceq_r h(a) \preceq_r
\mathrm{Sup}_r(a)$ for every tuple $a \in X^n$. -/
def IsOrderInternal {X : Type*} (r : X → X → Prop) [InducesLattice r]
    {n : ℕ} [NeZero n] (h : (Fin n → X) → X) : Prop :=
  ∀ a : Fin n → X, r (orderInf r a) (h a) ∧ r (h a) (orderSup r a)
theorem isOrderInternal_def {X : Type*} (r : X → X → Prop) [InducesLattice r]
    {n : ℕ} [NeZero n] (h : (Fin n → X) → X) :
    IsOrderInternal r h = ∀ a : Fin n → X, r (orderInf r a) (h a) ∧ r (h a) (orderSup r a) := rfl
@[simp, grind =] theorem isOrderInternal_iff {X : Type*} {r : X → X → Prop} [InducesLattice r]
    {n : ℕ} [NeZero n] {h : (Fin n → X) → X} :
    IsOrderInternal r h ↔ ∀ a : Fin n → X, r (orderInf r a) (h a) ∧ r (h a) (orderSup r a) :=
  Iff.rfl

/-- Constant binary interval operator $h(a_1, a_2) = [0, 1]$ is not `latticeLe`-internal: at
$([0.1, 0.3], [0.2, 0.4])$, its output `[0, 1]` is incomparable with both $\mathrm{Inf}_{Lo} =
[0.1, 0.3]$ and $\mathrm{Sup}_{Lo} = [0.2, 0.4]$. -/
theorem not_isOrderInternal_constUnitInterval :
    let h : (Fin 2 → NonemptyInterval ℝ) → NonemptyInterval ℝ := fun _ ↦ unitClosedInterval
    let a : Fin 2 → NonemptyInterval ℝ :=
      ![⟨(0.1, 0.3), by norm_num⟩, ⟨(0.2, 0.4), by norm_num⟩]
    ¬ IsOrderInternal latticeLe h ∧
      (¬ latticeLe (orderInf latticeLe a) (h a) ∧ ¬ latticeLe (h a) (orderInf latticeLe a)) ∧
      (¬ latticeLe (orderSup latticeLe a) (h a) ∧ ¬ latticeLe (h a) (orderSup latticeLe a)) := by
  intro h a
  have hinf : orderInf latticeLe a = ⟨(0.1, 0.3), by norm_num⟩ := by
    rw [orderInf_latticeLe_eq_latticeInf]; ext
    · change realMin ![(0.1 : ℝ), 0.2] = 0.1; rw [realMin_pair]; norm_num
    · change realMin ![(0.3 : ℝ), 0.4] = 0.3; rw [realMin_pair]; norm_num
  have hsup : orderSup latticeLe a = ⟨(0.2, 0.4), by norm_num⟩ := by
    rw [orderSup_latticeLe_eq_latticeSup]; ext
    · change realMax ![(0.1 : ℝ), 0.2] = 0.2; rw [realMax_pair]; norm_num
    · change realMax ![(0.3 : ℝ), 0.4] = 0.4; rw [realMax_pair]; norm_num
  have hi1 : ¬ latticeLe (orderInf latticeLe a) (h a) := by
    rw [hinf]; intro hc; have := hc.1; norm_num [h] at this
  have hi2 : ¬ latticeLe (h a) (orderInf latticeLe a) := by
    rw [hinf]; intro hc; have := hc.2; norm_num [h] at this
  have hs1 : ¬ latticeLe (orderSup latticeLe a) (h a) := by
    rw [hsup]; intro hc; have := hc.1; norm_num [h] at this
  have hs2 : ¬ latticeLe (h a) (orderSup latticeLe a) := by
    rw [hsup]; intro hc; have := hc.2; norm_num [h] at this
  exact ⟨fun hint ↦ hi1 (hint a).1, ⟨hi1, hi2⟩, ⟨hs1, hs2⟩⟩

/-- For any lattice-inducing order `r` and any `r`-increasing operator `h : X^n → X` (`n ≥ 1`),
`h` is `r`-internal if and only if `h` is idempotent. -/
theorem isOrderInternal_iff_isIdempotent {X : Type*} (r : X → X → Prop) [InducesLattice r]
    {n : ℕ} [NeZero n] {h : (Fin n → X) → X} (hinc : IsOrderIncreasing r h) :
    IsOrderInternal r h ↔ IsIdempotent h := by
  have hmono := (isOrderIncreasing_iff_forall_rel (r := r)).mp hinc
  refine ⟨fun hint x ↦ ?_, fun hidem a ↦ ?_⟩
  · rcases hint (fun _ ↦ x) with ⟨h1, h2⟩
    rw [orderInf_const] at h1
    rw [orderSup_const] at h2
    exact antisymm h2 h1
  · exact ⟨hidem (orderInf r a) ▸ hmono _ _ (orderInf_le r a),
      hidem (orderSup r a) ▸ hmono _ _ (le_orderSup r a)⟩

/-! ### Section 5.1: Non-separability of lexicographic extrema and sharpness examples -/

/-- For every arity `n ≥ 2`, the lexicographic minimum operator `orderMin lex1Le` is not
separable. -/
theorem not_isSeparable_orderMin_lex1Le {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    ¬ IsSeparable (orderMin lex1Le (n := n)) := by
  rintro ⟨f, g, hsep⟩
  let i₀ : Fin n := ⟨0, by omega⟩
  let iₙ : Fin n := ⟨n - 1, by omega⟩
  have hne : i₀ ≠ iₙ := fun h ↦ by have := congrArg Fin.val h; dsimp [i₀, iₙ] at this; omega
  let a : Fin n → NonemptyInterval ℝ := fun i ↦
    if i = i₀ then ⟨(0, 2), by norm_num⟩
    else if i = iₙ then ⟨(1, 3), by norm_num⟩
    else ⟨(1, 2), by norm_num⟩
  let b : Fin n → NonemptyInterval ℝ := fun i ↦
    if i = i₀ then ⟨(1, 2), by norm_num⟩
    else if i = iₙ then ⟨(0, 3), by norm_num⟩
    else ⟨(1, 2), by norm_num⟩
  have hmin_a : orderMin lex1Le a = ⟨(0, 2), by norm_num⟩ := by
    rw [orderMin_eq_iff]
    refine ⟨⟨i₀, by simp [a]⟩, fun i ↦ ?_⟩
    by_cases h0 : i = i₀
    · subst h0; simp only [a, ↓reduceIte]; exact refl_of lex1Le _
    · by_cases hl : i = iₙ
      · subst hl; simp only [a, hne.symm, ↓reduceIte, lex1Le_iff]; left; norm_num
      · simp only [a, h0, hl, ↓reduceIte, lex1Le_iff]; left; norm_num
  have hmin_b : orderMin lex1Le b = ⟨(0, 3), by norm_num⟩ := by
    rw [orderMin_eq_iff]
    refine ⟨⟨iₙ, by simp [b, hne.symm]⟩, fun i ↦ ?_⟩
    by_cases hl : i = iₙ
    · subst hl; simp only [b, hne.symm, ↓reduceIte]; exact refl_of lex1Le _
    · by_cases h0 : i = i₀
      · subst h0; simp only [b, ↓reduceIte, lex1Le_iff]; left; norm_num
      · simp only [b, h0, hl, ↓reduceIte, lex1Le_iff]; left; norm_num
  have hsnd_eq : (fun i ↦ (a i).snd) = (fun i ↦ (b i).snd) := by
    ext i; by_cases h0 : i = i₀
    · subst h0; simp [a, b]
    · by_cases hl : i = iₙ
      · subst hl; simp [a, b, hne.symm]
      · simp [a, b, h0, hl]
  have ha := (hsep a).2; have hb := (hsep b).2
  rw [hmin_a] at ha; rw [hmin_b, ← hsnd_eq] at hb
  change (2 : ℝ) = _ at ha; change (3 : ℝ) = _ at hb
  linarith

/-- For every arity `n ≥ 2`, the type 2 lexicographic minimum operator `orderMin lex2Le` is not
separable. -/
theorem not_isSeparable_orderMin_lex2Le {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    ¬ IsSeparable (orderMin lex2Le (n := n)) := by
  rintro ⟨f, g, hsep⟩
  let i₀ : Fin n := ⟨0, by omega⟩
  let iₙ : Fin n := ⟨n - 1, by omega⟩
  have hne : i₀ ≠ iₙ := fun h ↦ by have := congrArg Fin.val h; dsimp [i₀, iₙ] at this; omega
  let a : Fin n → NonemptyInterval ℝ := fun i ↦
    if i = i₀ then ⟨(0, 2), by norm_num⟩
    else if i = iₙ then ⟨(1, 3), by norm_num⟩
    else ⟨(0, 3), by norm_num⟩
  let b : Fin n → NonemptyInterval ℝ := fun i ↦
    if i = i₀ then ⟨(0, 3), by norm_num⟩
    else if i = iₙ then ⟨(1, 2), by norm_num⟩
    else ⟨(0, 3), by norm_num⟩
  have hmin_a : orderMin lex2Le a = ⟨(0, 2), by norm_num⟩ := by
    rw [orderMin_eq_iff]
    refine ⟨⟨i₀, by simp [a]⟩, fun i ↦ ?_⟩
    by_cases h0 : i = i₀
    · subst h0; simp only [a, ↓reduceIte]; exact refl_of lex2Le _
    · by_cases hl : i = iₙ
      · subst hl; simp only [a, hne.symm, ↓reduceIte, lex2Le_iff]; left; norm_num
      · simp only [a, h0, hl, ↓reduceIte, lex2Le_iff]; left; norm_num
  have hmin_b : orderMin lex2Le b = ⟨(1, 2), by norm_num⟩ := by
    rw [orderMin_eq_iff]
    refine ⟨⟨iₙ, by simp [b, hne.symm]⟩, fun i ↦ ?_⟩
    by_cases hl : i = iₙ
    · subst hl; simp only [b, hne.symm, ↓reduceIte]; exact refl_of lex2Le _
    · by_cases h0 : i = i₀
      · subst h0; simp only [b, ↓reduceIte, lex2Le_iff]; left; norm_num
      · simp only [b, h0, hl, ↓reduceIte, lex2Le_iff]; left; norm_num
  have hfst_eq : (fun i ↦ (a i).fst) = (fun i ↦ (b i).fst) := by
    ext i; by_cases h0 : i = i₀
    · subst h0; simp [a, b]
    · by_cases hl : i = iₙ
      · subst hl; simp [a, b, hne.symm]
      · simp [a, b, h0, hl]
  have ha := (hsep a).1; have hb := (hsep b).1
  rw [hmin_a] at ha; rw [hmin_b, ← hfst_eq] at hb
  change (0 : ℝ) = _ at ha; change (1 : ℝ) = _ at hb
  linarith

/-- Separable binary operator with constant zero lower and upper components $f = g = 0$. -/
def example1SepOp : (Fin 2 → NonemptyInterval ℝ) → NonemptyInterval ℝ :=
  mkSeparable (fun _ ↦ 0) (fun _ ↦ 0) (fun _ _ _ ↦ le_rfl)
theorem example1SepOp_def :
    example1SepOp = mkSeparable (fun _ ↦ 0) (fun _ ↦ 0) (fun _ _ _ ↦ le_rfl) := rfl

/-- `example1SepOp` is both `lex1Le`-increasing and `lex2Le`-increasing even though neither
component function is strictly increasing. -/
theorem isOrderIncreasing_example1SepOp :
    IsSeparableWith example1SepOp (fun _ ↦ 0) (fun _ ↦ 0) ∧
      IsOrderIncreasing lex1Le example1SepOp ∧
      IsOrderIncreasing lex2Le example1SepOp ∧
      ¬ IsStrictOrderIncreasing (· < ·) (fun _ : Fin 2 → ℝ ↦ (0 : ℝ)) := by
  have hconst : ∀ a : Fin 2 → NonemptyInterval ℝ, example1SepOp a = 0 := fun _ ↦ by ext <;> rfl
  refine ⟨isSeparableWith_mkSeparable _ _ _, fun a i b _ ↦ ?_, fun a i b _ ↦ ?_, fun hs ↦ ?_⟩
  · rw [hconst a, hconst (Function.update a i b)]; exact refl_of lex1Le 0
  · rw [hconst a, hconst (Function.update a i b)]; exact refl_of lex2Le 0
  · exact lt_irrefl (0 : ℝ) (hs ![0, 0] 0 1 zero_lt_one)

/-- Positive-part upper component $g(x, y) = \max(0, x)$. -/
noncomputable def example2PosPart (x : Fin 2 → ℝ) : ℝ := if x 0 ≤ 0 then 0 else x 0
theorem example2PosPart_def (x : Fin 2 → ℝ) :
    example2PosPart x = if x 0 ≤ 0 then 0 else x 0 := rfl

/-- Separable binary operator with $f(x, y) = 0$ and $g(x, y) = \max(0, x)$. -/
noncomputable def example2aSepOp : (Fin 2 → NonemptyInterval ℝ) → NonemptyInterval ℝ :=
  mkSeparable (fun _ ↦ 0) example2PosPart fun _ y _ ↦ by
    rw [example2PosPart]; split_ifs with h <;> linarith

/-- Both components of `example2aSepOp` are increasing on `ℝ^2`, yet `example2aSepOp` is not
`lex1Le`-increasing. -/
theorem not_isOrderIncreasing_lex1Le_example2aSepOp :
    IsOrderIncreasing (· ≤ ·) (fun _ : Fin 2 → ℝ ↦ (0 : ℝ)) ∧
      IsOrderIncreasing (· ≤ ·) example2PosPart ∧
      ¬ IsOrderIncreasing lex1Le example2aSepOp := by
  refine ⟨fun _ _ _ _ ↦ le_rfl, ?_, ?_⟩
  · rw [isOrderIncreasing_iff_forall_rel]
    intro a b hab; simp only [example2PosPart]; have h0 := hab 0; split_ifs <;> linarith
  · intro hinc
    let u : Fin 2 → NonemptyInterval ℝ := ![⟨(2, 7), by norm_num⟩, ⟨(6, 12), by norm_num⟩]
    let v : NonemptyInterval ℝ := ⟨(4, 5), by norm_num⟩
    have huv : lex1Le (u 0) v := .inl (by change (2 : ℝ) < 4; norm_num)
    rcases hinc u 0 v huv with hlt | ⟨_, hle⟩
    · change (0 : ℝ) < 0 at hlt; norm_num at hlt
    · change example2PosPart ![7, 12] ≤ example2PosPart ![5, 12] at hle
      simp only [example2PosPart, Matrix.cons_val_zero] at hle; norm_num at hle

/-- Negative-part lower component $g'(x, y) = \min(0, x)$. -/
noncomputable def example2NegPart (x : Fin 2 → ℝ) : ℝ := if x 0 ≤ 0 then x 0 else 0
theorem example2NegPart_def (x : Fin 2 → ℝ) :
    example2NegPart x = if x 0 ≤ 0 then x 0 else 0 := rfl

/-- Separable binary operator with $f = \min(0, x)$ and $g = 0$. -/
noncomputable def example2bSepOp : (Fin 2 → NonemptyInterval ℝ) → NonemptyInterval ℝ :=
  mkSeparable example2NegPart (fun _ ↦ 0) fun x _ _ ↦ by
    rw [example2NegPart]; split_ifs with h <;> linarith

/-- Both components of `example2bSepOp` are increasing on `ℝ^2`, yet `example2bSepOp` is not
`lex2Le`-increasing. -/
theorem not_isOrderIncreasing_lex2Le_example2bSepOp :
    IsOrderIncreasing (· ≤ ·) example2NegPart ∧
      IsOrderIncreasing (· ≤ ·) (fun _ : Fin 2 → ℝ ↦ (0 : ℝ)) ∧
      ¬ IsOrderIncreasing lex2Le example2bSepOp := by
  refine ⟨?_, fun _ _ _ _ ↦ le_rfl, ?_⟩
  · rw [isOrderIncreasing_iff_forall_rel]
    intro a b hab; simp only [example2NegPart]; have h0 := hab 0; split_ifs <;> linarith
  · intro hinc
    let u : Fin 2 → NonemptyInterval ℝ := ![⟨(-2, 5), by norm_num⟩, ⟨(6, 12), by norm_num⟩]
    let v : NonemptyInterval ℝ := ⟨(-4, 7), by norm_num⟩
    have huv : lex2Le (u 0) v := .inl (by change (5 : ℝ) < 7; norm_num)
    rcases hinc u 0 v huv with hlt | ⟨_, hle⟩
    · change (0 : ℝ) < 0 at hlt; norm_num at hlt
    · change example2NegPart ![-2, 6] ≤ example2NegPart ![-4, 6] at hle
      simp only [example2NegPart, Matrix.cons_val_zero] at hle; norm_num at hle

/-- Separable binary operator with $f(x, y) = -e^{-x}$ and $g(x, y) = e^{-x}$. -/
noncomputable def example2cSepOp : (Fin 2 → NonemptyInterval ℝ) → NonemptyInterval ℝ :=
  mkSeparable (fun x ↦ -Real.exp (-x 0)) (fun y ↦ Real.exp (-y 0)) fun x y _ ↦ by
    linarith [Real.exp_pos (-x 0), Real.exp_pos (-y 0)]

/-- `example2cSepOp` has strictly increasing first-coordinate lower dependence and strictly
decreasing upper dependence, fails binary `IsStrictOrderIncreasing` on `Fin 2 → ℝ` because its
lower component ignores the second coordinate, and fails to be `lex1Le`-increasing. -/
theorem not_isOrderIncreasing_lex1Le_example2cSepOp :
    StrictMono (fun t : ℝ ↦ -Real.exp (-t)) ∧
      StrictAnti (fun t : ℝ ↦ Real.exp (-t)) ∧
      ¬ IsStrictOrderIncreasing (· < ·) (fun x : Fin 2 → ℝ ↦ -Real.exp (-x 0)) ∧
      ¬ IsOrderIncreasing lex1Le example2cSepOp := by
  refine ⟨fun _ _ hab ↦ neg_lt_neg (Real.exp_lt_exp.mpr (neg_lt_neg hab)),
    fun _ _ hab ↦ Real.exp_lt_exp.mpr (neg_lt_neg hab), fun hs ↦ ?_, fun hinc ↦ ?_⟩
  · have h := hs ![0, 0] 1 1 zero_lt_one
    simp only [Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)] at h
    exact lt_irrefl _ h
  · let u : Fin 2 → NonemptyInterval ℝ := ![⟨(0, 1), by norm_num⟩, ⟨(0, 2), by norm_num⟩]
    let v : NonemptyInterval ℝ := ⟨(0, 2), by norm_num⟩
    have huv : lex1Le (u 0) v := .inr ⟨rfl, by change (1 : ℝ) ≤ 2; norm_num⟩
    rcases hinc u 0 v huv with hlt | ⟨_, hle⟩
    · change -Real.exp (-(0 : ℝ)) < -Real.exp (-(0 : ℝ)) at hlt; exact lt_irrefl _ hlt
    · change Real.exp (-(1 : ℝ)) ≤ Real.exp (-(2 : ℝ)) at hle
      linarith [Real.exp_lt_exp.mpr (by norm_num : -(2 : ℝ) < -(1 : ℝ))]

/-- Strictly increasing binary real map $f(x, y) = -e^{-(x + y)}$. -/
noncomputable def example2cRepairedLower (x : Fin 2 → ℝ) : ℝ := -Real.exp (-(x 0 + x 1))
theorem example2cRepairedLower_def (x : Fin 2 → ℝ) :
    example2cRepairedLower x = -Real.exp (-(x 0 + x 1)) := rfl

/-- Strictly decreasing binary real map $g(x, y) = e^{-(x + y)}$. -/
noncomputable def example2cRepairedUpper (y : Fin 2 → ℝ) : ℝ := Real.exp (-(y 0 + y 1))
theorem example2cRepairedUpper_def (y : Fin 2 → ℝ) :
    example2cRepairedUpper y = Real.exp (-(y 0 + y 1)) := rfl

/-- Separable binary operator with strictly increasing lower component $f(x, y) = -e^{-(x + y)}$
and strictly decreasing upper component $g(x, y) = e^{-(x + y)}$. -/
noncomputable def example2cRepairedSepOp : (Fin 2 → NonemptyInterval ℝ) → NonemptyInterval ℝ :=
  mkSeparable example2cRepairedLower example2cRepairedUpper fun x y _ ↦ by
    rw [example2cRepairedLower_def, example2cRepairedUpper_def]
    linarith [Real.exp_pos (-(x 0 + x 1)), Real.exp_pos (-(y 0 + y 1))]
theorem example2cRepairedSepOp_def :
    example2cRepairedSepOp =
      mkSeparable example2cRepairedLower example2cRepairedUpper (fun x y _ ↦ by
        rw [example2cRepairedLower_def, example2cRepairedUpper_def]
        linarith [Real.exp_pos (-(x 0 + x 1)), Real.exp_pos (-(y 0 + y 1))]) := rfl

/-- `example2cRepairedSepOp` is separable on $\mathcal{L}(\mathbb{R})^2$ with lower component
strictly increasing in both coordinates and upper component strictly decreasing in both
coordinates, and fails `lex1Le`-monotonicity on $([0, 1], [0, 2])$ vs. $([0, 2], [0, 2])$. -/
theorem not_isOrderIncreasing_lex1Le_example2cRepairedSepOp :
    IsSeparableWith example2cRepairedSepOp example2cRepairedLower example2cRepairedUpper ∧
      IsStrictOrderIncreasing (· < ·) example2cRepairedLower ∧
      (∀ (x : Fin 2 → ℝ) (i : Fin 2) (y : ℝ), x i < y →
        example2cRepairedUpper (Function.update x i y) < example2cRepairedUpper x) ∧
      ¬ IsOrderIncreasing (· ≤ ·) example2cRepairedUpper ∧
      ¬ IsOrderIncreasing lex1Le example2cRepairedSepOp := by
  have hf : IsStrictOrderIncreasing (· < ·) example2cRepairedLower := by
    intro x i y hxy; fin_cases i
    · change x 0 < y at hxy
      change -Real.exp (-(x 0 + x 1)) < -Real.exp (-(y + x 1))
      exact neg_lt_neg (Real.exp_lt_exp.mpr (by linarith))
    · change x 1 < y at hxy
      change -Real.exp (-(x 0 + x 1)) < -Real.exp (-(x 0 + y))
      exact neg_lt_neg (Real.exp_lt_exp.mpr (by linarith))
  have hg : ∀ (x : Fin 2 → ℝ) (i : Fin 2) (y : ℝ), x i < y →
      example2cRepairedUpper (Function.update x i y) < example2cRepairedUpper x := by
    intro x i y hxy; fin_cases i
    · change x 0 < y at hxy
      change Real.exp (-(y + x 1)) < Real.exp (-(x 0 + x 1))
      exact Real.exp_lt_exp.mpr (by linarith)
    · change x 1 < y at hxy
      change Real.exp (-(x 0 + y)) < Real.exp (-(x 0 + x 1))
      exact Real.exp_lt_exp.mpr (by linarith)
  have hng : ¬ IsOrderIncreasing (· ≤ ·) example2cRepairedUpper := by
    intro hinc
    have hle := hinc ![0, 0] 0 1 zero_le_one
    change Real.exp (-((0 : ℝ) + 0)) ≤ Real.exp (-((1 : ℝ) + 0)) at hle
    linarith [Real.exp_lt_exp.mpr (by norm_num : -((1 : ℝ) + 0) < -((0 : ℝ) + 0))]
  refine ⟨isSeparableWith_mkSeparable _ _ _, hf, hg, hng, fun hinc ↦ ?_⟩
  let u : Fin 2 → NonemptyInterval ℝ := ![⟨(0, 1), by norm_num⟩, ⟨(0, 2), by norm_num⟩]
  let v : NonemptyInterval ℝ := ⟨(0, 2), by norm_num⟩
  have huv : lex1Le (u 0) v := .inr ⟨rfl, by change (1 : ℝ) ≤ 2; norm_num⟩
  rcases hinc u 0 v huv with hlt | ⟨_, hle⟩
  · change -Real.exp (-((0 : ℝ) + 0)) < -Real.exp (-((0 : ℝ) + 0)) at hlt
    exact lt_irrefl _ hlt
  · change Real.exp (-((1 : ℝ) + 2)) ≤ Real.exp (-((2 : ℝ) + 2)) at hle
    linarith [Real.exp_lt_exp.mpr (by norm_num : -((2 : ℝ) + 2) < -((1 : ℝ) + 2))]

/-- Separable binary operator with $f(x, y) = -e^{x_0}$ and $g(x, y) = e^{y_0}$. -/
noncomputable def example2dSepOp : (Fin 2 → NonemptyInterval ℝ) → NonemptyInterval ℝ :=
  mkSeparable (fun x ↦ -Real.exp (x 0)) (fun y ↦ Real.exp (y 0)) fun x y _ ↦ by
    linarith [Real.exp_pos (x 0), Real.exp_pos (y 0)]

/-- `example2dSepOp` has strictly decreasing first-coordinate lower dependence and strictly
increasing upper dependence, fails binary `IsStrictOrderIncreasing` on `Fin 2 → ℝ` because its
upper component ignores the second coordinate, and fails to be `lex2Le`-increasing. -/
theorem not_isOrderIncreasing_lex2Le_example2dSepOp :
    StrictAnti (fun t : ℝ ↦ -Real.exp t) ∧
      StrictMono (fun t : ℝ ↦ Real.exp t) ∧
      ¬ IsStrictOrderIncreasing (· < ·) (fun y : Fin 2 → ℝ ↦ Real.exp (y 0)) ∧
      ¬ IsOrderIncreasing lex2Le example2dSepOp := by
  refine ⟨fun _ _ hab ↦ neg_lt_neg (Real.exp_lt_exp.mpr hab), Real.exp_strictMono,
    fun hs ↦ ?_, fun hinc ↦ ?_⟩
  · have h := hs ![0, 0] 1 1 zero_lt_one
    simp only [Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)] at h
    exact lt_irrefl _ h
  · let u : Fin 2 → NonemptyInterval ℝ := ![⟨(-2, 0), by norm_num⟩, ⟨(-2, 0), by norm_num⟩]
    let v : NonemptyInterval ℝ := ⟨(-1, 0), by norm_num⟩
    have huv : lex2Le (u 0) v := .inr ⟨rfl, by change (-2 : ℝ) ≤ -1; norm_num⟩
    rcases hinc u 0 v huv with hlt | ⟨_, hle⟩
    · change Real.exp (0 : ℝ) < Real.exp (0 : ℝ) at hlt; exact lt_irrefl _ hlt
    · change -Real.exp (-2 : ℝ) ≤ -Real.exp (-1 : ℝ) at hle
      linarith [Real.exp_lt_exp.mpr (by norm_num : (-2 : ℝ) < -1)]

/-- Strictly decreasing binary real map $f(x, y) = -e^{x + y}$. -/
noncomputable def example2dRepairedLower (x : Fin 2 → ℝ) : ℝ := -Real.exp (x 0 + x 1)
theorem example2dRepairedLower_def (x : Fin 2 → ℝ) :
    example2dRepairedLower x = -Real.exp (x 0 + x 1) := rfl

/-- Strictly increasing binary real map $g(x, y) = e^{x + y}$. -/
noncomputable def example2dRepairedUpper (y : Fin 2 → ℝ) : ℝ := Real.exp (y 0 + y 1)
theorem example2dRepairedUpper_def (y : Fin 2 → ℝ) :
    example2dRepairedUpper y = Real.exp (y 0 + y 1) := rfl

/-- Separable binary operator with strictly decreasing lower component $f(x, y) = -e^{x + y}$ and
strictly increasing upper component $g(x, y) = e^{x + y}$. -/
noncomputable def example2dRepairedSepOp : (Fin 2 → NonemptyInterval ℝ) → NonemptyInterval ℝ :=
  mkSeparable example2dRepairedLower example2dRepairedUpper fun x y _ ↦ by
    rw [example2dRepairedLower_def, example2dRepairedUpper_def]
    linarith [Real.exp_pos (x 0 + x 1), Real.exp_pos (y 0 + y 1)]
theorem example2dRepairedSepOp_def :
    example2dRepairedSepOp =
      mkSeparable example2dRepairedLower example2dRepairedUpper (fun x y _ ↦ by
        rw [example2dRepairedLower_def, example2dRepairedUpper_def]
        linarith [Real.exp_pos (x 0 + x 1), Real.exp_pos (y 0 + y 1)]) := rfl

/-- `example2dRepairedSepOp` is separable on $\mathcal{L}(\mathbb{R})^2$ with lower component
strictly decreasing in both coordinates and upper component strictly increasing in both
coordinates, and fails `lex2Le`-monotonicity on $([-2, 0], [-2, 0])$ vs. $([-1, 0], [-2, 0])$. -/
theorem not_isOrderIncreasing_lex2Le_example2dRepairedSepOp :
    IsSeparableWith example2dRepairedSepOp example2dRepairedLower example2dRepairedUpper ∧
      (∀ (x : Fin 2 → ℝ) (i : Fin 2) (y : ℝ), x i < y →
        example2dRepairedLower (Function.update x i y) < example2dRepairedLower x) ∧
      ¬ IsOrderIncreasing (· ≤ ·) example2dRepairedLower ∧
      IsStrictOrderIncreasing (· < ·) example2dRepairedUpper ∧
      ¬ IsOrderIncreasing lex2Le example2dRepairedSepOp := by
  have hf : ∀ (x : Fin 2 → ℝ) (i : Fin 2) (y : ℝ), x i < y →
      example2dRepairedLower (Function.update x i y) < example2dRepairedLower x := by
    intro x i y hxy; fin_cases i
    · change x 0 < y at hxy
      change -Real.exp (y + x 1) < -Real.exp (x 0 + x 1)
      exact neg_lt_neg (Real.exp_lt_exp.mpr (by linarith))
    · change x 1 < y at hxy
      change -Real.exp (x 0 + y) < -Real.exp (x 0 + x 1)
      exact neg_lt_neg (Real.exp_lt_exp.mpr (by linarith))
  have hnf : ¬ IsOrderIncreasing (· ≤ ·) example2dRepairedLower := by
    intro hinc
    have hle := hinc ![0, 0] 0 1 zero_le_one
    change -Real.exp ((0 : ℝ) + 0) ≤ -Real.exp ((1 : ℝ) + 0) at hle
    linarith [Real.exp_lt_exp.mpr (by norm_num : ((0 : ℝ) + 0) < (1 : ℝ) + 0)]
  have hg : IsStrictOrderIncreasing (· < ·) example2dRepairedUpper := by
    intro x i y hxy; fin_cases i
    · change x 0 < y at hxy
      change Real.exp (x 0 + x 1) < Real.exp (y + x 1)
      exact Real.exp_lt_exp.mpr (by linarith)
    · change x 1 < y at hxy
      change Real.exp (x 0 + x 1) < Real.exp (x 0 + y)
      exact Real.exp_lt_exp.mpr (by linarith)
  refine ⟨isSeparableWith_mkSeparable _ _ _, hf, hnf, hg, fun hinc ↦ ?_⟩
  let u : Fin 2 → NonemptyInterval ℝ := ![⟨(-2, 0), by norm_num⟩, ⟨(-2, 0), by norm_num⟩]
  let v : NonemptyInterval ℝ := ⟨(-1, 0), by norm_num⟩
  have huv : lex2Le (u 0) v := .inr ⟨rfl, by change (-2 : ℝ) ≤ -1; norm_num⟩
  rcases hinc u 0 v huv with hlt | ⟨_, hle⟩
  · change Real.exp ((0 : ℝ) + 0) < Real.exp ((0 : ℝ) + 0) at hlt
    exact lt_irrefl _ hlt
  · change -Real.exp ((-2 : ℝ) + -2) ≤ -Real.exp ((-1 : ℝ) + -2) at hle
    linarith [Real.exp_lt_exp.mpr (by norm_num : ((-2 : ℝ) + -2) < (-1 : ℝ) + -2)]

/-- Strictly increasing binary real map $f(x, y) = x + e^y$. -/
noncomputable def example3Lower (x : Fin 2 → ℝ) : ℝ := x 0 + Real.exp (x 1)
theorem example3Lower_def (x : Fin 2 → ℝ) : example3Lower x = x 0 + Real.exp (x 1) := rfl

/-- Strictly increasing binary real map $g(x, y) = e^x + y$. -/
noncomputable def example3Upper (y : Fin 2 → ℝ) : ℝ := Real.exp (y 0) + y 1
theorem example3Upper_def (y : Fin 2 → ℝ) : example3Upper y = Real.exp (y 0) + y 1 := rfl

private lemma four_le_exp_two : (4 : ℝ) ≤ Real.exp 2 := by
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hmul : (2 : ℝ) * 2 ≤ Real.exp 1 * Real.exp 1 :=
    mul_le_mul he1 he1 (by norm_num) (by linarith)
  have hsum : Real.exp 1 * Real.exp 1 = Real.exp 2 := by rw [← Real.exp_add]; ring_nf
  linarith

private lemma eight_le_exp_three : (8 : ℝ) ≤ Real.exp 3 := by
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have he2 := four_le_exp_two
  have hmul : (2 : ℝ) * 4 ≤ Real.exp 1 * Real.exp 2 :=
    mul_le_mul he1 he2 (by norm_num) (by linarith)
  have hsum : Real.exp 1 * Real.exp 2 = Real.exp 3 := by rw [← Real.exp_add]; ring_nf
  linarith

/-- Counterexample showing that the literal pair $f(x, y) = x + e^y$, $g(x, y) = e^x + y$ does not
globally define a separable interval operator on $\mathcal{L}(\mathbb{R})^2$: at $([0, 0], [2, 2])$
one has $g(0, 2) = 3 < e^2 = f(0, 2)$. -/
theorem example3_not_globally_valid_components :
    IsStrictOrderIncreasing (· < ·) example3Lower ∧
      IsStrictOrderIncreasing (· < ·) example3Upper ∧
      (∃ a : Fin 2 → NonemptyInterval ℝ,
        example3Upper (fun i ↦ (a i).snd) < example3Lower (fun i ↦ (a i).fst)) ∧
      ¬ ∃ h : (Fin 2 → NonemptyInterval ℝ) → NonemptyInterval ℝ,
        IsSeparableWith h example3Lower example3Upper := by
  have hf : IsStrictOrderIncreasing (· < ·) example3Lower := by
    intro x i y hxy; fin_cases i
    · change x 0 < y at hxy; change x 0 + Real.exp (x 1) < y + Real.exp (x 1); linarith
    · change x 1 < y at hxy; change x 0 + Real.exp (x 1) < x 0 + Real.exp y
      linarith [Real.exp_lt_exp.mpr hxy]
  have hg : IsStrictOrderIncreasing (· < ·) example3Upper := by
    intro x i y hxy; fin_cases i
    · change x 0 < y at hxy; change Real.exp (x 0) + x 1 < Real.exp y + x 1
      linarith [Real.exp_lt_exp.mpr hxy]
    · change x 1 < y at hxy; change Real.exp (x 0) + x 1 < Real.exp (x 0) + y; linarith
  let a : Fin 2 → NonemptyInterval ℝ := ![⟨(0, 0), by norm_num⟩, ⟨(2, 2), by norm_num⟩]
  have hbad : example3Upper (fun i ↦ (a i).snd) < example3Lower (fun i ↦ (a i).fst) := by
    change Real.exp 0 + 2 < 0 + Real.exp 2
    rw [Real.exp_zero]; linarith [four_le_exp_two]
  refine ⟨hf, hg, ⟨a, hbad⟩, ?_⟩
  rintro ⟨h, hsep⟩
  have hle := (h a).fst_le_snd
  rw [(hsep a).1, (hsep a).2] at hle; linarith

/-- On the evaluated inputs $([-1, 3], [0, 0])$ and $([1, 2], [0, 0])$, `example3Lower` and
`example3Upper` produce valid intervals $[0, e^3]$ and $[2, e^2]$ reversing `xuYagerLe`. -/
theorem example3_paper_pair_reversal :
    let u : Fin 2 → NonemptyInterval ℝ := ![⟨(-1, 3), by norm_num⟩, ⟨(0, 0), by norm_num⟩]
    let v : Fin 2 → NonemptyInterval ℝ := ![⟨(1, 2), by norm_num⟩, ⟨(0, 0), by norm_num⟩]
    xuYagerLe (u 0) (v 0) ∧
      example3Lower (fun i ↦ (u i).fst) = 0 ∧
      example3Upper (fun i ↦ (u i).snd) = Real.exp 3 ∧
      example3Lower (fun i ↦ (v i).fst) = 2 ∧
      example3Upper (fun i ↦ (v i).snd) = Real.exp 2 ∧
      ¬ xuYagerLe ⟨(0, Real.exp 3), (Real.exp_pos 3).le⟩
        ⟨(2, Real.exp 2), by linarith [four_le_exp_two]⟩ := by
  intro u v
  refine ⟨.inl (by change (-1 : ℝ) + 3 < 1 + 2; norm_num), ?_, ?_, ?_, ?_, ?_⟩
  · change (-1 : ℝ) + Real.exp 0 = 0; rw [Real.exp_zero]; ring
  · change Real.exp 3 + 0 = Real.exp 3; ring
  · change (1 : ℝ) + Real.exp 0 = 2; rw [Real.exp_zero]; ring
  · change Real.exp 2 + 0 = Real.exp 2; ring
  · rw [not_xuYagerLe_iff]
    left
    change 2 + Real.exp 2 < 0 + Real.exp 3
    have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have he2 := four_le_exp_two
    have hexp3 : Real.exp 3 = Real.exp 1 * Real.exp 2 := by rw [← Real.exp_add]; ring_nf
    have hmul : 2 * Real.exp 2 ≤ Real.exp 1 * Real.exp 2 :=
      mul_le_mul_of_nonneg_right he1 (Real.exp_pos 2).le
    have hstrict : 2 + Real.exp 2 < 2 * Real.exp 2 := by linarith
    linarith

/-- Globally well-defined separable binary operator with strictly increasing components
$f(x, y) = x + y$ and $g(x, y) = e^x + y$ satisfying $f(x, y) < g(x, y)$ everywhere on
$\mathbb{R}^2$. -/
noncomputable def example3RepairedSepOp : (Fin 2 → NonemptyInterval ℝ) → NonemptyInterval ℝ :=
  mkSeparable (fun x ↦ x 0 + x 1) example3Upper fun x y hxy ↦ by
    have hx : x 0 < Real.exp (x 0) := by linarith [Real.add_one_le_exp (x 0)]
    have hexp : Real.exp (x 0) ≤ Real.exp (y 0) := Real.exp_le_exp.mpr (hxy 0)
    have hy1 := hxy 1
    change x 0 + x 1 ≤ Real.exp (y 0) + y 1
    linarith

/-- `example3RepairedSepOp` is a globally well-defined separable operator on
$\mathcal{L}(\mathbb{R})^2$ whose lower and upper component functions are both strictly increasing
in every variable, yet `example3RepairedSepOp` is not `xuYagerLe`-increasing (witnessed on
$[-1, 3] \preceq_{XY} [1, 2]$ with second input $[0, 0]$). -/
theorem not_isOrderIncreasing_xuYagerLe_example3RepairedSepOp :
    IsSeparableWith example3RepairedSepOp (fun x ↦ x 0 + x 1) example3Upper ∧
      IsStrictOrderIncreasing (· < ·) (fun x : Fin 2 → ℝ ↦ x 0 + x 1) ∧
      IsStrictOrderIncreasing (· < ·) example3Upper ∧
      ¬ IsOrderIncreasing xuYagerLe example3RepairedSepOp := by
  have hf : IsStrictOrderIncreasing (· < ·) (fun x : Fin 2 → ℝ ↦ x 0 + x 1) := by
    intro x i y hxy; fin_cases i
    · change x 0 < y at hxy; change x 0 + x 1 < y + x 1; linarith
    · change x 1 < y at hxy; change x 0 + x 1 < x 0 + y; linarith
  have hg : IsStrictOrderIncreasing (· < ·) example3Upper :=
    example3_not_globally_valid_components.2.1
  refine ⟨isSeparableWith_mkSeparable _ _ _, hf, hg, fun hinc ↦ ?_⟩
  let u : Fin 2 → NonemptyInterval ℝ := ![⟨(-1, 3), by norm_num⟩, ⟨(0, 0), by norm_num⟩]
  let v : NonemptyInterval ℝ := ⟨(1, 2), by norm_num⟩
  have huv : xuYagerLe (u 0) v := .inl (by change (-1 : ℝ) + 3 < 1 + 2; norm_num)
  have hstep := hinc u 0 v huv
  have hnot : ¬ xuYagerLe (example3RepairedSepOp u)
      (example3RepairedSepOp (Function.update u 0 v)) := by
    rw [not_xuYagerLe_iff]; left
    change (1 + 0) + (Real.exp 2 + 0) < (-1 + 0) + (Real.exp 3 + 0)
    have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have he2 := four_le_exp_two
    have hexp3 : Real.exp 3 = Real.exp 1 * Real.exp 2 := by rw [← Real.exp_add]; ring_nf
    have hmul : 2 * Real.exp 2 ≤ Real.exp 1 * Real.exp 2 :=
      mul_le_mul_of_nonneg_right he1 (Real.exp_pos 2).le
    linarith
  exact hnot hstep

/-! ### Section 5.2: Infimum and supremum averages and cross-order failures -/

/-- Under any lattice-inducing order `r`, the tuple infimum operator `orderInf r` is idempotent. -/
theorem isIdempotent_orderInf {X : Type*} (r : X → X → Prop) [InducesLattice r]
    {n : ℕ} [NeZero n] : IsIdempotent (orderInf r (n := n)) :=
  orderInf_const r

/-- Under any lattice-inducing order `r`, the tuple infimum operator `orderInf r` is
`r`-increasing. -/
theorem isOrderIncreasing_orderInf {X : Type*} (r : X → X → Prop) [InducesLattice r]
    {n : ℕ} [NeZero n] : IsOrderIncreasing r (orderInf r (n := n)) := by
  intro a i b hab
  rw [le_orderInf_iff r]
  intro j
  by_cases hj : j = i
  · subst hj; simpa using trans_of r (orderInf_le r a j) hab
  · simpa [Function.update_of_ne hj] using orderInf_le r a j

/-- For any lattice-inducing order `r`, the infimum operator `orderInf r` is an `r`-average. -/
theorem isIntervalAverage_orderInf {X : Type*} (r : X → X → Prop) [InducesLattice r]
    {n : ℕ} [NeZero n] : IsIntervalAverage r (orderInf r (n := n)) :=
  ⟨isIdempotent_orderInf r, isOrderIncreasing_orderInf r⟩

/-- Under any lattice-inducing order `r`, the tuple supremum operator `orderSup r` is idempotent.
-/
theorem isIdempotent_orderSup {X : Type*} (r : X → X → Prop) [InducesLattice r]
    {n : ℕ} [NeZero n] : IsIdempotent (orderSup r (n := n)) :=
  orderSup_const r

/-- Under any lattice-inducing order `r`, the tuple supremum operator `orderSup r` is
`r`-increasing. -/
theorem isOrderIncreasing_orderSup {X : Type*} (r : X → X → Prop) [InducesLattice r]
    {n : ℕ} [NeZero n] : IsOrderIncreasing r (orderSup r (n := n)) := by
  intro a i b hab
  rw [orderSup_le_iff r]
  intro j
  by_cases hj : j = i
  · subst hj
    exact trans_of r hab (by simpa using le_orderSup r (Function.update a j b) j)
  · simpa [Function.update_of_ne hj] using le_orderSup r (Function.update a i b) j

/-- For any lattice-inducing order `r`, the supremum operator `orderSup r` is an `r`-average. -/
theorem isIntervalAverage_orderSup {X : Type*} (r : X → X → Prop) [InducesLattice r]
    {n : ℕ} [NeZero n] : IsIntervalAverage r (orderSup r (n := n)) :=
  ⟨isIdempotent_orderSup r, isOrderIncreasing_orderSup r⟩

/-- For any total order `r`, the minimum operator `orderMin r` is an `r`-average. -/
theorem isIntervalAverage_orderMin {X : Type*} (r : X → X → Prop) [IsLinearOrder X r]
    {n : ℕ} [NeZero n] : IsIntervalAverage r (orderMin r (n := n)) := by
  have heq : (orderMin r (n := n)) = orderInf r := funext (fun a ↦ (orderInf_eq_orderMin r a).symm)
  rw [heq]
  exact isIntervalAverage_orderInf r

/-- For any total order `r`, the maximum operator `orderMax r` is an `r`-average. -/
theorem isIntervalAverage_orderMax {X : Type*} (r : X → X → Prop) [IsLinearOrder X r]
    {n : ℕ} [NeZero n] : IsIntervalAverage r (orderMax r (n := n)) := by
  have heq : (orderMax r (n := n)) = orderSup r := funext (fun a ↦ (orderSup_eq_orderMax r a).symm)
  rw [heq]
  exact isIntervalAverage_orderSup r

/-- The componentwise lattice infimum `latticeInf` is a `latticeLe`-average. -/
theorem isIntervalAverage_latticeInf {n : ℕ} [NeZero n] :
    IsIntervalAverage latticeLe (latticeInf (n := n)) := by
  have heq : (latticeInf (n := n)) = orderInf latticeLe :=
    funext fun a ↦ (orderInf_latticeLe_eq_latticeInf a).symm
  rw [heq]; exact isIntervalAverage_orderInf latticeLe

/-- The componentwise lattice supremum `latticeSup` is a `latticeLe`-average. -/
theorem isIntervalAverage_latticeSup {n : ℕ} [NeZero n] :
    IsIntervalAverage latticeLe (latticeSup (n := n)) := by
  have heq : (latticeSup (n := n)) = orderSup latticeLe :=
    funext fun a ↦ (orderSup_latticeLe_eq_latticeSup a).symm
  rw [heq]; exact isIntervalAverage_orderSup latticeLe

private lemma realMin_update_const {n : ℕ} [NeZero n] (hn : 2 ≤ n) (c x : ℝ) :
    realMin (Function.update (fun _ : Fin n ↦ c) ⟨n - 1, by omega⟩ x) = min c x := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let iₙ : Fin n := ⟨n - 1, by omega⟩
  have hne : i₀ ≠ iₙ := fun h ↦ by have := congrArg Fin.val h; dsimp [i₀, iₙ] at this; omega
  let f : Fin n → ℝ := Function.update (fun _ : Fin n ↦ c) iₙ x
  change Finset.univ.inf' Finset.univ_nonempty f = min c x
  refine le_antisymm ?_ ?_
  · refine le_min ?_ ?_
    · have h0 : Finset.univ.inf' Finset.univ_nonempty f ≤ f i₀ :=
        Finset.inf'_le f (Finset.mem_univ i₀)
      have hf0 : f i₀ = c := by simp [f, Function.update_of_ne hne]
      rwa [hf0] at h0
    · have hn' : Finset.univ.inf' Finset.univ_nonempty f ≤ f iₙ :=
        Finset.inf'_le f (Finset.mem_univ iₙ)
      have hfn : f iₙ = x := by simp [f]
      rwa [hfn] at hn'
  · rw [Finset.le_inf'_iff]
    intro j _
    by_cases hj : j = iₙ
    · have hfn : f j = x := by simp [f, hj]
      rw [hfn]; exact min_le_right c x
    · have hfj : f j = c := by simp [f, Function.update_of_ne hj]
      rw [hfj]; exact min_le_left c x

private lemma realMax_update_const {n : ℕ} [NeZero n] (hn : 2 ≤ n) (c x : ℝ) :
    realMax (Function.update (fun _ : Fin n ↦ c) ⟨n - 1, by omega⟩ x) = max c x := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let iₙ : Fin n := ⟨n - 1, by omega⟩
  have hne : i₀ ≠ iₙ := fun h ↦ by have := congrArg Fin.val h; dsimp [i₀, iₙ] at this; omega
  let f : Fin n → ℝ := Function.update (fun _ : Fin n ↦ c) iₙ x
  change Finset.univ.sup' Finset.univ_nonempty f = max c x
  refine le_antisymm ?_ ?_
  · rw [Finset.sup'_le_iff]
    intro j _
    by_cases hj : j = iₙ
    · have hfn : f j = x := by simp [f, hj]
      rw [hfn]; exact le_max_right c x
    · have hfj : f j = c := by simp [f, Function.update_of_ne hj]
      rw [hfj]; exact le_max_left c x
  · refine max_le ?_ ?_
    · have h0 : f i₀ ≤ Finset.univ.sup' Finset.univ_nonempty f :=
        Finset.le_sup' f (Finset.mem_univ i₀)
      have hf0 : f i₀ = c := by simp [f, Function.update_of_ne hne]
      rwa [hf0] at h0
    · have hn' : f iₙ ≤ Finset.univ.sup' Finset.univ_nonempty f :=
        Finset.le_sup' f (Finset.mem_univ iₙ)
      have hfn : f iₙ = x := by simp [f]
      rwa [hfn] at hn'

private lemma latticeInf_const_except_last {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (c x : NonemptyInterval ℝ) :
    let iₙ : Fin n := ⟨n - 1, by omega⟩
    latticeInf (Function.update (fun _ : Fin n ↦ c) iₙ x) =
      ⟨(min c.fst x.fst, min c.snd x.snd), min_le_min c.fst_le_snd x.fst_le_snd⟩ := by
  intro iₙ
  have hfst : (fun k : Fin n ↦ (Function.update (fun _ ↦ c) iₙ x k).fst) =
      Function.update (fun _ : Fin n ↦ c.fst) iₙ x.fst := by
    ext j; by_cases hj : j = iₙ <;> [subst hj; skip] <;> simp [*]
  have hsnd : (fun k : Fin n ↦ (Function.update (fun _ ↦ c) iₙ x k).snd) =
      Function.update (fun _ : Fin n ↦ c.snd) iₙ x.snd := by
    ext j; by_cases hj : j = iₙ <;> [subst hj; skip] <;> simp [*]
  ext
  · simp only [fst_latticeInf, hfst]; exact realMin_update_const hn c.fst x.fst
  · simp only [snd_latticeInf, hsnd]; exact realMin_update_const hn c.snd x.snd

private lemma latticeSup_const_except_last {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (c x : NonemptyInterval ℝ) :
    let iₙ : Fin n := ⟨n - 1, by omega⟩
    latticeSup (Function.update (fun _ : Fin n ↦ c) iₙ x) =
      ⟨(max c.fst x.fst, max c.snd x.snd), max_le_max c.fst_le_snd x.fst_le_snd⟩ := by
  intro iₙ
  have hfst : (fun k : Fin n ↦ (Function.update (fun _ ↦ c) iₙ x k).fst) =
      Function.update (fun _ : Fin n ↦ c.fst) iₙ x.fst := by
    ext j; by_cases hj : j = iₙ <;> [subst hj; skip] <;> simp [*]
  have hsnd : (fun k : Fin n ↦ (Function.update (fun _ ↦ c) iₙ x k).snd) =
      Function.update (fun _ : Fin n ↦ c.snd) iₙ x.snd := by
    ext j; by_cases hj : j = iₙ <;> [subst hj; skip] <;> simp [*]
  ext
  · simp only [fst_latticeSup, hfst]; exact realMax_update_const hn c.fst x.fst
  · simp only [snd_latticeSup, hsnd]; exact realMax_update_const hn c.snd x.snd

/-- For every arity `n ≥ 2` and every admissible parameter pair `α, β ∈ [0, 1]` with `α ≠ β`, the
lattice infimum operator `latticeInf` is not `alphaBetaLe α β`-increasing. -/
theorem not_isOrderIncreasing_latticeInf_alphaBetaLe {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {α β : ℝ} (hα : α ∈ Set.Icc 0 1) (hβ : β ∈ Set.Icc 0 1) (hne : α ≠ β) :
    ¬ IsOrderIncreasing (alphaBetaLe α β) (latticeInf (n := n)) := by
  intro hinc
  let _ := isLinearOrder_alphaBetaLe hne
  let iₙ : Fin n := ⟨n - 1, by omega⟩
  rcases hα with ⟨hα0, hα1⟩; rcases hβ with ⟨hβ0, hβ1⟩
  rcases hα1.lt_or_eq with hαlt1 | rfl
  · rcases hα0.lt_or_eq with hαpos | hαeq0
    · let d : ℝ := 1
      let b : ℝ := 1 + (1 - α) / (4 * α)
      have hb_pos : 0 < (1 - α) / (4 * α) := div_pos (by linarith) (by linarith)
      have hdb : d < b := by dsimp [d, b]; linarith
      let c : NonemptyInterval ℝ := ⟨(0, b + d), by dsimp [d]; linarith⟩
      let x : NonemptyInterval ℝ := ⟨(0, b), by dsimp [d]; linarith⟩
      let y : NonemptyInterval ℝ := ⟨(1 / 2, d), by dsimp [d]; norm_num⟩
      have hxy : alphaBetaLe α β x y := by
        rw [alphaBetaLe_iff, pairLexLe_iff]; left
        simp only [atanassovK_apply, x, y, b, d]
        have hmul : α * ((1 - α) / (4 * α)) = (1 - α) / 4 := by field_simp
        linarith
      let tup := Function.update (fun _ : Fin n ↦ c) iₙ x
      have hstep := hinc tup iₙ y (by simpa [tup] using hxy)
      have hupd : Function.update tup iₙ y = Function.update (fun _ : Fin n ↦ c) iₙ y := by
        simp [tup]
      rw [hupd, latticeInf_const_except_last hn c x, latticeInf_const_except_last hn c y] at hstep
      have hminx : min c.fst x.fst = 0 ∧ min c.snd x.snd = b :=
        ⟨min_eq_left le_rfl, min_eq_right (by dsimp [c, x, d]; linarith)⟩
      have hminy : min c.fst y.fst = 0 ∧ min c.snd y.snd = d :=
        ⟨min_eq_left (by norm_num [c, y]), min_eq_right (by dsimp [c, y, d]; linarith)⟩
      rcases hstep with hlt | ⟨heq, _⟩
      · simp only [atanassovK_apply, hminx.1, hminx.2, hminy.1, hminy.2] at hlt
        nlinarith
      · simp only [atanassovK_apply, hminx.1, hminx.2, hminy.1, hminy.2] at heq
        nlinarith
    · have hβpos : 0 < β := lt_of_le_of_ne hβ0 (hαeq0 ▸ hne)
      let c : NonemptyInterval ℝ := ⟨(0, 3), by norm_num⟩
      let x : NonemptyInterval ℝ := ⟨(0, 2), by norm_num⟩
      let y : NonemptyInterval ℝ := ⟨(1 / 2, 1), by norm_num⟩
      have hxy : alphaBetaLe α β x y := by
        rw [alphaBetaLe_iff, pairLexLe_iff]; left
        simp only [atanassovK_apply, ← hαeq0, x, y]; norm_num
      let tup := Function.update (fun _ : Fin n ↦ c) iₙ x
      have hstep := hinc tup iₙ y (by simpa [tup] using hxy)
      have hupd : Function.update tup iₙ y = Function.update (fun _ : Fin n ↦ c) iₙ y := by
        simp [tup]
      rw [hupd, latticeInf_const_except_last hn c x, latticeInf_const_except_last hn c y] at hstep
      have hminx : min c.fst x.fst = 0 ∧ min c.snd x.snd = 2 := by norm_num [c, x]
      have hminy : min c.fst y.fst = 0 ∧ min c.snd y.snd = 1 := by norm_num [c, y]
      rcases hstep with hlt | ⟨_, hle⟩
      · simp only [atanassovK_apply, ← hαeq0, hminx.1, hminx.2, hminy.1, hminy.2] at hlt
        norm_num at hlt
      · simp only [atanassovK_apply, hminx.1, hminx.2, hminy.1, hminy.2] at hle
        nlinarith
  · have hβlt1 : β < 1 := lt_of_le_of_ne hβ1 hne.symm
    let c : NonemptyInterval ℝ := ⟨(1 / 4, 3 / 4), by norm_num⟩
    let x : NonemptyInterval ℝ := ⟨(1 / 2, 1), by norm_num⟩
    let y : NonemptyInterval ℝ := ⟨(0, 2), by norm_num⟩
    have hxy : alphaBetaLe 1 β x y := by
      rw [alphaBetaLe_iff, pairLexLe_iff]; left
      simp only [atanassovK_apply, x, y]; norm_num
    let tup := Function.update (fun _ : Fin n ↦ c) iₙ x
    have hstep := hinc tup iₙ y (by simpa [tup] using hxy)
    have hupd : Function.update tup iₙ y = Function.update (fun _ : Fin n ↦ c) iₙ y := by
      simp [tup]
    rw [hupd, latticeInf_const_except_last hn c x, latticeInf_const_except_last hn c y] at hstep
    have hminx : min c.fst x.fst = 1 / 4 ∧ min c.snd x.snd = 3 / 4 := by norm_num [c, x]
    have hminy : min c.fst y.fst = 0 ∧ min c.snd y.snd = 3 / 4 := by norm_num [c, y]
    rcases hstep with hlt | ⟨_, hle⟩
    · simp only [atanassovK_apply, hminx.1, hminx.2, hminy.1, hminy.2] at hlt
      norm_num at hlt
    · simp only [atanassovK_apply, hminx.1, hminx.2, hminy.1, hminy.2] at hle
      nlinarith

/-- For every arity `n ≥ 2` and `α, β ∈ [0, 1]` with `α ≠ β`, `latticeInf` is not an
`alphaBetaLe α β`-average. -/
theorem not_isIntervalAverage_latticeInf_alphaBetaLe {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {α β : ℝ} (hα : α ∈ Set.Icc 0 1) (hβ : β ∈ Set.Icc 0 1) (hne : α ≠ β) :
    ¬ IsIntervalAverage (alphaBetaLe α β) (latticeInf (n := n)) :=
  fun h ↦ not_isOrderIncreasing_latticeInf_alphaBetaLe hn hα hβ hne h.2

/-- For every arity `n ≥ 2` and every admissible parameter pair `α, β ∈ [0, 1]` with `α ≠ β`, the
lattice supremum operator `latticeSup` is not `alphaBetaLe α β`-increasing. -/
theorem not_isOrderIncreasing_latticeSup_alphaBetaLe {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {α β : ℝ} (hα : α ∈ Set.Icc 0 1) (hβ : β ∈ Set.Icc 0 1) (hne : α ≠ β) :
    ¬ IsOrderIncreasing (alphaBetaLe α β) (latticeSup (n := n)) := by
  intro hinc
  let iₙ : Fin n := ⟨n - 1, by omega⟩
  rcases hα with ⟨hα0, hα1⟩; rcases hβ with ⟨hβ0, hβ1⟩
  rcases hα0.lt_or_eq with hαpos | hαeq0
  · rcases hα1.lt_or_eq with hαlt1 | rfl
    · let a_val : ℝ := min (1 / 3 : ℝ) (α / (4 * (1 - α)))
      have ha_pos : 0 < a_val := lt_min (by norm_num) (div_pos hαpos (by linarith))
      have ha_le1 : a_val ≤ 1 / 3 := min_le_left _ _
      have ha_le2 : a_val ≤ α / (4 * (1 - α)) := min_le_right _ _
      let c : NonemptyInterval ℝ := ⟨(0, 1), by norm_num⟩
      let x : NonemptyInterval ℝ := ⟨(a_val, 1 / 2), by linarith⟩
      let y : NonemptyInterval ℝ := ⟨(0, 1), by norm_num⟩
      have hxy : alphaBetaLe α β x y := by
        rw [alphaBetaLe_iff, pairLexLe_iff]; left
        simp only [atanassovK_apply, x, y]
        have hmul : (1 - α) * a_val ≤ (1 - α) * (α / (4 * (1 - α))) :=
          mul_le_mul_of_nonneg_left ha_le2 (by linarith)
        have hsimp : (1 - α) * (α / (4 * (1 - α))) = α / 4 := by
          have h1 : 1 - α ≠ 0 := by linarith
          field_simp
        linarith
      let tup := Function.update (fun _ : Fin n ↦ c) iₙ x
      have hstep := hinc tup iₙ y (by simpa [tup] using hxy)
      have hupd : Function.update tup iₙ y = Function.update (fun _ : Fin n ↦ c) iₙ y := by
        simp [tup]
      rw [hupd, latticeSup_const_except_last hn c x, latticeSup_const_except_last hn c y] at hstep
      have hmaxx : max c.fst x.fst = a_val ∧ max c.snd x.snd = 1 :=
        ⟨max_eq_right ha_pos.le, max_eq_left (by norm_num [c, x])⟩
      have hmaxy : max c.fst y.fst = 0 ∧ max c.snd y.snd = 1 := by norm_num [c, y]
      rcases hstep with hlt | ⟨heq, _⟩
      · simp only [atanassovK_apply, hmaxx.1, hmaxx.2, hmaxy.1, hmaxy.2] at hlt
        nlinarith
      · simp only [atanassovK_apply, hmaxx.1, hmaxx.2, hmaxy.1, hmaxy.2] at heq
        nlinarith
    · have hβlt1 : β < 1 := lt_of_le_of_ne hβ1 hne.symm
      let c : NonemptyInterval ℝ := ⟨(0, 2), by norm_num⟩
      let x : NonemptyInterval ℝ := ⟨(1, 1), by norm_num⟩
      let y : NonemptyInterval ℝ := ⟨(0, 2), by norm_num⟩
      have hxy : alphaBetaLe 1 β x y := by
        rw [alphaBetaLe_iff, pairLexLe_iff]; left
        simp only [atanassovK_apply, x, y]; norm_num
      let tup := Function.update (fun _ : Fin n ↦ c) iₙ x
      have hstep := hinc tup iₙ y (by simpa [tup] using hxy)
      have hupd : Function.update tup iₙ y = Function.update (fun _ : Fin n ↦ c) iₙ y := by
        simp [tup]
      rw [hupd, latticeSup_const_except_last hn c x, latticeSup_const_except_last hn c y] at hstep
      have hmaxx : max c.fst x.fst = 1 ∧ max c.snd x.snd = 2 := by norm_num [c, x]
      have hmaxy : max c.fst y.fst = 0 ∧ max c.snd y.snd = 2 := by norm_num [c, y]
      rcases hstep with hlt | ⟨_, hle⟩
      · simp only [atanassovK_apply, hmaxx.1, hmaxx.2, hmaxy.1, hmaxy.2] at hlt
        norm_num at hlt
      · simp only [atanassovK_apply, hmaxx.1, hmaxx.2, hmaxy.1, hmaxy.2] at hle
        nlinarith
  · have hβpos : 0 < β := lt_of_le_of_ne hβ0 (hαeq0 ▸ hne)
    let c : NonemptyInterval ℝ := ⟨(1, 2), by norm_num⟩
    let x : NonemptyInterval ℝ := ⟨(0, 3), by norm_num⟩
    let y : NonemptyInterval ℝ := ⟨(1, 2), by norm_num⟩
    have hxy : alphaBetaLe α β x y := by
      rw [alphaBetaLe_iff, pairLexLe_iff]; left
      simp only [atanassovK_apply, ← hαeq0, x, y]; norm_num
    let tup := Function.update (fun _ : Fin n ↦ c) iₙ x
    have hstep := hinc tup iₙ y (by simpa [tup] using hxy)
    have hupd : Function.update tup iₙ y = Function.update (fun _ : Fin n ↦ c) iₙ y := by
      simp [tup]
    rw [hupd, latticeSup_const_except_last hn c x, latticeSup_const_except_last hn c y] at hstep
    have hmaxx : max c.fst x.fst = 1 ∧ max c.snd x.snd = 3 := by norm_num [c, x]
    have hmaxy : max c.fst y.fst = 1 ∧ max c.snd y.snd = 2 := by norm_num [c, y]
    rcases hstep with hlt | ⟨_, hle⟩
    · simp only [atanassovK_apply, ← hαeq0, hmaxx.1, hmaxx.2, hmaxy.1, hmaxy.2] at hlt
      norm_num at hlt
    · simp only [atanassovK_apply, hmaxx.1, hmaxx.2, hmaxy.1, hmaxy.2] at hle
      nlinarith

/-- For every arity `n ≥ 2` and `α, β ∈ [0, 1]` with `α ≠ β`, `latticeSup` is not an
`alphaBetaLe α β`-average. -/
theorem not_isIntervalAverage_latticeSup_alphaBetaLe {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {α β : ℝ} (hα : α ∈ Set.Icc 0 1) (hβ : β ∈ Set.Icc 0 1) (hne : α ≠ β) :
    ¬ IsIntervalAverage (alphaBetaLe α β) (latticeSup (n := n)) :=
  fun h ↦ not_isOrderIncreasing_latticeSup_alphaBetaLe hn hα hβ hne h.2

end Papers.arxiv_2610_30138
