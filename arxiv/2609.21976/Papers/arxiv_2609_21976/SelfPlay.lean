module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashkan Soleymani, Georgios Piliouras,
   "Multiplicative Optimism for Constant Regret in Games", arXiv:2609.21976 (v1),
   https://arxiv.org/abs/2609.21976v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_21976.Movement
public import PaperLib.Optimization.GameTheory.CoarseCorrelatedEquilibrium

import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hellinger Comparison, Self-Play Regret Bound, and Coarse Correlated Equilibrium Guarantee

This module formalizes the Hellinger expectation and product-distribution comparisons, the
self-play prediction-error bound, the uniform squared Hellinger path-length and potential bounds,
the constant individual external regret guarantee, and the empirical time-average coarse
correlated equilibrium guarantee for **Multiplicatively Optimistic Regret Matching** (`MORM`)
under standard Lean axioms:

- **Hellinger distance and expectation differences**:
  `Papers.arxiv_2609_21976.sum_abs_weights_sub_le_two_norm_sqrtSimplex`,
  `Papers.arxiv_2609_21976.abs_expectation_sub_le_two_norm_sqrtSimplex`, and
  `Papers.arxiv_2609_21976.abs_expectation_sub_le_norm_sqrtSimplex`.
- **Hellinger distance between product distributions**:
  `Papers.arxiv_2609_21976.norm_sqrtSimplex_productStdSimplex_sub_sq_le` and
  `Papers.arxiv_2609_21976.abs_expectation_productStdSimplex_sub_le`.
- **Prediction error and potential-movement inequality under self-play**:
  `Papers.arxiv_2609_21976.norm_centeredUtility_actionPayoff_sub_sq_le`,
  `Papers.arxiv_2609_21976.selfPlay_prediction_error_bound`,
  `Papers.arxiv_2609_21976.sum_norm_selfPlayCenteredUtil_sub_sq_le`, and
  `Papers.arxiv_2609_21976.selfPlay_potential_movement_inequality`.
- **Path length and constant individual regret in finite-game self-play**:
  `Papers.arxiv_2609_21976.selfPlay_path_length_and_potential`,
  `Papers.arxiv_2609_21976.selfPlay_individual_regret`, and
  `Papers.arxiv_2609_21976.selfPlay_cumulative_payoff_sub_le`.
- **Empirical time-average coarse correlated equilibrium guarantee**:
  `Papers.arxiv_2609_21976.selfPlayEmpiricalJoint`,
  `Papers.arxiv_2609_21976.selfPlay_isEpsCoarseCorrelatedEquilibrium`, and
  `Papers.arxiv_2609_21976.selfPlay_empirical_deviation_le`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2609.21976v1`):
- Section 2.3: Corollary `\label{cor:cce}` (`\eqref{eq:average}`).
- Section 4.5: Lemma `\label{lem:game}` and potential-movement
  inequality `\eqref{eq:self-play}`.
- Section 4.6: Proposition `\label{prop:closure}` and Theorem
  `\label{thm:self-play}`.
- Section 4.7: Corollary `\label{cor:cce}`.
- Appendix D.1: Lemma `\label{lem:expectation-comparison}`
  (`\eqref{eq:root-tv}`).
- Appendix D.2: Lemma `\label{lem:product-comparison}`
  (`\eqref{eq:product}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_21976

open Finset Real

/-! ### Hellinger Distance and Differences of Expectations -/

section ExpectationComparison

/-- Total-variation $\ell_1$ distance between two simplex distributions is bounded by twice the
$\ell_2$ distance between their coordinatewise square roots:
$\|\vec{x} - \vec{y}\|_1 \le 2 \|\sqrt{\vec{x}} - \sqrt{\vec{y}}\|_2$. -/
theorem sum_abs_weights_sub_le_two_norm_sqrtSimplex {A : Type*} [Fintype A]
    (x y : Convexity.StdSimplex ℝ A) :
    ∑ a, |x.weights a - y.weights a| ≤ 2 * ‖sqrtSimplex x - sqrtSimplex y‖ := by
  have hfac : ∀ a : A,
      |x.weights a - y.weights a| =
        |Real.sqrt (x.weights a) - Real.sqrt (y.weights a)| *
          (Real.sqrt (x.weights a) + Real.sqrt (y.weights a)) := by
    intro a
    have hx := Real.sq_sqrt (x.weights_nonneg a)
    have hy := Real.sq_sqrt (y.weights_nonneg a)
    have hsum_nn : 0 ≤ Real.sqrt (x.weights a) + Real.sqrt (y.weights a) :=
      add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    calc
      |x.weights a - y.weights a|
        = |(Real.sqrt (x.weights a) - Real.sqrt (y.weights a)) *
            (Real.sqrt (x.weights a) + Real.sqrt (y.weights a))| := by
            congr 1
            nlinarith
      _ = |Real.sqrt (x.weights a) - Real.sqrt (y.weights a)| *
            (Real.sqrt (x.weights a) + Real.sqrt (y.weights a)) := by
            rw [abs_mul, abs_of_nonneg hsum_nn]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun a : A ↦ |Real.sqrt (x.weights a) - Real.sqrt (y.weights a)|)
    (fun a : A ↦ Real.sqrt (x.weights a) + Real.sqrt (y.weights a))
  have hdiff_sq :
      (∑ a : A, |Real.sqrt (x.weights a) - Real.sqrt (y.weights a)| ^ 2) =
        ‖sqrtSimplex x - sqrtSimplex y‖ ^ 2 := by
    rw [norm_sqrtSimplex_sub_sq]
    exact Finset.sum_congr rfl fun a _ ↦ sq_abs _
  have hsum_norm : ‖sqrtSimplex x + sqrtSimplex y‖ ≤ 2 := by
    calc
      ‖sqrtSimplex x + sqrtSimplex y‖ ≤ ‖sqrtSimplex x‖ + ‖sqrtSimplex y‖ := norm_add_le _ _
      _ = 2 := by rw [norm_sqrtSimplex, norm_sqrtSimplex]; norm_num
  have hsum_sq :
      (∑ a : A, (Real.sqrt (x.weights a) + Real.sqrt (y.weights a)) ^ 2) ≤ 4 := by
    have heq :
        ‖sqrtSimplex x + sqrtSimplex y‖ ^ 2 =
          ∑ a : A, (Real.sqrt (x.weights a) + Real.sqrt (y.weights a)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [PiLp.add_apply, sqrtSimplex_apply, sqrtSimplex_apply, Real.norm_eq_abs, sq_abs]
    nlinarith [norm_nonneg (sqrtSimplex x + sqrtSimplex y)]
  have hsq_le :
      (∑ a : A, |x.weights a - y.weights a|) ^ 2 ≤ (2 * ‖sqrtSimplex x - sqrtSimplex y‖) ^ 2 := by
    simp_rw [hfac]
    calc
      (∑ a : A, |Real.sqrt (x.weights a) - Real.sqrt (y.weights a)| *
          (Real.sqrt (x.weights a) + Real.sqrt (y.weights a))) ^ 2
        ≤ (∑ a : A, |Real.sqrt (x.weights a) - Real.sqrt (y.weights a)| ^ 2) *
            ∑ a : A, (Real.sqrt (x.weights a) + Real.sqrt (y.weights a)) ^ 2 := hcs
      _ = ‖sqrtSimplex x - sqrtSimplex y‖ ^ 2 *
            ∑ a : A, (Real.sqrt (x.weights a) + Real.sqrt (y.weights a)) ^ 2 := by
            rw [hdiff_sq]
      _ ≤ ‖sqrtSimplex x - sqrtSimplex y‖ ^ 2 * 4 :=
            mul_le_mul_of_nonneg_left hsum_sq (sq_nonneg _)
      _ = (2 * ‖sqrtSimplex x - sqrtSimplex y‖) ^ 2 := by ring
  have hnn_lhs : 0 ≤ ∑ a : A, |x.weights a - y.weights a| :=
    Finset.sum_nonneg fun a _ ↦ abs_nonneg _
  have hnn_rhs : 0 ≤ 2 * ‖sqrtSimplex x - sqrtSimplex y‖ := by positivity
  nlinarith

/-- Expectation difference of any function $g : A \to [-1, 1]$ under two simplex distributions is
bounded by $2 \|\sqrt{\vec{x}} - \sqrt{\vec{y}}\|_2$. -/
theorem abs_expectation_sub_le_two_norm_sqrtSimplex {A : Type*} [Fintype A]
    (x y : Convexity.StdSimplex ℝ A) {g : A → ℝ}
    (hg : ∀ a, g a ∈ Set.Icc (-1 : ℝ) 1) :
    |(∑ a, x.weights a * g a) - ∑ a, y.weights a * g a| ≤
      2 * ‖sqrtSimplex x - sqrtSimplex y‖ := by
  have hsub :
      (∑ a, x.weights a * g a) - ∑ a, y.weights a * g a =
        ∑ a, (x.weights a - y.weights a) * g a := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ (sub_mul _ _ _).symm
  rw [hsub]
  calc
    |∑ a, (x.weights a - y.weights a) * g a|
      ≤ ∑ a, |(x.weights a - y.weights a) * g a| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ a, |x.weights a - y.weights a| * |g a| :=
        Finset.sum_congr rfl fun a _ ↦ abs_mul _ _
    _ ≤ ∑ a, |x.weights a - y.weights a| * 1 :=
        Finset.sum_le_sum fun a _ ↦
          mul_le_mul_of_nonneg_left (abs_le.mpr (hg a)) (abs_nonneg _)
    _ = ∑ a, |x.weights a - y.weights a| := by simp
    _ ≤ 2 * ‖sqrtSimplex x - sqrtSimplex y‖ :=
        sum_abs_weights_sub_le_two_norm_sqrtSimplex x y

/-- Expectation difference of any function $g : A \to [0, 1]$ under two simplex distributions is
bounded by $\|\sqrt{\vec{x}} - \sqrt{\vec{y}}\|_2$ via centering by $1/2$. -/
theorem abs_expectation_sub_le_norm_sqrtSimplex {A : Type*} [Fintype A]
    (x y : Convexity.StdSimplex ℝ A) {g : A → ℝ}
    (hg : ∀ a, g a ∈ Set.Icc (0 : ℝ) 1) :
    |(∑ a, x.weights a * g a) - ∑ a, y.weights a * g a| ≤
      ‖sqrtSimplex x - sqrtSimplex y‖ := by
  have hzero : ∑ a, (x.weights a - y.weights a) = 0 := by
    rw [Finset.sum_sub_distrib, x.total_of_fintype, y.total_of_fintype, sub_self]
  have hshift :
      (∑ a, x.weights a * g a) - ∑ a, y.weights a * g a =
        ∑ a, (x.weights a - y.weights a) * (g a - 1 / 2) := by
    calc
      (∑ a, x.weights a * g a) - ∑ a, y.weights a * g a
        = (∑ a, (x.weights a - y.weights a) * g a) -
            (1 / 2 : ℝ) * ∑ a, (x.weights a - y.weights a) := by
            rw [hzero, mul_zero, sub_zero, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun a _ ↦ (sub_mul _ _ _).symm
      _ = ∑ a, (x.weights a - y.weights a) * (g a - 1 / 2) := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun a _ ↦ by ring
  rw [hshift]
  calc
    |∑ a, (x.weights a - y.weights a) * (g a - 1 / 2)|
      ≤ ∑ a, |(x.weights a - y.weights a) * (g a - 1 / 2)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ a, |x.weights a - y.weights a| * |g a - 1 / 2| :=
        Finset.sum_congr rfl fun a _ ↦ abs_mul _ _
    _ ≤ ∑ a, |x.weights a - y.weights a| * (1 / 2) := by
        refine Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [abs_le]
        constructor <;> linarith [(hg a).1, (hg a).2]
    _ = (1 / 2 : ℝ) * ∑ a, |x.weights a - y.weights a| := by
        rw [← Finset.sum_mul, mul_comm]
    _ ≤ (1 / 2 : ℝ) * (2 * ‖sqrtSimplex x - sqrtSimplex y‖) :=
        mul_le_mul_of_nonneg_left (sum_abs_weights_sub_le_two_norm_sqrtSimplex x y)
          (by positivity)
    _ = ‖sqrtSimplex x - sqrtSimplex y‖ := by ring

end ExpectationComparison

/-! ### Hellinger Distance between Product Distributions -/

section ProductComparison

/-- Squared $\ell_2$ square-root distance equals $2(1 - \sum_a \sqrt{x[a] y[a]})$. -/
private lemma norm_sqrtSimplex_sub_sq_eq_two_mul_one_sub {A : Type*} [Fintype A]
    (x y : Convexity.StdSimplex ℝ A) :
    ‖sqrtSimplex x - sqrtSimplex y‖ ^ 2 =
      2 * (1 - ∑ a, Real.sqrt (x.weights a * y.weights a)) := by
  rw [norm_sqrtSimplex_sub_sq]
  have hterm : ∀ a : A,
      (Real.sqrt (x.weights a) - Real.sqrt (y.weights a)) ^ 2 =
        x.weights a + y.weights a - 2 * Real.sqrt (x.weights a * y.weights a) := by
    intro a
    have hx := Real.sq_sqrt (x.weights_nonneg a)
    have hy := Real.sq_sqrt (y.weights_nonneg a)
    rw [Real.sqrt_mul (x.weights_nonneg a)]
    nlinarith
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    x.total_of_fintype, y.total_of_fintype]
  ring

/-- The Bhattacharyya overlap $\sum_a \sqrt{x[a] y[a]}$ of two simplex distributions lies in
$[0, 1]$. -/
private lemma sum_sqrt_weights_mul_mem_Icc {A : Type*} [Fintype A]
    (x y : Convexity.StdSimplex ℝ A) :
    (∑ a, Real.sqrt (x.weights a * y.weights a)) ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨Finset.sum_nonneg fun a _ ↦ Real.sqrt_nonneg _, ?_⟩
  have hnn : 0 ≤ ‖sqrtSimplex x - sqrtSimplex y‖ ^ 2 := sq_nonneg _
  rw [norm_sqrtSimplex_sub_sq_eq_two_mul_one_sub] at hnn
  linarith

/-- Square root of a finite product of nonnegative reals equals the product of square roots. -/
private lemma sqrt_prod_of_nonneg {J : Type*} (s : Finset J) {f : J → ℝ}
    (hf : ∀ j ∈ s, 0 ≤ f j) :
    Real.sqrt (∏ j ∈ s, f j) = ∏ j ∈ s, Real.sqrt (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j₀ s hj₀ ih =>
      rw [Finset.prod_insert hj₀, Finset.prod_insert hj₀,
        Real.sqrt_mul (hf j₀ (Finset.mem_insert_self j₀ s)),
        ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))]

/-- Subadditivity $1 - \prod_{j \in s} h_j \le \sum_{j \in s} (1 - h_j)$ together with
$\prod_{j \in s} h_j \le 1$ for factors $h_j \in [0, 1]$. -/
private lemma prod_le_one_and_one_sub_prod_le_sum {J : Type*} (s : Finset J) {h : J → ℝ}
    (hh : ∀ j ∈ s, h j ∈ Set.Icc (0 : ℝ) 1) :
    ∏ j ∈ s, h j ≤ 1 ∧ 1 - ∏ j ∈ s, h j ≤ ∑ j ∈ s, (1 - h j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j₀ s hj₀ ih =>
      have hj₀_mem := hh j₀ (Finset.mem_insert_self j₀ s)
      have hs_mem : ∀ j ∈ s, h j ∈ Set.Icc (0 : ℝ) 1 :=
        fun j hj ↦ hh j (Finset.mem_insert_of_mem hj)
      have hprod_nn : 0 ≤ ∏ j ∈ s, h j :=
        Finset.prod_nonneg fun j hj ↦ (hs_mem j hj).1
      obtain ⟨hprod_le, hih⟩ := ih hs_mem
      rw [Finset.prod_insert hj₀, Finset.sum_insert hj₀]
      exact ⟨by nlinarith [hj₀_mem.1, hj₀_mem.2], by nlinarith [hj₀_mem.1, hj₀_mem.2]⟩

/-- Squared $\ell_2$ square-root distance between independent product distributions is at most the
sum of squared $\ell_2$ square-root distances between their coordinate factors:
$\|\sqrt{\bigotimes_j \vec{x}_j} - \sqrt{\bigotimes_j \vec{y}_j}\|_2^2 \le
\sum_j \|\sqrt{\vec{x}_j} - \sqrt{\vec{y}_j}\|_2^2$, including the empty index set. -/
theorem norm_sqrtSimplex_productStdSimplex_sub_sq_le {J : Type*} [Fintype J]
    [DecidableEq J] {B : J → Type*} [∀ j, Fintype (B j)]
    (x y : ∀ j, Convexity.StdSimplex ℝ (B j)) :
    ‖sqrtSimplex (GameTheory.productStdSimplex x) -
        sqrtSimplex (GameTheory.productStdSimplex y)‖ ^ 2 ≤
      ∑ j, ‖sqrtSimplex (x j) - sqrtSimplex (y j)‖ ^ 2 := by
  let h : J → ℝ := fun j ↦ ∑ b : B j, Real.sqrt ((x j).weights b * (y j).weights b)
  have hoverlap :
      (∑ s : (∀ j, B j),
          Real.sqrt ((GameTheory.productStdSimplex x).weights s *
            (GameTheory.productStdSimplex y).weights s)) =
        ∏ j, h j := by
    calc
      (∑ s : (∀ j, B j),
          Real.sqrt ((GameTheory.productStdSimplex x).weights s *
            (GameTheory.productStdSimplex y).weights s))
        = ∑ s : (∀ j, B j), ∏ j, Real.sqrt ((x j).weights (s j) * (y j).weights (s j)) := by
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [GameTheory.weights_productStdSimplex_apply,
              GameTheory.weights_productStdSimplex_apply, ← Finset.prod_mul_distrib]
            exact sqrt_prod_of_nonneg Finset.univ fun j _ ↦
              mul_nonneg ((x j).weights_nonneg _) ((y j).weights_nonneg _)
      _ = ∏ j, h j :=
            (Fintype.prod_sum fun j b ↦ Real.sqrt ((x j).weights b * (y j).weights b)).symm
  rw [norm_sqrtSimplex_sub_sq_eq_two_mul_one_sub, hoverlap]
  have hrhs :
      (∑ j, ‖sqrtSimplex (x j) - sqrtSimplex (y j)‖ ^ 2) = 2 * ∑ j, (1 - h j) := by
    simp_rw [norm_sqrtSimplex_sub_sq_eq_two_mul_one_sub, ← Finset.mul_sum]
    rfl
  rw [hrhs]
  exact mul_le_mul_of_nonneg_left
    ((prod_le_one_and_one_sub_prod_le_sum Finset.univ
      fun j _ ↦ sum_sqrt_weights_mul_mem_Icc (x j) (y j)).2)
    (by positivity)

/-- Expectation difference of any function $g : (\prod_j B_j) \to [-1, 1]$ under two product
distributions is bounded by $2 (\sum_j \|\sqrt{\vec{x}_j} - \sqrt{\vec{y}_j}\|_2^2)^{1/2}$. -/
theorem abs_expectation_productStdSimplex_sub_le {J : Type*} [Fintype J]
    [DecidableEq J] {B : J → Type*} [∀ j, Fintype (B j)]
    (x y : ∀ j, Convexity.StdSimplex ℝ (B j))
    {g : (∀ j, B j) → ℝ} (hg : ∀ s, g s ∈ Set.Icc (-1 : ℝ) 1) :
    |(∑ s, (GameTheory.productStdSimplex x).weights s * g s) -
        ∑ s, (GameTheory.productStdSimplex y).weights s * g s| ≤
      2 * Real.sqrt (∑ j, ‖sqrtSimplex (x j) - sqrtSimplex (y j)‖ ^ 2) := by
  have h1 := abs_expectation_sub_le_two_norm_sqrtSimplex
    (GameTheory.productStdSimplex x) (GameTheory.productStdSimplex y) hg
  have h2 :
      ‖sqrtSimplex (GameTheory.productStdSimplex x) -
          sqrtSimplex (GameTheory.productStdSimplex y)‖ ≤
        Real.sqrt (∑ j, ‖sqrtSimplex (x j) - sqrtSimplex (y j)‖ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt (norm_sqrtSimplex_productStdSimplex_sub_sq_le x y)
  linarith

end ProductComparison

/-! ### Prediction Error and Potential-Movement Inequality under Self-Play -/

section SelfPlayPredictionError

/-- Extend player $i$'s action $a \in A_i$ and an opponent profile
$s_{-i} \in \prod_{j \ne i} A_j$ to a full pure-action profile in $\prod_j A_j$. -/
private def extendOppProfile {ι : Type*} [DecidableEq ι] {A : ι → Type*}
    (i : ι) (a : A i) (sOpp : ∀ j : {j : ι // j ≠ i}, A j.1) (j : ι) : A j :=
  if h : j = i then h ▸ a else sOpp ⟨j, h⟩

/-- Coordinate `actionPayoff u i z a` equals player $i$'s expected payoff against the opponents'
product distribution $\bigotimes_{j \ne i} z_j$. -/
private lemma actionPayoff_eq_sum_productStdSimplex_opp
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    (u : ι → (∀ j, A j) → ℝ) (i : ι) (z : ∀ j, Convexity.StdSimplex ℝ (A j)) (a : A i) :
    actionPayoff u i z a =
      ∑ sOpp : (∀ j : {j : ι // j ≠ i}, A j.1),
        (GameTheory.productStdSimplex (fun j : {j : ι // j ≠ i} ↦ z j.1)).weights sOpp *
          u i (extendOppProfile i a sOpp) := by
  classical
  rw [actionPayoff_def, GameTheory.mixedPayoff_apply]
  have hfilter :
      (∑ s : (∀ j, A j), (∏ j, (Function.update z i (.single a) j).weights (s j)) * u i s) =
        ∑ s : (∀ j, A j) with s i = a,
          (∏ j, (Function.update z i (.single a) j).weights (s j)) * u i s := by
    refine (Finset.sum_subset (Finset.filter_subset _ Finset.univ) fun s _ hs ↦ ?_).symm
    have hne : s i ≠ a := fun ha ↦ hs (Finset.mem_filter.mpr ⟨Finset.mem_univ s, ha⟩)
    have h0 : ∏ j, (Function.update z i (.single a) j).weights (s j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i)
        (by simp [Finsupp.single_eq_of_ne' (Ne.symm hne)])
    rw [h0, zero_mul]
  rw [hfilter]
  refine Finset.sum_nbij' (fun s (j : {j : ι // j ≠ i}) ↦ s j.1) (extendOppProfile i a)
    ?_ ?_ ?_ ?_ ?_
  · intro _ _
    exact Finset.mem_univ _
  · intro sOpp _
    simp [extendOppProfile]
  · intro s hs
    have hsa : s i = a := (Finset.mem_filter.mp hs).2
    funext j
    by_cases hj : j = i
    · subst hj
      simp [extendOppProfile, hsa]
    · simp [extendOppProfile, hj]
  · intro sOpp _
    funext ⟨j, hj⟩
    simp [extendOppProfile, hj]
  · intro s hs
    have hsa : s i = a := (Finset.mem_filter.mp hs).2
    have hext : extendOppProfile i a (fun j : {j : ι // j ≠ i} ↦ s j.1) = s := by
      funext j
      by_cases hj : j = i
      · subst hj
        simp [extendOppProfile, hsa]
      · simp [extendOppProfile, hj]
    rw [hext]
    congr 1
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hi_one : (Function.update z i (.single a) i).weights (s i) = 1 := by
      simp [hsa]
    rw [hi_one, one_mul, GameTheory.weights_productStdSimplex_apply]
    have herase :
        ∏ j ∈ Finset.univ.erase i, (Function.update z i (.single a) j).weights (s j) =
          ∏ j ∈ Finset.univ.erase i, (z j).weights (s j) :=
      Finset.prod_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
    rw [herase]
    exact Finset.prod_subtype (Finset.univ.erase i) (by intro j; simp)
      (fun j ↦ (z j).weights (s j))

/-- Two-profile game-feedback stability bound: for payoffs in $[0, 1]$, the squared $\ell_\infty$
change in player $i$'s centered utility vector between mixed strategy profiles $\vec{x}$ and
$\vec{y}$ is at most $5 \sum_j \|\sqrt{\vec{x}_j} - \sqrt{\vec{y}_j}\|_2^2$. -/
theorem norm_centeredUtility_actionPayoff_sub_sq_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] {u : ι → (∀ j, A j) → ℝ}
    (hu : ∀ j s, u j s ∈ Set.Icc (0 : ℝ) 1)
    (x y : ∀ j, Convexity.StdSimplex ℝ (A j)) (i : ι) :
    ‖centeredUtility (x i) (actionPayoff u i x) -
        centeredUtility (y i) (actionPayoff u i y)‖ ^ 2 ≤
      5 * ∑ j, ‖sqrtSimplex (x j) - sqrtSimplex (y j)‖ ^ 2 := by
  let xOpp : ∀ j : {j : ι // j ≠ i}, Convexity.StdSimplex ℝ (A j.1) := fun j ↦ x j.1
  let yOpp : ∀ j : {j : ι // j ≠ i}, Convexity.StdSimplex ℝ (A j.1) := fun j ↦ y j.1
  let νx : A i → ℝ := actionPayoff u i x
  let νy : A i → ℝ := actionPayoff u i y
  let R : ℝ := Real.sqrt (∑ j : {j : ι // j ≠ i}, ‖sqrtSimplex (x j.1) - sqrtSimplex (y j.1)‖ ^ 2)
  let r : ℝ := ‖sqrtSimplex (x i) - sqrtSimplex (y i)‖
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
  have hr_nn : 0 ≤ r := norm_nonneg _
  have hopp_diff : ∀ a b : A i, |(νx a - νx b) - (νy a - νy b)| ≤ 2 * R := by
    intro a b
    let g : (∀ j : {j : ι // j ≠ i}, A j.1) → ℝ :=
      fun sOpp ↦ u i (extendOppProfile i a sOpp) - u i (extendOppProfile i b sOpp)
    have hg : ∀ sOpp, g sOpp ∈ Set.Icc (-1 : ℝ) 1 := fun sOpp ↦
      ⟨by linarith [(hu i (extendOppProfile i a sOpp)).1, (hu i (extendOppProfile i b sOpp)).2],
        by linarith [(hu i (extendOppProfile i a sOpp)).2, (hu i (extendOppProfile i b sOpp)).1]⟩
    have hx_sub :
        νx a - νx b = ∑ sOpp, (GameTheory.productStdSimplex xOpp).weights sOpp * g sOpp := by
      dsimp [νx]
      rw [actionPayoff_eq_sum_productStdSimplex_opp u i x a,
        actionPayoff_eq_sum_productStdSimplex_opp u i x b, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun sOpp _ ↦ (mul_sub _ _ _).symm
    have hy_sub :
        νy a - νy b = ∑ sOpp, (GameTheory.productStdSimplex yOpp).weights sOpp * g sOpp := by
      dsimp [νy]
      rw [actionPayoff_eq_sum_productStdSimplex_opp u i y a,
        actionPayoff_eq_sum_productStdSimplex_opp u i y b, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun sOpp _ ↦ (mul_sub _ _ _).symm
    rw [hx_sub, hy_sub]
    exact abs_expectation_productStdSimplex_sub_le xOpp yOpp hg
  have hcenter : |(∑ b, (x i).weights b * νy b) - ∑ b, (y i).weights b * νy b| ≤ r :=
    abs_expectation_sub_le_norm_sqrtSimplex (x i) (y i) (actionPayoff_mem_Icc hu i y)
  have hnorm_le : ‖centeredUtility (x i) νx - centeredUtility (y i) νy‖ ≤ 2 * R + r := by
    refine pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 2 * R + r) |>.mpr fun a ↦ ?_
    rw [Pi.sub_apply, Real.norm_eq_abs, centeredUtility_def, centeredUtility_def]
    let d : A i → ℝ := fun b ↦ (νx a - νx b) - (νy a - νy b)
    have hdecomp :
        (νx a - ∑ b, (x i).weights b * νx b) - (νy a - ∑ b, (y i).weights b * νy b) =
          (∑ b, (x i).weights b * d b) -
            ((∑ b, (x i).weights b * νy b) - ∑ b, (y i).weights b * νy b) := by
      have hexp :
          ∑ b, (x i).weights b * d b =
            (∑ b, (x i).weights b) * (νx a - νy a) -
              ∑ b, (x i).weights b * νx b + ∑ b, (x i).weights b * νy b := by
        calc
          ∑ b, (x i).weights b * d b
            = ∑ b, ((x i).weights b * (νx a - νy a) -
                (x i).weights b * νx b + (x i).weights b * νy b) :=
              Finset.sum_congr rfl fun b _ ↦ by dsimp [d]; ring
          _ = (∑ b, (x i).weights b) * (νx a - νy a) -
                ∑ b, (x i).weights b * νx b + ∑ b, (x i).weights b * νy b := by
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
      rw [hexp, (x i).total_of_fintype, one_mul]
      ring
    have h1 : |∑ b, (x i).weights b * d b| ≤ 2 * R := by
      calc
        |∑ b, (x i).weights b * d b|
          ≤ ∑ b, |(x i).weights b * d b| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ b, (x i).weights b * |d b| := Finset.sum_congr rfl fun b _ ↦ by
            rw [abs_mul, abs_of_nonneg ((x i).weights_nonneg b)]
        _ ≤ ∑ b, (x i).weights b * (2 * R) := Finset.sum_le_sum fun b _ ↦
            mul_le_mul_of_nonneg_left (hopp_diff a b) ((x i).weights_nonneg b)
        _ = 2 * R := by rw [← Finset.sum_mul, (x i).total_of_fintype, one_mul]
    rw [hdecomp]
    exact (abs_sub _ _).trans (add_le_add h1 hcenter)
  have hR_sq :
      R ^ 2 = ∑ j ∈ Finset.univ.erase i, ‖sqrtSimplex (x j) - sqrtSimplex (y j)‖ ^ 2 := by
    dsimp [R]
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    exact (Finset.sum_subtype (Finset.univ.erase i) (by intro j; simp)
      (fun j ↦ ‖sqrtSimplex (x j) - sqrtSimplex (y j)‖ ^ 2)).symm
  have hsum_split :
      R ^ 2 + r ^ 2 = ∑ j, ‖sqrtSimplex (x j) - sqrtSimplex (y j)‖ ^ 2 := by
    rw [hR_sq]
    exact Finset.sum_erase_add Finset.univ
      (fun j ↦ ‖sqrtSimplex (x j) - sqrtSimplex (y j)‖ ^ 2) (Finset.mem_univ i)
  have hsq1 : ‖centeredUtility (x i) νx - centeredUtility (y i) νy‖ ^ 2 ≤ (2 * R + r) ^ 2 := by
    nlinarith [norm_nonneg (centeredUtility (x i) νx - centeredUtility (y i) νy)]
  nlinarith [sq_nonneg (R - 2 * r)]

/-- Single-round self-play prediction-error bound: for every player $i$ and round $t \ge 2$,
$\|\vec{u}_i^{(t)} - \vec{u}_i^{(t-1)}\|_\infty^2 \le
5 \sum_j \|\sqrt{\vec{x}_j^{(t)}} - \sqrt{\vec{x}_j^{(t-1)}}\|_2^2$. -/
theorem selfPlay_prediction_error_bound (c η : ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    {u : ι → (∀ j, A j) → ℝ} (hu : ∀ j s, u j s ∈ Set.Icc (0 : ℝ) 1)
    (i : ι) {t : ℕ} (ht : 2 ≤ t) :
    ‖selfPlayCenteredUtil c η u t i - selfPlayCenteredUtil c η u (t - 1) i‖ ^ 2 ≤
      5 * ∑ j, ‖sqrtSimplex (selfPlayStrategy c η u t j) -
        sqrtSimplex (selfPlayStrategy c η u (t - 1) j)‖ ^ 2 := by
  rw [selfPlayCenteredUtil_eq u (by omega : 1 ≤ t) i,
    selfPlayCenteredUtil_eq u (by omega : 1 ≤ t - 1) i]
  exact norm_centeredUtility_actionPayoff_sub_sq_le hu
    (selfPlayStrategy c η u t) (selfPlayStrategy c η u (t - 1)) i

/-- Cumulative prediction-error bound over rounds $1, \ldots, T$ in fixed-game self-play:
$\sum_{t=1}^T \|\vec{u}_i^{(t)} - \vec{u}_i^{(t-1)}\|_\infty^2 \le
1 + 5 \sum_j \sum_{t=2}^T \|\sqrt{\vec{x}_j^{(t)}} - \sqrt{\vec{x}_j^{(t-1)}}\|_2^2$. -/
theorem sum_norm_selfPlayCenteredUtil_sub_sq_le (c η : ℝ)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    {u : ι → (∀ j, A j) → ℝ} (hu : ∀ j s, u j s ∈ Set.Icc (0 : ℝ) 1)
    (i : ι) {T : ℕ} (hT : 1 ≤ T) :
    ∑ t ∈ Finset.Ico 1 (T + 1),
        ‖selfPlayCenteredUtil c η u t i - selfPlayCenteredUtil c η u (t - 1) i‖ ^ 2 ≤
      1 + 5 * ∑ j, ∑ t ∈ Finset.Ico 2 (T + 1),
        ‖sqrtSimplex (selfPlayStrategy c η u t j) -
          sqrtSimplex (selfPlayStrategy c η u (t - 1) j)‖ ^ 2 := by
  rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < T + 1)]
  have ht1 : ‖selfPlayCenteredUtil c η u 1 i - selfPlayCenteredUtil c η u 0 i‖ ^ 2 ≤ 1 := by
    rw [selfPlayCenteredUtil_zero, sub_zero]
    have hn1 := norm_selfPlayCenteredUtil_le_one c η hu 1 i
    nlinarith [norm_nonneg (selfPlayCenteredUtil c η u 1 i)]
  have htail :
      ∑ t ∈ Finset.Ico 2 (T + 1),
          ‖selfPlayCenteredUtil c η u t i - selfPlayCenteredUtil c η u (t - 1) i‖ ^ 2 ≤
        5 * ∑ j, ∑ t ∈ Finset.Ico 2 (T + 1),
          ‖sqrtSimplex (selfPlayStrategy c η u t j) -
            sqrtSimplex (selfPlayStrategy c η u (t - 1) j)‖ ^ 2 := by
    calc
      ∑ t ∈ Finset.Ico 2 (T + 1),
          ‖selfPlayCenteredUtil c η u t i - selfPlayCenteredUtil c η u (t - 1) i‖ ^ 2
        ≤ ∑ t ∈ Finset.Ico 2 (T + 1),
            5 * ∑ j, ‖sqrtSimplex (selfPlayStrategy c η u t j) -
              sqrtSimplex (selfPlayStrategy c η u (t - 1) j)‖ ^ 2 :=
          Finset.sum_le_sum fun t ht ↦
            selfPlay_prediction_error_bound c η hu i (Finset.mem_Ico.mp ht).1
      _ = 5 * ∑ j, ∑ t ∈ Finset.Ico 2 (T + 1),
            ‖sqrtSimplex (selfPlayStrategy c η u t j) -
              sqrtSimplex (selfPlayStrategy c η u (t - 1) j)‖ ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
  linarith

/-- Playerwise self-play potential-and-movement inequality: for $0 < \eta \le 1 / 16$,
$c = 2 + \log d$, $d \ge 2$, and $T \ge 1$,
$\Psi_i(\eta \vec{U}_i^{(T+1)}) + \frac{1}{4} \sum_{t=2}^T
\|\sqrt{\vec{x}_i^{(t)}} - \sqrt{\vec{x}_i^{(t-1)}}\|_2^2 \le
3c + 10\eta^2 + 50\eta^2 \sum_j \sum_{t=2}^T
\|\sqrt{\vec{x}_j^{(t)}} - \sqrt{\vec{x}_j^{(t-1)}}\|_2^2$. -/
theorem selfPlay_potential_movement_inequality {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ℕ} (hd : 2 ≤ d) {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (hcard : ∀ i, Fintype.card (A i) ≤ d)
    {η : ℝ} (hη0 : 0 < η) (hη16 : η ≤ 1 / 16)
    {u : ι → (∀ j, A j) → ℝ} (hu : ∀ j s, u j s ∈ Set.Icc (0 : ℝ) 1)
    (i : ι) {T : ℕ} (hT : 1 ≤ T) :
    let c := mormScale d
    potential c (η • selfPlayCumUtil c η u (T + 1) i) +
        (1 / 4 : ℝ) * ∑ t ∈ Finset.Ico 2 (T + 1),
          ‖sqrtSimplex (selfPlayStrategy c η u t i) -
            sqrtSimplex (selfPlayStrategy c η u (t - 1) i)‖ ^ 2 ≤
      3 * c + 10 * η ^ 2 +
        50 * η ^ 2 * ∑ j, ∑ t ∈ Finset.Ico 2 (T + 1),
          ‖sqrtSimplex (selfPlayStrategy c η u t j) -
            sqrtSimplex (selfPlayStrategy c η u (t - 1) j)‖ ^ 2 := by
  intro c
  let ν : ℕ → A i → ℝ := fun t ↦ actionPayoff u i (selfPlayStrategy c η u t)
  have hν : ∀ t, 1 ≤ t → ∀ a, ν t a ∈ Set.Icc (0 : ℝ) 1 :=
    fun t _ a ↦ actionPayoff_mem_Icc hu i (selfPlayStrategy c η u t) a
  have htraj := selfPlay_eq_openLoop c η u i
  have hrvu :
      potential c (η • openLoopCumUtil c η ν (T + 1)) ≤
        3 * c +
          10 * η ^ 2 * (∑ t ∈ Finset.Ico 1 (T + 1),
            ‖openLoopCenteredUtil c η ν t - openLoopCenteredUtil c η ν (t - 1)‖ ^ 2) -
          (1 / 4 : ℝ) * ∑ t ∈ Finset.Ico 2 (T + 1),
            ‖sqrtSimplex (openLoopStrategy c η ν t) -
              sqrtSimplex (openLoopStrategy c η ν (t - 1))‖ ^ 2 :=
    potential_rvu_inequality hd (hcard i) hη0 hη16 hν hT
  have hU : selfPlayCumUtil c η u (T + 1) i = openLoopCumUtil c η ν (T + 1) :=
    (htraj T).1
  have hvar_eq :
      ∑ t ∈ Finset.Ico 1 (T + 1),
          ‖openLoopCenteredUtil c η ν t - openLoopCenteredUtil c η ν (t - 1)‖ ^ 2 =
        ∑ t ∈ Finset.Ico 1 (T + 1),
          ‖selfPlayCenteredUtil c η u t i - selfPlayCenteredUtil c η u (t - 1) i‖ ^ 2 := by
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [← (htraj t).2.1, ← (htraj (t - 1)).2.1]
  have hmov_eq :
      ∑ t ∈ Finset.Ico 2 (T + 1),
          ‖sqrtSimplex (openLoopStrategy c η ν t) -
            sqrtSimplex (openLoopStrategy c η ν (t - 1))‖ ^ 2 =
        ∑ t ∈ Finset.Ico 2 (T + 1),
          ‖sqrtSimplex (selfPlayStrategy c η u t i) -
            sqrtSimplex (selfPlayStrategy c η u (t - 1) i)‖ ^ 2 := by
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have ht2 : 2 ≤ t := (Finset.mem_Ico.mp ht).1
    have h1 : openLoopStrategy c η ν t = selfPlayStrategy c η u t i := by
      have hk : (t - 1) + 1 = t := by omega
      rw [← hk]
      exact ((htraj (t - 1)).2.2).symm
    have h2 : openLoopStrategy c η ν (t - 1) = selfPlayStrategy c η u (t - 1) i := by
      have hk : (t - 2) + 1 = t - 1 := by omega
      rw [← hk]
      exact ((htraj (t - 2)).2.2).symm
    rw [h1, h2]
  rw [hU, ← hmov_eq]
  rw [hvar_eq] at hrvu
  have hpred := sum_norm_selfPlayCenteredUtil_sub_sq_le c η hu i hT
  have hpred_mul := mul_le_mul_of_nonneg_left hpred (by positivity : 0 ≤ 10 * η ^ 2)
  linarith

end SelfPlayPredictionError

/-! ### Uniform Squared Hellinger Path Length and Constant Individual Regret -/

section SelfPlayClosureAndRegret

/-- Uniform squared Hellinger path-length bound and terminal potential bound under MORM self-play
with $c = 2 + \log d$ and $\eta = 1 / (32 \sqrt{n})$:
$\sum_{j=1}^n \sum_{t=2}^T \|\sqrt{\vec{x}_j^{(t)}} - \sqrt{\vec{x}_j^{(t-1)}}\|_2^2 \le 16 n c$
and $\Psi_i(\eta \vec{U}_i^{(T+1)}) \le 4 c$ for all players $i$ and horizons $T \ge 1$. -/
theorem selfPlay_path_length_and_potential {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {d : ℕ} (hd : 2 ≤ d) {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (hcard : ∀ i, Fintype.card (A i) ≤ d)
    {u : ι → (∀ j, A j) → ℝ} (hu : ∀ j s, u j s ∈ Set.Icc (0 : ℝ) 1)
    {T : ℕ} (hT : 1 ≤ T) :
    let n := Fintype.card ι
    let c := mormScale d
    let η := mormEta n
    ∑ j, ∑ t ∈ Finset.Ico 2 (T + 1),
        ‖sqrtSimplex (selfPlayStrategy c η u t j) -
          sqrtSimplex (selfPlayStrategy c η u (t - 1) j)‖ ^ 2 ≤ 16 * (n : ℝ) * c ∧
      ∀ i, potential c (η • selfPlayCumUtil c η u (T + 1) i) ≤ 4 * c := by
  intro n c η
  have hn1 : 1 ≤ n := Fintype.card_pos
  have hn_real : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hc2 : 2 < c := two_lt_mormScale hd
  have hc1 : 1 < c := by linarith
  have hη0 : 0 < η := mormEta_pos hn1
  have hη32 : η ≤ 1 / 32 := mormEta_le hn1
  have hη16 : η ≤ 1 / 16 := by linarith
  have hnη2 : (n : ℝ) * η ^ 2 = 1 / 1024 := mul_mormEta_sq hn1
  let m : ι → ℝ := fun j ↦ ∑ t ∈ Finset.Ico 2 (T + 1),
    ‖sqrtSimplex (selfPlayStrategy c η u t j) -
      sqrtSimplex (selfPlayStrategy c η u (t - 1) j)‖ ^ 2
  let M : ℝ := ∑ j, m j
  have hm_nn : ∀ j, 0 ≤ m j := fun j ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hplayer : ∀ i : ι,
      potential c (η • selfPlayCumUtil c η u (T + 1) i) + (1 / 4 : ℝ) * m i ≤
        3 * c + 10 * η ^ 2 + 50 * η ^ 2 * M :=
    fun i ↦ selfPlay_potential_movement_inequality hd hcard hη0 hη16 hu i hT
  have hsum_players :
      (∑ i : ι, potential c (η • selfPlayCumUtil c η u (T + 1) i)) + (1 / 4 : ℝ) * M ≤
        (n : ℝ) * (3 * c + 10 * η ^ 2 + 50 * η ^ 2 * M) := by
    calc
      (∑ i : ι, potential c (η • selfPlayCumUtil c η u (T + 1) i)) + (1 / 4 : ℝ) * M
        = ∑ i : ι, (potential c (η • selfPlayCumUtil c η u (T + 1) i) + (1 / 4 : ℝ) * m i) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ ∑ _i : ι, (3 * c + 10 * η ^ 2 + 50 * η ^ 2 * M) :=
            Finset.sum_le_sum fun i _ ↦ hplayer i
      _ = (n : ℝ) * (3 * c + 10 * η ^ 2 + 50 * η ^ 2 * M) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hpot_sum_nn : 0 ≤ ∑ i : ι, potential c (η • selfPlayCumUtil c η u (T + 1) i) :=
    Finset.sum_nonneg fun i _ ↦ (potential_pos hc1 _).le
  have hnc_ge : 2 < (n : ℝ) * c := by nlinarith
  have hM_bound : M ≤ 16 * (n : ℝ) * c := by
    have hexpand :
        (n : ℝ) * (3 * c + 10 * η ^ 2 + 50 * η ^ 2 * M) =
          3 * (n : ℝ) * c + 10 * ((n : ℝ) * η ^ 2) + 50 * ((n : ℝ) * η ^ 2) * M := by
      ring
    rw [hexpand, hnη2] at hsum_players
    linarith
  refine ⟨hM_bound, fun i ↦ ?_⟩
  have hη2_le : η ^ 2 ≤ 1 / 1024 := by nlinarith [hη0.le, hη32]
  have hi := hplayer i
  have hMi : 50 * η ^ 2 * M ≤ 50 * η ^ 2 * (16 * (n : ℝ) * c) :=
    mul_le_mul_of_nonneg_left hM_bound (by positivity)
  have hMi_eq : 50 * η ^ 2 * (16 * (n : ℝ) * c) = (800 / 1024 : ℝ) * c := by
    calc
      50 * η ^ 2 * (16 * (n : ℝ) * c) = 800 * ((n : ℝ) * η ^ 2) * c := by ring
      _ = (800 / 1024 : ℝ) * c := by rw [hnη2]; ring
  linarith [hm_nn i]

/-- Constant individual external regret guarantee for MORM self-play in a fixed $n$-player finite
game with at most $d \ge 2$ actions per player and payoffs in $[0, 1]$:
$\mathrm{Reg}_i^{(T)} \le 96 \sqrt{n} (2 + \log d)$ uniformly over all players $i$ and horizons
$T \ge 1$. -/
theorem selfPlay_individual_regret {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {d : ℕ} (hd : 2 ≤ d) {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (hcard : ∀ i, Fintype.card (A i) ≤ d)
    {u : ι → (∀ j, A j) → ℝ} (hu : ∀ j s, u j s ∈ Set.Icc (0 : ℝ) 1)
    (i : ι) {T : ℕ} (hT : 1 ≤ T) :
    externalRegret (selfPlayCumUtil (mormScale d) (mormEta (Fintype.card ι)) u (T + 1) i) ≤
      96 * Real.sqrt (Fintype.card ι) * (2 + Real.log d) := by
  let n := Fintype.card ι
  let c := mormScale d
  let η := mormEta n
  have hn1 : 1 ≤ n := Fintype.card_pos
  have hc1 : 1 < c := by linarith [two_lt_mormScale hd]
  have hη0 : 0 < η := mormEta_pos hn1
  have hpot : potential c (η • selfPlayCumUtil c η u (T + 1) i) ≤ 4 * c :=
    (selfPlay_path_length_and_potential hd hcard hu hT).2 i
  have hcert := add_externalRegret_le_potential hc1 (η • selfPlayCumUtil c η u (T + 1) i)
  rw [externalRegret_smul_of_nonneg hη0.le] at hcert
  have hη_reg : η * externalRegret (selfPlayCumUtil c η u (T + 1) i) ≤ 3 * c := by
    linarith
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast hn1)
  have h32_pos : 0 < 32 * Real.sqrt (n : ℝ) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hη_reg h32_pos.le
  have hlhs :
      32 * Real.sqrt (n : ℝ) * (η * externalRegret (selfPlayCumUtil c η u (T + 1) i)) =
        externalRegret (selfPlayCumUtil c η u (T + 1) i) := by
    dsimp [η]
    rw [mormEta_def]
    field_simp [hsqrt_pos.ne']
  rw [hlhs] at hmul
  calc
    externalRegret (selfPlayCumUtil c η u (T + 1) i)
      ≤ 32 * Real.sqrt (n : ℝ) * (3 * c) := hmul
    _ = 96 * Real.sqrt (n : ℝ) * (2 + Real.log d) := by
        dsimp [c]
        rw [mormScale_def]
        ring

/-- Cumulative expected payoff gap of player $i$ against any fixed mixed comparator
$\vec{y}_i \in \Delta(A_i)$ over rounds $1, \ldots, T$ of MORM self-play is at most
$96 \sqrt{n} (2 + \log d)$. -/
theorem selfPlay_cumulative_payoff_sub_le {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {d : ℕ} (hd : 2 ≤ d) {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (hcard : ∀ i, Fintype.card (A i) ≤ d)
    {u : ι → (∀ j, A j) → ℝ} (hu : ∀ j s, u j s ∈ Set.Icc (0 : ℝ) 1)
    (i : ι) {T : ℕ} (hT : 1 ≤ T) (y : Convexity.StdSimplex ℝ (A i)) :
    let c := mormScale d
    let η := mormEta (Fintype.card ι)
    ∑ t ∈ Finset.Ico 1 (T + 1),
        (GameTheory.mixedPayoff u i (Function.update (selfPlayStrategy c η u t) i y) -
          GameTheory.mixedPayoff u i (selfPlayStrategy c η u t)) ≤
      96 * Real.sqrt (Fintype.card ι) * (2 + Real.log d) := by
  intro c η
  let ν : ℕ → A i → ℝ := fun t ↦ actionPayoff u i (selfPlayStrategy c η u t)
  have hsum_eq :
      ∑ t ∈ Finset.Ico 1 (T + 1),
          (GameTheory.mixedPayoff u i (Function.update (selfPlayStrategy c η u t) i y) -
            GameTheory.mixedPayoff u i (selfPlayStrategy c η u t)) =
        ∑ t ∈ Finset.Ico 1 (T + 1),
          (∑ a, y.weights a * ν t a -
            ∑ a, (selfPlayStrategy c η u t i).weights a * ν t a) := by
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [GameTheory.mixedPayoff_update_eq_sum, ← inner_weights_actionPayoff]
    simp_rw [← actionPayoff_def]
    rfl
  have hcum :
      ∑ t ∈ Finset.Ico 1 (T + 1), centeredUtility (selfPlayStrategy c η u t i) (ν t) =
        selfPlayCumUtil c η u (T + 1) i := by
    rw [selfPlayCumUtil_eq_sum]
    exact Finset.sum_congr rfl fun t ht ↦
      (selfPlayCenteredUtil_eq u (Finset.mem_Ico.mp ht).1 i).symm
  rw [hsum_eq]
  exact (sum_inner_sub_le_externalRegret (fun t ↦ selfPlayStrategy c η u t i) ν T y).trans
    (hcum.symm ▸ selfPlay_individual_regret hd hcard hu i hT)

end SelfPlayClosureAndRegret

/-! ### Empirical Time-Average Coarse Correlated Equilibrium Guarantee -/

section SelfPlayEquilibrium

/-- Empirical time-average joint distribution
$\overline{\sigma}^{(T)} = \frac{1}{T} \sum_{t=1}^T \bigotimes_{j=1}^n \vec{x}_j^{(t)}$
played over the first $T \ge 1$ rounds of fixed-rate MORM self-play. -/
noncomputable def selfPlayEmpiricalJoint {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (c η : ℝ) (u : ι → (∀ j, A j) → ℝ) (T : ℕ) (hT : 1 ≤ T) :
    Convexity.StdSimplex ℝ (∀ j, A j) :=
  GameTheory.averageStdSimplex (Finset.Ico 1 (T + 1)) (Finset.nonempty_Ico.mpr (by omega))
    (fun t ↦ GameTheory.productStdSimplex (selfPlayStrategy c η u t))

/-- Definitional equation for `selfPlayEmpiricalJoint`. -/
theorem selfPlayEmpiricalJoint_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (c η : ℝ) (u : ι → (∀ j, A j) → ℝ) (T : ℕ) (hT : 1 ≤ T) :
    selfPlayEmpiricalJoint c η u T hT =
      GameTheory.averageStdSimplex (Finset.Ico 1 (T + 1))
        (Finset.nonempty_Ico.mpr (by omega))
        (fun t ↦ GameTheory.productStdSimplex (selfPlayStrategy c η u t)) := by
  rfl

/-- Pointwise joint weight formula for `selfPlayEmpiricalJoint`. -/
@[simp]
theorem weights_selfPlayEmpiricalJoint_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (c η : ℝ) (u : ι → (∀ j, A j) → ℝ) (T : ℕ) (hT : 1 ≤ T) (s : ∀ j, A j) :
    (selfPlayEmpiricalJoint c η u T hT).weights s =
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.Ico 1 (T + 1),
        ∏ j, (selfPlayStrategy c η u t j).weights (s j) := by
  rw [selfPlayEmpiricalJoint_def, GameTheory.weights_averageStdSimplex_apply, Nat.card_Ico,
    Nat.add_sub_cancel_right]
  simp [GameTheory.weights_productStdSimplex_apply]

/-- Coarse correlated equilibrium convergence guarantee for MORM self-play: the empirical
time-average joint distribution $\overline{\sigma}^{(T)}$ over rounds $1, \ldots, T$ is a
$(96 \sqrt{n} (2 + \log d) / T)$-coarse correlated equilibrium. -/
theorem selfPlay_isEpsCoarseCorrelatedEquilibrium
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {d : ℕ} (hd : 2 ≤ d) {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (hcard : ∀ i, Fintype.card (A i) ≤ d)
    {u : ι → (∀ j, A j) → ℝ} (hu : ∀ j s, u j s ∈ Set.Icc (0 : ℝ) 1)
    {T : ℕ} (hT : 1 ≤ T) :
    let c := mormScale d
    let η := mormEta (Fintype.card ι)
    GameTheory.IsEpsCoarseCorrelatedEquilibrium u
      (96 * Real.sqrt (Fintype.card ι) * (2 + Real.log d) / (T : ℝ))
      (selfPlayEmpiricalJoint c η u T hT) := by
  intro c η
  rw [selfPlayEmpiricalJoint_def]
  have hcard_Ico : ((Finset.Ico 1 (T + 1)).card : ℝ) = (T : ℝ) := by
    rw [Nat.card_Ico, Nat.add_sub_cancel_right]
  rw [← hcard_Ico]
  refine GameTheory.isEpsCoarseCorrelatedEquilibrium_averageStdSimplex_productStdSimplex u
    (Finset.nonempty_Ico.mpr (by omega)) (selfPlayStrategy c η u) ?_
  intro i b
  have hterm :
      ∑ t ∈ Finset.Ico 1 (T + 1),
          (GameTheory.mixedPayoff u i
              (Function.update (selfPlayStrategy c η u t) i (.single b)) -
            GameTheory.mixedPayoff u i (selfPlayStrategy c η u t)) =
        selfPlayCumUtil c η u (T + 1) i b := by
    rw [selfPlayCumUtil_eq_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [selfPlayCenteredUtil_eq u (Finset.mem_Ico.mp ht).1 i, centeredUtility_def,
      actionPayoff_def, inner_weights_actionPayoff]
  rw [hterm]
  exact (le_externalRegret _ b).trans (selfPlay_individual_regret hd hcard hu i hT)

/-- Explicit unilateral fixed-action deviation bound for `selfPlayEmpiricalJoint`: committing to
any fixed action $b \in A_i$ improves player $i$'s expected payoff under $\overline{\sigma}^{(T)}$
by at most $96 \sqrt{n} (2 + \log d) / T$. -/
theorem selfPlay_empirical_deviation_le
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {d : ℕ} (hd : 2 ≤ d) {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (hcard : ∀ i, Fintype.card (A i) ≤ d)
    {u : ι → (∀ j, A j) → ℝ} (hu : ∀ j s, u j s ∈ Set.Icc (0 : ℝ) 1)
    {T : ℕ} (hT : 1 ≤ T) (i : ι) (b : A i) :
    let c := mormScale d
    let η := mormEta (Fintype.card ι)
    ∑ s : (∀ j, A j), (selfPlayEmpiricalJoint c η u T hT).weights s *
        u i (Function.update s i b) ≤
      (∑ s : (∀ j, A j), (selfPlayEmpiricalJoint c η u T hT).weights s * u i s) +
        96 * Real.sqrt (Fintype.card ι) * (2 + Real.log d) / (T : ℝ) :=
  GameTheory.isEpsCoarseCorrelatedEquilibrium_iff.mp
    (selfPlay_isEpsCoarseCorrelatedEquilibrium hd hcard hu hT) i b

end SelfPlayEquilibrium

end Papers.arxiv_2609_21976
