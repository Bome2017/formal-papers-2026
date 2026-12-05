module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dudley Stark, "Poisson approximations of
   the number of fixed points in random multiset permutations", arXiv:2608.00710,
   https://arxiv.org/abs/2608.00710. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Papers.arxiv_2608_00710.MeanVariance
public import Papers.arxiv_2608_00710.PoissonApprox

import PaperLib.Probability.Distributions.ChenStein.LowerBound
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Underdispersed Lower Bounds for Poisson Approximation of Multiset Fixed Points

Formalization of Section 4 of Dudley Stark, *Poisson approximations of the
number of fixed points in random multiset permutations* (`arXiv:2608.00710`), together with the
abstract slow-rate conclusion (`c > 1` admits a multiset sequence with total-variation convergence
rate bounded below by `n^{-1/2} / (log n)^2`) and the `sqrtExampleSeq c` lower bound.

## Main declarations

- **Finite-$n$ mean–variance gap and Cauchy–Schwarz / $\ell^3$--$\ell^2$ estimate**:
  - `Papers.arxiv_2608_00710.sum_cube_le_sum_sq_rpow`:
    $\sum a_i^3 \le (\sum a_i^2)^{3/2} = (n\lambda)^{3/2}$.
  - `Papers.arxiv_2608_00710.multisetFixedMean_sub_var_eq`:
    exact identity for $\lambda - \sigma^2$ (`lines 694–697`).
  - `Papers.arxiv_2608_00710.multisetFixedMean_sub_var_ge`,
    `Papers.arxiv_2608_00710.multisetFixedMean_sub_var_le`:
    sharp two-sided bounds on $\lambda - \sigma^2$.
- **Theorem `\label{lowermy}`**:
  - `Papers.arxiv_2608_00710.multisetFixedMean_isLittleO_of_sq_isLittleO_sum_cube`:
    from `\label{infassump}` ($\lambda^2 = o((1/n)\sum a_i^3)$) follows $\lambda = o(n)$.
  - `Papers.arxiv_2608_00710.multisetFixedMean_sub_var_isEquivalent`:
    $\lambda - \sigma^2 \sim (2 / n^2)\sum_{i=1}^k a_i^3$.
  - `Papers.arxiv_2608_00710.underdispersed_of_sq_isLittleO_sum_cube`:
    $\sigma^2 < \lambda$ eventually.
  - `Papers.arxiv_2608_00710.le_tvDist_fixedPointCount_of_sq_isLittleO_sum_cube` and
    `Papers.arxiv_2608_00710.eps_multiset_isEquivalent`:
    eventually `(\ref{lower})` holds and
    $\varepsilon \sim (\lambda^{-1} \wedge 1) \frac{2}{n^2}\sum_{i=1}^k a_i^3$.
- **Section 4 `sqrtExampleSeq c` (`c > 1`) lower bound (`lines 716–721`)**:
  - `Papers.arxiv_2608_00710.sqrtExampleSeq_sq_isLittleO_sum_cube`: verifies `\label{infassump}`.
  - `Papers.arxiv_2608_00710.sqrtExampleSeq_eps_isEquivalent`:
    $\varepsilon \sim 2 (c^{-1} \wedge 1)(c - 1)^{3/2} n^{-1/2}$.
  - `Papers.arxiv_2608_00710.eventually_le_tvDist_sqrtExampleSeq_div_log_sq`:
    lower bound $c' n^{-1/2} / (\log n)^2 \le \mathrm{d}_{\mathrm{TV}}(\mathcal{L}(W_n),
    \mathrm{Po}(\lambda_n))$.
  - Abstract headline (`lines 198–200`) for any $c > 1$:
  `Papers.arxiv_2608_00710.exists_seq_tendsto_poissonMeasure_and_lower_rpow_neg_half_div_log_sq`.

- `Papers.arxiv_2608_00710.not_tendsto_corbound_of_rpow_half`:
    counterexample at $a_0 = \lceil n^{3/4} \rceil$ showing $\lambda_n = \Theta(n^{1/2}) =
    o(n^{2/3})$ still has $\mathrm{d}_{\mathrm{TV}} \to 0$ even though
    $\lambda_n^{3/2} n^{-1/2} \to \infty$ (`line 621`).
- `Papers.arxiv_2608_00710.exists_pos_sum_sq_eq_one_and_sum_cube_gt_div_sqrt`,
  `Papers.arxiv_2608_00710.rpow_two_lt_rpow_three_halves_quarter`:
  explicit witnesses disproving the `lines 681–688` Lagrange interior-maximum and
  $c^{3/2} \le c^2$ ($c \in (0, 1]$) proof-step claims.

## Source correspondence

- `multiset_fixed-f2.tex` (`arXiv:2608.00710`):
  - Abstract (`lines 198–200`), Section 3 (`line 621`), and Section 4 (`lines 635–725`),
    including Theorem `\label{lowermy}`, Eq. `\label{infassump}`, Eq. `\label{varepsasym}`,
    Eq. `\label{explan}`, and `lines 716–721`.

## Formalization Notes

- On `line 621` (`arXiv:2608.00710`), Corollary `\label{rate}` writes that when
  $\lambda = o(n^{2/3})$ the bound `(\ref{corbound})` ($O(\lambda^{3/2} n^{-1/2})$) is $o(1)$;
  for $\lambda_n = \Theta(n^{1/2}) = o(n^{2/3})$, $\lambda_n^{3/2} n^{-1/2} \to \infty$ while the
  Poisson total-variation convergence $\mathrm{d}_{\mathrm{TV}} \to 0$ holds up to
  $\lambda = o(n)$ via $(1 - e^{-\lambda})/\lambda \le \lambda^{-1}$
  (`Papers.arxiv_2608_00710.not_tendsto_corbound_of_rpow_half`).
- In the proof of Theorem `\label{lowermy}` (`lines 674–689`, `arXiv:2608.00710`), the paper
  identifies the interior Lagrange critical point $\tilde{x}_i = \sqrt{c / k}$ of
  $\sum_{i=1}^k x_i^3$ subject to $\sum_{i=1}^k x_i^2 = c$ (giving $k^{-1/2} c^{3/2}$, which is
  actually the minimum on $(0, \infty)^k$ while the maximum $c^{3/2}$ occurs on the boundary) and
  writes `c^{3/2} ≤ c^2` for $c \in (0, 1]$ on `line 688` (the reverse of the true inequality
  $c^2 \le c^{3/2}$ on $(0, 1]$, whereas the desired implication uses $c^2 / c^{3/2} = c^{1/2}$).
  The theorem statements $\lambda = o(n)$ and Theorem `\label{lowermy}` themselves hold without
  modification, and we prove `\sum a_i^3 ≤ (\sum a_i^2)^{3/2}` directly via $\ell^3$--$\ell^2$ norm
  monotonicity.
-/

@[expose] public section

namespace Papers.arxiv_2608_00710

open Filter MeasureTheory ProbabilityTheory Set
open scoped Asymptotics BigOperators ENNReal Finset NNReal Nat Real Topology

section AuxiliaryInequalities

/-- Elementary $\ell^3$--$\ell^2$ norm monotonicity on `Fin k`:
$(\sum_{i=1}^k a_i^3) \le (\sum_{i=1}^k a_i^2)^{3/2}$. -/
theorem sum_cube_le_sum_sq_rpow {k : ℕ} (a : Fin k → ℕ) :
    (∑ i : Fin k, (a i : ℝ) ^ 3) ≤ (∑ i : Fin k, (a i : ℝ) ^ 2) ^ (3 / 2 : ℝ) := by
  let S : ℝ := ∑ i : Fin k, (a i : ℝ) ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hS_nn with hS0 | hS_pos
  · have ha0 : ∀ i : Fin k, a i = 0 := fun i ↦ by
      have hi_le : (a i : ℝ) ^ 2 ≤ S :=
        Finset.single_le_sum (f := fun j : Fin k ↦ (a j : ℝ) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
      have hsq : (a i : ℝ) ^ 2 = 0 := le_antisymm (hi_le.trans hS0.symm.le) (sq_nonneg _)
      exact_mod_cast sq_eq_zero_iff.mp hsq
    simp [ha0, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]
  · have hsqrt_sq : Real.sqrt S ^ 2 = S := Real.sq_sqrt hS_nn
    have hle_sqrt : ∀ i : Fin k, (a i : ℝ) ≤ Real.sqrt S := fun i ↦ by
      apply Real.le_sqrt_of_sq_le
      exact Finset.single_le_sum (f := fun j : Fin k ↦ (a j : ℝ) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
    have hrpow : S ^ (3 / 2 : ℝ) = Real.sqrt S * S := by
      rw [show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num, Real.rpow_add_one' hS_nn (by norm_num),
        Real.sqrt_eq_rpow]
    rw [hrpow, show Real.sqrt S * S = ∑ i : Fin k, Real.sqrt S * (a i : ℝ) ^ 2 by
      simp only [S, Finset.mul_sum]]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    calc (a i : ℝ) ^ 3 = (a i : ℝ) * (a i : ℝ) ^ 2 := by ring
      _ ≤ Real.sqrt S * (a i : ℝ) ^ 2 := mul_le_mul_of_nonneg_right (hle_sqrt i) (sq_nonneg _)

/-- Exact identity for $\lambda - \sigma^2$ (`lines 694–697`) when $n = \sum_i a_i > 1$:
$$\lambda - \sigma^2 = \sum_{i=1}^k \frac{a_i^3}{n^2} +
\sum_{i=1}^k \frac{a_i^2(a_i - 1)}{n(n - 1)} -
\sum_{i=1}^k \frac{a_i^3(a_i - 1)}{n^2(n - 1)} -
\frac{2}{n^2(n - 1)} \sum_{i < j} a_i^2 a_j^2.$$ -/
theorem multisetFixedMean_sub_var_eq {k : ℕ} {a : Fin k → ℕ} (ha : 1 < ∑ i : Fin k, a i) :
    let n : ℝ := ∑ i : Fin k, (a i : ℝ)
    multisetFixedMean a - multisetFixedVar a =
      ∑ i : Fin k, (a i : ℝ) ^ 3 / n ^ 2 +
        ∑ i : Fin k, (a i : ℝ) ^ 2 * ((a i : ℝ) - 1) / (n * (n - 1)) -
        ∑ i : Fin k, (a i : ℝ) ^ 3 * ((a i : ℝ) - 1) / (n ^ 2 * (n - 1)) -
        (2 / (n ^ 2 * (n - 1))) *
          ∑ i : Fin k, ∑ j ∈ Finset.Ioi i, (a i : ℝ) ^ 2 * (a j : ℝ) ^ 2 := by
  intro n
  have hn_ge2 : (2 : ℝ) ≤ n := by dsimp [n]; exact_mod_cast Nat.succ_le_of_lt ha
  have hn0 : n ≠ 0 := by linarith
  have hn1 : n - 1 ≠ 0 := by linarith
  rw [multisetFixedMean_def, multisetFixedVar_def]
  dsimp only
  have hterm (i : Fin k) :
      (a i : ℝ) ^ 2 / n -
          ((a i : ℝ) ^ 2 / n) * (1 - (a i : ℝ) / n) * (1 - ((a i : ℝ) - 1) / (n - 1)) =
        (a i : ℝ) ^ 3 / n ^ 2 +
          (a i : ℝ) ^ 2 * ((a i : ℝ) - 1) / (n * (n - 1)) -
          (a i : ℝ) ^ 3 * ((a i : ℝ) - 1) / (n ^ 2 * (n - 1)) := by
    field_simp; ring
  have hsum_eq :
      (∑ i : Fin k, (a i : ℝ) ^ 2 / n) -
          (∑ i : Fin k,
            ((a i : ℝ) ^ 2 / n) * (1 - (a i : ℝ) / n) * (1 - ((a i : ℝ) - 1) / (n - 1))) =
        ∑ i : Fin k, (a i : ℝ) ^ 3 / n ^ 2 +
          ∑ i : Fin k, (a i : ℝ) ^ 2 * ((a i : ℝ) - 1) / (n * (n - 1)) -
          ∑ i : Fin k, (a i : ℝ) ^ 3 * ((a i : ℝ) - 1) / (n ^ 2 * (n - 1)) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun i _ ↦ hterm i,
      Finset.sum_sub_distrib, Finset.sum_add_distrib]
  linarith

/-- Lower bound on $\lambda - \sigma^2$ (`lines 698–705`) for all $n > 1$:
$$2\left(1 - \frac{\theta}{n}\right) \sum_{i=1}^k \frac{a_i^3}{n^2} - \frac{\lambda}{n} -
\frac{2\lambda^2}{n - 1} \le \lambda - \sigma^2.$$ -/
theorem multisetFixedMean_sub_var_ge {k : ℕ} {a : Fin k → ℕ} (ha : 1 < ∑ i : Fin k, a i) :
    let n : ℝ := ∑ i : Fin k, (a i : ℝ)
    let θ : ℝ := (multisetMaxBlock a : ℝ)
    let lam : ℝ := multisetFixedMean a
    2 * (1 - θ / n) * (∑ i : Fin k, (a i : ℝ) ^ 3 / n ^ 2) - lam / n - 2 * lam ^ 2 / (n - 1) ≤
      lam - multisetFixedVar a := by
  intro n θ lam
  have hn_ge2 : (2 : ℝ) ≤ n := by dsimp [n]; exact_mod_cast Nat.succ_le_of_lt ha
  have hn_pos : 0 < n := by linarith
  have hn1_pos : 0 < n - 1 := by linarith
  have hθ_nn : 0 ≤ θ := Nat.cast_nonneg _
  rw [multisetFixedMean_sub_var_eq ha]
  have hT12 :
      ∑ i : Fin k, (a i : ℝ) ^ 3 / n ^ 2 +
          ∑ i : Fin k, (a i : ℝ) ^ 2 * ((a i : ℝ) - 1) / (n * (n - 1)) -
          ∑ i : Fin k, (a i : ℝ) ^ 3 * ((a i : ℝ) - 1) / (n ^ 2 * (n - 1)) ≥
        2 * (1 - θ / n) * (∑ i : Fin k, (a i : ℝ) ^ 3 / n ^ 2) - lam / n := by
    have hpt (i : Fin k) :
        2 * (1 - θ / n) * ((a i : ℝ) ^ 3 / n ^ 2) - (a i : ℝ) ^ 2 / n ^ 2 ≤
          (a i : ℝ) ^ 3 / n ^ 2 +
            (a i : ℝ) ^ 2 * ((a i : ℝ) - 1) / (n * (n - 1)) -
            (a i : ℝ) ^ 3 * ((a i : ℝ) - 1) / (n ^ 2 * (n - 1)) := by
      rcases Nat.eq_zero_or_pos (a i) with hi0 | hi_pos
      · simp [hi0]
      · have hai1 : (1 : ℝ) ≤ (a i : ℝ) := by exact_mod_cast hi_pos
        have hai_le_n : (a i : ℝ) ≤ n :=
          Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ i)
        have hai_le_θ : (a i : ℝ) ≤ θ := by
          dsimp [θ]
          exact_mod_cast le_multisetMaxBlock a i
        have hrew : (a i : ℝ) ^ 3 / n ^ 2 +
              (a i : ℝ) ^ 2 * ((a i : ℝ) - 1) / (n * (n - 1)) -
              (a i : ℝ) ^ 3 * ((a i : ℝ) - 1) / (n ^ 2 * (n - 1)) =
            (a i : ℝ) ^ 3 / n ^ 2 +
              ((a i : ℝ) ^ 2 * ((a i : ℝ) - 1) * (n - (a i : ℝ))) / (n ^ 2 * (n - 1)) := by
          field_simp; ring
        have hdiv_ge : ((a i : ℝ) ^ 2 * ((a i : ℝ) - 1) * (n - (a i : ℝ))) / (n ^ 2 * (n - 1)) ≥
            ((a i : ℝ) ^ 2 * ((a i : ℝ) - 1) * (n - (a i : ℝ))) / n ^ 3 := by
          rw [ge_iff_le]
          exact div_le_div_of_nonneg_left
            (mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by linarith))
            (mul_pos (sq_pos_of_pos hn_pos) hn1_pos) (by nlinarith)
        have hnum_ge : ((a i : ℝ) ^ 2 * ((a i : ℝ) - 1) * (n - (a i : ℝ))) / n ^ 3 ≥
            (1 - 2 * (θ / n)) * ((a i : ℝ) ^ 3 / n ^ 2) - (a i : ℝ) ^ 2 / n ^ 2 := by
          rw [ge_iff_le, show ((a i : ℝ) ^ 2 * ((a i : ℝ) - 1) * (n - (a i : ℝ))) / n ^ 3 =
              ((a i : ℝ) ^ 3 / n ^ 2 - (a i : ℝ) ^ 4 / n ^ 3 -
                (a i : ℝ) ^ 2 / n ^ 2 + (a i : ℝ) ^ 3 / n ^ 3) by field_simp; ring]
          have h1 : (a i : ℝ) ^ 4 / n ^ 3 ≤ (θ / n) * ((a i : ℝ) ^ 3 / n ^ 2) := by
            rw [show (θ / n) * ((a i : ℝ) ^ 3 / n ^ 2) = (θ * (a i : ℝ) ^ 3) / n ^ 3 by ring]
            exact div_le_div_of_nonneg_right
              (by nlinarith [pow_nonneg (Nat.cast_nonneg (a i) : 0 ≤ (a i : ℝ)) 3])
              (pow_nonneg hn_pos.le 3)
          have h2 : 0 ≤ (a i : ℝ) ^ 3 / n ^ 3 := by positivity
          have h3 : 0 ≤ (θ / n) * ((a i : ℝ) ^ 3 / n ^ 2) := by positivity
          nlinarith
        linarith
    have hsum_lam : ∑ i : Fin k, (a i : ℝ) ^ 2 / n ^ 2 = lam / n := by
      dsimp [lam]; rw [multisetFixedMean_def, ← Finset.sum_div, ← Finset.sum_div, div_div, sq]
    calc 2 * (1 - θ / n) * (∑ i : Fin k, (a i : ℝ) ^ 3 / n ^ 2) - lam / n
        = ∑ i : Fin k, (2 * (1 - θ / n) * ((a i : ℝ) ^ 3 / n ^ 2) - (a i : ℝ) ^ 2 / n ^ 2) := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_lam]
      _ ≤ ∑ i : Fin k, ((a i : ℝ) ^ 3 / n ^ 2 +
              (a i : ℝ) ^ 2 * ((a i : ℝ) - 1) / (n * (n - 1)) -
              (a i : ℝ) ^ 3 * ((a i : ℝ) - 1) / (n ^ 2 * (n - 1))) :=
            Finset.sum_le_sum fun i _ ↦ hpt i
      _ = ∑ i : Fin k, (a i : ℝ) ^ 3 / n ^ 2 +
            ∑ i : Fin k, (a i : ℝ) ^ 2 * ((a i : ℝ) - 1) / (n * (n - 1)) -
            ∑ i : Fin k, (a i : ℝ) ^ 3 * ((a i : ℝ) - 1) / (n ^ 2 * (n - 1)) := by
            rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hT3 :
      (2 / (n ^ 2 * (n - 1))) *
          ∑ i : Fin k, ∑ j ∈ Finset.Ioi i, (a i : ℝ) ^ 2 * (a j : ℝ) ^ 2 ≤
        2 * lam ^ 2 / (n - 1) := by
    have hlam_eq : ∑ i : Fin k, (a i : ℝ) ^ 2 = n * lam := by
      dsimp [lam]; rw [multisetFixedMean_def, ← Finset.sum_div, mul_div_cancel₀ _ hn_pos.ne']
    have hIoi :
        (∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, (a i : ℝ) ^ 2 * (a j : ℝ) ^ 2) =
          2 * ∑ i : Fin k, ∑ j ∈ Finset.Ioi i, (a i : ℝ) ^ 2 * (a j : ℝ) ^ 2 := by
      have hsplit : ∀ x : Fin k, ∑ y ∈ Finset.univ.erase x, (a x : ℝ) ^ 2 * (a y : ℝ) ^ 2 =
          ∑ y ∈ Finset.Ioi x, (a x : ℝ) ^ 2 * (a y : ℝ) ^ 2 +
            ∑ y ∈ Finset.Iio x, (a x : ℝ) ^ 2 * (a y : ℝ) ^ 2 := fun x ↦ by
        rw [← Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 ↦
          lt_asymm (Finset.mem_Ioi.mp h1) (Finset.mem_Iio.mp h2))]
        congr 1; ext y; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
          Finset.mem_Ioi, Finset.mem_Iio, ne_comm]; exact ne_iff_lt_or_gt
      have hIio :
          (∑ x : Fin k, ∑ y ∈ Finset.Iio x, (a x : ℝ) ^ 2 * (a y : ℝ) ^ 2) =
            ∑ x : Fin k, ∑ y ∈ Finset.Ioi x, (a x : ℝ) ^ 2 * (a y : ℝ) ^ 2 :=
        calc _ = ∑ x : Fin k, ∑ y : Fin k,
                if y < x then (a x : ℝ) ^ 2 * (a y : ℝ) ^ 2 else 0 :=
                Finset.sum_congr rfl fun _ _ ↦ by rw [← Finset.sum_filter]; congr 1; ext; simp
          _ = ∑ y : Fin k, ∑ x : Fin k,
                if y < x then (a y : ℝ) ^ 2 * (a x : ℝ) ^ 2 else 0 := by
                rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦
                  Finset.sum_congr rfl fun _ _ ↦ by ring_nf
          _ = _ := Finset.sum_congr rfl fun _ _ ↦ by
                rw [← Finset.sum_filter]; congr 1; ext; simp
      simp_rw [hsplit, Finset.sum_add_distrib, hIio]; ring
    have hdiag : (∑ i : Fin k, (a i : ℝ) ^ 2) ^ 2 =
        ∑ i : Fin k, (a i : ℝ) ^ 4 +
          2 * ∑ i : Fin k, ∑ j ∈ Finset.Ioi i, (a i : ℝ) ^ 2 * (a j : ℝ) ^ 2 := by
      have hs : (∑ i : Fin k, (a i : ℝ) ^ 2) ^ 2 = ∑ i : Fin k, (a i : ℝ) ^ 4 +
          ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, (a i : ℝ) ^ 2 * (a j : ℝ) ^ 2 := by
        rw [sq, Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]; ring
      rw [hs, hIoi]
    have h4 : 0 ≤ ∑ i : Fin k, (a i : ℝ) ^ 4 := Finset.sum_nonneg fun _ _ ↦ by positivity
    have h2prod : 2 * ∑ i : Fin k, ∑ j ∈ Finset.Ioi i, (a i : ℝ) ^ 2 * (a j : ℝ) ^ 2 ≤
        (n * lam) ^ 2 := by rw [← hlam_eq]; linarith
    calc (2 / (n ^ 2 * (n - 1))) *
          ∑ i : Fin k, ∑ j ∈ Finset.Ioi i, (a i : ℝ) ^ 2 * (a j : ℝ) ^ 2
        = (2 * ∑ i : Fin k, ∑ j ∈ Finset.Ioi i, (a i : ℝ) ^ 2 * (a j : ℝ) ^ 2) /
            (n ^ 2 * (n - 1)) := by ring
      _ ≤ (n * lam) ^ 2 / (n ^ 2 * (n - 1)) := div_le_div_of_nonneg_right h2prod (by positivity)
      _ = lam ^ 2 / (n - 1) := by field_simp
      _ ≤ 2 * lam ^ 2 / (n - 1) := by
            apply div_le_div_of_nonneg_right _ hn1_pos.le; linarith [sq_nonneg lam]
  linarith

/-- Upper bound on $\lambda - \sigma^2$ for all $n > 1$:
$\lambda - \sigma^2 \le \bigl(2 + \frac{1}{n - 1}\bigr) \sum_{i=1}^k \frac{a_i^3}{n^2}$. -/
theorem multisetFixedMean_sub_var_le {k : ℕ} {a : Fin k → ℕ} (ha : 1 < ∑ i : Fin k, a i) :
    let n : ℝ := ∑ i : Fin k, (a i : ℝ)
    multisetFixedMean a - multisetFixedVar a ≤
      (2 + 1 / (n - 1)) * ∑ i : Fin k, (a i : ℝ) ^ 3 / n ^ 2 := by
  intro n
  have hn_ge2 : (2 : ℝ) ≤ n := by dsimp [n]; exact_mod_cast Nat.succ_le_of_lt ha
  have hn_pos : 0 < n := by linarith
  have hn1_pos : 0 < n - 1 := by linarith
  rw [multisetFixedMean_sub_var_eq ha]
  have h1 : ∀ i : Fin k,
      (a i : ℝ) ^ 2 * ((a i : ℝ) - 1) / (n * (n - 1)) -
        (a i : ℝ) ^ 3 * ((a i : ℝ) - 1) / (n ^ 2 * (n - 1)) ≤
        (1 + 1 / (n - 1)) * ((a i : ℝ) ^ 3 / n ^ 2) := fun i ↦ by
    have hai_le : (a i : ℝ) ≤ n :=
      Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ i)
    rcases Nat.eq_zero_or_pos (a i) with hi0 | hi_pos
    · simp [hi0]
    · have hai1 : (1 : ℝ) ≤ a i := by exact_mod_cast hi_pos
      have hsub : (a i : ℝ) ^ 2 * ((a i : ℝ) - 1) / (n * (n - 1)) -
          (a i : ℝ) ^ 3 * ((a i : ℝ) - 1) / (n ^ 2 * (n - 1)) =
          ((a i : ℝ) ^ 2 * ((a i : ℝ) - 1) * (n - (a i : ℝ))) / (n ^ 2 * (n - 1)) := by
        field_simp
      rw [hsub, div_le_iff₀ (mul_pos (sq_pos_of_pos hn_pos) hn1_pos)]
      have hnum : (a i : ℝ) ^ 2 * ((a i : ℝ) - 1) * (n - (a i : ℝ)) ≤
          (a i : ℝ) ^ 3 * n := by
        have : 0 ≤ (a i : ℝ) ^ 2 * ((a i : ℝ) - 1) := mul_nonneg (sq_nonneg _) (by linarith)
        have : n - (a i : ℝ) ≤ n := sub_le_self _ (Nat.cast_nonneg _)
        nlinarith [sq_nonneg (a i : ℝ)]
      have hfac : (1 + 1 / (n - 1)) * ((a i : ℝ) ^ 3 / n ^ 2) * (n ^ 2 * (n - 1)) =
          (a i : ℝ) ^ 3 * n := by field_simp; ring
      linarith
  have hS_sub :
      ∑ i : Fin k, (a i : ℝ) ^ 2 * ((a i : ℝ) - 1) / (n * (n - 1)) -
          ∑ i : Fin k, (a i : ℝ) ^ 3 * ((a i : ℝ) - 1) / (n ^ 2 * (n - 1)) ≤
        (1 + 1 / (n - 1)) * ∑ i : Fin k, (a i : ℝ) ^ 3 / n ^ 2 := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ h1 i
  have hT3_nn : 0 ≤ (2 / (n ^ 2 * (n - 1))) *
      ∑ i : Fin k, ∑ j ∈ Finset.Ioi i, (a i : ℝ) ^ 2 * (a j : ℝ) ^ 2 :=
    mul_nonneg (div_nonneg zero_le_two (mul_nonneg (sq_nonneg _) hn1_pos.le))
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
  linarith

end AuxiliaryInequalities

section TheoremLowermy

/-- Key implication in Theorem `\label{lowermy}` (`lines 674–689`):
under `(\ref{assump})` and `(\ref{infassump})` ($\lambda^2 = o((1/n)\sum_i a_i^3)$),
we necessarily have $\lambda = o(n)$. -/
theorem multisetFixedMean_isLittleO_of_sq_isLittleO_sum_cube
    {k : ℕ → ℕ} {a : ∀ n, Fin (k n) → ℕ}
    (hsum : ∀ᶠ n in Filter.atTop, ∑ i : Fin (k n), a n i = n)
    (hinf : (fun n : ℕ ↦ multisetFixedMean (a n) ^ 2) =o[Filter.atTop]
      (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ i : Fin (k n), (a n i : ℝ) ^ 3)) :
    (fun n : ℕ ↦ multisetFixedMean (a n)) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  rw [Asymptotics.isLittleO_iff] at hinf ⊢
  intro c hc
  filter_upwards [hsum, Filter.eventually_ge_atTop 1,
    hinf (Real.sqrt_pos.mpr hc)] with n hsn hn1 hbound
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hlam_nn : 0 ≤ multisetFixedMean (a n) := multisetFixedMean_nonneg _
  have hsnR : ∑ i : Fin (k n), (a n i : ℝ) = (n : ℝ) := by exact_mod_cast hsn
  have hsq_eq : ∑ i : Fin (k n), (a n i : ℝ) ^ 2 = (n : ℝ) * multisetFixedMean (a n) := by
    rw [multisetFixedMean_def, ← Finset.sum_div, hsnR, mul_div_cancel₀ _ hn_pos.ne']
  have hcube_le : ∑ i : Fin (k n), (a n i : ℝ) ^ 3 ≤
      ((n : ℝ) * multisetFixedMean (a n)) ^ (3 / 2 : ℝ) := by
    rw [← hsq_eq]
    exact sum_cube_le_sum_sq_rpow (a n)
  have hlam_pos : 0 < multisetFixedMean (a n) :=
    lt_of_lt_of_le zero_lt_one (one_le_multisetFixedMean (by omega))
  have hrhs_le : (1 / (n : ℝ)) * ∑ i : Fin (k n), (a n i : ℝ) ^ 3 ≤
      (n : ℝ) ^ (1 / 2 : ℝ) * multisetFixedMean (a n) ^ (3 / 2 : ℝ) := by
    calc (1 / (n : ℝ)) * ∑ i : Fin (k n), (a n i : ℝ) ^ 3
        ≤ (1 / (n : ℝ)) * ((n : ℝ) * multisetFixedMean (a n)) ^ (3 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_left hcube_le (by positivity)
      _ = (n : ℝ) ^ (1 / 2 : ℝ) * multisetFixedMean (a n) ^ (3 / 2 : ℝ) := by
            rw [Real.mul_rpow hn_pos.le hlam_nn,
              show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num,
              Real.rpow_add_one' hn_pos.le (by norm_num)]
            field_simp
  rw [Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity))]
    at hbound
  have hcomb : multisetFixedMean (a n) ^ 2 ≤
      Real.sqrt c * (n : ℝ) ^ (1 / 2 : ℝ) * multisetFixedMean (a n) ^ (3 / 2 : ℝ) := by
    calc multisetFixedMean (a n) ^ 2
        ≤ Real.sqrt c * ((1 / (n : ℝ)) * ∑ i : Fin (k n), (a n i : ℝ) ^ 3) := hbound
      _ ≤ Real.sqrt c * ((n : ℝ) ^ (1 / 2 : ℝ) * multisetFixedMean (a n) ^ (3 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hrhs_le (Real.sqrt_nonneg _)
      _ = Real.sqrt c * (n : ℝ) ^ (1 / 2 : ℝ) * multisetFixedMean (a n) ^ (3 / 2 : ℝ) := by ring
  have hpow_half : multisetFixedMean (a n) ^ (1 / 2 : ℝ) ≤
      Real.sqrt c * (n : ℝ) ^ (1 / 2 : ℝ) := by
    have hpos32 : 0 < multisetFixedMean (a n) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hlam_pos _
    have hsq2 : multisetFixedMean (a n) ^ 2 =
        multisetFixedMean (a n) ^ (1 / 2 : ℝ) * multisetFixedMean (a n) ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_add hlam_pos]
      congr 1; norm_num
    rw [hsq2] at hcomb
    exact le_of_mul_le_mul_right hcomb hpos32
  rw [Real.norm_of_nonneg hlam_nn, Real.norm_of_nonneg hn_pos.le]
  calc multisetFixedMean (a n)
      = (multisetFixedMean (a n) ^ (1 / 2 : ℝ)) ^ 2 := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hlam_nn]; norm_num
    _ ≤ (Real.sqrt c * (n : ℝ) ^ (1 / 2 : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (Real.rpow_nonneg hlam_nn _) hpow_half 2
    _ = c * (n : ℝ) := by
          rw [mul_pow, Real.sq_sqrt hc.le, ← Real.rpow_natCast _ 2,
            ← Real.rpow_mul hn_pos.le]; norm_num

private lemma mean_div_isLittleO_sum_cube_div_sq {k : ℕ → ℕ} {a : ∀ n, Fin (k n) → ℕ}
    (hsum : ∀ᶠ n in Filter.atTop, ∑ i : Fin (k n), a n i = n)
    (hinf : (fun n : ℕ ↦ multisetFixedMean (a n) ^ 2) =o[Filter.atTop]
      (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ i : Fin (k n), (a n i : ℝ) ^ 3)) :
    (fun n : ℕ ↦ multisetFixedMean (a n) / (n : ℝ)) =o[Filter.atTop]
      (fun n : ℕ ↦ (2 / (n : ℝ) ^ 2) * ∑ i : Fin (k n), (a n i : ℝ) ^ 3) := by
  rw [Asymptotics.isLittleO_iff] at hinf ⊢
  intro c hc
  filter_upwards [hsum, Filter.eventually_ge_atTop 1, hinf (by positivity : 0 < 2 * c)]
    with n hsn hn1 hbound
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hlam1 : 1 ≤ multisetFixedMean (a n) := one_le_multisetFixedMean (by omega)
  have hlam_sq : multisetFixedMean (a n) ≤ multisetFixedMean (a n) ^ 2 := by nlinarith
  rw [Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ by positivity))] at hbound
  rw [Real.norm_of_nonneg (div_nonneg (multisetFixedMean_nonneg _) hn_pos.le),
    Real.norm_of_nonneg (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ by positivity))]
  calc multisetFixedMean (a n) / (n : ℝ)
      ≤ multisetFixedMean (a n) ^ 2 / (n : ℝ) :=
          div_le_div_of_nonneg_right hlam_sq hn_pos.le
    _ ≤ (2 * c * ((1 / (n : ℝ)) * ∑ i : Fin (k n), (a n i : ℝ) ^ 3)) / (n : ℝ) :=
          div_le_div_of_nonneg_right hbound hn_pos.le
    _ = c * ((2 / (n : ℝ) ^ 2) * ∑ i : Fin (k n), (a n i : ℝ) ^ 3) := by ring

/-- Equation `\label{explan}`: under `(\ref{assump})` and `(\ref{infassump})`,
$\lambda - \sigma^2 \sim \frac{2}{n^2} \sum_{i=1}^k a_i^3$. -/
theorem multisetFixedMean_sub_var_isEquivalent
    {k : ℕ → ℕ} {a : ∀ n, Fin (k n) → ℕ}
    (hsum : ∀ᶠ n in Filter.atTop, ∑ i : Fin (k n), a n i = n)
    (hinf : (fun n : ℕ ↦ multisetFixedMean (a n) ^ 2) =o[Filter.atTop]
      (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ i : Fin (k n), (a n i : ℝ) ^ 3)) :
    (fun n : ℕ ↦ multisetFixedMean (a n) -
        Var[fun w : MultisetPerm (a n) ↦ (w.fixedPointCount : ℝ);
          multisetUniformMeasure (a n)]) ~[Filter.atTop]
      (fun n : ℕ ↦ (2 / (n : ℝ) ^ 2) * ∑ i : Fin (k n), (a n i : ℝ) ^ 3) := by
  have hlam_o := multisetFixedMean_isLittleO_of_sq_isLittleO_sum_cube hsum hinf
  have hθ_o := multisetMaxBlock_isLittleO_of_mean_isLittleO hsum hlam_o
  have hθ_div0 : Filter.Tendsto (fun n : ℕ ↦ (multisetMaxBlock (a n) : ℝ) / (n : ℝ))
      Filter.atTop (𝓝 0) := hθ_o.tendsto_div_nhds_zero
  have hlam2_o : (fun n : ℕ ↦ multisetFixedMean (a n) ^ 2 / ((n : ℝ) - 1)) =o[Filter.atTop]
      (fun n : ℕ ↦ (2 / (n : ℝ) ^ 2) * ∑ i : Fin (k n), (a n i : ℝ) ^ 3) := by
    rw [Asymptotics.isLittleO_iff] at hinf ⊢
    intro c hc
    filter_upwards [Filter.eventually_ge_atTop 2, hinf (by positivity : 0 < c)]
      with n hn2 hbound
    have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    rw [Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_of_nonneg (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ ↦ by positivity))] at hbound
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) hn1_pos.le),
      Real.norm_of_nonneg (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ ↦ by positivity))]
    calc multisetFixedMean (a n) ^ 2 / ((n : ℝ) - 1)
        ≤ (c * ((1 / (n : ℝ)) * ∑ i : Fin (k n), (a n i : ℝ) ^ 3)) / ((n : ℝ) - 1) :=
            div_le_div_of_nonneg_right hbound hn1_pos.le
      _ ≤ (c * ((1 / (n : ℝ)) * ∑ i : Fin (k n), (a n i : ℝ) ^ 3)) / ((n : ℝ) / 2) := by
            refine div_le_div_of_nonneg_left
              (mul_nonneg hc.le (mul_nonneg (by positivity)
                (Finset.sum_nonneg fun _ _ ↦ by positivity)))
              (by linarith) (by linarith)
      _ = c * ((2 / (n : ℝ) ^ 2) * ∑ i : Fin (k n), (a n i : ℝ) ^ 3) := by
            field_simp
  have hlam1_o := mean_div_isLittleO_sum_cube_div_sq hsum hinf
  rw [Asymptotics.IsEquivalent, Asymptotics.isLittleO_iff]
  intro c hc
  rw [Asymptotics.isLittleO_iff] at hlam1_o hlam2_o
  have hθ_small : ∀ᶠ n : ℕ in Filter.atTop,
      (multisetMaxBlock (a n) : ℝ) / (n : ℝ) ≤ c / 3 :=
    hθ_div0.eventually_le_const (by linarith)
  have h1n_small : ∀ᶠ n : ℕ in Filter.atTop, 1 / ((n : ℝ) - 1) ≤ c := by
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / c + 1)
    filter_upwards [Filter.eventually_ge_atTop (max N 2)] with n hn
    have hN_le : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_left N 2) hn
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_right N 2) hn
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    rw [div_le_iff₀ hn1_pos]
    have hlt : 1 / c < (n : ℝ) - 1 := by linarith
    rw [div_lt_iff₀ hc] at hlt
    nlinarith
  filter_upwards [hsum, Filter.eventually_ge_atTop 2, hθ_small, h1n_small,
    hlam1_o (by positivity : 0 < c / 3), hlam2_o (by positivity : 0 < c / 6)]
    with n hsn hn2 hθn h1n hl1 hl2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn2R : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hsnR : ∑ i : Fin (k n), (a n i : ℝ) = (n : ℝ) := by exact_mod_cast hsn
  have hha : 1 < ∑ i : Fin (k n), a n i := by omega
  have hge := multisetFixedMean_sub_var_ge hha
  have hle := multisetFixedMean_sub_var_le hha
  dsimp only at hge hle
  rw [hsnR] at hge hle
  simp_rw [Pi.sub_apply, variance_fixedPointCount]
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ by positivity))]
  have hS_nn : 0 ≤ (2 / (n : ℝ) ^ 2) * ∑ i : Fin (k n), (a n i : ℝ) ^ 3 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)
  have hS_eq : ∑ i : Fin (k n), (a n i : ℝ) ^ 3 / (n : ℝ) ^ 2 =
      (1 / 2 : ℝ) * ((2 / (n : ℝ) ^ 2) * ∑ i : Fin (k n), (a n i : ℝ) ^ 3) := by
    rw [← Finset.sum_div]; ring
  rw [hS_eq] at hge hle
  rw [show 2 * (1 - (multisetMaxBlock (a n) : ℝ) / (n : ℝ)) *
        ((1 / 2 : ℝ) * ((2 / (n : ℝ) ^ 2) * ∑ i : Fin (k n), (a n i : ℝ) ^ 3)) =
      (2 / (n : ℝ) ^ 2) * ∑ i : Fin (k n), (a n i : ℝ) ^ 3 -
        ((multisetMaxBlock (a n) : ℝ) / (n : ℝ)) *
          ((2 / (n : ℝ) ^ 2) * ∑ i : Fin (k n), (a n i : ℝ) ^ 3) by ring] at hge
  rw [show (2 + 1 / ((n : ℝ) - 1)) *
        ((1 / 2 : ℝ) * ((2 / (n : ℝ) ^ 2) * ∑ i : Fin (k n), (a n i : ℝ) ^ 3)) =
      (2 / (n : ℝ) ^ 2) * ∑ i : Fin (k n), (a n i : ℝ) ^ 3 +
        (1 / 2 : ℝ) * ((1 / ((n : ℝ) - 1)) *
          ((2 / (n : ℝ) ^ 2) * ∑ i : Fin (k n), (a n i : ℝ) ^ 3)) by ring] at hle
  rw [Real.norm_of_nonneg (div_nonneg (multisetFixedMean_nonneg _) hn_pos.le),
    Real.norm_of_nonneg hS_nn] at hl1
  rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) hn1_pos.le),
    Real.norm_of_nonneg hS_nn] at hl2
  have hθS : ((multisetMaxBlock (a n) : ℝ) / (n : ℝ)) *
      ((2 / (n : ℝ) ^ 2) * ∑ i : Fin (k n), (a n i : ℝ) ^ 3) ≤
      (c / 3) * ((2 / (n : ℝ) ^ 2) * ∑ i : Fin (k n), (a n i : ℝ) ^ 3) :=
    mul_le_mul_of_nonneg_right hθn hS_nn
  have h1S : (1 / ((n : ℝ) - 1)) *
      ((2 / (n : ℝ) ^ 2) * ∑ i : Fin (k n), (a n i : ℝ) ^ 3) ≤
      c * ((2 / (n : ℝ) ^ 2) * ∑ i : Fin (k n), (a n i : ℝ) ^ 3) :=
    mul_le_mul_of_nonneg_right h1n hS_nn
  have hlow : -c * ((2 / (n : ℝ) ^ 2) * ∑ i : Fin (k n), (a n i : ℝ) ^ 3) ≤
      (multisetFixedMean (a n) - multisetFixedVar (a n)) -
        (2 / (n : ℝ) ^ 2) * ∑ i : Fin (k n), (a n i : ℝ) ^ 3 := by
    rw [mul_div_assoc 2] at hge
    linarith
  have hupp : (multisetFixedMean (a n) - multisetFixedVar (a n)) -
        (2 / (n : ℝ) ^ 2) * ∑ i : Fin (k n), (a n i : ℝ) ^ 3 ≤
      c * ((2 / (n : ℝ) ^ 2) * ∑ i : Fin (k n), (a n i : ℝ) ^ 3) := by
    linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Under `(\ref{assump})` and `(\ref{infassump})`, $W_n$ is eventually strictly underdispersed:
$\mathrm{Var}(W_n) < \mathbb{E}[W_n]$. -/
theorem underdispersed_of_sq_isLittleO_sum_cube
    {k : ℕ → ℕ} {a : ∀ n, Fin (k n) → ℕ}
    (hsum : ∀ᶠ n in Filter.atTop, ∑ i : Fin (k n), a n i = n)
    (hinf : (fun n : ℕ ↦ multisetFixedMean (a n) ^ 2) =o[Filter.atTop]
      (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ i : Fin (k n), (a n i : ℝ) ^ 3)) :
    ∀ᶠ n : ℕ in Filter.atTop,
      Var[fun w : MultisetPerm (a n) ↦ (w.fixedPointCount : ℝ);
          multisetUniformMeasure (a n)] < multisetFixedMean (a n) := by
  have heq := multisetFixedMean_sub_var_isEquivalent hsum hinf
  rw [Asymptotics.IsEquivalent, Asymptotics.isLittleO_iff] at heq
  filter_upwards [hsum, Filter.eventually_ge_atTop 1, heq (by norm_num : (0 : ℝ) < 1 / 2)]
    with n hsn hn1 hbound
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hsnR : ∑ i : Fin (k n), (a n i : ℝ) = (n : ℝ) := by exact_mod_cast hsn
  have hsum_cube_pos : 0 < ∑ i : Fin (k n), (a n i : ℝ) ^ 3 := by
    have h1 : (n : ℝ) ≤ ∑ i : Fin (k n), (a n i : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ multisetFixedMean (a n) := one_le_multisetFixedMean (by omega)
      rw [multisetFixedMean_def, ← Finset.sum_div, hsnR, le_div_iff₀ hn_pos] at this
      linarith
    have h2 : ∑ i : Fin (k n), (a n i : ℝ) ^ 2 ≤ ∑ i : Fin (k n), (a n i : ℝ) ^ 3 :=
      Finset.sum_le_sum fun i _ ↦ by
        rcases Nat.eq_zero_or_pos (a n i) with hi0 | hi_pos
        · simp [hi0]
        · have hi1 : (1 : ℝ) ≤ (a n i : ℝ) := by exact_mod_cast hi_pos
          calc (a n i : ℝ) ^ 2 = 1 * (a n i : ℝ) ^ 2 := by ring
            _ ≤ (a n i : ℝ) * (a n i : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hi1 (sq_nonneg _)
            _ = (a n i : ℝ) ^ 3 := by ring
    linarith
  have hS_pos : 0 < (2 / (n : ℝ) ^ 2) * ∑ i : Fin (k n), (a n i : ℝ) ^ 3 := by positivity
  rw [Pi.sub_apply, Real.norm_eq_abs, Real.norm_of_nonneg hS_pos.le, abs_le] at hbound
  linarith [hbound.1]

/-- **Theorem `\label{lowermy}`, Part 1**: under `(\ref{assump})` and `(\ref{infassump})`,
the Barbour–Holst–Janson lower bound `\label{lower}` eventually holds for $W_n$. -/
theorem le_tvDist_fixedPointCount_of_sq_isLittleO_sum_cube
    {k : ℕ → ℕ} {a : ∀ n, Fin (k n) → ℕ}
    (hsum : ∀ᶠ n in Filter.atTop, ∑ i : Fin (k n), a n i = n)
    (hinf : (fun n : ℕ ↦ multisetFixedMean (a n) ^ 2) =o[Filter.atTop]
      (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ i : Fin (k n), (a n i : ℝ) ^ 3)) :
    ∀ᶠ n : ℕ in Filter.atTop,
      let lam : ℝ := multisetFixedMean (a n)
      let sigSq : ℝ := Var[fun w : MultisetPerm (a n) ↦ (w.fixedPointCount : ℝ);
        multisetUniformMeasure (a n)]
      let eps : ℝ := min 1 lam * |sigSq / lam - 1|
      (1 / 1600 : ℝ) * eps * (1 + Real.log eps⁻¹)⁻¹ *
          min 1 (max lam 1 * (1 + Real.log eps⁻¹)⁻¹) ≤
        tvDist ((multisetUniformMeasure (a n)).map MultisetPerm.fixedPointCount)
          (poissonMeasure lam.toNNReal) / 2 := by
  filter_upwards [underdispersed_of_sq_isLittleO_sum_cube hsum hinf] with n hlt
  have hmeas : Measurable (MultisetPerm.fixedPointCount : MultisetPerm (a n) → ℕ) := .of_discrete
  have hmem : MemLp (fun w : MultisetPerm (a n) ↦ (w.fixedPointCount : ℝ)) 2
      (multisetUniformMeasure (a n)) := MemLp.of_discrete
  have hlt' : Var[fun w : MultisetPerm (a n) ↦ (w.fixedPointCount : ℝ);
        multisetUniformMeasure (a n)] <
      ∫ w : MultisetPerm (a n), (w.fixedPointCount : ℝ) ∂(multisetUniformMeasure (a n)) := by
    simpa only [integral_fixedPointCount] using hlt
  have hbound :=
    PaperLib.ProbabilityTheory.le_tvDist_map_poissonMeasure_div_two_of_variance_lt
      hmeas hmem hlt'
  simpa only [integral_fixedPointCount] using hbound

/-- **Theorem `\label{lowermy}`, Part 2**:
under `(\ref{assump})` and `(\ref{infassump})`,
$$\varepsilon_n = (1 \wedge \lambda_n)\left|\frac{\sigma_n^2}{\lambda_n} - 1\right|
\sim (\lambda_n^{-1} \wedge 1) \frac{2}{n^2}\sum_{i=1}^k a_i^3.$$ -/
theorem eps_multiset_isEquivalent
    {k : ℕ → ℕ} {a : ∀ n, Fin (k n) → ℕ}
    (hsum : ∀ᶠ n in Filter.atTop, ∑ i : Fin (k n), a n i = n)
    (hinf : (fun n : ℕ ↦ multisetFixedMean (a n) ^ 2) =o[Filter.atTop]
      (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ i : Fin (k n), (a n i : ℝ) ^ 3)) :
    (fun n : ℕ ↦
        min 1 (multisetFixedMean (a n)) *
          |Var[fun w : MultisetPerm (a n) ↦ (w.fixedPointCount : ℝ);
              multisetUniformMeasure (a n)] / multisetFixedMean (a n) - 1|) ~[Filter.atTop]
      (fun n : ℕ ↦
        min ((multisetFixedMean (a n))⁻¹) 1 *
          ((2 / (n : ℝ) ^ 2) * ∑ i : Fin (k n), (a n i : ℝ) ^ 3)) := by
  have heq_sub := multisetFixedMean_sub_var_isEquivalent hsum hinf
  have hunder := underdispersed_of_sq_isLittleO_sum_cube hsum hinf
  have heq_abs :
      (fun n : ℕ ↦
          min 1 (multisetFixedMean (a n)) *
            |Var[fun w : MultisetPerm (a n) ↦ (w.fixedPointCount : ℝ);
                multisetUniformMeasure (a n)] / multisetFixedMean (a n) - 1|) =ᶠ[Filter.atTop]
        (fun n : ℕ ↦
          min ((multisetFixedMean (a n))⁻¹) 1 *
            (multisetFixedMean (a n) -
              Var[fun w : MultisetPerm (a n) ↦ (w.fixedPointCount : ℝ);
                multisetUniformMeasure (a n)])) := by
    filter_upwards [hsum, Filter.eventually_ge_atTop 1, hunder] with n hsn hn1 hlt
    have hlam_pos : 0 < multisetFixedMean (a n) :=
      lt_of_lt_of_le zero_lt_one (one_le_multisetFixedMean (by omega))
    have hsig_lt : Var[fun w : MultisetPerm (a n) ↦ (w.fixedPointCount : ℝ);
        multisetUniformMeasure (a n)] < multisetFixedMean (a n) := hlt
    have hmin_eq : min 1 (multisetFixedMean (a n)) / multisetFixedMean (a n) =
        min ((multisetFixedMean (a n))⁻¹) 1 := by
      have h1 : 1 ≤ multisetFixedMean (a n) := one_le_multisetFixedMean (by omega)
      have h2 : (multisetFixedMean (a n))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
      rw [min_eq_left h1, min_eq_left h2, one_div]
    have habs_eq : |Var[fun w : MultisetPerm (a n) ↦ (w.fixedPointCount : ℝ);
          multisetUniformMeasure (a n)] / multisetFixedMean (a n) - 1| =
        (multisetFixedMean (a n) -
          Var[fun w : MultisetPerm (a n) ↦ (w.fixedPointCount : ℝ);
            multisetUniformMeasure (a n)]) / multisetFixedMean (a n) := by
      have hdiv_lt : Var[fun w : MultisetPerm (a n) ↦ (w.fixedPointCount : ℝ);
          multisetUniformMeasure (a n)] / multisetFixedMean (a n) < 1 :=
        (div_lt_one hlam_pos).mpr hsig_lt
      rw [abs_of_neg (sub_neg.mpr hdiv_lt)]
      field_simp; ring
    rw [habs_eq, ← hmin_eq]; ring
  have hprod := (Asymptotics.IsEquivalent.refl :
    (fun n : ℕ ↦ min ((multisetFixedMean (a n))⁻¹) 1) ~[Filter.atTop]
      (fun n : ℕ ↦ min ((multisetFixedMean (a n))⁻¹) 1)).mul heq_sub
  exact hprod.congr_left heq_abs.symm

end TheoremLowermy

section SectionFourExample

/-- Verification of condition `\label{infassump}` for `sqrtExampleSeq c` ($c > 1$):
$\lambda_n^2 = o((1 / n) \sum_i a_i^3)$. -/
theorem sqrtExampleSeq_sq_isLittleO_sum_cube {c : ℝ} (hc : 1 < c) :
    (fun n : ℕ ↦ multisetFixedMean (sqrtExampleSeq c n) ^ 2) =o[Filter.atTop]
      (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ i : Fin (sqrtExampleDim c n),
        (sqrtExampleSeq c n i : ℝ) ^ 3) := by
  have hc_pos : 0 < c := by linarith
  have hc1 : 0 < (c - 1) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos (sub_pos.mpr hc) _
  have hlam_tend := tendsto_multisetFixedMean_sqrtExampleSeq hc
  have hlam_big : (fun n : ℕ ↦ multisetFixedMean (sqrtExampleSeq c n) ^ 2) =O[Filter.atTop]
      (1 : ℕ → ℝ) := (hlam_tend.pow 2).isBigO_one ℝ
  have hrpow : (1 : ℕ → ℝ) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ (1 / 2 : ℝ)) := by
    refine Asymptotics.isLittleO_of_tendsto'
      (Filter.eventually_atTop.mpr ⟨1, fun _ hn h0 ↦ absurd h0 (by positivity)⟩) ?_
    have ht := (_root_.tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      tendsto_natCast_atTop_atTop
    exact ht.congr' (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ by
      simp [Real.rpow_neg (Nat.cast_nonneg n)]⟩)
  have hsum_asymp : (fun n : ℕ ↦ (n : ℝ) ^ (1 / 2 : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ i : Fin (sqrtExampleDim c n),
        (sqrtExampleSeq c n i : ℝ) ^ 3) := by
    obtain ⟨C, hCpos, hC⟩ := (isBigO_sum_cube_div_sq_sqrtExampleSeq_sub hc).exists_pos
    rw [Asymptotics.isBigOWith_iff] at hC
    refine Asymptotics.isBigO_iff.mpr ⟨2 / (c - 1) ^ (3 / 2 : ℝ), ?_⟩
    obtain ⟨N, hN⟩ := exists_nat_gt ((2 * C / (c - 1) ^ (3 / 2 : ℝ)) ^ 2 + 1)
    filter_upwards [hC, Filter.eventually_ge_atTop (max N 1)] with n hcn hn
    have hn1 : 1 ≤ n := le_trans (le_max_right N 1) hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hN_le : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_left N 1) hn
    have hn_half_pos : 0 < (n : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hn_pos _
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)] at hcn
    have habs_le : (c - 1) ^ (3 / 2 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) - C * (n : ℝ)⁻¹ ≤
        ∑ i : Fin (sqrtExampleDim c n), (sqrtExampleSeq c n i : ℝ) ^ 3 / (n : ℝ) ^ 2 := by
      linarith [(abs_le.mp hcn).1]
    have hC_le : C * (n : ℝ)⁻¹ ≤
        (1 / 2 : ℝ) * ((c - 1) ^ (3 / 2 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))) := by
      have hn_half_eq : (n : ℝ) ^ (-(1 / 2 : ℝ)) = (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ)⁻¹ := by
        rw [show (-(1 / 2 : ℝ)) = (1 / 2 : ℝ) - 1 by norm_num, Real.rpow_sub hn_pos, Real.rpow_one,
          div_eq_mul_inv]
      have hC_half : C ≤ (1 / 2 : ℝ) * (c - 1) ^ (3 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) := by
        have hlt_sq : (2 * C / (c - 1) ^ (3 / 2 : ℝ)) ^ 2 < (n : ℝ) := by linarith
        have hlt_half : 2 * C / (c - 1) ^ (3 / 2 : ℝ) < (n : ℝ) ^ (1 / 2 : ℝ) := by
          rw [← Real.sqrt_eq_rpow]
          exact Real.lt_sqrt_of_sq_lt hlt_sq
        have : 2 * C < (c - 1) ^ (3 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) :=
          (div_lt_iff₀' hc1).mp hlt_half
        linarith
      calc C * (n : ℝ)⁻¹
          ≤ ((1 / 2 : ℝ) * (c - 1) ^ (3 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ)) * (n : ℝ)⁻¹ :=
              mul_le_mul_of_nonneg_right hC_half (inv_nonneg.mpr hn_pos.le)
        _ = (1 / 2 : ℝ) * ((c - 1) ^ (3 / 2 : ℝ) * ((n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ)⁻¹)) := by
              ring
        _ = (1 / 2 : ℝ) * ((c - 1) ^ (3 / 2 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))) := by
              rw [← hn_half_eq]
    have hlow : (1 / 2 : ℝ) * ((c - 1) ^ (3 / 2 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))) ≤
        ∑ i : Fin (sqrtExampleDim c n), (sqrtExampleSeq c n i : ℝ) ^ 3 / (n : ℝ) ^ 2 := by
      linarith
    have hsum_eq :
        (1 / (n : ℝ)) * ∑ i : Fin (sqrtExampleDim c n), (sqrtExampleSeq c n i : ℝ) ^ 3 =
          (n : ℝ) * ∑ i : Fin (sqrtExampleDim c n),
            (sqrtExampleSeq c n i : ℝ) ^ 3 / (n : ℝ) ^ 2 := by
      rw [← Finset.sum_div]; field_simp
    have hmul_eq : (n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) = (n : ℝ) ^ (1 / 2 : ℝ) := by
      nth_rw 1 [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hn_pos]; norm_num
    rw [Real.norm_of_nonneg hn_half_pos.le,
      Real.norm_of_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)),
      hsum_eq]
    calc (n : ℝ) ^ (1 / 2 : ℝ)
        = (2 / (c - 1) ^ (3 / 2 : ℝ)) *
            ((n : ℝ) * ((1 / 2 : ℝ) * ((c - 1) ^ (3 / 2 : ℝ) *
              (n : ℝ) ^ (-(1 / 2 : ℝ))))) := by
            have h1 : (c - 1) ^ (3 / 2 : ℝ) ≠ 0 := hc1.ne'
            calc (n : ℝ) ^ (1 / 2 : ℝ)
                = (2 / (c - 1) ^ (3 / 2 : ℝ)) *
                    ((1 / 2 : ℝ) * (c - 1) ^ (3 / 2 : ℝ) *
                      ((n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)))) := by
                    rw [hmul_eq]; field_simp
              _ = (2 / (c - 1) ^ (3 / 2 : ℝ)) *
                    ((n : ℝ) * ((1 / 2 : ℝ) * ((c - 1) ^ (3 / 2 : ℝ) *
                      (n : ℝ) ^ (-(1 / 2 : ℝ))))) := by
                    ring
      _ ≤ (2 / (c - 1) ^ (3 / 2 : ℝ)) *
            ((n : ℝ) * ∑ i : Fin (sqrtExampleDim c n),
              (sqrtExampleSeq c n i : ℝ) ^ 3 / (n : ℝ) ^ 2) := by
            gcongr
  exact (hlam_big.trans_isLittleO hrpow).trans_isBigO hsum_asymp

/-- Section 4 (`line 720`): for `sqrtExampleSeq c` ($c > 1$),
$\varepsilon_n \sim 2 (c^{-1} \wedge 1) (c - 1)^{3/2} n^{-1/2} =
2 c^{-1} (c - 1)^{3/2} n^{-1/2}$. -/
theorem sqrtExampleSeq_eps_isEquivalent {c : ℝ} (hc : 1 < c) :
    (fun n : ℕ ↦
        min 1 (multisetFixedMean (sqrtExampleSeq c n)) *
          |Var[fun w : MultisetPerm (sqrtExampleSeq c n) ↦ (w.fixedPointCount : ℝ);
              multisetUniformMeasure (sqrtExampleSeq c n)] /
            multisetFixedMean (sqrtExampleSeq c n) - 1|) ~[Filter.atTop]
      (fun n : ℕ ↦
        2 * min (c⁻¹) 1 * (c - 1) ^ (3 / 2 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))) := by
  have heps := eps_multiset_isEquivalent (sum_sqrtExampleSeq hc)
    (sqrtExampleSeq_sq_isLittleO_sum_cube hc)
  have hlam_tend := tendsto_multisetFixedMean_sqrtExampleSeq hc
  have hmin_tend : Filter.Tendsto (fun n : ℕ ↦ min ((multisetFixedMean (sqrtExampleSeq c n))⁻¹) 1)
      Filter.atTop (nhds (min (c⁻¹) 1)) :=
    ((hlam_tend.inv₀ (by linarith)).min tendsto_const_nhds)
  have hc_pos : 0 < c := by linarith
  have hmin_pos : min (c⁻¹) 1 ≠ 0 := (lt_min (inv_pos.mpr hc_pos) one_pos).ne'
  have hmin_eq :
      (fun n : ℕ ↦ min ((multisetFixedMean (sqrtExampleSeq c n))⁻¹) 1) ~[Filter.atTop]
        (fun _ : ℕ ↦ min (c⁻¹) 1) := by
    rw [Asymptotics.IsEquivalent, Asymptotics.isLittleO_iff]
    intro δ hδ
    have hlim : ∀ᶠ n : ℕ in Filter.atTop,
        |min ((multisetFixedMean (sqrtExampleSeq c n))⁻¹) 1 - min (c⁻¹) 1| ≤
          δ * |min (c⁻¹) 1| := by
      have hsub : Filter.Tendsto (fun n : ℕ ↦
          |min ((multisetFixedMean (sqrtExampleSeq c n))⁻¹) 1 - min (c⁻¹) 1|)
          Filter.atTop (nhds 0) := by
        simpa using (hmin_tend.sub_const (min (c⁻¹) 1)).abs
      exact hsub.eventually_le_const (mul_pos hδ (abs_pos.mpr hmin_pos))
    exact hlim.mono fun n hn ↦ by simpa [Real.norm_eq_abs] using hn
  have hcube_sub := isBigO_sum_cube_div_sq_sqrtExampleSeq_sub hc
  have hc32 : (c - 1) ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (sub_pos.mpr hc) _).ne'
  have hinv_rpow : (fun n : ℕ ↦ (n : ℝ)⁻¹) =o[Filter.atTop]
      (fun n : ℕ ↦ (c - 1) ^ (3 / 2 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))) := by
    refine Asymptotics.isLittleO_of_tendsto'
      (Filter.eventually_atTop.mpr ⟨1, fun n hn h0 ↦ by
        have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
        have : 0 < (c - 1) ^ (3 / 2 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
        exact absurd h0 this.ne'⟩) ?_
    have heq_div : ∀ᶠ n : ℕ in Filter.atTop,
        (n : ℝ)⁻¹ / ((c - 1) ^ (3 / 2 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))) =
          ((c - 1) ^ (3 / 2 : ℝ))⁻¹ * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hdiv : (n : ℝ)⁻¹ / (n : ℝ) ^ (-(1 / 2 : ℝ)) = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_sub hn_pos]; norm_num
      calc (n : ℝ)⁻¹ / ((c - 1) ^ (3 / 2 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)))
          = ((c - 1) ^ (3 / 2 : ℝ))⁻¹ * ((n : ℝ)⁻¹ / (n : ℝ) ^ (-(1 / 2 : ℝ))) := by ring
        _ = ((c - 1) ^ (3 / 2 : ℝ))⁻¹ * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by rw [hdiv]
    have ht := ((_root_.tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      tendsto_natCast_atTop_atTop).const_mul ((c - 1) ^ (3 / 2 : ℝ))⁻¹
    simpa only [mul_zero] using ht.congr' (heq_div.mono fun _ h ↦ h.symm)
  have hsum_eq :
      (fun n : ℕ ↦ (2 : ℝ) / (n : ℝ) ^ 2 * ∑ i : Fin (sqrtExampleDim c n),
        (sqrtExampleSeq c n i : ℝ) ^ 3) ~[Filter.atTop]
        (fun n : ℕ ↦ 2 * (c - 1) ^ (3 / 2 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))) := by
    have h1 :
        (fun n : ℕ ↦ ∑ i : Fin (sqrtExampleDim c n), (sqrtExampleSeq c n i : ℝ) ^ 3 / (n : ℝ) ^ 2)
          ~[Filter.atTop]
          (fun n : ℕ ↦ (c - 1) ^ (3 / 2 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))) :=
      (hcube_sub.trans_isLittleO hinv_rpow).isEquivalent
    have h2 := (Asymptotics.IsEquivalent.refl :
      (fun _ : ℕ ↦ (2 : ℝ)) ~[Filter.atTop] (fun _ : ℕ ↦ (2 : ℝ))).mul h1
    refine (h2.congr_left (Filter.Eventually.of_forall fun n ↦ ?_)).congr_right
      (Filter.Eventually.of_forall fun n ↦ ?_)
    · dsimp only [Pi.mul_apply]; rw [← Finset.sum_div]; ring
    · dsimp only [Pi.mul_apply]; ring
  have hprod := hmin_eq.mul hsum_eq
  refine (heps.trans hprod).congr_right (Filter.Eventually.of_forall fun n ↦ ?_)
  dsimp only [Pi.mul_apply]; ring

/-- Section 4 (`lines 720–721`): for `sqrtExampleSeq c` with $c > 1$, there exists $c' > 0$ such
that eventually $c' n^{-1/2} / (\log n)^2 \le \mathrm{d}_{\mathrm{TV}}(\mathcal{L}(W_n),
\mathrm{Po}(\lambda_n))$. -/
theorem eventually_le_tvDist_sqrtExampleSeq_div_log_sq {c : ℝ} (hc : 1 < c) :
    ∃ c' > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop,
      c' * (n : ℝ) ^ (-(1 / 2 : ℝ)) / (Real.log (n : ℝ)) ^ 2 ≤
        tvDist ((multisetUniformMeasure (sqrtExampleSeq c n)).map MultisetPerm.fixedPointCount)
          (poissonMeasure (multisetFixedMean (sqrtExampleSeq c n)).toNNReal) / 2 := by
  have hc_pos : 0 < c := by linarith
  have hc32 : 0 < (c - 1) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos (sub_pos.mpr hc) _
  let K : ℝ := 2 * min (c⁻¹) 1 * (c - 1) ^ (3 / 2 : ℝ)
  have hK_pos : 0 < K := mul_pos (mul_pos two_pos (lt_min (inv_pos.mpr hc_pos) one_pos)) hc32
  have heps_eq := sqrtExampleSeq_eps_isEquivalent hc
  have heps_bd : ∀ᶠ n : ℕ in Filter.atTop,
      (1 / 2 : ℝ) * K * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤
        min 1 (multisetFixedMean (sqrtExampleSeq c n)) *
          |Var[fun w : MultisetPerm (sqrtExampleSeq c n) ↦ (w.fixedPointCount : ℝ);
              multisetUniformMeasure (sqrtExampleSeq c n)] /
            multisetFixedMean (sqrtExampleSeq c n) - 1| ∧
      min 1 (multisetFixedMean (sqrtExampleSeq c n)) *
          |Var[fun w : MultisetPerm (sqrtExampleSeq c n) ↦ (w.fixedPointCount : ℝ);
              multisetUniformMeasure (sqrtExampleSeq c n)] /
            multisetFixedMean (sqrtExampleSeq c n) - 1| ≤
        (3 / 2 : ℝ) * K * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [Asymptotics.IsEquivalent, Asymptotics.isLittleO_iff] at heps_eq
    filter_upwards [heps_eq (by norm_num : (0 : ℝ) < 1 / 2),
      Filter.eventually_ge_atTop 1] with n hn hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hK_nn : 0 ≤ K * (n : ℝ) ^ (-(1 / 2 : ℝ)) := mul_nonneg hK_pos.le (by positivity)
    rw [Pi.sub_apply, Real.norm_eq_abs, Real.norm_of_nonneg hK_nn, abs_le] at hn
    change _ ≤ _ ∧ _ ≤ _
    dsimp [K]
    constructor <;> linarith [hn.1, hn.2]
  have hlam_tend := tendsto_multisetFixedMean_sqrtExampleSeq hc
  have hlam_le_2c : ∀ᶠ n : ℕ in Filter.atTop, multisetFixedMean (sqrtExampleSeq c n) ≤ 2 * c :=
    hlam_tend.eventually_le_const (by linarith)
  have hlam_ge1 : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ multisetFixedMean (sqrtExampleSeq c n) := by
    filter_upwards [sum_sqrtExampleSeq hc, Filter.eventually_ge_atTop 1] with n hsn hn1
    exact one_le_multisetFixedMean (by omega)
  have hlb := le_tvDist_fixedPointCount_of_sq_isLittleO_sum_cube
    (sum_sqrtExampleSeq hc) (sqrtExampleSeq_sq_isLittleO_sum_cube hc)
  have heps_tend0 : Filter.Tendsto (fun n : ℕ ↦
      min 1 (multisetFixedMean (sqrtExampleSeq c n)) *
        |Var[fun w : MultisetPerm (sqrtExampleSeq c n) ↦ (w.fixedPointCount : ℝ);
            multisetUniformMeasure (sqrtExampleSeq c n)] /
          multisetFixedMean (sqrtExampleSeq c n) - 1|) Filter.atTop (𝓝 0) := by
    have hrpow0 : Filter.Tendsto (fun n : ℕ ↦ K * (n : ℝ) ^ (-(1 / 2 : ℝ))) Filter.atTop (𝓝 0) := by
      simpa using ((_root_.tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        tendsto_natCast_atTop_atTop).const_mul K
    exact (heps_eq.symm.tendsto_nhds hrpow0)
  have heps_small : ∀ᶠ n : ℕ in Filter.atTop,
      min 1 (multisetFixedMean (sqrtExampleSeq c n)) *
        |Var[fun w : MultisetPerm (sqrtExampleSeq c n) ↦ (w.fixedPointCount : ℝ);
            multisetUniformMeasure (sqrtExampleSeq c n)] /
          multisetFixedMean (sqrtExampleSeq c n) - 1| ≤
        Real.exp (-(2 * c)) :=
    heps_tend0.eventually_le_const (Real.exp_pos _)
  refine ⟨K / 7200, by positivity, ?_⟩
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((2 / K) ^ 2 + Real.exp 2 + 3)
  filter_upwards [heps_bd, hlam_le_2c, hlam_ge1, heps_small, hlb,
    Filter.eventually_ge_atTop (max N₁ 3)] with n ⟨heps_lo, _⟩ hlam2c hlam1 heps_sm hlb_n hn
  have hn3 : 3 ≤ n := le_trans (le_max_right N₁ 3) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hN1_le : (N₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_left N₁ 3) hn
  have hexp2_lt_n : Real.exp 2 < (n : ℝ) := by
    have : 0 ≤ (2 / K) ^ 2 := sq_nonneg _
    linarith
  have hlog_ge2 : 2 ≤ Real.log (n : ℝ) := by
    rw [← Real.log_exp 2]
    exact Real.log_le_log (Real.exp_pos 2) hexp2_lt_n.le
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  let lam := multisetFixedMean (sqrtExampleSeq c n)
  let sigSq := Var[fun w : MultisetPerm (sqrtExampleSeq c n) ↦ (w.fixedPointCount : ℝ);
    multisetUniformMeasure (sqrtExampleSeq c n)]
  let eps := min 1 lam * |sigSq / lam - 1|
  let L := 1 + Real.log eps⁻¹
  have heps_pos : 0 < eps := lt_of_lt_of_le (by positivity) heps_lo
  have h2c_le_log : 2 * c ≤ Real.log eps⁻¹ := by
    have hexp_inv : Real.exp (2 * c) ≤ eps⁻¹ := by
      calc Real.exp (2 * c) = (Real.exp (-(2 * c)))⁻¹ := by rw [Real.exp_neg, inv_inv]
        _ ≤ eps⁻¹ := inv_anti₀ heps_pos heps_sm
    have hlog_le : Real.log (Real.exp (2 * c)) ≤ Real.log eps⁻¹ :=
      Real.log_le_log (Real.exp_pos _) hexp_inv
    rwa [Real.log_exp] at hlog_le
  have hmax_le_L : max lam 1 ≤ L := by
    have : max lam 1 ≤ 2 * c := max_le hlam2c (by linarith)
    dsimp [L]
    linarith
  have hL_pos : 0 < L := lt_of_lt_of_le (by positivity) hmax_le_L
  have hmax_div_L : max lam 1 * L⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hL_pos]; exact hmax_le_L
  have hmin_ge_L_inv : L⁻¹ ≤ min 1 (max lam 1 * L⁻¹) := by
    rw [min_eq_right hmax_div_L]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (le_max_right lam 1)
      (inv_nonneg.mpr hL_pos.le)
  have heps_inv_le : eps⁻¹ ≤ (2 / K) * (n : ℝ) ^ (1 / 2 : ℝ) := by
    rw [inv_le_comm₀ heps_pos (by positivity)]
    calc ((2 / K) * (n : ℝ) ^ (1 / 2 : ℝ))⁻¹
        = (K / 2) * ((n : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by field_simp
      _ = (1 / 2 : ℝ) * K * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
            rw [← Real.rpow_neg hn_pos.le]; ring
      _ ≤ eps := heps_lo
  have h2K_lt_n : (2 / K) ^ 2 < (n : ℝ) := by
    have : 0 < Real.exp 2 := Real.exp_pos 2
    linarith
  have h2K_lt_sqrt : 2 / K < (n : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.lt_sqrt_of_sq_lt h2K_lt_n
  have heps_inv_le_n : eps⁻¹ ≤ (n : ℝ) := by
    have hmul : (2 / K) * (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_right h2K_lt_sqrt.le (Real.rpow_nonneg hn_pos.le _)
    have hsq : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) = (n : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    exact heps_inv_le.trans (hmul.trans_eq hsq)
  have hL_le : L ≤ (3 / 2 : ℝ) * Real.log (n : ℝ) := by
    have hlog_eps : Real.log eps⁻¹ ≤ Real.log (n : ℝ) :=
      Real.log_le_log (inv_pos.mpr heps_pos) heps_inv_le_n
    dsimp [L]
    linarith
  have hL_inv_ge : ((3 / 2 : ℝ) * Real.log (n : ℝ))⁻¹ ≤ L⁻¹ :=
    inv_anti₀ hL_pos hL_le
  have hsq_ge : (((3 / 2 : ℝ) * Real.log (n : ℝ))⁻¹) ^ 2 ≤ L⁻¹ * min 1 (max lam 1 * L⁻¹) := by
    calc (((3 / 2 : ℝ) * Real.log (n : ℝ))⁻¹) ^ 2
        = ((3 / 2 : ℝ) * Real.log (n : ℝ))⁻¹ * ((3 / 2 : ℝ) * Real.log (n : ℝ))⁻¹ := sq _
      _ ≤ L⁻¹ * L⁻¹ := mul_le_mul hL_inv_ge hL_inv_ge (by positivity) (inv_nonneg.mpr hL_pos.le)
      _ ≤ L⁻¹ * min 1 (max lam 1 * L⁻¹) :=
            mul_le_mul_of_nonneg_left hmin_ge_L_inv (inv_nonneg.mpr hL_pos.le)
  have hprod_ge :
      (K / 7200) * (n : ℝ) ^ (-(1 / 2 : ℝ)) / (Real.log (n : ℝ)) ^ 2 ≤
        (1 / 1600 : ℝ) * eps * L⁻¹ * min 1 (max lam 1 * L⁻¹) := by
    calc (K / 7200) * (n : ℝ) ^ (-(1 / 2 : ℝ)) / (Real.log (n : ℝ)) ^ 2
        = (1 / 1600 : ℝ) * ((1 / 2 : ℝ) * K * (n : ℝ) ^ (-(1 / 2 : ℝ))) *
            (((3 / 2 : ℝ) * Real.log (n : ℝ))⁻¹) ^ 2 := by
            field_simp; ring
      _ ≤ (1 / 1600 : ℝ) * eps * (L⁻¹ * min 1 (max lam 1 * L⁻¹)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left heps_lo (by positivity)) hsq_ge
              (by positivity) (by positivity)
      _ = (1 / 1600 : ℝ) * eps * L⁻¹ * min 1 (max lam 1 * L⁻¹) := by ring
  exact hprod_ge.trans hlb_n

/-- **Abstract Slow-Rate Headline Theorem (`lines 198–200`)**: for every $c > 1$, there exists a
sequence of multisets $a(n)$ on $n$ letters ($\sum_i a_n(i) = n$ eventually) whose expected number
of fixed points satisfies $\lambda_n \to c$, whose fixed-point count converges in total variation to
$\mathrm{Po}(c)$, and yet $\mathrm{d}_{\mathrm{TV}}(\mathcal{L}(W_n), \mathrm{Po}(\lambda_n))$
decays no faster than $c' n^{-1/2} / (\log n)^2$ for some $c' > 0$. -/
theorem exists_seq_tendsto_poissonMeasure_and_lower_rpow_neg_half_div_log_sq
    {c : ℝ} (hc : 1 < c) :
    ∃ (k : ℕ → ℕ) (a : ∀ n, Fin (k n) → ℕ),
      (∀ᶠ n in Filter.atTop, ∑ i : Fin (k n), a n i = n) ∧
      Filter.Tendsto (fun n ↦ multisetFixedMean (a n)) Filter.atTop (𝓝 c) ∧
      Filter.Tendsto (fun n ↦
          tvDist ((multisetUniformMeasure (a n)).map MultisetPerm.fixedPointCount)
            (poissonMeasure c.toNNReal) / 2)
        Filter.atTop (𝓝 0) ∧
      ∃ c' > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop,
        c' * (n : ℝ) ^ (-(1 / 2 : ℝ)) / (Real.log (n : ℝ)) ^ 2 ≤
          tvDist ((multisetUniformMeasure (a n)).map MultisetPerm.fixedPointCount)
            (poissonMeasure (multisetFixedMean (a n)).toNNReal) / 2 :=
  ⟨sqrtExampleDim c, sqrtExampleSeq c, sum_sqrtExampleSeq hc,
    tendsto_multisetFixedMean_sqrtExampleSeq hc,
    (ge_one_and_tendsto_tvDist_fixedPointCount_const
      (sum_sqrtExampleSeq hc) (tendsto_multisetFixedMean_sqrtExampleSeq hc)).2,
    eventually_le_tvDist_sqrtExampleSeq_div_log_sq hc⟩

/-- Disproof of the literal Corollary `\label{rate}` `O(\lambda^{3/2} n^{-1/2})` decay claim on
`line 621` under $\lambda = o(n^{2/3})$: for $a_0 = \lceil n^{3/4} \rceil$
and remaining letters $1$, one has $\lambda_n = \Theta(n^{1/2}) = o(n^{2/3})$, so the actual
total variation distance converges to $0$ (by `tendsto_tvDist_fixedPointCount_zero_of_isLittleO`),
whereas $\lambda_n^{3/2} n^{-1/2} \to \infty$ instead of $o(1)$. -/
theorem not_tendsto_corbound_of_rpow_half :
    let k : ℕ → ℕ := fun n ↦ n - Nat.ceil ((n : ℝ) ^ (3 / 4 : ℝ)) + 1
    let a : ∀ n, Fin (k n) → ℕ :=
      fun n i ↦ if i.1 = 0 then Nat.ceil ((n : ℝ) ^ (3 / 4 : ℝ)) else 1
    (∀ᶠ n : ℕ in Filter.atTop, ∑ i : Fin (k n), a n i = n) ∧
      ((fun n : ℕ ↦ multisetFixedMean (a n)) =o[Filter.atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ (2 / 3 : ℝ))) ∧
      Filter.Tendsto (fun n : ℕ ↦
          tvDist ((multisetUniformMeasure (a n)).map MultisetPerm.fixedPointCount)
            (poissonMeasure (multisetFixedMean (a n)).toNNReal) / 2)
        Filter.atTop (𝓝 0) ∧
      Filter.Tendsto (fun n : ℕ ↦
          multisetFixedMean (a n) ^ (3 / 2 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)))
        Filter.atTop Filter.atTop := by
  intro k a
  have hbounds : ∀ᶠ n : ℕ in Filter.atTop,
      1 ≤ Nat.ceil ((n : ℝ) ^ (3 / 4 : ℝ)) ∧ Nat.ceil ((n : ℝ) ^ (3 / 4 : ℝ)) ≤ n := by
    refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    refine ⟨Nat.one_le_ceil_iff.mpr
      (lt_of_lt_of_le zero_lt_one (Real.one_le_rpow hn1 (by norm_num))), ?_⟩
    rw [Nat.ceil_le]
    exact (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num : (3 / 4 : ℝ) ≤ 1)).trans_eq
      (Real.rpow_one _)
  have hsum : ∀ᶠ n : ℕ in Filter.atTop, ∑ i : Fin (k n), a n i = n := by
    filter_upwards [hbounds] with n ⟨_, hmn⟩
    dsimp [a, k]
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact Nat.add_sub_cancel' hmn
  have hlam_eq : ∀ᶠ n : ℕ in Filter.atTop,
      (n : ℝ) ^ (1 / 2 : ℝ) ≤ multisetFixedMean (a n) ∧
        multisetFixedMean (a n) ≤ 4 * (n : ℝ) ^ (1 / 2 : ℝ) + 1 := by
    filter_upwards [hbounds, hsum, Filter.eventually_ge_atTop 1] with n ⟨_, hmn⟩ hsn hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hsnR : ∑ i : Fin (k n), (a n i : ℝ) = (n : ℝ) := by exact_mod_cast hsn
    let m : ℕ := Nat.ceil ((n : ℝ) ^ (3 / 4 : ℝ))
    have hmean : multisetFixedMean (a n) = ((m : ℝ) ^ 2 + ((n : ℝ) - (m : ℝ))) / (n : ℝ) := by
      rw [multisetFixedMean_def, ← Finset.sum_div, hsnR]
      congr 1
      change (∑ i : Fin (n - m + 1), ((if i.1 = 0 then m else 1 : ℕ) : ℝ) ^ 2) = _
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, Nat.cast_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
      rw [Nat.cast_sub hmn]
    have hr_nn : 0 ≤ (n : ℝ) ^ (3 / 4 : ℝ) := by positivity
    have hm_ge : (n : ℝ) ^ (3 / 4 : ℝ) ≤ (m : ℝ) := Nat.le_ceil _
    have hm_le : (m : ℝ) ≤ 2 * (n : ℝ) ^ (3 / 4 : ℝ) := by
      have h1 : 1 ≤ (n : ℝ) ^ (3 / 4 : ℝ) := Real.one_le_rpow (by exact_mod_cast hn1) (by norm_num)
      linarith [Nat.ceil_lt_add_one hr_nn]
    have hpow2 : ((n : ℝ) ^ (3 / 4 : ℝ)) ^ 2 = (n : ℝ) ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_pos.le]; norm_num
    have hm2_ge : (n : ℝ) ^ (3 / 2 : ℝ) ≤ (m : ℝ) ^ 2 := by
      rw [← hpow2]; exact pow_le_pow_left₀ hr_nn hm_ge 2
    have hm2_le : (m : ℝ) ^ 2 ≤ 4 * (n : ℝ) ^ (3 / 2 : ℝ) := by
      calc (m : ℝ) ^ 2
          ≤ (2 * (n : ℝ) ^ (3 / 4 : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hm_le 2
        _ = 4 * ((n : ℝ) ^ (3 / 4 : ℝ)) ^ 2 := by ring
        _ = 4 * (n : ℝ) ^ (3 / 2 : ℝ) := by rw [hpow2]
    have hdiv_pow : (n : ℝ) ^ (3 / 2 : ℝ) / (n : ℝ) = (n : ℝ) ^ (1 / 2 : ℝ) := by
      rw [show (1 / 2 : ℝ) = (3 / 2 : ℝ) - 1 by norm_num, Real.rpow_sub hn_pos, Real.rpow_one]
    have hnm_nn : 0 ≤ (n : ℝ) - (m : ℝ) := sub_nonneg.mpr (by exact_mod_cast hmn)
    have hnm_le : (n : ℝ) - (m : ℝ) ≤ (n : ℝ) := sub_le_self _ (Nat.cast_nonneg _)
    rw [hmean]
    constructor
    · calc (n : ℝ) ^ (1 / 2 : ℝ)
          = (n : ℝ) ^ (3 / 2 : ℝ) / (n : ℝ) := hdiv_pow.symm
        _ ≤ ((m : ℝ) ^ 2 + ((n : ℝ) - (m : ℝ))) / (n : ℝ) :=
              div_le_div_of_nonneg_right (by linarith) hn_pos.le
    · calc ((m : ℝ) ^ 2 + ((n : ℝ) - (m : ℝ))) / (n : ℝ)
          ≤ (4 * (n : ℝ) ^ (3 / 2 : ℝ) + (n : ℝ)) / (n : ℝ) :=
              div_le_div_of_nonneg_right (by linarith) hn_pos.le
        _ = 4 * (n : ℝ) ^ (1 / 2 : ℝ) + 1 := by
              rw [← hdiv_pow]; field_simp
  have hlam_o : (fun n : ℕ ↦ multisetFixedMean (a n)) =o[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (2 / 3 : ℝ)) := by
    have hbig : (fun n : ℕ ↦ multisetFixedMean (a n)) =O[Filter.atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ (1 / 2 : ℝ)) := by
      refine Asymptotics.isBigO_iff.mpr ⟨5, ?_⟩
      filter_upwards [hlam_eq, Filter.eventually_ge_atTop 1] with n ⟨_, hhi⟩ hn1
      have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      have h1pow : 1 ≤ (n : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hn1R (by norm_num)
      rw [Real.norm_of_nonneg (multisetFixedMean_nonneg _),
        Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
      linarith
    have ho : (fun n : ℕ ↦ (n : ℝ) ^ (1 / 2 : ℝ)) =o[Filter.atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ (2 / 3 : ℝ)) := by
      refine Asymptotics.isLittleO_of_tendsto'
        (Filter.eventually_atTop.mpr ⟨1, fun _ hn h0 ↦ absurd h0 (by positivity)⟩) ?_
      have hdiv : ∀ᶠ n : ℕ in Filter.atTop,
          (n : ℝ) ^ (1 / 2 : ℝ) / (n : ℝ) ^ (2 / 3 : ℝ) = (n : ℝ) ^ (-(1 / 6 : ℝ)) :=
        Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ by
          rw [← Real.rpow_sub (by exact_mod_cast hn)]; norm_num⟩
      exact ((_root_.tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 6)).comp
        tendsto_natCast_atTop_atTop).congr' (hdiv.mono fun _ h ↦ h.symm)
    exact hbig.trans_isLittleO ho
  have hcor_atTop : Filter.Tendsto (fun n : ℕ ↦
      multisetFixedMean (a n) ^ (3 / 2 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)))
      Filter.atTop Filter.atTop := by
    have hpow_ge : ∀ᶠ n : ℕ in Filter.atTop,
        (n : ℝ) ^ (1 / 4 : ℝ) ≤
          multisetFixedMean (a n) ^ (3 / 2 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      filter_upwards [hlam_eq, Filter.eventually_ge_atTop 1] with n ⟨hlo, _⟩ hn1
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      have h1 : ((n : ℝ) ^ (1 / 2 : ℝ)) ^ (3 / 2 : ℝ) ≤ multisetFixedMean (a n) ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hn_pos.le _) hlo (by norm_num)
      have h2 : ((n : ℝ) ^ (1 / 2 : ℝ)) ^ (3 / 2 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) =
          (n : ℝ) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_mul hn_pos.le, ← Real.rpow_add hn_pos]; norm_num
      calc (n : ℝ) ^ (1 / 4 : ℝ)
          = ((n : ℝ) ^ (1 / 2 : ℝ)) ^ (3 / 2 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := h2.symm
        _ ≤ multisetFixedMean (a n) ^ (3 / 2 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
              mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hn_pos.le _)
    have ht14 : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / 4 : ℝ)) Filter.atTop Filter.atTop :=
      (_root_.tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop
    exact Filter.tendsto_atTop_mono' Filter.atTop hpow_ge ht14
  exact ⟨hsum, hlam_o, tendsto_tvDist_fixedPointCount_zero_of_isLittleO hsum hlam_o, hcor_atTop⟩

/-- Witness refuting the proof-step deduction (`lines 681–683`) that the interior critical point
$\tilde{x}_i = \sqrt{c / k}$ (with objective value $k^{-1/2} c^{3/2}$) maximizes $\sum_i x_i^3$
subject to $\sum_i x_i^2 = c$: for $k = 5$, $c = 1$, and
$x = (4/5, 3/10, 3/10, 3/10, 3/10) \in (0, \infty)^5$, one has $\sum_{i=1}^5 x_i^2 = 1$ while
$\sum_{i=1}^5 x_i^3 = 31/50 = 0.62 > 1/\sqrt{5}$. (Indeed $\tilde{x}$ is the minimum on
$(0,\infty)^k$ by power-mean monotonicity, and the maximum $c^{3/2}$ occurs on the boundary.) -/
theorem exists_pos_sum_sq_eq_one_and_sum_cube_gt_div_sqrt :
    ∃ x : Fin 5 → ℝ,
      (∀ i, 0 < x i) ∧
      (∑ i : Fin 5, x i ^ 2 = 1) ∧
      ((1 : ℝ) / Real.sqrt 5 < ∑ i : Fin 5, x i ^ 3) := by
  refine ⟨![4 / 5, 3 / 10, 3 / 10, 3 / 10, 3 / 10], ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num
  · simp [Fin.sum_univ_five]
    norm_num
  · have hsum : (∑ i : Fin 5, (![4 / 5, 3 / 10, 3 / 10, 3 / 10, 3 / 10] : Fin 5 → ℝ) i ^ 3) =
        31 / 50 := by
      simp [Fin.sum_univ_five]
      norm_num
    rw [hsum, div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    have hsqrt5 : 2 < Real.sqrt 5 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith

/-- Witness at $c = 1/4 \in (0, 1]$ refuting the inequality $c^{3/2} \le c^2$ written on
`line 688`: $(1/4)^2 = 1/16 < 1/8 = (1/4)^{3/2}$. -/
theorem rpow_two_lt_rpow_three_halves_quarter :
    (0 : ℝ) < 1 / 4 ∧ (1 / 4 : ℝ) ≤ 1 ∧
      ((1 / 4 : ℝ) ^ (2 : ℝ) < (1 / 4 : ℝ) ^ (3 / 2 : ℝ)) := by
  have h16 : (1 / 4 : ℝ) ^ (2 : ℝ) = 1 / 16 := by norm_num
  have h8 : (1 / 4 : ℝ) ^ (3 / 2 : ℝ) = 1 / 8 := by
    rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by positivity)]
    norm_num
  refine ⟨by norm_num, by norm_num, ?_⟩
  rw [h16, h8]
  norm_num

end SectionFourExample

end Papers.arxiv_2608_00710
