module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandra V. Antoniouk, Anatoly N.
   Kochubei, "Monotonicity Property of Non-Archimedean Heat Equation", arXiv:2606.20567,
   https://arxiv.org/abs/2606.20567. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_20567.HeatKernel
public import Papers.arxiv_2606_20567.CoefficientMonotonicity

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import TauCeti.NumberTheory.LocalField.Padic

/-!
# Sharpness Witness at the Boundary Case $N = 0$

In Section 4 of Antoniouk--Kochubei (`arXiv:2606.20567v3`, `monotone-4.tex`), the unnumbered
Theorem establishes $G_{\alpha_0}(t, x, x) > G_{\alpha_1}(t, x, x)$ for $N \le -1$ and
$n < \alpha_0 < \alpha_1$. This module formalizes an explicit $\mathbb{Q}_2$ witness showing
that the hypothesis $N \le -1$ is sharp: at $N = 0$, the boundary eigenvalue
$\lambda_0^{(\alpha)} = \frac{q - 1}{q(1 - q^{-\alpha - 1})}$ is strictly decreasing in
$\alpha$, and for $K = \mathbb{Q}_2$, $n = 1$, $N = 0$, $1 < \alpha_0 = 2 < \alpha_1 = 3$,
$t = 1 > 0$, and $x = 0 \in \Omega = \{y \in \mathbb{Q}_2^1 \mid \|y\|_{\mathbb{Q}_2^1} \le 1\}$,
both $G_2(1, 0, 0)$ and $G_3(1, 0, 0)$ are real and satisfy
$$G_2(1, 0, 0) \le \frac{28}{27} e^{-4/7} < e^{-8/15} < G_3(1, 0, 0).$$

## Main declarations

* `Papers.«arxiv-2606.20567».zero_mem_ultrametricBall_padicTwo_zero`: membership of
  $0 \in \mathbb{Q}_2^1$ in $\Omega$ for $N = 0$.
* `Papers.«arxiv-2606.20567».dirichletHeatKernel_padicTwo_zero_two_im`,
  `Papers.«arxiv-2606.20567».dirichletHeatKernel_padicTwo_zero_three_im`: vanishing of the
  imaginary parts of $G_2(1, 0, 0)$ and $G_3(1, 0, 0)$ over $\mathbb{Q}_2$.
* `Papers.«arxiv-2606.20567».dirichletHeatKernel_padicTwo_zero_two_lt_three`: strict inequality
  $\mathrm{Re}\,G_2(1, 0, 0) < \mathrm{Re}\,G_3(1, 0, 0)$ for $K = \mathbb{Q}_2$, $n = 1$, $N = 0$,
  $\alpha_0 = 2$, $\alpha_1 = 3$, $t = 1$, and $x = 0 \in \Omega$.

## Source correspondence

* Section 4 (`monotone-4.tex`, sharpness of the $N \le -1$ hypothesis in the unnumbered Theorem):
  `zero_mem_ultrametricBall_padicTwo_zero`, `dirichletHeatKernel_padicTwo_zero_two_im`,
  `dirichletHeatKernel_padicTwo_zero_three_im`,
  `dirichletHeatKernel_padicTwo_zero_two_lt_three`.
-/

public section

open Filter MeasureTheory Measure Set Topology ValuativeRel

namespace Papers.arxiv_2606_20567

section PadicTwoBoundaryCounterexample

private lemma residueCard_unramified_padicTwo_one :
    residueCard (UnramifiedExtension ℚ_[2] 1) = 2 := by
  rw [residueCard_def, natCard_residueField_unramifiedExtension, Padic.natCard_residueField]
  norm_num

private lemma dirichletBoundaryEigenvalue_unramified_padicTwo_zero_two :
    dirichletBoundaryEigenvalue (UnramifiedExtension ℚ_[2] 1) 0 (2 / (1 : ℕ)) = 4 / 7 := by
  rw [dirichletBoundaryEigenvalue_def, ← residueCard_def, residueCard_unramified_padicTwo_one]
  norm_num [show -(2 / (1 : ℕ) : ℝ) - 1 = (-3 : ℤ) by norm_num, Real.rpow_intCast]

private lemma dirichletBoundaryEigenvalue_unramified_padicTwo_zero_three :
    dirichletBoundaryEigenvalue (UnramifiedExtension ℚ_[2] 1) 0 (3 / (1 : ℕ)) = 8 / 15 := by
  rw [dirichletBoundaryEigenvalue_def, ← residueCard_def, residueCard_unramified_padicTwo_one]
  norm_num [show -(3 / (1 : ℕ) : ℝ) - 1 = (-4 : ℤ) by norm_num, Real.rpow_intCast]

private lemma vtConst_unramified_padicTwo_one_two :
    vtConst (UnramifiedExtension ℚ_[2] 1) 1 2 = 24 / 7 := by
  rw [vtConst_def, ← residueCard_def, residueCard_unramified_padicTwo_one]
  norm_num [show (2 : ℝ) = ((2 : ℤ) : ℝ) by norm_num,
    show -(2 : ℝ) - (1 : ℕ) = (-3 : ℤ) by norm_num, Real.rpow_intCast]

private lemma four_pow_ge_one_add_three_mul (k : ℕ) :
    (1 : ℝ) + 3 * (k : ℝ) ≤ (4 : ℝ) ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    push_cast
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    calc (1 : ℝ) + 3 * ((k : ℝ) + 1)
      _ ≤ 4 * (1 + 3 * (k : ℝ)) := by linarith
      _ ≤ 4 * (4 : ℝ) ^ k := mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = (4 : ℝ) ^ (k + 1) := by ring

private lemma kozyrevEigenvalue_unramified_padicTwo_zero_two_ge (k : ℕ) :
    17 / 5 + 8 * (k : ℝ) ≤ kozyrevEigenvalue (UnramifiedExtension ℚ_[2] 1) 0 2 k := by
  rw [kozyrevEigenvalue_eq (UnramifiedExtension ℚ_[2] 1) 0 (by norm_num : (0 : ℝ) < 2) k,
    vtConst_unramified_padicTwo_one_two, residueCard_unramified_padicTwo_one]
  norm_num only [Nat.cast_ofNat, Int.cast_zero, neg_zero, zero_add, mul_zero]
  have hdiff_nonneg : 0 ≤ (2 : ℝ) ^ (2 * (k : ℝ)) - 1 := by
    refine sub_nonneg.mpr (Real.one_le_rpow (by norm_num) ?_)
    positivity
  have hpow_eq : (2 : ℝ) ^ (2 * (k : ℝ)) = (4 : ℝ) ^ k := by
    rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    norm_num
  have h4k := four_pow_ge_one_add_three_mul k
  nlinarith

private lemma exp_neg_seventeen_fifths_lt : Real.exp (-17 / 5) < 1 / 28 := by
  have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 17 / 5) 7
  have hpoly : (28 : ℝ) < ∑ i ∈ Finset.range 7, (17 / 5 : ℝ) ^ i / (i.factorial : ℝ) := by
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  have hexp_gt : (28 : ℝ) < Real.exp (17 / 5) := hpoly.trans_le hsum
  have hprod : Real.exp (-17 / 5) * Real.exp (17 / 5) = 1 := by
    rw [← Real.exp_add]
    norm_num
  nlinarith [Real.exp_pos (-17 / 5)]

private lemma two_mul_exp_neg_eight_lt : 2 * Real.exp (-8) < 1 / 500 := by
  have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 4) 5
  have hpoly : (34 : ℝ) < ∑ i ∈ Finset.range 5, (4 : ℝ) ^ i / (i.factorial : ℝ) := by
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  have hexp4 : (34 : ℝ) < Real.exp 4 := hpoly.trans_le hsum
  have hexp8 : (34 : ℝ) ^ 2 < Real.exp 8 := by
    have h8 : Real.exp 8 = Real.exp 4 * Real.exp 4 := by
      rw [← Real.exp_add]
      norm_num
    rw [h8, sq]
    nlinarith [Real.exp_pos 4]
  have hprod : Real.exp (-8) * Real.exp 8 = 1 := by
    rw [← Real.exp_add]
    norm_num
  nlinarith [Real.exp_pos (-8)]

private lemma heatKernelLocal_unramified_padicTwo_zero_two_re_le :
    (heatKernelLocal (UnramifiedExtension ℚ_[2] 1) 0 2 1 0 0).re ≤ 28 / 27 := by
  set L := UnramifiedExtension ℚ_[2] 1
  have h0 : (0 : L) ∈ TauCeti.valuationBall L (-0) :=
    (TauCeti.valuationBallAddSubgroup L 0).zero_mem
  rw [heatKernelLocal_diag_eq L 0 2 1 h0, Complex.ofReal_re]
  have hterm_nonneg (k : ℕ) :
      0 ≤ Real.exp (-1 * kozyrevEigenvalue L 0 2 k) *
        (((residueCard L : ℝ) - 1) * (residueCard L : ℝ) ^ ((-0 : ℝ) + (k : ℝ))) := by
    rw [residueCard_unramified_padicTwo_one]
    positivity
  have hterm_le (k : ℕ) :
      Real.exp (-1 * kozyrevEigenvalue L 0 2 k) *
        (((residueCard L : ℝ) - 1) * (residueCard L : ℝ) ^ ((-0 : ℝ) + (k : ℝ))) ≤
      (1 / 28 : ℝ) * (1 / 500 : ℝ) ^ k := by
    have heig := kozyrevEigenvalue_unramified_padicTwo_zero_two_ge k
    have hexp_le : Real.exp (-1 * kozyrevEigenvalue L 0 2 k) ≤
        Real.exp (-17 / 5) * (Real.exp (-8)) ^ k := by
      calc Real.exp (-1 * kozyrevEigenvalue L 0 2 k)
        _ ≤ Real.exp (-17 / 5 + (k : ℝ) * (-8)) := Real.exp_le_exp.mpr (by linarith)
        _ = Real.exp (-17 / 5) * (Real.exp (-8)) ^ k := by rw [Real.exp_add, Real.exp_nat_mul]
    rw [residueCard_unramified_padicTwo_one]
    norm_num only [Nat.cast_ofNat, neg_zero, zero_add, one_mul]
    rw [Real.rpow_natCast]
    calc Real.exp (-1 * kozyrevEigenvalue L 0 2 k) * (2 : ℝ) ^ k
      _ ≤ (Real.exp (-17 / 5) * (Real.exp (-8)) ^ k) * (2 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_right hexp_le (by positivity)
      _ = Real.exp (-17 / 5) * (2 * Real.exp (-8)) ^ k := by
          rw [mul_assoc, mul_comm ((Real.exp (-8)) ^ k), ← mul_pow]
      _ ≤ (1 / 28 : ℝ) * (1 / 500 : ℝ) ^ k :=
          mul_le_mul exp_neg_seventeen_fifths_lt.le
            (pow_le_pow_left₀ (by positivity) two_mul_exp_neg_eight_lt.le k)
            (by positivity) (by norm_num)
  have hgeom_sum : Summable (fun k : ℕ ↦ (1 / 28 : ℝ) * (1 / 500 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 500 : ℝ) < 1)).mul_left _
  have hseries_sum :
      Summable (fun k : ℕ ↦ Real.exp (-1 * kozyrevEigenvalue L 0 2 k) *
        (((residueCard L : ℝ) - 1) * (residueCard L : ℝ) ^ ((-0 : ℝ) + (k : ℝ)))) :=
    Summable.of_nonneg_of_le hterm_nonneg hterm_le hgeom_sum
  have htsum_le :
      (∑' k : ℕ, Real.exp (-1 * kozyrevEigenvalue L 0 2 k) *
        (((residueCard L : ℝ) - 1) * (residueCard L : ℝ) ^ ((-0 : ℝ) + (k : ℝ)))) ≤
      ∑' k : ℕ, (1 / 28 : ℝ) * (1 / 500 : ℝ) ^ k :=
    hseries_sum.tsum_le_tsum hterm_le hgeom_sum
  rw [tsum_mul_left,
    tsum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 500 : ℝ) < 1)] at htsum_le
  linarith

/-- The origin $0 \in \mathbb{Q}_2^1$ lies in the unit ultrametric ball
$\Omega = \{x \in \mathbb{Q}_2^1 \mid \|x\|_{\mathbb{Q}_2^1} \le 1\}$ at $N = 0$. -/
theorem zero_mem_ultrametricBall_padicTwo_zero :
    (0 : Fin 1 → ℚ_[2]) ∈ ultrametricBall ℚ_[2] 1 0 := by
  rw [mem_ultrametricBall_iff, supAbsNorm_zero, zpow_zero]
  norm_num

/-- At $K = \mathbb{Q}_2$, $n = 1$, $N = 0$, $\alpha = 2$, $t = 1$, and $x = 0 \in \Omega$, the
Dirichlet heat kernel value $G_2(1, 0, 0)$ has zero imaginary part. -/
theorem dirichletHeatKernel_padicTwo_zero_two_im :
    (dirichletHeatKernel ℚ_[2] 1 0 2 1 0 0).im = 0 :=
  dirichletHeatKernel_diag_im ℚ_[2] 1 0 (by norm_num) (by norm_num)
    zero_mem_ultrametricBall_padicTwo_zero

/-- At $K = \mathbb{Q}_2$, $n = 1$, $N = 0$, $\alpha = 3$, $t = 1$, and $x = 0 \in \Omega$, the
Dirichlet heat kernel value $G_3(1, 0, 0)$ has zero imaginary part. -/
theorem dirichletHeatKernel_padicTwo_zero_three_im :
    (dirichletHeatKernel ℚ_[2] 1 0 3 1 0 0).im = 0 :=
  dirichletHeatKernel_diag_im ℚ_[2] 1 0 (by norm_num) (by norm_num)
    zero_mem_ultrametricBall_padicTwo_zero

/-- **Sharpness of $N \le -1$ at the boundary case $N = 0$**: for $K = \mathbb{Q}_2$, $n = 1$,
$N = 0$, $1 < \alpha_0 = 2 < \alpha_1 = 3$, $t = 1 > 0$, and $x = 0 \in \Omega$, the diagonal
Dirichlet heat kernel values satisfy
$$\mathrm{Re}\,G_2(1, 0, 0) < \mathrm{Re}\,G_3(1, 0, 0),$$
demonstrating that the $N \le -1$ hypothesis of the unnumbered Theorem in Section 4 of
`monotone-4.tex` cannot be relaxed to $N \le 0$. -/
theorem dirichletHeatKernel_padicTwo_zero_two_lt_three :
    (dirichletHeatKernel ℚ_[2] 1 0 2 1 0 0).re <
      (dirichletHeatKernel ℚ_[2] 1 0 3 1 0 0).re := by
  set L := UnramifiedExtension ℚ_[2] 1
  have h0 : (0 : L) ∈ TauCeti.valuationBall L (-0) :=
    (TauCeti.valuationBallAddSubgroup L 0).zero_mem
  have hG2_eq : dirichletHeatKernel ℚ_[2] 1 0 2 1 0 0 =
      dirichletHeatKernelOne L 0 (2 / (1 : ℕ)) 1 0 0 := by
    rw [dirichletHeatKernel_def, map_zero]
  have hG3_eq : dirichletHeatKernel ℚ_[2] 1 0 3 1 0 0 =
      dirichletHeatKernelOne L 0 (3 / (1 : ℕ)) 1 0 0 := by
    rw [dirichletHeatKernel_def, map_zero]
  have hG2_re : (dirichletHeatKernel ℚ_[2] 1 0 2 1 0 0).re ≤ Real.exp (-4 / 7) * (28 / 27) := by
    rw [hG2_eq, dirichletHeatKernelOne_def, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      heatKernelLocal_diag_im L 0 (by norm_num : (0 : ℝ) < 2 / (1 : ℕ))
        (by norm_num : (0 : ℝ) < 1) h0,
      mul_zero, sub_zero, dirichletBoundaryEigenvalue_unramified_padicTwo_zero_two, mul_one]
    have hH2 := heatKernelLocal_unramified_padicTwo_zero_two_re_le
    norm_num at hH2 ⊢
    exact mul_le_mul_of_nonneg_left hH2 (Real.exp_pos _).le
  have hG3_re : Real.exp (-8 / 15) < (dirichletHeatKernel ℚ_[2] 1 0 3 1 0 0).re := by
    rw [hG3_eq, dirichletHeatKernelOne_def, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      heatKernelLocal_diag_im L 0 (by norm_num : (0 : ℝ) < 3 / (1 : ℕ))
        (by norm_num : (0 : ℝ) < 1) h0,
      mul_zero, sub_zero, dirichletBoundaryEigenvalue_unramified_padicTwo_zero_three, mul_one]
    have hH3 := heatKernelLocal_diag_re_gt_one L 0 (by norm_num : (0 : ℝ) < 3 / (1 : ℕ))
      (by norm_num : (0 : ℝ) < 1) h0
    have hmul : Real.exp (-(8 / 15 : ℝ)) * 1 <
        Real.exp (-(8 / 15 : ℝ)) * (heatKernelLocal L 0 (3 / (1 : ℕ)) 1 0 0).re :=
      mul_lt_mul_of_pos_left hH3 (Real.exp_pos _)
    linarith
  have hexp_gap : Real.exp (-4 / 7) * (109 / 105) ≤ Real.exp (-8 / 15) := by
    have hlin : (109 / 105 : ℝ) ≤ Real.exp (4 / 105) := by
      linarith [Real.add_one_le_exp (4 / 105 : ℝ)]
    have hsum_exp : Real.exp (-4 / 7) * Real.exp (4 / 105) = Real.exp (-8 / 15) := by
      rw [← Real.exp_add]
      norm_num
    calc Real.exp (-4 / 7) * (109 / 105)
      _ ≤ Real.exp (-4 / 7) * Real.exp (4 / 105) :=
          mul_le_mul_of_nonneg_left hlin (Real.exp_pos _).le
      _ = Real.exp (-8 / 15) := hsum_exp
  have hstrict : Real.exp (-4 / 7) * (28 / 27) < Real.exp (-4 / 7) * (109 / 105) :=
    mul_lt_mul_of_pos_left (by norm_num) (Real.exp_pos _)
  linarith

end PadicTwoBoundaryCounterexample

end Papers.arxiv_2606_20567
