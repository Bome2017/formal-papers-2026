module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. R. Holcombe, "A Regularised Wallis
   Hierarchy", arXiv:2606.23973, https://arxiv.org/abs/2606.23973. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.UniformOn
public import Papers.arxiv_2606_23973.ZetaTails

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# One-Sided Canonical Factors and Entire Parameterized Wallis Products

This module formalizes the parameterized entire Wallis products $F_m(z)$ and $G_m(z)$, the behavior
of $F_m$ at its simple zero $z = 1$ and at the imaginary point $z = i$, the one-sided canonical
product $\Phi_m(z)$, and the symmetric factorization $\Phi_m(z)\Phi_m(-z) = F_m(z)$ from
S. R. Holcombe, *A Regularised Wallis Hierarchy* (`arXiv:2606.23973`), under standard Lean axioms.

Replacing $1$ by $z^2$ in the regularised Wallis hierarchy yields an entire infinite product
$F_m(z) = \prod_{n=1}^{\infty} \exp\!\left(\sum_{j=1}^{J_m} \frac{z^{2j} n^{m-2j}}{j}\right)
  \left(1 - \frac{z^2}{n^2}\right)^{n^m}$.
Splitting off the $n = 1$ factor expresses $F_m(z)$ as
$\exp\!\left(\sum_{j=1}^{J_m} \frac{z^{2j}}{j}\right) (1 - z^2) G_m(z)$, where the tail product
$G_m(z)$ over $n \ge 2$ satisfies $G_m(1) = P_m$. Differentiating at the simple zero $z = 1$
recovers $P_m = -F_m'(1) / (2 e^{H_{J_m}})$, whereas evaluating at $z = i$ extracts the hyperbolic
companion factor $2 e^{E_m} G_m(i)$ with $E_m = \sum_{j=1}^{J_m} (-1)^j / j$. Finally, the
one-sided canonical product
$\Phi_m(z) = \prod_{n=1}^{\infty} \exp\!\left(\sum_{j=1}^{m+1} \frac{(-1)^j z^j n^{m-j}}{j}\right)
  \left(1 + \frac{z}{n}\right)^{n^m}$
converges locally uniformly on $\mathbb{C}$ to an entire function with zeros at the negative
integers $-1, -2, \dots$ and satisfies $\Phi_m(z)\Phi_m(-z) = F_m(z)$ by parity cancellation of odd
logarithmic counterterms.

## Main declarations

* `Papers.arxiv_2606_23973.wallisParamFactor`, `Papers.arxiv_2606_23973.wallisParamProd`,
  `Papers.arxiv_2606_23973.wallisParamTailProd`: parameterized regularised Wallis factors and
  the entire infinite products $F_m(z)$ ($n \ge 1$) and $G_m(z)$ ($n \ge 2$).
* `Papers.arxiv_2606_23973.hasProdLocallyUniformlyOn_wallisParamFactor`,
  `Papers.arxiv_2606_23973.hasProdLocallyUniformlyOn_wallisParamTailFactor`,
  `Papers.arxiv_2606_23973.differentiable_wallisParamProd`,
  `Papers.arxiv_2606_23973.differentiable_wallisParamTailProd`: locally uniform convergence and
  entireness of $F_m$ and $G_m$ on $\mathbb{C}$.
* `Papers.arxiv_2606_23973.wallisParamProd_eq_mul_tail`,
  `Papers.arxiv_2606_23973.deriv_wallisParamProd_one`,
  `Papers.arxiv_2606_23973.wallisProd_eq_neg_deriv_wallisParamProd_one`: factorization of the
  $n = 1$ term and recovery of $P_m$ from $F_m'(1)$.
* `Papers.arxiv_2606_23973.altHarmonicCutoff`,
  `Papers.arxiv_2606_23973.wallisParamProd_I_eq_tprod`,
  `Papers.arxiv_2606_23973.wallisParamProd_I_eq_two_mul_exp_mul_tail`: alternating harmonic
  cutoff $E_m$ and evaluation of $F_m(i)$.
* `Papers.arxiv_2606_23973.oneSidedWallisFactor`, `Papers.arxiv_2606_23973.oneSidedWallisProd`,
  `Papers.arxiv_2606_23973.hasSum_oneSided_log`,
  `Papers.arxiv_2606_23973.differentiable_oneSidedWallisProd`,
  `Papers.arxiv_2606_23973.oneSidedWallisProd_eq_zero_iff`: the one-sided canonical product
  $\Phi_m(z)$, its logarithmic expansion, entireness, and zero locus.
* `Papers.arxiv_2606_23973.oneSidedWallisFactor_mul_neg`,
  `Papers.arxiv_2606_23973.oneSidedWallisProd_mul_neg`: symmetric factorization
  $\Phi_m(z)\Phi_m(-z) = F_m(z)$ at the factor and infinite-product levels.

## Source correspondence

* Section 5 (*One-sided factors and Kurokawa multiple sine functions*, lines 678–713 of
  `regularised_wallis_hierarchy.tex`): `wallisParamFactor`, `wallisParamFactor_def`,
  `wallisParamFactor_zero_right`, `wallisParamFactor_one_right`, `wallisParamProd`,
  `wallisParamProd_def`, `wallisParamProd_zero`, `wallisParamTailProd`, `wallisParamTailProd_def`,
  `wallisParamTailProd_zero`, `hasProdLocallyUniformlyOn_wallisParamFactor`,
  `hasProdLocallyUniformlyOn_wallisParamTailFactor`, `multipliable_wallisParamFactor`,
  `multipliable_wallisParamTailFactor`, `hasProd_wallisParamFactor`,
  `hasProd_wallisParamTailFactor`, `differentiable_wallisParamProd`,
  `differentiable_wallisParamTailProd`, `wallisParamProd_eq_mul_tail`, `wallisParamProd_one`,
  `wallisParamTailProd_one`, `wallisParamProd_eq_zero_iff`.
* Section 5 (*One-sided factors and Kurokawa multiple sine functions*, lines 714–752 of
  `regularised_wallis_hierarchy.tex`): `deriv_wallisParamProd_one`,
  `wallisProd_eq_neg_deriv_wallisParamProd_one`, `altHarmonicCutoff`, `altHarmonicCutoff_def`,
  `wallisParamProd_I_eq_tprod`, `wallisParamProd_I_eq_two_mul_exp_mul_tail`.
* Section 5 (*One-sided factors and Kurokawa multiple sine functions*, lines 754–797 of
  `regularised_wallis_hierarchy.tex`): `oneSidedWallisFactor`, `oneSidedWallisFactor_def`,
  `oneSidedWallisFactor_zero_right`, `oneSidedWallisProd`, `oneSidedWallisProd_def`,
  `oneSidedWallisProd_zero`, `hasSum_oneSided_log`,
  `hasProdLocallyUniformlyOn_oneSidedWallisFactor`, `multipliable_oneSidedWallisFactor`,
  `hasProd_oneSidedWallisFactor`, `differentiable_oneSidedWallisProd`,
  `oneSidedWallisProd_eq_zero_iff`, `oneSidedWallisFactor_mul_neg`, `oneSidedWallisProd_mul_neg`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_23973

/-! ### Parameterized and one-sided regularised Wallis definitions -/

/-- Parameterized regularised Wallis factor
$\exp\!\left(\sum_{j=1}^{J_m} \frac{z^{2j} n^{m-2j}}{j}\right)
  \left(1 - \frac{z^2}{n^2}\right)^{n^m}$. -/
noncomputable def wallisParamFactor (m n : ℕ) (z : ℂ) : ℂ :=
  Complex.exp
    (∑ j ∈ Finset.Icc 1 (wallisCutoff m),
      z ^ (2 * j) * ((n : ℂ) ^ ((m : ℤ) - 2 * (j : ℤ))) / (j : ℂ)) *
    (1 - z ^ 2 / (n : ℂ) ^ 2) ^ (n ^ m)

/-- Definitional unfolding of `wallisParamFactor`. -/
lemma wallisParamFactor_def (m n : ℕ) (z : ℂ) :
    wallisParamFactor m n z =
      Complex.exp
        (∑ j ∈ Finset.Icc 1 (wallisCutoff m),
          z ^ (2 * j) * ((n : ℂ) ^ ((m : ℤ) - 2 * (j : ℤ))) / (j : ℂ)) *
        (1 - z ^ 2 / (n : ℂ) ^ 2) ^ (n ^ m) := by
  rfl

/-- At $z = 0$, every parameterized Wallis factor evaluates to $1$. -/
@[simp, grind =]
lemma wallisParamFactor_zero_right (m n : ℕ) :
    wallisParamFactor m n 0 = 1 := by
  rw [wallisParamFactor_def]
  have hsum : ∑ j ∈ Finset.Icc 1 (wallisCutoff m),
      (0 : ℂ) ^ (2 * j) * ((n : ℂ) ^ ((m : ℤ) - 2 * (j : ℤ))) / (j : ℂ) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj0 : 2 * j ≠ 0 := by
      have := (Finset.mem_Icc.mp hj).1
      omega
    simp [zero_pow hj0]
  rw [hsum, Complex.exp_zero, one_mul]
  simp

/-- At $z = 1$, `wallisParamFactor m n 1` coerces the real `wallisFactor m n` into $\mathbb{C}$. -/
@[simp, grind =]
lemma wallisParamFactor_one_right (m n : ℕ) :
    wallisParamFactor m n 1 = (wallisFactor m n : ℂ) := by
  rw [wallisParamFactor_def, wallisFactor_def]
  push_cast
  simp

/-- Full parameterized regularised Wallis infinite product
$F_m(z) = \prod_{k=0}^{\infty} \mathrm{wallisParamFactor}(m, k + 1, z)$ over $n = k + 1 \ge 1$. -/
noncomputable def wallisParamProd (m : ℕ) (z : ℂ) : ℂ :=
  ∏' k : ℕ, wallisParamFactor m (k + 1) z

/-- Definitional unfolding of `wallisParamProd`. -/
lemma wallisParamProd_def (m : ℕ) (z : ℂ) :
    wallisParamProd m z = ∏' k : ℕ, wallisParamFactor m (k + 1) z := by
  rfl

/-- At $z = 0$, the parameterized Wallis product evaluates to $F_m(0) = 1$. -/
@[simp, grind =]
lemma wallisParamProd_zero (m : ℕ) :
    wallisParamProd m 0 = 1 := by
  rw [wallisParamProd_def]
  simp

/-- Tail parameterized regularised Wallis infinite product
$G_m(z) = \prod_{k=0}^{\infty} \mathrm{wallisParamFactor}(m, k + 2, z)$ over $n = k + 2 \ge 2$. -/
noncomputable def wallisParamTailProd (m : ℕ) (z : ℂ) : ℂ :=
  ∏' k : ℕ, wallisParamFactor m (k + 2) z

/-- Definitional unfolding of `wallisParamTailProd`. -/
lemma wallisParamTailProd_def (m : ℕ) (z : ℂ) :
    wallisParamTailProd m z = ∏' k : ℕ, wallisParamFactor m (k + 2) z := by
  rfl

/-- At $z = 0$, the tail parameterized Wallis product evaluates to $G_m(0) = 1$. -/
@[simp, grind =]
lemma wallisParamTailProd_zero (m : ℕ) :
    wallisParamTailProd m 0 = 1 := by
  rw [wallisParamTailProd_def]
  simp

/-- Alternating harmonic cutoff $E_m = \sum_{j=1}^{J_m} \frac{(-1)^j}{j}$ governing the $n = 1$
factor of $F_m(i)$. -/
noncomputable def altHarmonicCutoff (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 (wallisCutoff m), (-1 : ℝ) ^ j / (j : ℝ)

/-- Definitional unfolding of `altHarmonicCutoff`. -/
lemma altHarmonicCutoff_def (m : ℕ) :
    altHarmonicCutoff m = ∑ j ∈ Finset.Icc 1 (wallisCutoff m), (-1 : ℝ) ^ j / (j : ℝ) := by
  rfl

/-- One-sided canonical Wallis factor
$\exp\!\left(\sum_{j=1}^{m+1} \frac{(-1)^j z^j n^{m-j}}{j}\right)
  \left(1 + \frac{z}{n}\right)^{n^m}$. -/
noncomputable def oneSidedWallisFactor (m n : ℕ) (z : ℂ) : ℂ :=
  Complex.exp
    (∑ j ∈ Finset.Icc 1 (m + 1),
      (-1 : ℂ) ^ j * z ^ j * ((n : ℂ) ^ ((m : ℤ) - (j : ℤ))) / (j : ℂ)) *
    (1 + z / (n : ℂ)) ^ (n ^ m)

/-- Definitional unfolding of `oneSidedWallisFactor`. -/
lemma oneSidedWallisFactor_def (m n : ℕ) (z : ℂ) :
    oneSidedWallisFactor m n z =
      Complex.exp
        (∑ j ∈ Finset.Icc 1 (m + 1),
          (-1 : ℂ) ^ j * z ^ j * ((n : ℂ) ^ ((m : ℤ) - (j : ℤ))) / (j : ℂ)) *
        (1 + z / (n : ℂ)) ^ (n ^ m) := by
  rfl

/-- At $z = 0$, every one-sided Wallis factor evaluates to $1$. -/
@[simp, grind =]
lemma oneSidedWallisFactor_zero_right (m n : ℕ) :
    oneSidedWallisFactor m n 0 = 1 := by
  rw [oneSidedWallisFactor_def]
  have hsum : ∑ j ∈ Finset.Icc 1 (m + 1),
      (-1 : ℂ) ^ j * (0 : ℂ) ^ j * ((n : ℂ) ^ ((m : ℤ) - (j : ℤ))) / (j : ℂ) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj0 : j ≠ 0 := by
      have := (Finset.mem_Icc.mp hj).1
      omega
    simp [zero_pow hj0]
  rw [hsum, Complex.exp_zero, one_mul]
  simp

/-- One-sided canonical Wallis infinite product
$\Phi_m(z) = \prod_{k=0}^{\infty} \mathrm{oneSidedWallisFactor}(m, k + 1, z)$ over
$n = k + 1 \ge 1$. -/
noncomputable def oneSidedWallisProd (m : ℕ) (z : ℂ) : ℂ :=
  ∏' k : ℕ, oneSidedWallisFactor m (k + 1) z

/-- Definitional unfolding of `oneSidedWallisProd`. -/
lemma oneSidedWallisProd_def (m : ℕ) (z : ℂ) :
    oneSidedWallisProd m z = ∏' k : ℕ, oneSidedWallisFactor m (k + 1) z := by
  rfl

/-- At $z = 0$, the one-sided Wallis product evaluates to $\Phi_m(0) = 1$. -/
@[simp, grind =]
lemma oneSidedWallisProd_zero (m : ℕ) :
    oneSidedWallisProd m 0 = 1 := by
  rw [oneSidedWallisProd_def]
  simp

/-! ### Logarithmic expansion and entireness of the one-sided canonical product -/

/-- Weighted logarithmic Taylor expansion
$n^m \log(1 + z / n) = \sum_{k=0}^{\infty} \frac{(-1)^{k+2} z^{k+1} n^{m - (k+1)}}{k + 1}$ for
$n \ge 1$ and $\|z\| < n$. -/
theorem hasSum_oneSided_log (m : ℕ) {n : ℕ} (hn : 1 ≤ n) {z : ℂ} (hz : ‖z‖ < (n : ℝ)) :
    HasSum
      (fun k : ℕ ↦
        (-1 : ℂ) ^ (k + 2) * z ^ (k + 1) * ((n : ℂ) ^ ((m : ℤ) - ((k + 1 : ℕ) : ℤ))) /
          ((k + 1 : ℕ) : ℂ))
      ((n : ℂ) ^ m * Complex.log (1 + z / (n : ℂ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hw_lt : ‖z / (n : ℂ)‖ < 1 := by
    rw [norm_div, Complex.norm_natCast, div_lt_one hn_pos]
    exact hz
  have hshift := (hasSum_nat_add_iff'
    (f := fun j : ℕ ↦ (-1 : ℂ) ^ (j + 1) * (z / (n : ℂ)) ^ j / (j : ℂ)) 1).mpr
    (Complex.hasSum_taylorSeries_log hw_lt)
  simp only [Finset.sum_range_one, Nat.cast_zero, div_zero, sub_zero] at hshift
  refine (hshift.mul_left ((n : ℂ) ^ m)).congr_fun fun k ↦ ?_
  have hzpow : (n : ℂ) ^ ((m : ℤ) - ((k + 1 : ℕ) : ℤ)) = (n : ℂ) ^ m / (n : ℂ) ^ (k + 1) := by
    rw [zpow_sub₀ hn0, zpow_natCast, zpow_natCast]
  rw [div_pow, hzpow]
  field

private lemma logTaylor_succ_eq_neg_sum (M : ℕ) (w : ℂ) :
    Complex.logTaylor (M + 1) w = -∑ j ∈ Finset.Icc 1 M, (-1 : ℂ) ^ j * w ^ j / (j : ℂ) := by
  induction M with
  | zero => simp [Complex.logTaylor_succ, Complex.logTaylor_zero]
  | succ M ih =>
    rw [Complex.logTaylor_succ, Pi.add_apply, ih, Finset.sum_Icc_succ_top (Nat.succ_pos M),
      neg_add, ← sub_eq_add_neg]
    have hterm : (-1 : ℂ) ^ (M + 1 + 1) * w ^ (M + 1) / ((M + 1 : ℕ) : ℂ) =
        -((-1 : ℂ) ^ (M + 1) * w ^ (M + 1) / ((M + 1 : ℕ) : ℂ)) := by
      rw [pow_succ (-1 : ℂ) (M + 1)]
      ring
    rw [hterm]
    rfl

private lemma oneSidedWallisFactor_eq_exp_sub_logTaylor (m : ℕ) {n : ℕ} (hn : 1 ≤ n) {z : ℂ}
    (hw : ‖z / (n : ℂ)‖ ≤ 1 / 2) :
    oneSidedWallisFactor m n z =
      Complex.exp ((n : ℂ) ^ m *
        (Complex.log (1 + z / (n : ℂ)) - Complex.logTaylor (m + 2) (z / (n : ℂ)))) := by
  let w : ℂ := z / (n : ℂ)
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1w_ne : 1 + w ≠ 0 := by
    intro h
    have hw_eq : w = -1 := eq_neg_of_add_eq_zero_right h
    have hnorm : ‖w‖ = 1 := by simp [hw_eq]
    linarith
  have hsum : ∑ j ∈ Finset.Icc 1 (m + 1),
      (-1 : ℂ) ^ j * z ^ j * ((n : ℂ) ^ ((m : ℤ) - (j : ℤ))) / (j : ℂ) =
      -(n : ℂ) ^ m * Complex.logTaylor (m + 2) w := by
    rw [logTaylor_succ_eq_neg_sum (m + 1) w, neg_mul, mul_neg, neg_neg, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hzpow : (n : ℂ) ^ ((m : ℤ) - (j : ℤ)) = (n : ℂ) ^ m / (n : ℂ) ^ j := by
      rw [zpow_sub₀ hn0, zpow_natCast, zpow_natCast]
    dsimp [w]
    rw [div_pow, hzpow]
    field
  have hpow : (1 + w) ^ (n ^ m) = Complex.exp ((n : ℂ) ^ m * Complex.log (1 + w)) := by
    conv_lhs => rw [← Complex.exp_log h1w_ne]
    rw [← Complex.exp_nat_mul, Nat.cast_pow]
  rw [oneSidedWallisFactor_def]
  change Complex.exp _ * (1 + w) ^ (n ^ m) = _
  rw [hsum, hpow, ← Complex.exp_add]
  congr 1
  ring

private lemma norm_oneSidedWallisFactor_sub_one_le (m : ℕ) {n : ℕ} (hn : 1 ≤ n) {R : ℝ}
    (hR_lin : 2 * R ≤ (n : ℝ)) (hR_pow : 2 * R ^ (m + 2) ≤ (n : ℝ) ^ 2) {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖oneSidedWallisFactor m n z - 1‖ ≤ 4 * R ^ (m + 2) * (1 / (n : ℝ) ^ 2) := by
  have hR0 : 0 ≤ R := (norm_nonneg z).trans hz
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let w : ℂ := z / (n : ℂ)
  have hw_norm : ‖w‖ = ‖z‖ / (n : ℝ) := by
    rw [norm_div, Complex.norm_natCast]
  have hw_half : ‖w‖ ≤ 1 / 2 := by
    rw [hw_norm, div_le_iff₀ hn_pos]
    linarith
  have hw_lt : ‖w‖ < 1 := lt_of_le_of_lt hw_half (by norm_num)
  rw [oneSidedWallisFactor_eq_exp_sub_logTaylor m hn hw_half]
  have hinv : (1 - ‖w‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have hm2 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) + 1 := by
    linarith [Nat.cast_nonneg (α := ℝ) (m + 1)]
  have hlog_le : ‖Complex.log (1 + w) - Complex.logTaylor (m + 2) w‖ ≤ 2 * ‖w‖ ^ (m + 2) := by
    calc ‖Complex.log (1 + w) - Complex.logTaylor (m + 2) w‖
        ≤ ‖w‖ ^ (m + 2) * (1 - ‖w‖)⁻¹ / (((m + 1 : ℕ) : ℝ) + 1) :=
          Complex.norm_log_sub_logTaylor_le (m + 1) hw_lt
      _ ≤ ‖w‖ ^ (m + 2) * (1 - ‖w‖)⁻¹ / 1 := by gcongr
      _ = ‖w‖ ^ (m + 2) * (1 - ‖w‖)⁻¹ := div_one _
      _ ≤ ‖w‖ ^ (m + 2) * 2 := by gcongr
      _ = 2 * ‖w‖ ^ (m + 2) := mul_comm _ _
  have harg_le :
      ‖(n : ℂ) ^ m * (Complex.log (1 + w) - Complex.logTaylor (m + 2) w)‖ ≤
        2 * R ^ (m + 2) / (n : ℝ) ^ 2 := by
    rw [norm_mul, norm_pow, Complex.norm_natCast]
    calc (n : ℝ) ^ m * ‖Complex.log (1 + w) - Complex.logTaylor (m + 2) w‖
        ≤ (n : ℝ) ^ m * (2 * ‖w‖ ^ (m + 2)) := by gcongr
      _ = (n : ℝ) ^ m * (2 * (‖z‖ / (n : ℝ)) ^ (m + 2)) := by rw [hw_norm]
      _ ≤ (n : ℝ) ^ m * (2 * (R / (n : ℝ)) ^ (m + 2)) := by gcongr
      _ = 2 * R ^ (m + 2) / (n : ℝ) ^ 2 := by
          rw [div_pow, pow_add (n : ℝ) m 2]
          field
  have harg_one : ‖(n : ℂ) ^ m * (Complex.log (1 + w) - Complex.logTaylor (m + 2) w)‖ ≤ 1 := by
    refine harg_le.trans ?_
    rwa [div_le_one (by positivity)]
  calc ‖Complex.exp ((n : ℂ) ^ m * (Complex.log (1 + w) - Complex.logTaylor (m + 2) w)) - 1‖
      ≤ 2 * ‖(n : ℂ) ^ m * (Complex.log (1 + w) - Complex.logTaylor (m + 2) w)‖ :=
        Complex.norm_exp_sub_one_le harg_one
    _ ≤ 2 * (2 * R ^ (m + 2) / (n : ℝ) ^ 2) := by gcongr
    _ = 4 * R ^ (m + 2) * (1 / (n : ℝ) ^ 2) := by ring

private lemma differentiable_oneSidedWallisFactor (m n : ℕ) :
    Differentiable ℂ (oneSidedWallisFactor m n) := by
  have hfun : oneSidedWallisFactor m n = fun z ↦
      Complex.exp
        (∑ j ∈ Finset.Icc 1 (m + 1),
          (-1 : ℂ) ^ j * z ^ j * ((n : ℂ) ^ ((m : ℤ) - (j : ℤ))) / (j : ℂ)) *
        (1 + z / (n : ℂ)) ^ (n ^ m) := by
    ext z
    exact oneSidedWallisFactor_def m n z
  rw [hfun]
  refine Differentiable.mul (Differentiable.cexp ?_) ?_
  · refine Differentiable.fun_sum fun j _ ↦ ?_
    exact (((differentiable_const _).mul (differentiable_id.pow j)).mul
      (differentiable_const _)).div_const _
  · exact ((differentiable_const 1).add (differentiable_id.div_const _)).pow (n ^ m)

private lemma exists_nonneg_norm_le_of_isCompact {K : Set ℂ} (hK : IsCompact K) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ z ∈ K, ‖z‖ ≤ R := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  refine ⟨max R 0, le_max_right R 0, fun z hz ↦ ?_⟩
  have hzR : dist z 0 ≤ R := Metric.mem_closedBall.mp (hR hz)
  rw [dist_zero_right] at hzR
  exact hzR.trans (le_max_left R 0)

private lemma summable_inv_sq_shift (C : ℝ) (s : ℕ) :
    Summable (fun k : ℕ ↦ C * (1 / ((k + s : ℕ) : ℝ) ^ 2)) :=
  ((_root_.summable_nat_add_iff (f := fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) s).mpr
    (Real.summable_one_div_nat_pow.mpr one_lt_two)).mul_left C

private lemma hasProdUniformlyOn_oneSidedWallisFactor_compact (m : ℕ) {K : Set ℂ}
    (hK : IsCompact K) :
    HasProdUniformlyOn (fun k z ↦ oneSidedWallisFactor m (k + 1) z)
      (oneSidedWallisProd m) K := by
  obtain ⟨R, _, hKR⟩ := exists_nonneg_norm_le_of_isCompact hK
  have hu := summable_inv_sq_shift (4 * R ^ (m + 2)) 1
  let f : ℕ → ℂ → ℂ := fun k z ↦ oneSidedWallisFactor m (k + 1) z - 1
  obtain ⟨N, hN⟩ := exists_nat_ge (max (2 * R) (2 * R ^ (m + 2)))
  have hbound : ∀ᶠ k in Filter.atTop, ∀ z ∈ K,
      ‖f k z‖ ≤ 4 * R ^ (m + 2) * (1 / ((k + 1 : ℕ) : ℝ) ^ 2) := by
    filter_upwards [Filter.eventually_ge_atTop N] with k hk z hz
    have hN_le : (N : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N ≤ k + 1)
    have h1_le : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 1)
    have hlin : 2 * R ≤ ((k + 1 : ℕ) : ℝ) := (le_max_left _ _).trans (hN.trans hN_le)
    have hpow : 2 * R ^ (m + 2) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by
      calc 2 * R ^ (m + 2) ≤ (N : ℝ) := (le_max_right _ _).trans hN
        _ ≤ ((k + 1 : ℕ) : ℝ) := hN_le
        _ ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
    exact norm_oneSidedWallisFactor_sub_one_le m (by omega) hlin hpow (hKR z hz)
  have hcts : ∀ k, ContinuousOn (f k) K := fun k ↦
    ((differentiable_oneSidedWallisFactor m (k + 1)).sub
      (differentiable_const 1)).continuous.continuousOn
  have hprod := Summable.hasProdUniformlyOn_nat_one_add hK hu hbound hcts
  have h1 : (fun k z ↦ 1 + f k z) = fun k z ↦ oneSidedWallisFactor m (k + 1) z := by
    ext k z
    simp [f]
  have h2 : (fun z ↦ ∏' i : ℕ, (1 + f i z)) = oneSidedWallisProd m := by
    ext z
    simp [f, oneSidedWallisProd_def]
  rwa [h1, h2] at hprod

/-- Locally uniform convergence on $\mathbb{C}$ of the one-sided canonical product
$\Phi_m(z) = \prod_{k=0}^{\infty} \mathrm{oneSidedWallisFactor}(m, k + 1, z)$. -/
theorem hasProdLocallyUniformlyOn_oneSidedWallisFactor (m : ℕ) :
    HasProdLocallyUniformlyOn (fun k z ↦ oneSidedWallisFactor m (k + 1) z)
      (oneSidedWallisProd m) Set.univ :=
  hasProdLocallyUniformlyOn_of_forall_compact isOpen_univ fun _ _ hK ↦
    hasProdUniformlyOn_oneSidedWallisFactor_compact m hK

/-- Pointwise multipliability of the one-sided canonical factors on $\mathbb{C}$. -/
theorem multipliable_oneSidedWallisFactor (m : ℕ) (z : ℂ) :
    Multipliable (fun k : ℕ ↦ oneSidedWallisFactor m (k + 1) z) :=
  ⟨oneSidedWallisProd m z,
    (hasProdUniformlyOn_oneSidedWallisFactor_compact m isCompact_singleton).hasProd
      (Set.mem_singleton z)⟩

/-- Pointwise infinite-product convergence of the one-sided canonical factors to $\Phi_m(z)$. -/
theorem hasProd_oneSidedWallisFactor (m : ℕ) (z : ℂ) :
    HasProd (fun k : ℕ ↦ oneSidedWallisFactor m (k + 1) z) (oneSidedWallisProd m z) :=
  (multipliable_oneSidedWallisFactor m z).hasProd

/-- The one-sided canonical product $\Phi_m$ is an entire function on $\mathbb{C}$. -/
theorem differentiable_oneSidedWallisProd (m : ℕ) :
    Differentiable ℂ (oneSidedWallisProd m) := by
  rw [← differentiableOn_univ]
  have hloc :=
    (hasProdLocallyUniformlyOn_oneSidedWallisFactor m).tendstoLocallyUniformlyOn_finsetRange
  refine hloc.differentiableOn (Filter.Eventually.of_forall fun N ↦ ?_) isOpen_univ
  exact (Differentiable.fun_finsetProd fun k _ ↦
    differentiable_oneSidedWallisFactor m (k + 1)).differentiableOn

private lemma oneSidedWallisFactor_eq_zero_iff (m : ℕ) {n : ℕ} (hn : 1 ≤ n) (z : ℂ) :
    oneSidedWallisFactor m n z = 0 ↔ z = -(n : ℂ) := by
  have hpow_ne : n ^ m ≠ 0 := (Nat.pow_pos (by omega)).ne'
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [oneSidedWallisFactor_def, mul_eq_zero, or_iff_right (Complex.exp_ne_zero _),
    pow_eq_zero_iff hpow_ne]
  constructor
  · intro h
    have h1 : z / (n : ℂ) = -1 := eq_neg_of_add_eq_zero_right h
    rw [div_eq_iff hn0] at h1
    linear_combination h1
  · rintro rfl
    rw [neg_div, div_self hn0, add_neg_cancel]

/-- The entire one-sided product $\Phi_m(z)$ vanishes if and only if $z = -n$ for some integer
$n \ge 1$. -/
theorem oneSidedWallisProd_eq_zero_iff (m : ℕ) (z : ℂ) :
    oneSidedWallisProd m z = 0 ↔ ∃ n : ℕ, 1 ≤ n ∧ z = -(n : ℂ) := by
  constructor
  · intro hz0
    by_contra! hne
    have hfac_ne : ∀ k : ℕ, oneSidedWallisFactor m (k + 1) z ≠ 0 := fun k hk0 ↦ by
      rw [oneSidedWallisFactor_eq_zero_iff m (by omega)] at hk0
      exact hne (k + 1) (by omega) hk0
    let R : ℝ := ‖z‖
    obtain ⟨N, hN⟩ := exists_nat_ge (max (2 * R) (2 * R ^ (m + 2)))
    let g : ℕ → ℂ := fun i ↦ oneSidedWallisFactor m (i + N + 1) z - 1
    have hg_sum : Summable (fun i : ℕ ↦ ‖g i‖) := by
      refine (summable_inv_sq_shift (4 * R ^ (m + 2)) (N + 1)).of_nonneg_of_le
        (fun _ ↦ norm_nonneg _) fun i ↦ ?_
      have hN_le : (N : ℝ) ≤ ((i + N + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N ≤ i + N + 1)
      have h1_le : (1 : ℝ) ≤ ((i + N + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ i + N + 1)
      have hlin : 2 * R ≤ ((i + N + 1 : ℕ) : ℝ) := (le_max_left _ _).trans (hN.trans hN_le)
      have hpow : 2 * R ^ (m + 2) ≤ ((i + N + 1 : ℕ) : ℝ) ^ 2 := by
        calc 2 * R ^ (m + 2) ≤ (N : ℝ) := (le_max_right _ _).trans hN
          _ ≤ ((i + N + 1 : ℕ) : ℝ) := hN_le
          _ ≤ ((i + N + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
      simpa only [g, Nat.add_assoc] using
        norm_oneSidedWallisFactor_sub_one_le m (by omega) hlin hpow le_rfl
    have h1g : (fun i : ℕ ↦ 1 + g i) = fun i : ℕ ↦ oneSidedWallisFactor m (i + N + 1) z := by
      ext i
      simp [g]
    have htail_ne : ∏' i : ℕ, oneSidedWallisFactor m (i + N + 1) z ≠ 0 := by
      rw [← h1g]
      exact tprod_one_add_ne_zero_of_summable
        (fun i ↦ by rw [congr_fun h1g i]; exact hfac_ne (i + N)) hg_sum
    have hmul : Multipliable (fun i : ℕ ↦ oneSidedWallisFactor m (i + N + 1) z) := by
      rw [← h1g]
      exact multipliable_one_add_of_summable hg_sum
    have hsplit : (∏ k ∈ Finset.range N, oneSidedWallisFactor m (k + 1) z) *
        (∏' i : ℕ, oneSidedWallisFactor m (i + N + 1) z) = oneSidedWallisProd m z := by
      rw [oneSidedWallisProd_def]
      exact Multipliable.prod_mul_tprod_nat_mul'
        (f := fun k ↦ oneSidedWallisFactor m (k + 1) z) (k := N)
        (by simpa only [Nat.add_right_comm] using hmul)
    have hfin_ne : ∏ k ∈ Finset.range N, oneSidedWallisFactor m (k + 1) z ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ ↦ hfac_ne k
    exact mul_ne_zero hfin_ne htail_ne (hsplit.trans hz0)
  · rintro ⟨n, hn, rfl⟩
    obtain ⟨k₀, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.add_comm 1 k₀]
    let z0 : ℂ := -((k₀ + 1 : ℕ) : ℂ)
    have hk0 : oneSidedWallisFactor m (k₀ + 1) z0 = 0 :=
      (oneSidedWallisFactor_eq_zero_iff m (by omega) z0).mpr rfl
    have hprod := (hasProd_oneSidedWallisFactor m z0).tendsto_prod_nat
    have hev0 : ∀ᶠ M : ℕ in Filter.atTop,
        ∏ k ∈ Finset.range M, oneSidedWallisFactor m (k + 1) z0 = 0 := by
      filter_upwards [Filter.eventually_ge_atTop (k₀ + 1)] with M hM
      exact Finset.prod_eq_zero (Finset.mem_range.mpr (by omega)) hk0
    exact tendsto_nhds_unique hprod (tendsto_const_nhds.congr' (hev0.mono fun _ h ↦ h.symm))

/-! ### Symmetric factorization and entireness of $F_m(z)$ and $G_m(z)$ -/

private lemma sum_parity_cancel_Icc (M : ℕ) (w : ℂ) :
    ∑ j ∈ Finset.Icc 1 M,
      ((-1 : ℂ) ^ j * w ^ j / (j : ℂ) + (-1 : ℂ) ^ j * (-w) ^ j / (j : ℂ)) =
      ∑ q ∈ Finset.Icc 1 (M / 2), w ^ (2 * q) / (q : ℂ) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos M), ih]
    rcases Nat.even_or_odd (M + 1) with ⟨r, hr⟩ | ⟨q, hq⟩
    · have hr1 : 1 ≤ r := by omega
      obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hr1
      rw [Nat.add_comm 1 q] at hr
      have hM_div : M / 2 = q := by omega
      have hM1_div : (M + 1) / 2 = q + 1 := by omega
      have hM1_eq : M + 1 = 2 * (q + 1) := by omega
      rw [hM_div, hM1_div, hM1_eq, Finset.sum_Icc_succ_top (by omega)]
      congr 1
      have hneg1 : (-1 : ℂ) ^ (2 * (q + 1)) = 1 := by
        rw [pow_mul]
        norm_num
      have hnegw : (-w) ^ (2 * (q + 1)) = w ^ (2 * (q + 1)) := by
        rw [pow_mul, neg_sq, ← pow_mul]
      have hq0 : ((q + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [hneg1, hnegw, one_mul]
      push_cast
      field
    · have hdiv_eq : (M + 1) / 2 = M / 2 := by omega
      rw [hdiv_eq, hq]
      have hodd : (-w) ^ (2 * q + 1) = -(w ^ (2 * q + 1)) := by
        rw [pow_succ (-w), pow_succ w, pow_mul, neg_sq, ← pow_mul]
        ring
      rw [hodd]
      ring

/-- Factorwise symmetric factorization
$\mathrm{oneSidedWallisFactor}(m, n, z) \cdot \mathrm{oneSidedWallisFactor}(m, n, -z) =
  \mathrm{wallisParamFactor}(m, n, z)$ for $n \ge 1$. -/
theorem oneSidedWallisFactor_mul_neg (m : ℕ) {n : ℕ} (hn : 1 ≤ n) (z : ℂ) :
    oneSidedWallisFactor m n z * oneSidedWallisFactor m n (-z) = wallisParamFactor m n z := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let w : ℂ := z / (n : ℂ)
  rw [oneSidedWallisFactor_def, oneSidedWallisFactor_def, wallisParamFactor_def,
    mul_mul_mul_comm, ← Complex.exp_add, ← mul_pow]
  congr 1
  · congr 1
    rw [← Finset.sum_add_distrib]
    have hlhs : ∑ j ∈ Finset.Icc 1 (m + 1),
        ((-1 : ℂ) ^ j * z ^ j * ((n : ℂ) ^ ((m : ℤ) - (j : ℤ))) / (j : ℂ) +
          (-1 : ℂ) ^ j * (-z) ^ j * ((n : ℂ) ^ ((m : ℤ) - (j : ℤ))) / (j : ℂ)) =
        (n : ℂ) ^ m * ∑ j ∈ Finset.Icc 1 (m + 1),
          ((-1 : ℂ) ^ j * w ^ j / (j : ℂ) + (-1 : ℂ) ^ j * (-w) ^ j / (j : ℂ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hzpow : (n : ℂ) ^ ((m : ℤ) - (j : ℤ)) = (n : ℂ) ^ m / (n : ℂ) ^ j := by
        rw [zpow_sub₀ hn0, zpow_natCast, zpow_natCast]
      dsimp [w]
      rw [← neg_div, div_pow, div_pow, hzpow]
      field
    rw [hlhs, sum_parity_cancel_Icc (m + 1) w, ← wallisCutoff_def m, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hzpow : (n : ℂ) ^ ((m : ℤ) - 2 * (q : ℤ)) = (n : ℂ) ^ m / (n : ℂ) ^ (2 * q) := by
      rw [zpow_sub₀ hn0, zpow_natCast]
      have h2q : (2 : ℤ) * (q : ℤ) = ((2 * q : ℕ) : ℤ) := by push_cast; ring
      rw [h2q, zpow_natCast]
    dsimp [w]
    rw [div_pow, hzpow]
    field
  · congr 1
    rw [← div_pow]
    ring

private lemma norm_wallisParamFactor_sub_one_le (m : ℕ) {n : ℕ} (hn : 1 ≤ n) {R : ℝ}
    (hR_lin : 2 * R ≤ (n : ℝ)) (hR_pow : 4 * R ^ (m + 2) ≤ (n : ℝ) ^ 2) {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖wallisParamFactor m n z - 1‖ ≤ 12 * R ^ (m + 2) * (1 / (n : ℝ) ^ 2) := by
  have hR0 : 0 ≤ R := (norm_nonneg z).trans hz
  have hpow2 : 2 * R ^ (m + 2) ≤ (n : ℝ) ^ 2 := by
    have : 0 ≤ R ^ (m + 2) := by positivity
    linarith
  let δ : ℝ := 4 * R ^ (m + 2) * (1 / (n : ℝ) ^ 2)
  have hδ0 : 0 ≤ δ := by positivity
  have hδ1 : δ ≤ 1 := by
    dsimp [δ]
    rw [mul_one_div, div_le_one (by positivity)]
    exact hR_pow
  let a : ℂ := oneSidedWallisFactor m n z
  let b : ℂ := oneSidedWallisFactor m n (-z)
  have ha : ‖a - 1‖ ≤ δ := norm_oneSidedWallisFactor_sub_one_le m hn hR_lin hpow2 hz
  have hb : ‖b - 1‖ ≤ δ :=
    norm_oneSidedWallisFactor_sub_one_le m hn hR_lin hpow2 ((norm_neg z).le.trans hz)
  rw [← oneSidedWallisFactor_mul_neg m hn z]
  have hid : a * b - 1 = (a - 1) * (b - 1) + ((a - 1) + (b - 1)) := by ring
  have hab : ‖a * b - 1‖ ≤ 3 * δ := by
    rw [hid]
    calc ‖(a - 1) * (b - 1) + ((a - 1) + (b - 1))‖
        ≤ ‖(a - 1) * (b - 1)‖ + ‖(a - 1) + (b - 1)‖ := norm_add_le _ _
      _ ≤ ‖a - 1‖ * ‖b - 1‖ + (‖a - 1‖ + ‖b - 1‖) := by
          gcongr
          · exact (norm_mul _ _).le
          · exact norm_add_le _ _
      _ ≤ δ * δ + (δ + δ) := by gcongr
      _ ≤ 1 * δ + (δ + δ) := by gcongr
      _ = 3 * δ := by ring
  have h3δ : 3 * δ = 12 * R ^ (m + 2) * (1 / (n : ℝ) ^ 2) := by
    dsimp [δ]
    ring
  exact h3δ ▸ hab

private lemma differentiable_wallisParamFactor (m n : ℕ) :
    Differentiable ℂ (wallisParamFactor m n) := by
  have hfun : wallisParamFactor m n = fun z ↦
      Complex.exp
        (∑ j ∈ Finset.Icc 1 (wallisCutoff m),
          z ^ (2 * j) * ((n : ℂ) ^ ((m : ℤ) - 2 * (j : ℤ))) / (j : ℂ)) *
        (1 - z ^ 2 / (n : ℂ) ^ 2) ^ (n ^ m) := by
    ext z
    exact wallisParamFactor_def m n z
  rw [hfun]
  refine Differentiable.mul (Differentiable.cexp ?_) ?_
  · refine Differentiable.fun_sum fun j _ ↦ ?_
    exact ((differentiable_id.pow (2 * j)).mul (differentiable_const _)).div_const _
  · exact ((differentiable_const 1).sub ((differentiable_id.pow 2).div_const _)).pow (n ^ m)

private lemma hasProdUniformlyOn_wallisParamFactor_shift_compact (m : ℕ) {s : ℕ} (hs : 1 ≤ s)
    {K : Set ℂ} (hK : IsCompact K) :
    HasProdUniformlyOn (fun k z ↦ wallisParamFactor m (k + s) z)
      (fun z ↦ ∏' k : ℕ, wallisParamFactor m (k + s) z) K := by
  obtain ⟨R, _, hKR⟩ := exists_nonneg_norm_le_of_isCompact hK
  have hu := summable_inv_sq_shift (12 * R ^ (m + 2)) s
  let f : ℕ → ℂ → ℂ := fun k z ↦ wallisParamFactor m (k + s) z - 1
  obtain ⟨N, hN⟩ := exists_nat_ge (max (2 * R) (4 * R ^ (m + 2)))
  have hbound : ∀ᶠ k in Filter.atTop, ∀ z ∈ K,
      ‖f k z‖ ≤ 12 * R ^ (m + 2) * (1 / ((k + s : ℕ) : ℝ) ^ 2) := by
    filter_upwards [Filter.eventually_ge_atTop N] with k hk z hz
    have hN_le : (N : ℝ) ≤ ((k + s : ℕ) : ℝ) := by exact_mod_cast (by omega : N ≤ k + s)
    have h1_le : (1 : ℝ) ≤ ((k + s : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + s)
    have hlin : 2 * R ≤ ((k + s : ℕ) : ℝ) := (le_max_left _ _).trans (hN.trans hN_le)
    have hpow : 4 * R ^ (m + 2) ≤ ((k + s : ℕ) : ℝ) ^ 2 := by
      calc 4 * R ^ (m + 2) ≤ (N : ℝ) := (le_max_right _ _).trans hN
        _ ≤ ((k + s : ℕ) : ℝ) := hN_le
        _ ≤ ((k + s : ℕ) : ℝ) ^ 2 := by nlinarith
    exact norm_wallisParamFactor_sub_one_le m (by omega) hlin hpow (hKR z hz)
  have hcts : ∀ k, ContinuousOn (f k) K := fun k ↦
    ((differentiable_wallisParamFactor m (k + s)).sub
      (differentiable_const 1)).continuous.continuousOn
  have hprod := Summable.hasProdUniformlyOn_nat_one_add hK hu hbound hcts
  have h1 : (fun k z ↦ 1 + f k z) = fun k z ↦ wallisParamFactor m (k + s) z := by
    ext k z
    simp [f]
  have h2 : (fun z ↦ ∏' i : ℕ, (1 + f i z)) =
      fun z ↦ ∏' k : ℕ, wallisParamFactor m (k + s) z := by
    ext z
    simp [f]
  rwa [h1, h2] at hprod

/-- Locally uniform convergence on $\mathbb{C}$ of the full parameterized Wallis product
$F_m(z) = \prod_{k=0}^{\infty} \mathrm{wallisParamFactor}(m, k + 1, z)$. -/
theorem hasProdLocallyUniformlyOn_wallisParamFactor (m : ℕ) :
    HasProdLocallyUniformlyOn (fun k z ↦ wallisParamFactor m (k + 1) z)
      (wallisParamProd m) Set.univ := by
  refine hasProdLocallyUniformlyOn_of_forall_compact isOpen_univ fun K _ hK ↦ ?_
  have hfun : (fun z ↦ ∏' k : ℕ, wallisParamFactor m (k + 1) z) = wallisParamProd m :=
    funext fun z ↦ (wallisParamProd_def m z).symm
  exact hfun ▸ hasProdUniformlyOn_wallisParamFactor_shift_compact m le_rfl hK

/-- Locally uniform convergence on $\mathbb{C}$ of the tail parameterized Wallis product
$G_m(z) = \prod_{k=0}^{\infty} \mathrm{wallisParamFactor}(m, k + 2, z)$. -/
theorem hasProdLocallyUniformlyOn_wallisParamTailFactor (m : ℕ) :
    HasProdLocallyUniformlyOn (fun k z ↦ wallisParamFactor m (k + 2) z)
      (wallisParamTailProd m) Set.univ := by
  refine hasProdLocallyUniformlyOn_of_forall_compact isOpen_univ fun K _ hK ↦ ?_
  have hfun : (fun z ↦ ∏' k : ℕ, wallisParamFactor m (k + 2) z) = wallisParamTailProd m :=
    funext fun z ↦ (wallisParamTailProd_def m z).symm
  exact hfun ▸ hasProdUniformlyOn_wallisParamFactor_shift_compact m (by omega : 1 ≤ 2) hK

/-- Pointwise multipliability of the full parameterized Wallis factors ($n = k + 1 \ge 1$). -/
theorem multipliable_wallisParamFactor (m : ℕ) (z : ℂ) :
    Multipliable (fun k : ℕ ↦ wallisParamFactor m (k + 1) z) :=
  ⟨wallisParamProd m z,
    (hasProdLocallyUniformlyOn_wallisParamFactor m).hasProd (Set.mem_univ z)⟩

/-- Pointwise multipliability of the tail parameterized Wallis factors ($n = k + 2 \ge 2$). -/
theorem multipliable_wallisParamTailFactor (m : ℕ) (z : ℂ) :
    Multipliable (fun k : ℕ ↦ wallisParamFactor m (k + 2) z) :=
  ⟨wallisParamTailProd m z,
    (hasProdLocallyUniformlyOn_wallisParamTailFactor m).hasProd (Set.mem_univ z)⟩

/-- Pointwise infinite-product convergence of `wallisParamFactor m (k + 1) z` to $F_m(z)$. -/
theorem hasProd_wallisParamFactor (m : ℕ) (z : ℂ) :
    HasProd (fun k : ℕ ↦ wallisParamFactor m (k + 1) z) (wallisParamProd m z) :=
  (hasProdLocallyUniformlyOn_wallisParamFactor m).hasProd (Set.mem_univ z)

/-- Pointwise infinite-product convergence of `wallisParamFactor m (k + 2) z` to $G_m(z)$. -/
theorem hasProd_wallisParamTailFactor (m : ℕ) (z : ℂ) :
    HasProd (fun k : ℕ ↦ wallisParamFactor m (k + 2) z) (wallisParamTailProd m z) :=
  (hasProdLocallyUniformlyOn_wallisParamTailFactor m).hasProd (Set.mem_univ z)

/-- The full parameterized Wallis product $F_m$ is an entire function on $\mathbb{C}$. -/
theorem differentiable_wallisParamProd (m : ℕ) :
    Differentiable ℂ (wallisParamProd m) := by
  rw [← differentiableOn_univ]
  have hloc :=
    (hasProdLocallyUniformlyOn_wallisParamFactor m).tendstoLocallyUniformlyOn_finsetRange
  refine hloc.differentiableOn (Filter.Eventually.of_forall fun N ↦ ?_) isOpen_univ
  exact (Differentiable.fun_finsetProd fun k _ ↦
    differentiable_wallisParamFactor m (k + 1)).differentiableOn

/-- The tail parameterized Wallis product $G_m$ is an entire function on $\mathbb{C}$. -/
theorem differentiable_wallisParamTailProd (m : ℕ) :
    Differentiable ℂ (wallisParamTailProd m) := by
  rw [← differentiableOn_univ]
  have hloc :=
    (hasProdLocallyUniformlyOn_wallisParamTailFactor m).tendstoLocallyUniformlyOn_finsetRange
  refine hloc.differentiableOn (Filter.Eventually.of_forall fun N ↦ ?_) isOpen_univ
  exact (Differentiable.fun_finsetProd fun k _ ↦
    differentiable_wallisParamFactor m (k + 2)).differentiableOn

/-- Symmetric infinite-product factorization $\Phi_m(z)\Phi_m(-z) = F_m(z)$ on $\mathbb{C}$. -/
theorem oneSidedWallisProd_mul_neg (m : ℕ) (z : ℂ) :
    oneSidedWallisProd m z * oneSidedWallisProd m (-z) = wallisParamProd m z := by
  have hmul := (hasProd_oneSidedWallisFactor m z).mul (hasProd_oneSidedWallisFactor m (-z))
  have hcongr : (fun k : ℕ ↦ oneSidedWallisFactor m (k + 1) z *
      oneSidedWallisFactor m (k + 1) (-z)) =
      fun k : ℕ ↦ wallisParamFactor m (k + 1) z := by
    ext k
    exact oneSidedWallisFactor_mul_neg m (Nat.le_add_left 1 k) z
  rw [hcongr] at hmul
  exact hmul.unique (hasProd_wallisParamFactor m z)

/-- The entire parameterized Wallis product $F_m(z)$ vanishes if and only if $z = \pm n$ for some
integer $n \ge 1$. -/
theorem wallisParamProd_eq_zero_iff (m : ℕ) (z : ℂ) :
    wallisParamProd m z = 0 ↔ ∃ n : ℕ, 1 ≤ n ∧ (z = (n : ℂ) ∨ z = -(n : ℂ)) := by
  rw [← oneSidedWallisProd_mul_neg, mul_eq_zero, oneSidedWallisProd_eq_zero_iff,
    oneSidedWallisProd_eq_zero_iff]
  constructor
  · rintro (⟨n, hn, rfl⟩ | ⟨n, hn, h⟩)
    · exact ⟨n, hn, Or.inr rfl⟩
    · exact ⟨n, hn, Or.inl (neg_inj.mp h)⟩
  · rintro ⟨n, hn, rfl | rfl⟩
    · exact Or.inr ⟨n, hn, rfl⟩
    · exact Or.inl ⟨n, hn, rfl⟩

/-- Splitting off the $n = 1$ factor gives
$F_m(z) = \exp\!\left(\sum_{j=1}^{J_m} \frac{z^{2j}}{j}\right) (1 - z^2) G_m(z)$. -/
theorem wallisParamProd_eq_mul_tail (m : ℕ) (z : ℂ) :
    wallisParamProd m z =
      Complex.exp (∑ j ∈ Finset.Icc 1 (wallisCutoff m), z ^ (2 * j) / (j : ℂ)) *
        (1 - z ^ 2) * wallisParamTailProd m z := by
  rw [wallisParamProd_def,
    tprod_eq_zero_mul' (f := fun k : ℕ ↦ wallisParamFactor m (k + 1) z)
      (multipliable_wallisParamTailFactor m z),
    ← wallisParamTailProd_def]
  have h1 : wallisParamFactor m 1 z =
      Complex.exp (∑ j ∈ Finset.Icc 1 (wallisCutoff m), z ^ (2 * j) / (j : ℂ)) * (1 - z ^ 2) := by
    rw [wallisParamFactor_def]
    simp
  rw [Nat.zero_add, h1]

/-- The full parameterized Wallis product vanishes at $z = 1$: $F_m(1) = 0$. -/
@[simp, grind =]
theorem wallisParamProd_one (m : ℕ) :
    wallisParamProd m 1 = 0 := by
  rw [wallisParamProd_eq_mul_tail]
  simp

/-- Evaluating the tail parameterized Wallis product at $z = 1$ recovers the real regularised
Wallis product $P_m$: $G_m(1) = P_m$. -/
@[simp, grind =]
theorem wallisParamTailProd_one (m : ℕ) :
    wallisParamTailProd m 1 = (wallisProd m : ℂ) := by
  have hreal : HasProd (fun k : ℕ ↦ (wallisFactor m (k + 2) : ℂ)) (wallisProd m : ℂ) :=
    (hasProd_wallisFactor m).map Complex.ofRealHom Complex.continuous_ofReal
  have hparam := hasProd_wallisParamTailFactor m 1
  simp only [wallisParamFactor_one_right] at hparam
  exact hparam.unique hreal

/-! ### Derivative at the simple zero $z = 1$ and evaluation at $z = i$ -/

private lemma sum_Icc_inv_eq_harmonic_cast (J : ℕ) :
    (∑ j ∈ Finset.Icc 1 J, (1 : ℂ) / (j : ℂ)) = (harmonic J : ℂ) := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos J), ih, harmonic_succ]
    push_cast
    simp [one_div]

/-- Differentiating $F_m(z)$ at its simple zero $z = 1$ yields
$F_m'(1) = -2 e^{H_{J_m}} P_m$. -/
theorem deriv_wallisParamProd_one (m : ℕ) :
    deriv (wallisParamProd m) 1 =
      -2 * Complex.exp (harmonic (wallisCutoff m) : ℂ) * (wallisProd m : ℂ) := by
  let A : ℂ → ℂ := fun z ↦
    Complex.exp (∑ j ∈ Finset.Icc 1 (wallisCutoff m), z ^ (2 * j) / (j : ℂ)) *
      wallisParamTailProd m z
  let B : ℂ → ℂ := fun z ↦ 1 - z ^ 2
  have hfun : wallisParamProd m = fun z ↦ B z * A z := by
    ext z
    rw [wallisParamProd_eq_mul_tail]
    dsimp [A, B]
    ring
  have hB : HasDerivAt B (-2 : ℂ) 1 := by
    have hpow := (hasDerivAt_pow 2 (1 : ℂ)).const_sub (1 : ℂ)
    convert hpow using 1
    norm_num
  have hA_diff : DifferentiableAt ℂ A 1 := by
    refine DifferentiableAt.mul (Differentiable.differentiableAt (Differentiable.cexp ?_))
      (differentiable_wallisParamTailProd m 1)
    exact Differentiable.fun_sum fun j _ ↦ (differentiable_id.pow (2 * j)).div_const _
  have hmul : HasDerivAt (fun z ↦ B z * A z)
      ((-2 : ℂ) * A 1 + B 1 * deriv A 1) 1 :=
    hB.mul hA_diff.hasDerivAt
  rw [hfun, hmul.deriv]
  have hB1 : B 1 = 0 := by simp [B]
  have hA1 : A 1 = Complex.exp (harmonic (wallisCutoff m) : ℂ) * (wallisProd m : ℂ) := by
    dsimp [A]
    simp only [one_pow, wallisParamTailProd_one]
    rw [sum_Icc_inv_eq_harmonic_cast]
  rw [hB1, zero_mul, add_zero, hA1, mul_assoc]

/-- Recovery of the regularised Wallis product $P_m$ from the derivative of $F_m$ at $z = 1$:
$P_m = -F_m'(1) / (2 e^{H_{J_m}})$. -/
theorem wallisProd_eq_neg_deriv_wallisParamProd_one (m : ℕ) :
    (wallisProd m : ℂ) =
      -deriv (wallisParamProd m) 1 / (2 * Complex.exp (harmonic (wallisCutoff m) : ℂ)) := by
  have hne : (2 : ℂ) * Complex.exp (harmonic (wallisCutoff m) : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.exp_ne_zero _)
  rw [deriv_wallisParamProd_one]
  field

/-- Infinite-product representation of $F_m(i)$ at the imaginary unit $z = i$:
$F_m(i) = \prod_{k=0}^{\infty} \exp\!\left(\sum_{j=1}^{J_m} \frac{(-1)^j (k+1)^{m-2j}}{j}\right)
  \left(1 + \frac{1}{(k+1)^2}\right)^{(k+1)^m}$. -/
theorem wallisParamProd_I_eq_tprod (m : ℕ) :
    wallisParamProd m Complex.I =
      ∏' k : ℕ,
        (Complex.exp
          (∑ j ∈ Finset.Icc 1 (wallisCutoff m),
            (-1 : ℂ) ^ j * (((k + 1 : ℕ) : ℂ) ^ ((m : ℤ) - 2 * (j : ℤ))) / (j : ℂ)) *
          (1 + 1 / ((k + 1 : ℕ) : ℂ) ^ 2) ^ ((k + 1) ^ m)) := by
  rw [wallisParamProd_def]
  refine tprod_congr fun k ↦ ?_
  rw [wallisParamFactor_def]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pow_mul, Complex.I_sq]
  · congr 1
    rw [Complex.I_sq, neg_div, sub_neg_eq_add]

/-- Splitting off the $n = 1$ factor at $z = i$ gives
$F_m(i) = 2 e^{E_m} G_m(i)$. -/
theorem wallisParamProd_I_eq_two_mul_exp_mul_tail (m : ℕ) :
    wallisParamProd m Complex.I =
      2 * Complex.exp (altHarmonicCutoff m : ℂ) * wallisParamTailProd m Complex.I := by
  rw [wallisParamProd_eq_mul_tail m Complex.I, altHarmonicCutoff_def]
  have hsum : (∑ j ∈ Finset.Icc 1 (wallisCutoff m), Complex.I ^ (2 * j) / (j : ℂ)) =
      ((∑ j ∈ Finset.Icc 1 (wallisCutoff m), (-1 : ℝ) ^ j / (j : ℝ) : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pow_mul, Complex.I_sq]
  have h1 : 1 - Complex.I ^ 2 = (2 : ℂ) := by
    rw [Complex.I_sq]
    norm_num
  rw [hsum, h1]
  ring

end Papers.arxiv_2606_23973
