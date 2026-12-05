module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jiahua Chen,
"Low-Order Inclusion Probabilities Do Not Determine Asymptotic Normality",
arXiv:2610.09168 (v1), https://arxiv.org/abs/2610.09168v1. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gaussian.Real

import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Centered Exponential-Quantile Vector and Limiting Centered Exponential Law

Formalization of the centered standard exponential law $E - 1$ ($E \sim \mathrm{Exp}(1)$) and the
centered exponential-quantile vector $\mathbf{w}_N \in \mathbb{R}^N$ from Section 4 of Jiahua Chen,
*Low-Order Inclusion Probabilities Do Not Determine Asymptotic Normality* (`arXiv:2610.09168v1`),
covering exact centering, logarithmic coordinate and range bounds, asymptotic first and second
moment convergence, permutation and bijection invariance of the empirical distribution, and weak
convergence of the empirical distribution to $E - 1$.

## Main declarations

* `ProbabilityTheory.centeredStdExpMeasure`, `ProbabilityTheory.cdf_centeredStdExpMeasure`,
  `ProbabilityTheory.integral_id_centeredStdExpMeasure`,
  `ProbabilityTheory.variance_id_centeredStdExpMeasure`,
  `ProbabilityTheory.centeredStdExpMeasure_ne_gaussianReal`:
  the law of $E - 1$ for $E \sim \mathrm{Exp}(1)$, its closed-form cumulative distribution function,
  zero mean, unit variance, atomlessness, and distinctness from $N(0, 1)$.
* `ProbabilityTheory.expQuantileRaw`, `ProbabilityTheory.expQuantileMean`,
  `ProbabilityTheory.expQuantileVec`, `ProbabilityTheory.expQuantileVec_eq_sub`,
  `ProbabilityTheory.sum_expQuantileVec`:
  the uncentered exponential midpoint quantiles, their finite-population mean $\bar u_N$, and the
  centered quantile vector $\mathbf{w}_N$ with $\sum_{i=1}^N w_{N,i} = 0$.
* `ProbabilityTheory.expQuantileRaw_nonneg`, `ProbabilityTheory.expQuantileRaw_le_log_two_mul`,
  `ProbabilityTheory.expQuantileVec_mem_Icc`, `ProbabilityTheory.abs_expQuantileVec_le`,
  `ProbabilityTheory.abs_expQuantileVec_le_two_mul_log`:
  sharp bounded-range intervals of width $\log(2N)$ and uniform $O(\log N)$ sup-norm bounds.
* `ProbabilityTheory.tendsto_expQuantileMean`, `ProbabilityTheory.tendsto_mean_sq_expQuantileVec`:
  asymptotic convergence $\bar u_N \to 1$ and $N^{-1} \|\mathbf{w}_N\|^2 \to 1$ as $N \to \infty$.
* `ProbabilityTheory.empiricalExpQuantileMeasure`,
  `ProbabilityTheory.map_uniformOn_eq_empiricalExpQuantileMeasure`,
  `ProbabilityTheory.map_uniformOn_perm_eq_empiricalExpQuantileMeasure`,
  `ProbabilityTheory.tendsto_cdf_empiricalExpQuantileMeasure`,
  `ProbabilityTheory.tendsto_probabilityMeasure_empiricalExpQuantileMeasure`,
  `ProbabilityTheory.tendstoInDistribution_centeredStdExpMeasure_of_map_eq`:
  the empirical distribution of $\mathbf{w}_N$, its invariance under bijections onto finite block
  families and permutations of $\mathrm{Fin}\,N$, pointwise cumulative distribution convergence,
  and weak convergence to $E - 1$.

## Source correspondence

* `main_2026Oct6.tex`, Subsection 4.1
  (*Prescribing the BIBD sample totals*, lines 758–796) and the proof of
  `\label{thm:counterexample}` (Subsection 4.4, lines 1054–1095).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory Real
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2610_09168

open ProbabilityTheory

/-! ### 1. Centered standard exponential law $E - 1$ ($E \sim \mathrm{Exp}(1)$) -/

/-- The distribution of $E - 1$ where $E \sim \mathrm{Exp}(1)$, realized as the pushforward of
`expMeasure 1` along `x ↦ x - 1`. -/
def centeredStdExpMeasure : Measure ℝ :=
  (expMeasure 1).map (fun x : ℝ ↦ x - 1)

/-- Definitional unfolding of `centeredStdExpMeasure`. -/
theorem centeredStdExpMeasure_def :
    centeredStdExpMeasure = (expMeasure 1).map (fun x : ℝ ↦ x - 1) := by
  rfl

/-- The centered standard exponential distribution is a probability measure on `ℝ`. -/
instance isProbabilityMeasure_centeredStdExpMeasure :
    IsProbabilityMeasure centeredStdExpMeasure := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  rw [centeredStdExpMeasure_def]
  infer_instance

/-- Every singleton has measure zero under `centeredStdExpMeasure`. -/
instance nullSingletonClass_centeredStdExpMeasure :
    NullSingletonClass centeredStdExpMeasure where
  measure_singleton y := by
    rw [centeredStdExpMeasure_def, Measure.map_apply (by fun_prop) (measurableSet_singleton y)]
    have hpre : (fun x : ℝ ↦ x - 1) ⁻¹' {y} = {y + 1} := by
      ext x
      simp [sub_eq_iff_eq_add]
    rw [hpre]
    exact measure_singleton (y + 1)

/-- Closed-form cumulative distribution function of `centeredStdExpMeasure`:
`1 - exp (-(x + 1))` on `[-1, ∞)` and `0` on `(-∞, -1)`. -/
@[simp, grind =]
theorem cdf_centeredStdExpMeasure (x : ℝ) :
    cdf centeredStdExpMeasure x = if -1 ≤ x then 1 - Real.exp (-(x + 1)) else 0 := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  rw [centeredStdExpMeasure_def, Measure.cdf_map (expMeasure 1) (fun y : ℝ ↦ y - 1) (by fun_prop)]
  have hpre : (fun y : ℝ ↦ y - 1) ⁻¹' Set.Iic x = Set.Iic (x + 1) := by
    ext y
    simp only [Set.mem_preimage, Set.mem_Iic, sub_le_iff_le_add]
  rw [hpre, ← cdf_eq_real, cdf_expMeasure_eq one_pos (x + 1), one_mul]
  have hcond : (0 ≤ x + 1) ↔ (-1 ≤ x) := by
    constructor <;> intro h <;> linarith
  simp [hcond]

/-- The identity random variable belongs to $L^2$ under `centeredStdExpMeasure`. -/
theorem memLp_id_centeredStdExpMeasure : MemLp id 2 centeredStdExpMeasure := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  rw [centeredStdExpMeasure_def]
  exact (memLp_map_measure_iff (by fun_prop) (by fun_prop)).mpr
    ((TauCeti.Probability.memLp_id_expMeasure one_pos).sub (memLp_const 1))

/-- The identity random variable is integrable under `centeredStdExpMeasure`. -/
theorem integrable_id_centeredStdExpMeasure : Integrable id centeredStdExpMeasure :=
  memLp_id_centeredStdExpMeasure.integrable one_le_two

/-- The centered standard exponential distribution has mean zero. -/
@[simp]
theorem integral_id_centeredStdExpMeasure : ∫ x, x ∂centeredStdExpMeasure = 0 := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hint : Integrable (fun x : ℝ ↦ x) (expMeasure 1) :=
    (TauCeti.Probability.memLp_id_expMeasure one_pos).integrable one_le_two
  rw [centeredStdExpMeasure_def, integral_map (by fun_prop) (by fun_prop),
    integral_sub hint (integrable_const 1), TauCeti.Probability.integral_id_expMeasure one_pos,
    integral_const]
  simp

/-- The centered standard exponential distribution has unit variance. -/
@[simp]
theorem variance_id_centeredStdExpMeasure : Var[id; centeredStdExpMeasure] = 1 := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  rw [centeredStdExpMeasure_def, variance_map aemeasurable_id (by fun_prop)]
  change Var[fun x : ℝ ↦ id x - 1; expMeasure 1] = 1
  rw [variance_sub_const (by fun_prop) 1, TauCeti.Probability.variance_id_expMeasure one_pos]
  norm_num

/-- The centered standard exponential law is distinct from the standard Gaussian law $N(0, 1)$,
as its cumulative distribution function vanishes at `-1` whereas the standard Gaussian cumulative
distribution function is everywhere strictly positive. -/
theorem centeredStdExpMeasure_ne_gaussianReal :
    centeredStdExpMeasure ≠ gaussianReal 0 1 := by
  intro h
  have hcdf := congrArg (fun μ : Measure ℝ ↦ cdf μ (-1)) h
  have hzero : cdf centeredStdExpMeasure (-1) = 0 := by simp
  have hpos : 0 < cdf (gaussianReal 0 1) (-1) :=
    TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero (-1)
  linarith

/-! ### 2. Centered exponential-quantile vector $\mathbf{w}_N$ and logarithmic range bounds -/

/-- Uncentered standard-exponential midpoint quantile
$u_{N,i} = -\log(1 - (i + 1/2)/N)$ for $i \in \mathrm{Fin}\,N$ (0-indexed counterpart of
$-\log(1 - (i - 0.5)/N)$ for $i = 1, \ldots, N$). -/
def expQuantileRaw (N : ℕ) (i : Fin N) : ℝ :=
  -Real.log (1 - ((i : ℝ) + 1 / 2) / (N : ℝ))

/-- Definitional unfolding of `expQuantileRaw`. -/
theorem expQuantileRaw_def (N : ℕ) (i : Fin N) :
    expQuantileRaw N i = -Real.log (1 - ((i : ℝ) + 1 / 2) / (N : ℝ)) := by
  rfl

/-- Arithmetic mean $\bar u_N = N^{-1} \sum_{j=0}^{N-1} u_{N,j}$ of the uncentered exponential
quantiles `expQuantileRaw N`. -/
def expQuantileMean (N : ℕ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ j : Fin N, expQuantileRaw N j

/-- Definitional unfolding of `expQuantileMean`. -/
theorem expQuantileMean_def (N : ℕ) :
    expQuantileMean N = (N : ℝ)⁻¹ * ∑ j : Fin N, expQuantileRaw N j := by
  rfl

@[simp]
theorem expQuantileMean_zero : expQuantileMean 0 = 0 := by
  simp [expQuantileMean_def]

/-- Centered exponential-quantile vector
$w_{N,i} = -\log(1 - (i + 1/2)/N) + N^{-1} \sum_{j=0}^{N-1} \log(1 - (j + 1/2)/N)$
for $i \in \mathrm{Fin}\,N$. -/
def expQuantileVec (N : ℕ) (i : Fin N) : ℝ :=
  -Real.log (1 - ((i : ℝ) + 1 / 2) / (N : ℝ)) +
    (N : ℝ)⁻¹ * ∑ j : Fin N, Real.log (1 - ((j : ℝ) + 1 / 2) / (N : ℝ))

/-- Definitional unfolding of `expQuantileVec`. -/
theorem expQuantileVec_def (N : ℕ) (i : Fin N) :
    expQuantileVec N i =
      -Real.log (1 - ((i : ℝ) + 1 / 2) / (N : ℝ)) +
        (N : ℝ)⁻¹ * ∑ j : Fin N, Real.log (1 - ((j : ℝ) + 1 / 2) / (N : ℝ)) := by
  rfl

/-- Each coordinate of `expQuantileVec N` equals `expQuantileRaw N i - expQuantileMean N`. -/
theorem expQuantileVec_eq_sub (N : ℕ) (i : Fin N) :
    expQuantileVec N i = expQuantileRaw N i - expQuantileMean N := by
  simp only [expQuantileVec_def, expQuantileRaw_def, expQuantileMean_def, Finset.sum_neg_distrib,
    mul_neg, sub_neg_eq_add]

private lemma one_sub_div_eq_rev {N : ℕ} (i : Fin N) :
    1 - ((i : ℝ) + 1 / 2) / (N : ℝ) = ((i.rev : ℝ) + 1 / 2) / (N : ℝ) := by
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr i.pos
  have hrev : ((i.rev : ℕ) : ℝ) = (N : ℝ) - (i : ℝ) - 1 := by
    have hle : i.val + 1 ≤ N := i.isLt
    rw [Fin.val_rev, Nat.cast_sub hle, Nat.cast_add, Nat.cast_one]
    ring
  rw [hrev]
  field_simp [hN.ne']
  ring

private lemma one_sub_div_bounds {N : ℕ} (i : Fin N) :
    1 / (2 * (N : ℝ)) ≤ 1 - ((i : ℝ) + 1 / 2) / (N : ℝ) ∧
      1 - ((i : ℝ) + 1 / 2) / (N : ℝ) ≤ 1 - 1 / (2 * (N : ℝ)) := by
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr i.pos
  have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i.val
  have hi1 : (i : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast i.isLt
  constructor
  · rw [one_sub_div hN.ne', div_le_div_iff₀ (by positivity) hN]
    nlinarith
  · have hsub : 1 - 1 / (2 * (N : ℝ)) = ((N : ℝ) - 1 / 2) / (N : ℝ) := by
      field_simp [hN.ne']
    rw [one_sub_div hN.ne', hsub, div_le_div_iff_of_pos_right hN]
    linarith

private lemma one_sub_div_pos {N : ℕ} (i : Fin N) :
    0 < 1 - ((i : ℝ) + 1 / 2) / (N : ℝ) := by
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr i.pos
  exact lt_of_lt_of_le (by positivity) (one_sub_div_bounds i).1

private lemma one_sub_div_lt_one {N : ℕ} (i : Fin N) :
    1 - ((i : ℝ) + 1 / 2) / (N : ℝ) < 1 := by
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr i.pos
  have hpos : 0 < 1 / (2 * (N : ℝ)) := by positivity
  linarith [(one_sub_div_bounds i).2]

/-- Reversal identity rewriting `expQuantileRaw N i` in terms of `i.rev`. -/
theorem expQuantileRaw_eq_neg_log_rev {N : ℕ} (i : Fin N) :
    expQuantileRaw N i = -Real.log (((i.rev : ℝ) + 1 / 2) / (N : ℝ)) := by
  rw [expQuantileRaw_def, one_sub_div_eq_rev]

/-- The uncentered quantiles `expQuantileRaw N` are strictly increasing on `Fin N`. -/
theorem strictMono_expQuantileRaw (N : ℕ) : StrictMono (expQuantileRaw N) := by
  intro i j hij
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr i.pos
  have hij' : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
  have hlt : 1 - ((j : ℝ) + 1 / 2) / (N : ℝ) < 1 - ((i : ℝ) + 1 / 2) / (N : ℝ) := by
    have hdiv : ((i : ℝ) + 1 / 2) / (N : ℝ) < ((j : ℝ) + 1 / 2) / (N : ℝ) :=
      div_lt_div_of_pos_right (by linarith) hN
    linarith
  rw [expQuantileRaw_def, expQuantileRaw_def, neg_lt_neg_iff]
  exact Real.log_lt_log (one_sub_div_pos j) hlt

/-- The centered quantile coordinates `expQuantileVec N` are strictly increasing on `Fin N`. -/
theorem strictMono_expQuantileVec (N : ℕ) : StrictMono (expQuantileVec N) := by
  intro i j hij
  rw [expQuantileVec_eq_sub, expQuantileVec_eq_sub]
  exact sub_lt_sub_right (strictMono_expQuantileRaw N hij) _

/-- Exact centering of the exponential-quantile vector: $\sum_{i=0}^{N-1} w_{N,i} = 0$. -/
@[simp, grind =]
theorem sum_expQuantileVec (N : ℕ) : ∑ i : Fin N, expQuantileVec N i = 0 := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    simp_rw [expQuantileVec_eq_sub]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      expQuantileMean_def, ← mul_assoc, mul_inv_cancel₀ hN', one_mul, sub_self]

/-- Every uncentered quantile `expQuantileRaw N i` is nonnegative. -/
theorem expQuantileRaw_nonneg {N : ℕ} (i : Fin N) : 0 ≤ expQuantileRaw N i := by
  rw [expQuantileRaw_def, Left.nonneg_neg_iff]
  exact Real.log_nonpos (one_sub_div_pos i).le (one_sub_div_lt_one i).le

/-- Sharp upper bound on the uncentered quantiles: $u_{N,i} \le \log(2N)$ (attained at
$i = N - 1$). -/
theorem expQuantileRaw_le_log_two_mul {N : ℕ} (i : Fin N) :
    expQuantileRaw N i ≤ Real.log (2 * (N : ℝ)) := by
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr i.pos
  have hlog : Real.log ((2 * (N : ℝ))⁻¹) ≤ Real.log (1 - ((i : ℝ) + 1 / 2) / (N : ℝ)) := by
    refine Real.log_le_log (by positivity) ?_
    simpa [one_div] using (one_sub_div_bounds i).1
  rw [Real.log_inv] at hlog
  rw [expQuantileRaw_def]
  linarith

/-- The finite-population mean `expQuantileMean N` is nonnegative for every `N`. -/
theorem expQuantileMean_nonneg (N : ℕ) : 0 ≤ expQuantileMean N := by
  rw [expQuantileMean_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun i _ ↦ expQuantileRaw_nonneg i)

/-- For `1 ≤ N`, the finite-population mean `expQuantileMean N` is at most `log (2 * N)`. -/
theorem expQuantileMean_le_log_two_mul {N : ℕ} (hN : 1 ≤ N) :
    expQuantileMean N ≤ Real.log (2 * (N : ℝ)) := by
  have hN' : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [expQuantileMean_def]
  calc (N : ℝ)⁻¹ * ∑ j : Fin N, expQuantileRaw N j
      ≤ (N : ℝ)⁻¹ * ∑ _j : Fin N, Real.log (2 * (N : ℝ)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ expQuantileRaw_le_log_two_mul j)
          (inv_nonneg.mpr hN'.le)
    _ = Real.log (2 * (N : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ hN'.ne', one_mul]

/-- Every coordinate of `expQuantileVec N` lies in the closed interval
`[-expQuantileMean N, log (2 * N) - expQuantileMean N]` of width `log (2 * N)`. -/
theorem expQuantileVec_mem_Icc {N : ℕ} (i : Fin N) :
    -expQuantileMean N ≤ expQuantileVec N i ∧
      expQuantileVec N i ≤ Real.log (2 * (N : ℝ)) - expQuantileMean N := by
  rw [expQuantileVec_eq_sub]
  exact ⟨by linarith [expQuantileRaw_nonneg i], by linarith [expQuantileRaw_le_log_two_mul i]⟩

/-- Uniform sup-norm bound $|w_{N,i}| \le \log(2N)$ for all $i \in \mathrm{Fin}\,N$. -/
theorem abs_expQuantileVec_le {N : ℕ} (i : Fin N) :
    |expQuantileVec N i| ≤ Real.log (2 * (N : ℝ)) := by
  have hmean0 : 0 ≤ expQuantileMean N := expQuantileMean_nonneg N
  have hmean1 : expQuantileMean N ≤ Real.log (2 * (N : ℝ)) :=
    expQuantileMean_le_log_two_mul i.pos
  have hmem := expQuantileVec_mem_Icc i
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Logarithmic sup-norm bound $|w_{N,i}| \le 2 \log N$ valid for all $N \ge 2$ and
$i \in \mathrm{Fin}\,N$. -/
theorem abs_expQuantileVec_le_two_mul_log {N : ℕ} (hN : 2 ≤ N) (i : Fin N) :
    |expQuantileVec N i| ≤ 2 * Real.log (N : ℝ) := by
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hle : Real.log (2 * (N : ℝ)) ≤ Real.log ((N : ℝ) ^ 2) :=
    Real.log_le_log (by positivity) (by nlinarith)
  rw [Real.log_pow, Nat.cast_ofNat] at hle
  exact (abs_expQuantileVec_le i).trans hle

/-! ### 3. Asymptotic moment convergence $\bar u_N \to 1$ and $N^{-1}\|\mathbf{w}_N\|^2 \to 1$ -/

private lemma midpoint_integral_sandwich {φ : ℝ → ℝ} (hcont : ContinuousOn φ (Set.Ioc 0 1))
    (hanti : AntitoneOn φ (Set.Ioc 0 1)) (hnonneg : ∀ s ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ φ s) {N : ℕ}
    (hN : 1 ≤ N) :
    (∫ s in (1 / (2 * (N : ℝ)))..(1 - 1 / (2 * (N : ℝ))), φ s) ≤
        (N : ℝ)⁻¹ * ∑ k : Fin N, φ (((k : ℝ) + 1 / 2) / (N : ℝ)) ∧
      (N : ℝ)⁻¹ * ∑ k : Fin N, φ (((k : ℝ) + 1 / 2) / (N : ℝ)) ≤
        (∫ s in (1 / (2 * (N : ℝ)))..(1 - 1 / (2 * (N : ℝ))), φ s) +
          (N : ℝ)⁻¹ * φ (1 / (2 * (N : ℝ))) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let x : ℕ → ℝ := fun m ↦ ((m : ℝ) + 1 / 2) / (N : ℝ)
  have hx0 : x 0 = 1 / (2 * (N : ℝ)) := by
    simp only [x, Nat.cast_zero, zero_add]
    field_simp [hNpos.ne']
  have hxlast : x (N - 1) = 1 - 1 / (2 * (N : ℝ)) := by
    simp only [x, Nat.cast_sub hN, Nat.cast_one]
    field_simp [hNpos.ne']
    ring
  have hx_step (m : ℕ) : x (m + 1) - x m = (N : ℝ)⁻¹ := by
    simp only [x, Nat.cast_add, Nat.cast_one]
    field_simp [hNpos.ne']
    ring
  have hx_le (m : ℕ) : x m ≤ x (m + 1) := by
    linarith [hx_step m, inv_nonneg.mpr hNpos.le]
  have hx_mem {m : ℕ} (hm : m < N) : x m ∈ Set.Ioc (0 : ℝ) 1 := by
    have hm1 : (m : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hm
    refine ⟨by positivity, ?_⟩
    rw [div_le_one hNpos]
    linarith
  have hint (k : ℕ) (hk : k < N - 1) : IntervalIntegrable φ volume (x k) (x (k + 1)) := by
    refine (hcont.mono ?_).intervalIntegrable
    rw [Set.uIcc_of_le (hx_le k)]
    intro s hs
    exact ⟨lt_of_lt_of_le (hx_mem (by omega)).1 hs.1, hs.2.trans (hx_mem (by omega)).2⟩
  have h_adj : (∑ k ∈ Finset.range (N - 1), ∫ s in x k..x (k + 1), φ s) =
      ∫ s in (1 / (2 * (N : ℝ)))..(1 - 1 / (2 * (N : ℝ))), φ s := by
    have h := intervalIntegral.sum_integral_adjacent_intervals fun k hk ↦ hint k hk
    rwa [hx0, hxlast] at h
  have hsum_fin : (∑ j : Fin N, φ (x j)) = ∑ m ∈ Finset.range ((N - 1) + 1), φ (x m) := by
    rw [Fin.sum_univ_eq_sum_range (fun m ↦ φ (x m)) N, Nat.sub_add_cancel hN]
  have hlow_step (k : ℕ) (hk : k ∈ Finset.range (N - 1)) :
      (N : ℝ)⁻¹ * φ (x (k + 1)) ≤ ∫ s in x k..x (k + 1), φ s := by
    have hk' : k < N - 1 := Finset.mem_range.mp hk
    have hconst : (∫ _s in x k..x (k + 1), φ (x (k + 1))) = (N : ℝ)⁻¹ * φ (x (k + 1)) := by
      rw [intervalIntegral.integral_const, hx_step, smul_eq_mul]
    rw [← hconst]
    refine intervalIntegral.integral_mono_on (hx_le k) intervalIntegrable_const (hint k hk') ?_
    intro s hs
    exact hanti ⟨lt_of_lt_of_le (hx_mem (by omega)).1 hs.1, hs.2.trans (hx_mem (by omega)).2⟩
      (hx_mem (by omega)) hs.2
  have hhigh_step (k : ℕ) (hk : k ∈ Finset.range (N - 1)) :
      (∫ s in x k..x (k + 1), φ s) ≤ (N : ℝ)⁻¹ * φ (x k) := by
    have hk' : k < N - 1 := Finset.mem_range.mp hk
    have hconst : (∫ _s in x k..x (k + 1), φ (x k)) = (N : ℝ)⁻¹ * φ (x k) := by
      rw [intervalIntegral.integral_const, hx_step, smul_eq_mul]
    rw [← hconst]
    refine intervalIntegral.integral_mono_on (hx_le k) (hint k hk') intervalIntegrable_const ?_
    intro s hs
    exact hanti (hx_mem (by omega))
      ⟨lt_of_lt_of_le (hx_mem (by omega)).1 hs.1, hs.2.trans (hx_mem (by omega)).2⟩ hs.1
  constructor
  · calc (∫ s in (1 / (2 * (N : ℝ)))..(1 - 1 / (2 * (N : ℝ))), φ s)
        = ∑ k ∈ Finset.range (N - 1), ∫ s in x k..x (k + 1), φ s := h_adj.symm
      _ ≤ ∑ k ∈ Finset.range (N - 1), (N : ℝ)⁻¹ * φ (x k) := Finset.sum_le_sum hhigh_step
      _ = (N : ℝ)⁻¹ * ∑ k ∈ Finset.range (N - 1), φ (x k) := (Finset.mul_sum _ _ _).symm
      _ ≤ (N : ℝ)⁻¹ * (∑ k ∈ Finset.range (N - 1), φ (x k) + φ (x (N - 1))) := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hNpos.le)
          linarith [hnonneg (x (N - 1)) (hx_mem (by omega))]
      _ = (N : ℝ)⁻¹ * ∑ k : Fin N, φ (x k) := by rw [hsum_fin, Finset.sum_range_succ]
  · calc (N : ℝ)⁻¹ * ∑ k : Fin N, φ (x k)
        = (N : ℝ)⁻¹ * (∑ k ∈ Finset.range (N - 1), φ (x (k + 1)) + φ (x 0)) := by
          rw [hsum_fin, Finset.sum_range_succ']
      _ = (∑ k ∈ Finset.range (N - 1), (N : ℝ)⁻¹ * φ (x (k + 1))) + (N : ℝ)⁻¹ * φ (x 0) := by
          rw [mul_add, Finset.mul_sum]
      _ ≤ (∑ k ∈ Finset.range (N - 1), ∫ s in x k..x (k + 1), φ s) + (N : ℝ)⁻¹ * φ (x 0) :=
          add_le_add (Finset.sum_le_sum hlow_step) le_rfl
      _ = (∫ s in (1 / (2 * (N : ℝ)))..(1 - 1 / (2 * (N : ℝ))), φ s) +
            (N : ℝ)⁻¹ * φ (1 / (2 * (N : ℝ))) := by rw [h_adj, hx0]

private lemma tendsto_midpoint_mean_of_antideriv {φ F : ℝ → ℝ} {L : ℝ}
    (hcont : ContinuousOn φ (Set.Ioc 0 1)) (hanti : AntitoneOn φ (Set.Ioc 0 1))
    (hnonneg : ∀ s ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ φ s)
    (hderiv : ∀ {s : ℝ}, s ≠ 0 → HasDerivAt F (φ s) s)
    (hFb : Tendsto (fun N : ℕ ↦ F (1 - 1 / (2 * (N : ℝ)))) atTop (𝓝 L))
    (hFa : Tendsto (fun N : ℕ ↦ F (1 / (2 * (N : ℝ)))) atTop (𝓝 0))
    (herr : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * φ (1 / (2 * (N : ℝ)))) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ k : Fin N, φ (((k : ℝ) + 1 / 2) / (N : ℝ)))
      atTop (𝓝 L) := by
  have hI : Tendsto (fun N : ℕ ↦ F (1 - 1 / (2 * (N : ℝ))) - F (1 / (2 * (N : ℝ))))
      atTop (𝓝 L) := by
    simpa using hFb.sub hFa
  have h_ftc {N : ℕ} (hN : 1 ≤ N) :
      (∫ s in (1 / (2 * (N : ℝ)))..(1 - 1 / (2 * (N : ℝ))), φ s) =
        F (1 - 1 / (2 * (N : ℝ))) - F (1 / (2 * (N : ℝ))) := by
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have h1 : 1 / (N : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hN) hNpos.le
    have hhalf : 1 / (2 * (N : ℝ)) = (1 / (N : ℝ)) / 2 := by ring
    have hab : 1 / (2 * (N : ℝ)) ≤ 1 - 1 / (2 * (N : ℝ)) := by linarith
    have ha_pos : 0 < 1 / (2 * (N : ℝ)) := by positivity
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ ?_
    · rw [Set.uIcc_of_le hab]
      exact fun s hs ↦ hderiv (lt_of_lt_of_le ha_pos hs.1).ne'
    · refine (hcont.mono ?_).intervalIntegrable
      rw [Set.uIcc_of_le hab]
      exact fun s hs ↦ ⟨lt_of_lt_of_le ha_pos hs.1, hs.2.trans (by linarith)⟩
  have hI_add : Tendsto
      (fun N : ℕ ↦ F (1 - 1 / (2 * (N : ℝ))) - F (1 / (2 * (N : ℝ))) +
        (N : ℝ)⁻¹ * φ (1 / (2 * (N : ℝ)))) atTop (𝓝 L) := by
    simpa only [add_zero] using hI.add herr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hI hI_add ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with N hN
    rw [← h_ftc hN]
    exact (midpoint_integral_sandwich hcont hanti hnonneg hN).1
  · filter_upwards [eventually_ge_atTop 1] with N hN
    rw [← h_ftc hN]
    exact (midpoint_integral_sandwich hcont hanti hnonneg hN).2

private lemma tendsto_pow_log_two_mul_div (n : ℕ) :
    Tendsto (fun N : ℕ ↦ (Real.log (2 * (N : ℝ))) ^ n / (2 * (N : ℝ))) atTop (𝓝 0) := by
  have h2N : Tendsto (fun N : ℕ ↦ 2 * (N : ℝ)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop two_pos tendsto_natCast_atTop_atTop
  simpa only [one_mul, add_zero, Function.comp_def] using
    (Real.tendsto_pow_log_div_mul_add_atTop 1 0 n one_ne_zero).comp h2N

private lemma tendsto_one_div_two_mul :
    Tendsto (fun N : ℕ ↦ 1 / (2 * (N : ℝ))) atTop (𝓝 0) :=
  (tendsto_pow_log_two_mul_div 0).congr fun N ↦ by rw [pow_zero]

private lemma hasDerivAt_sub_mul_log {s : ℝ} (hs : s ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ t - t * Real.log t) (-Real.log s) s := by
  have h : HasDerivAt (fun t : ℝ ↦ t - t * Real.log t) (1 - (1 * Real.log s + s * s⁻¹)) s :=
    (hasDerivAt_id s).sub ((hasDerivAt_id s).mul (Real.hasDerivAt_log hs))
  convert h using 1
  rw [mul_inv_cancel₀ hs]
  ring

private lemma hasDerivAt_mul_sq_log {s : ℝ} (hs : s ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ t * (Real.log t) ^ 2 - 2 * (t * Real.log t) + 2 * t)
      ((Real.log s) ^ 2) s := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t * (Real.log t) ^ 2)
      (1 * (Real.log s) ^ 2 + s * (2 * Real.log s ^ 1 * s⁻¹)) s :=
    (hasDerivAt_id s).mul ((Real.hasDerivAt_log hs).pow 2)
  have h2 : HasDerivAt (fun t : ℝ ↦ 2 * (t * Real.log t))
      (2 * (1 * Real.log s + s * s⁻¹)) s :=
    ((hasDerivAt_id s).mul (Real.hasDerivAt_log hs)).const_mul 2
  have h3 : HasDerivAt (fun t : ℝ ↦ 2 * t) (2 * 1) s :=
    (hasDerivAt_id s).const_mul 2
  convert (h1.sub h2).add h3 using 1
  have hss : s * s⁻¹ = 1 := mul_inv_cancel₀ hs
  calc (Real.log s) ^ 2
      = 1 * (Real.log s) ^ 2 + 2 * Real.log s * (s * s⁻¹) -
          2 * (1 * Real.log s + s * s⁻¹) + 2 * 1 := by rw [hss]; ring
    _ = 1 * (Real.log s) ^ 2 + s * (2 * Real.log s ^ 1 * s⁻¹) -
          2 * (1 * Real.log s + s * s⁻¹) + 2 * 1 := by ring

/-- The mean $\bar u_N = N^{-1} \sum_{j=0}^{N-1} u_{N,j}$ of the uncentered exponential quantiles
converges to `1` as $N \to \infty$. -/
theorem tendsto_expQuantileMean : Tendsto expQuantileMean atTop (𝓝 1) := by
  let F : ℝ → ℝ := fun s ↦ s - s * Real.log s
  have ha : Tendsto (fun N : ℕ ↦ 1 / (2 * (N : ℝ))) atTop (𝓝 0) := tendsto_one_div_two_mul
  have hb : Tendsto (fun N : ℕ ↦ 1 - 1 / (2 * (N : ℝ))) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub ha
  have hFb : Tendsto (fun N : ℕ ↦ F (1 - 1 / (2 * (N : ℝ)))) atTop (𝓝 1) := by
    have hcont : ContinuousAt F 1 :=
      continuousAt_id.sub (continuousAt_id.mul (Real.continuousAt_log one_ne_zero))
    have hF1 : F 1 = 1 := by simp [F]
    have h := hcont.tendsto.comp hb
    rwa [hF1] at h
  have hFa : Tendsto (fun N : ℕ ↦ F (1 / (2 * (N : ℝ)))) atTop (𝓝 0) := by
    have hlog : Tendsto (fun N : ℕ ↦ (1 / (2 * (N : ℝ))) * Real.log (1 / (2 * (N : ℝ))))
        atTop (𝓝 0) := by
      have h := (tendsto_pow_log_two_mul_div 1).neg
      rw [neg_zero] at h
      refine h.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N _
      simp only [one_div, Real.log_inv, pow_one]
      ring
    simpa [F] using ha.sub hlog
  have herr : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * (-Real.log (1 / (2 * (N : ℝ))))) atTop (𝓝 0) := by
    have h := (tendsto_pow_log_two_mul_div 1).const_mul 2
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [one_div, Real.log_inv, neg_neg, pow_one]
    field_simp [hN']
  have hmid := tendsto_midpoint_mean_of_antideriv
    (φ := fun s : ℝ ↦ -Real.log s) (F := F)
    ((Real.continuousOn_log.mono fun _ (hs : _ ∈ Set.Ioc (0 : ℝ) 1) ↦ hs.1.ne').neg)
    (fun _ (hx : _ ∈ Set.Ioc (0 : ℝ) 1) _ _ hxy ↦ neg_le_neg (Real.log_le_log hx.1 hxy))
    (fun _ hs ↦ Left.nonneg_neg_iff.mpr (Real.log_nonpos hs.1.le hs.2))
    hasDerivAt_sub_mul_log hFb hFa herr
  refine hmid.congr fun N ↦ ?_
  rw [expQuantileMean_def]
  congr 1
  simp_rw [expQuantileRaw_eq_neg_log_rev]
  exact (Equiv.sum_comp Fin.revPerm fun k : Fin N ↦ -Real.log (((k : ℝ) + 1 / 2) / (N : ℝ))).symm

/-- The raw second moment $N^{-1} \sum_{i=0}^{N-1} u_{N,i}^2$ converges to `2` as $N \to \infty$. -/
theorem tendsto_mean_sq_expQuantileRaw :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, (expQuantileRaw N i) ^ 2) atTop (𝓝 2) := by
  let G : ℝ → ℝ := fun s ↦ s * (Real.log s) ^ 2 - 2 * (s * Real.log s) + 2 * s
  have ha : Tendsto (fun N : ℕ ↦ 1 / (2 * (N : ℝ))) atTop (𝓝 0) := tendsto_one_div_two_mul
  have hb : Tendsto (fun N : ℕ ↦ 1 - 1 / (2 * (N : ℝ))) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub ha
  have hGb : Tendsto (fun N : ℕ ↦ G (1 - 1 / (2 * (N : ℝ)))) atTop (𝓝 2) := by
    have hcont : ContinuousAt G 1 := by
      have hlog : ContinuousAt Real.log 1 := Real.continuousAt_log one_ne_zero
      exact ((continuousAt_id.mul (hlog.pow 2)).sub
        (continuousAt_const.mul (continuousAt_id.mul hlog))).add
        (continuousAt_const.mul continuousAt_id)
    have hG1 : G 1 = 2 := by simp [G]
    have h := hcont.tendsto.comp hb
    rwa [hG1] at h
  have hGa : Tendsto (fun N : ℕ ↦ G (1 / (2 * (N : ℝ)))) atTop (𝓝 0) := by
    have hlog1 : Tendsto (fun N : ℕ ↦ (1 / (2 * (N : ℝ))) * Real.log (1 / (2 * (N : ℝ))))
        atTop (𝓝 0) := by
      have h := (tendsto_pow_log_two_mul_div 1).neg
      rw [neg_zero] at h
      refine h.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N _
      simp only [one_div, Real.log_inv, pow_one]
      ring
    have hlog2 : Tendsto (fun N : ℕ ↦ (1 / (2 * (N : ℝ))) * (Real.log (1 / (2 * (N : ℝ)))) ^ 2)
        atTop (𝓝 0) := by
      refine (tendsto_pow_log_two_mul_div 2).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N _
      simp only [one_div, Real.log_inv, neg_sq]
      ring
    simpa [G] using (hlog2.sub (hlog1.const_mul 2)).add (ha.const_mul 2)
  have herr : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * (Real.log (1 / (2 * (N : ℝ)))) ^ 2)
      atTop (𝓝 0) := by
    have h := (tendsto_pow_log_two_mul_div 2).const_mul 2
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [one_div, Real.log_inv, neg_sq]
    field_simp [hN']
  have hφ_anti : AntitoneOn (fun s : ℝ ↦ (Real.log s) ^ 2) (Set.Ioc 0 1) := by
    intro x hx y hy hxy
    have h1 : 0 ≤ -Real.log y := Left.nonneg_neg_iff.mpr (Real.log_nonpos hy.1.le hy.2)
    have h2 : -Real.log y ≤ -Real.log x := neg_le_neg (Real.log_le_log hx.1 hxy)
    have hsq : (-Real.log y) ^ 2 ≤ (-Real.log x) ^ 2 := pow_le_pow_left₀ h1 h2 2
    simpa only [neg_sq] using hsq
  have hmid := tendsto_midpoint_mean_of_antideriv
    (φ := fun s : ℝ ↦ (Real.log s) ^ 2) (F := G)
    ((Real.continuousOn_log.mono fun _ (hs : _ ∈ Set.Ioc (0 : ℝ) 1) ↦ hs.1.ne').pow 2)
    hφ_anti (fun _ _ ↦ sq_nonneg _) hasDerivAt_mul_sq_log hGb hGa herr
  refine hmid.congr fun N ↦ ?_
  congr 1
  have hsq : ∀ i : Fin N, (expQuantileRaw N i) ^ 2 =
      (Real.log (((i.rev : ℝ) + 1 / 2) / (N : ℝ))) ^ 2 := by
    intro i
    rw [expQuantileRaw_eq_neg_log_rev, neg_sq]
  simp_rw [hsq]
  exact (Equiv.sum_comp Fin.revPerm fun k : Fin N ↦
    (Real.log (((k : ℝ) + 1 / 2) / (N : ℝ))) ^ 2).symm

/-- Centering identity for the mean square of `expQuantileVec N` when `1 ≤ N`. -/
theorem mean_sq_expQuantileVec_eq {N : ℕ} (hN : 1 ≤ N) :
    (N : ℝ)⁻¹ * ∑ i : Fin N, (expQuantileVec N i) ^ 2 =
      (N : ℝ)⁻¹ * ∑ i : Fin N, (expQuantileRaw N i) ^ 2 - (expQuantileMean N) ^ 2 := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hexp : ∀ i : Fin N, (expQuantileVec N i) ^ 2 =
      (expQuantileRaw N i) ^ 2 - 2 * expQuantileMean N * expQuantileRaw N i +
        (expQuantileMean N) ^ 2 := by
    intro i
    rw [expQuantileVec_eq_sub]
    ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_add, mul_sub]
  have hmid : (N : ℝ)⁻¹ * (2 * expQuantileMean N * ∑ i : Fin N, expQuantileRaw N i) =
      2 * (expQuantileMean N) ^ 2 := by
    rw [expQuantileMean_def]
    ring
  have hconst : (N : ℝ)⁻¹ * ((N : ℝ) * (expQuantileMean N) ^ 2) = (expQuantileMean N) ^ 2 := by
    rw [← mul_assoc, inv_mul_cancel₀ hN', one_mul]
  rw [hmid, hconst]
  ring

/-- The normalized squared Euclidean norm $N^{-1} \sum_{i=0}^{N-1} w_{N,i}^2$ converges to `1`
as $N \to \infty$. -/
theorem tendsto_mean_sq_expQuantileVec :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, (expQuantileVec N i) ^ 2) atTop (𝓝 1) := by
  have hlim : Tendsto
      (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, (expQuantileRaw N i) ^ 2 - (expQuantileMean N) ^ 2)
      atTop (𝓝 (2 - 1 ^ 2)) :=
    tendsto_mean_sq_expQuantileRaw.sub (tendsto_expQuantileMean.pow 2)
  norm_num at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  exact (mean_sq_expQuantileVec_eq hN).symm

/-- Composition of `tendsto_expQuantileMean` along any family `N : ι → ℕ` diverging to `atTop`. -/
theorem tendsto_expQuantileMean_comp {ι : Type*} {l : Filter ι} {N : ι → ℕ}
    (hN : Tendsto N l atTop) :
    Tendsto (fun k ↦ expQuantileMean (N k)) l (𝓝 1) :=
  tendsto_expQuantileMean.comp hN

/-- Composition of `tendsto_mean_sq_expQuantileVec` along any family `N : ι → ℕ` diverging to
`atTop`. -/
theorem tendsto_mean_sq_expQuantileVec_comp {ι : Type*} {l : Filter ι} {N : ι → ℕ}
    (hN : Tendsto N l atTop) :
    Tendsto (fun k ↦ (N k : ℝ)⁻¹ * ∑ i : Fin (N k), (expQuantileVec (N k) i) ^ 2) l (𝓝 1) :=
  tendsto_mean_sq_expQuantileVec.comp hN

/-! ### 4. Empirical distribution, permutation invariance, and weak convergence to $E - 1$ -/

/-- Empirical distribution of the coordinates of `expQuantileVec N`, realized as the pushforward
of the uniform measure on `Fin N`. -/
def empiricalExpQuantileMeasure (N : ℕ) : Measure ℝ :=
  (uniformOn (Set.univ : Set (Fin N))).map (expQuantileVec N)

/-- Definitional unfolding of `empiricalExpQuantileMeasure`. -/
theorem empiricalExpQuantileMeasure_def (N : ℕ) :
    empiricalExpQuantileMeasure N =
      (uniformOn (Set.univ : Set (Fin N))).map (expQuantileVec N) := by
  rfl

@[simp]
theorem empiricalExpQuantileMeasure_zero : empiricalExpQuantileMeasure 0 = 0 := by
  have hempty : (Set.univ : Set (Fin 0)) = ∅ := Set.eq_empty_of_isEmpty _
  rw [empiricalExpQuantileMeasure_def, hempty, uniformOn_empty_meas, Measure.map_zero]

/-- For `1 ≤ N`, the empirical distribution `empiricalExpQuantileMeasure N` is a probability
measure on `ℝ`. -/
theorem isProbabilityMeasure_empiricalExpQuantileMeasure {N : ℕ} (hN : 1 ≤ N) :
    IsProbabilityMeasure (empiricalExpQuantileMeasure N) := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  rw [empiricalExpQuantileMeasure_def]
  infer_instance

/-- Typeclass instance registering `IsProbabilityMeasure (empiricalExpQuantileMeasure N)` for
nonzero `N`. -/
instance instIsProbabilityMeasureEmpiricalExpQuantileMeasure (N : ℕ) [NeZero N] :
    IsProbabilityMeasure (empiricalExpQuantileMeasure N) :=
  isProbabilityMeasure_empiricalExpQuantileMeasure (Nat.pos_of_ne_zero (NeZero.ne N))

/-- The empirical distribution `empiricalExpQuantileMeasure N` has mean zero for every `N`. -/
@[simp]
theorem integral_id_empiricalExpQuantileMeasure (N : ℕ) :
    ∫ x, x ∂empiricalExpQuantileMeasure N = 0 := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · rw [empiricalExpQuantileMeasure_def,
      integral_map (measurable_of_finite _).aemeasurable (by fun_prop),
      TauCeti.Probability.integral_uniformOn_univ]
    simp

/-- The variance of `empiricalExpQuantileMeasure N` equals $N^{-1} \sum_{i=0}^{N-1} w_{N,i}^2$. -/
theorem variance_id_empiricalExpQuantileMeasure (N : ℕ) :
    Var[id; empiricalExpQuantileMeasure N] = (N : ℝ)⁻¹ * ∑ i : Fin N, (expQuantileVec N i) ^ 2 := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · rw [variance_of_integral_eq_zero aemeasurable_id (integral_id_empiricalExpQuantileMeasure N),
      empiricalExpQuantileMeasure_def,
      integral_map (measurable_of_finite _).aemeasurable (by fun_prop),
      TauCeti.Probability.integral_uniformOn_univ]
    simp [Fintype.card_fin, smul_eq_mul]

/-- The variance of `empiricalExpQuantileMeasure N` converges to `1` as $N \to \infty$. -/
theorem tendsto_variance_id_empiricalExpQuantileMeasure :
    Tendsto (fun N : ℕ ↦ Var[id; empiricalExpQuantileMeasure N]) atTop (𝓝 1) := by
  simpa only [variance_id_empiricalExpQuantileMeasure] using tendsto_mean_sq_expQuantileVec

/-- Permuting the coordinates of `expQuantileVec N` leaves its empirical distribution unchanged. -/
@[simp]
theorem map_expQuantileVec_comp_perm {N : ℕ} (τ : Equiv.Perm (Fin N)) :
    (uniformOn (Set.univ : Set (Fin N))).map (expQuantileVec N ∘ τ) =
      empiricalExpQuantileMeasure N := by
  rw [← Measure.map_map (measurable_of_finite _) (measurable_of_finite _),
    τ.map_uniformOn_univ, empiricalExpQuantileMeasure_def]

/-- Pushing the uniform measure on a finite set `S` forward by a real-valued map `g` that agrees
with `expQuantileVec N` along an equivalence `e : Fin N ≃ {x // x ∈ S}` yields
`empiricalExpQuantileMeasure N`. -/
theorem map_uniformOn_eq_empiricalExpQuantileMeasure {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {N : ℕ} (S : Finset α) (g : α → ℝ)
    (e : Fin N ≃ {x // x ∈ S}) (hg : ∀ i : Fin N, g (e i).1 = expQuantileVec N i) :
    (uniformOn (S : Set α)).map g = empiricalExpQuantileMeasure N := by
  let f : Fin N → α := fun i ↦ (e i).1
  have hbij : Set.BijOn f (Set.univ : Set (Fin N)) (S : Set α) := by
    refine ⟨fun i _ ↦ (e i).2, fun i _ j _ hij ↦ e.injective (Subtype.ext hij), ?_⟩
    intro x hx
    exact ⟨e.symm ⟨x, hx⟩, Set.mem_univ _, by simp [f]⟩
  have hf_meas : Measurable f := measurable_of_finite f
  have hg_ae : AEMeasurable g ((uniformOn (Set.univ : Set (Fin N))).map f) := by
    rw [hbij.map_uniformOn]
    exact S.aemeasurable_uniformOn_finset g
  rw [← hbij.map_uniformOn, AEMeasurable.map_map_of_aemeasurable hg_ae hf_meas.aemeasurable,
    empiricalExpQuantileMeasure_def]
  congr 1
  funext i
  exact hg i

/-- Permutation-invariant counterpart of `map_uniformOn_eq_empiricalExpQuantileMeasure`: if `g`
assigns the permuted quantile coordinates `expQuantileVec N (τ i)` along `e : Fin N ≃ {x // x ∈ S}`,
the pushforward of `uniformOn (S : Set α)` by `g` still equals `empiricalExpQuantileMeasure N`. -/
theorem map_uniformOn_perm_eq_empiricalExpQuantileMeasure {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {N : ℕ} (S : Finset α) (g : α → ℝ)
    (e : Fin N ≃ {x // x ∈ S}) (τ : Equiv.Perm (Fin N))
    (hg : ∀ i : Fin N, g (e i).1 = expQuantileVec N (τ i)) :
    (uniformOn (S : Set α)).map g = empiricalExpQuantileMeasure N := by
  refine map_uniformOn_eq_empiricalExpQuantileMeasure S g (τ.symm.trans e) fun j ↦ ?_
  simpa using hg (τ.symm j)

/-- Pushing the uniform measure on a finite type `β` forward along `g : β → ℝ` matching
`expQuantileVec N` under `e : Fin N ≃ β` yields `empiricalExpQuantileMeasure N`. -/
theorem map_uniformOn_univ_eq_empiricalExpQuantileMeasure {β : Type*}
    [MeasurableSpace β] [MeasurableSingletonClass β] {N : ℕ} (g : β → ℝ) (e : Fin N ≃ β)
    (hg : ∀ i : Fin N, g (e i) = expQuantileVec N i) :
    (uniformOn (Set.univ : Set β)).map g = empiricalExpQuantileMeasure N := by
  let _ : Fintype β := Fintype.ofEquiv (Fin N) e
  let eu : β ≃ {x // x ∈ (Finset.univ : Finset β)} :=
    ⟨fun b ↦ ⟨b, Finset.mem_univ b⟩, Subtype.val, fun _ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  simpa using map_uniformOn_eq_empiricalExpQuantileMeasure (Finset.univ : Finset β) g
    (e.trans eu) hg

private lemma expQuantileVec_le_iff {N : ℕ} (i : Fin N) (x : ℝ) :
    expQuantileVec N i ≤ x ↔
      (i : ℝ) + 1 / 2 ≤ (N : ℝ) * (1 - Real.exp (-(x + expQuantileMean N))) := by
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr i.pos
  have hpos : 0 < 1 - ((i : ℝ) + 1 / 2) / (N : ℝ) := one_sub_div_pos i
  rw [expQuantileVec_eq_sub, expQuantileRaw_def, sub_le_iff_le_add, neg_le,
    Real.le_log_iff_exp_le hpos]
  constructor <;> intro h
  · have h1 : ((i : ℝ) + 1 / 2) / (N : ℝ) ≤ 1 - Real.exp (-(x + expQuantileMean N)) := by
      linarith
    have h2 := (div_le_iff₀ hN).mp h1
    linarith
  · have h2 : (i : ℝ) + 1 / 2 ≤ (1 - Real.exp (-(x + expQuantileMean N))) * (N : ℝ) := by
      linarith
    have h1 : ((i : ℝ) + 1 / 2) / (N : ℝ) ≤ 1 - Real.exp (-(x + expQuantileMean N)) :=
      (div_le_iff₀ hN).mpr h2
    linarith

private lemma card_filter_lt_eq {N m : ℕ} (hm : m ≤ N) :
    (Finset.univ.filter fun i : Fin N ↦ i.val < m).card = m := by
  have hmap : (Finset.univ.filter fun i : Fin N ↦ i.val < m).map Fin.valEmbedding =
      Finset.range m := by
    ext k
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_range]
    exact ⟨fun ⟨i, hi, hik⟩ ↦ hik ▸ hi, fun hk ↦ ⟨⟨k, hk.trans_le hm⟩, hk, rfl⟩⟩
  rw [← Finset.card_map Fin.valEmbedding, hmap, Finset.card_range]

private lemma tendsto_cdf_empiricalExpQuantileMeasure_of_lt {x : ℝ} (hx : x < -1) :
    Tendsto (fun N : ℕ ↦ cdf (empiricalExpQuantileMeasure N) x) atTop
      (𝓝 (cdf centeredStdExpMeasure x)) := by
  have htarget : cdf centeredStdExpMeasure x = 0 := by
    rw [cdf_centeredStdExpMeasure, ite_eq_right (not_le.mpr hx)]
  rw [htarget]
  have hev_mean : ∀ᶠ N : ℕ in atTop, x < -expQuantileMean N := by
    have hlim : Tendsto (fun N : ℕ ↦ -expQuantileMean N) atTop (𝓝 (-1)) :=
      tendsto_expQuantileMean.neg
    exact (tendsto_order.mp hlim).1 x hx
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1, hev_mean] with N hN hmean
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  rw [empiricalExpQuantileMeasure_def, TauCeti.Probability.cdf_map_uniformOn_univ]
  have hempty : (Finset.univ.filter fun i : Fin N ↦ expQuantileVec N i ≤ x) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro i _
    have hlow := (expQuantileVec_mem_Icc i).1
    linarith
  simp [hempty]

private lemma cdf_empiricalExpQuantileMeasure_bounds_of_le {N : ℕ} (hN : 1 ≤ N) {x : ℝ}
    (hpN : 1 / (2 * (N : ℝ)) ≤ 1 - Real.exp (-(x + expQuantileMean N))) :
    (1 - Real.exp (-(x + expQuantileMean N))) - 1 / (2 * (N : ℝ)) ≤
        cdf (empiricalExpQuantileMeasure N) x ∧
      cdf (empiricalExpQuantileMeasure N) x ≤
        (1 - Real.exp (-(x + expQuantileMean N))) + 1 / (2 * (N : ℝ)) := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let p : ℝ := 1 - Real.exp (-(x + expQuantileMean N))
  let t : ℝ := (N : ℝ) * p - 1 / 2
  have ht0 : 0 ≤ t := by
    have hpN' : 1 / 2 ≤ (N : ℝ) * p := by
      have h := mul_le_mul_of_nonneg_left hpN hNpos.le
      have h1 : (N : ℝ) * (1 / (2 * (N : ℝ))) = 1 / 2 := by
        field_simp [hNpos.ne']
      linarith
    dsimp only [t]
    linarith
  have hp_lt_one : p < 1 := by
    dsimp only [p]
    linarith [Real.exp_pos (-(x + expQuantileMean N))]
  have ht_lt : t < (N : ℝ) := by
    dsimp only [t]
    nlinarith
  have hfloor_lt : ⌊t⌋₊ < N := by
    exact_mod_cast (Nat.floor_le ht0).trans_lt ht_lt
  have hcard : (Finset.univ.filter fun i : Fin N ↦ expQuantileVec N i ≤ x).card = ⌊t⌋₊ + 1 := by
    have hfilt : (Finset.univ.filter fun i : Fin N ↦ expQuantileVec N i ≤ x) =
        Finset.univ.filter fun i : Fin N ↦ i.val < ⌊t⌋₊ + 1 := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, expQuantileVec_le_iff]
      have hle_t : ((i : ℝ) + 1 / 2 ≤ (N : ℝ) * p) ↔ ((i.val : ℝ) ≤ t) := by
        dsimp only [t]
        constructor <;> intro h <;> linarith
      have hfloor : ((i.val : ℝ) ≤ t) ↔ i.val ≤ ⌊t⌋₊ := (Nat.le_floor_iff ht0).symm
      exact hle_t.trans (hfloor.trans Nat.lt_succ_iff.symm)
    rw [hfilt, card_filter_lt_eq hfloor_lt]
  rw [empiricalExpQuantileMeasure_def, TauCeti.Probability.cdf_map_uniformOn_univ,
    Fintype.card_fin, hcard]
  constructor
  · rw [le_div_iff₀ hNpos]
    have hgt : t < ((⌊t⌋₊ + 1 : ℕ) : ℝ) := by
      simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one t
    have h1 : (p - 1 / (2 * (N : ℝ))) * (N : ℝ) = t := by
      dsimp only [t]
      field_simp [hNpos.ne']
    linarith
  · rw [div_le_iff₀ hNpos]
    have hle : ((⌊t⌋₊ + 1 : ℕ) : ℝ) ≤ t + 1 := by
      rw [Nat.cast_add, Nat.cast_one]
      linarith [Nat.floor_le ht0]
    have h1 : (p + 1 / (2 * (N : ℝ))) * (N : ℝ) = t + 1 := by
      dsimp only [t]
      field_simp [hNpos.ne']
      ring
    linarith

private lemma tendsto_cdf_empiricalExpQuantileMeasure_of_gt {x : ℝ} (hx : -1 < x) :
    Tendsto (fun N : ℕ ↦ cdf (empiricalExpQuantileMeasure N) x) atTop
      (𝓝 (cdf centeredStdExpMeasure x)) := by
  have htarget : cdf centeredStdExpMeasure x = 1 - Real.exp (-(x + 1)) := by
    rw [cdf_centeredStdExpMeasure, ite_eq_left hx.le]
  rw [htarget]
  let p : ℕ → ℝ := fun N ↦ 1 - Real.exp (-(x + expQuantileMean N))
  have hp_lim : Tendsto p atTop (𝓝 (1 - Real.exp (-(x + 1)))) :=
    tendsto_const_nhds.sub (Real.continuous_exp.tendsto _ |>.comp
      ((tendsto_const_nhds.add tendsto_expQuantileMean).neg))
  have hp_pos : 0 < 1 - Real.exp (-(x + 1)) := by
    have hexp : Real.exp (-(x + 1)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  have hhalf : Tendsto (fun N : ℕ ↦ 1 / (2 * (N : ℝ))) atTop (𝓝 0) := tendsto_one_div_two_mul
  have hev_p : ∀ᶠ N : ℕ in atTop, 1 / (2 * (N : ℝ)) ≤ p N := by
    have hdiff : Tendsto (fun N : ℕ ↦ p N - 1 / (2 * (N : ℝ))) atTop
        (𝓝 (1 - Real.exp (-(x + 1)) - 0)) := hp_lim.sub hhalf
    rw [sub_zero] at hdiff
    filter_upwards [(tendsto_order.mp hdiff).1 0 hp_pos] with N hN using by linarith
  have hlow_lim : Tendsto (fun N : ℕ ↦ p N - 1 / (2 * (N : ℝ))) atTop
      (𝓝 (1 - Real.exp (-(x + 1)))) := by
    simpa only [sub_zero] using hp_lim.sub hhalf
  have hhigh_lim : Tendsto (fun N : ℕ ↦ p N + 1 / (2 * (N : ℝ))) atTop
      (𝓝 (1 - Real.exp (-(x + 1)))) := by
    simpa only [add_zero] using hp_lim.add hhalf
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hhigh_lim ?_ ?_
  · filter_upwards [eventually_ge_atTop 1, hev_p] with N hN hpN
    exact (cdf_empiricalExpQuantileMeasure_bounds_of_le hN hpN).1
  · filter_upwards [eventually_ge_atTop 1, hev_p] with N hN hpN
    exact (cdf_empiricalExpQuantileMeasure_bounds_of_le hN hpN).2

/-- Weak convergence of the empirical distributions `empiricalExpQuantileMeasure (N + 1)` to
`centeredStdExpMeasure` in `ProbabilityMeasure ℝ` as $N \to \infty$. -/
theorem tendsto_probabilityMeasure_empiricalExpQuantileMeasure :
    Tendsto (β := ProbabilityMeasure ℝ)
      (fun N : ℕ ↦ ⟨empiricalExpQuantileMeasure (N + 1),
        isProbabilityMeasure_empiricalExpQuantileMeasure (Nat.le_add_left 1 N)⟩)
      atTop
      (𝓝 centeredStdExpMeasure.toProbabilityMeasure) := by
  refine ProbabilityMeasure.tendsto_of_tendsto_cdf_of_dense (D := ({-1}ᶜ : Set ℝ))
    (dense_compl_singleton (-1)) fun x hx ↦ ?_
  have hne : x ≠ -1 := hx
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (tendsto_cdf_empiricalExpQuantileMeasure_of_lt hlt).comp (tendsto_add_atTop_nat 1)
  · exact (tendsto_cdf_empiricalExpQuantileMeasure_of_gt hgt).comp (tendsto_add_atTop_nat 1)

/-- Pointwise convergence of the empirical cumulative distribution function of $\mathbf{w}_N$ to
the cumulative distribution function of $E - 1$ at every $x \in \mathbb{R}$. -/
theorem tendsto_cdf_empiricalExpQuantileMeasure (x : ℝ) :
    Tendsto (fun N : ℕ ↦ cdf (empiricalExpQuantileMeasure N) x) atTop
      (𝓝 (cdf centeredStdExpMeasure x)) := by
  have : NullSingletonClass (centeredStdExpMeasure.toProbabilityMeasure : Measure ℝ) := by
    rw [Measure.coe_toProbabilityMeasure]
    infer_instance
  have hshift : Tendsto (fun N : ℕ ↦ cdf (empiricalExpQuantileMeasure (N + 1)) x) atTop
      (𝓝 (cdf (centeredStdExpMeasure.toProbabilityMeasure : Measure ℝ) x)) :=
    (ProbabilityMeasure.tendsto_iff_tendsto_cdf
      (μ := centeredStdExpMeasure.toProbabilityMeasure)).mp
      tendsto_probabilityMeasure_empiricalExpQuantileMeasure x
  exact (tendsto_add_atTop_iff_nat 1).mp hshift

/-- Pointwise cumulative distribution convergence of `empiricalExpQuantileMeasure (N k)` along any
family `N : ι → ℕ` diverging to `atTop`. -/
theorem tendsto_cdf_empiricalExpQuantileMeasure_comp {ι : Type*} {l : Filter ι} {N : ι → ℕ}
    (hN : Tendsto N l atTop) (x : ℝ) :
    Tendsto (fun k ↦ cdf (empiricalExpQuantileMeasure (N k)) x) l
      (𝓝 (cdf centeredStdExpMeasure x)) :=
  (tendsto_cdf_empiricalExpQuantileMeasure x).comp hN

private def empiricalExpQuantileProbMeasureTotal (N : ℕ) : ProbabilityMeasure ℝ :=
  if h : 1 ≤ N then
    ⟨empiricalExpQuantileMeasure N, isProbabilityMeasure_empiricalExpQuantileMeasure h⟩
  else centeredStdExpMeasure.toProbabilityMeasure

private lemma coe_empiricalExpQuantileProbMeasureTotal {N : ℕ} (hN : 1 ≤ N) :
    (empiricalExpQuantileProbMeasureTotal N : Measure ℝ) = empiricalExpQuantileMeasure N := by
  simp [empiricalExpQuantileProbMeasureTotal, hN]

private lemma tendsto_empiricalExpQuantileProbMeasureTotal :
    Tendsto empiricalExpQuantileProbMeasureTotal atTop
      (𝓝 centeredStdExpMeasure.toProbabilityMeasure) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  refine tendsto_probabilityMeasure_empiricalExpQuantileMeasure.congr fun N ↦ ?_
  exact ProbabilityMeasure.toMeasure_injective
    (coe_empiricalExpQuantileProbMeasureTotal (Nat.le_add_left 1 N)).symm

/-- Weak convergence in `ProbabilityMeasure ℝ` of `empiricalExpQuantileMeasure (N k)` along any
family `N : ι → ℕ` with `1 ≤ N k` and `N k → ∞`, without requiring `l` to be countably
generated. -/
theorem tendsto_probabilityMeasure_empiricalExpQuantileMeasure_comp {ι : Type*} {l : Filter ι}
    {N : ι → ℕ} (hN_pos : ∀ k, 1 ≤ N k) (hN : Tendsto N l atTop) :
    Tendsto (β := ProbabilityMeasure ℝ)
      (fun k ↦ ⟨empiricalExpQuantileMeasure (N k),
        isProbabilityMeasure_empiricalExpQuantileMeasure (hN_pos k)⟩)
      l
      (𝓝 centeredStdExpMeasure.toProbabilityMeasure) := by
  refine (tendsto_empiricalExpQuantileProbMeasureTotal.comp hN).congr fun k ↦ ?_
  exact ProbabilityMeasure.toMeasure_injective
    (coe_empiricalExpQuantileProbMeasureTotal (hN_pos k))

/-- Convergence in distribution to `centeredStdExpMeasure` for any family of real random variables
whose laws eventually equal `empiricalExpQuantileMeasure (N k)` with `N k → ∞`. -/
theorem tendstoInDistribution_centeredStdExpMeasure_of_map_eq {ι : Type*} {l : Filter ι}
    {Ω : ι → Type*} [∀ k, MeasurableSpace (Ω k)] {P : (k : ι) → Measure (Ω k)}
    [∀ k, IsProbabilityMeasure (P k)] {X : (k : ι) → Ω k → ℝ} {N : ι → ℕ}
    (hX : ∀ k, AEMeasurable (X k) (P k)) (hN : Tendsto N l atTop)
    (hlaw : ∀ᶠ k in l, (P k).map (X k) = empiricalExpQuantileMeasure (N k)) :
    TendstoInDistribution X l id P centeredStdExpMeasure where
  forall_aemeasurable := hX
  aemeasurable_limit := aemeasurable_id
  tendsto := by
    have hlim : (⟨centeredStdExpMeasure.map id, inferInstance⟩ : ProbabilityMeasure ℝ) =
        centeredStdExpMeasure.toProbabilityMeasure :=
      ProbabilityMeasure.toMeasure_injective Measure.map_id
    rw [hlim]
    refine (tendsto_empiricalExpQuantileProbMeasureTotal.comp hN).congr' ?_
    filter_upwards [hN.eventually (eventually_ge_atTop 1), hlaw] with k hk1 hklaw
    exact ProbabilityMeasure.toMeasure_injective
      ((coe_empiricalExpQuantileProbMeasureTotal hk1).trans hklaw.symm)

end Papers.arxiv_2610_09168
