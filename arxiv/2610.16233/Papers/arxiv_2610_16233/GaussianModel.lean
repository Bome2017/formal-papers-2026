module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gengze Xu, Anxin Guo, Yifei Hu, Xiangyu Wu,
   Yong Liu, Ziqiao Wang, "Learning Rules, Memorizing Facts: An Information-Theoretic View of
   Hallucination", arXiv:2610.16233 (v1), https://arxiv.org/abs/2610.16233v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.CDF
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import TauCeti.Probability.Distributions.Gaussian.Quantile

/-!
# Additive Gaussian Rules-and-Facts Data-Mixing Model and Empirical Definitions

This module formalizes the additive Gaussian rules-and-facts data-mixing model, its unit-variance
Gaussian likelihood score, Cartesian composite fact pool, empirical negative log-likelihood
objective and unique global minimizer, empirical atomic and composite fact recalls, factuality
tolerance neighborhood, conditional false-positive hallucination rate, and asymptotic population
recall and false-positive formulas under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_16233.stdNormalPdf`, `Papers.arxiv_2610_16233.stdNormalCdf`,
  `Papers.arxiv_2610_16233.unitGaussianScore`,
  `Papers.arxiv_2610_16233.unitGaussianScore_ge_iff_abs_sub_le`: standard Gaussian density,
  cumulative distribution function, unit-variance Gaussian likelihood score, and symmetric
  threshold equivalence.
* `Papers.arxiv_2610_16233.compositePool`, `Papers.arxiv_2610_16233.compositeProportion`,
  `Papers.arxiv_2610_16233.gaussianLoss`, `Papers.arxiv_2610_16233.empiricalGaussianObj`,
  `Papers.arxiv_2610_16233.empiricalGaussianMin`,
  `Papers.arxiv_2610_16233.empiricalGaussianObj_eq_min_add_sq`,
  `Papers.arxiv_2610_16233.isMinOn_empiricalGaussianObj`,
  `Papers.arxiv_2610_16233.isMinOn_empiricalGaussianObj_iff`: Cartesian composite fact pool,
  composite training proportion, quadratic negative log-likelihood loss, empirical training
  objective, and unique global minimization at `empiricalGaussianMin`.
* `Papers.arxiv_2610_16233.atomicEmpiricalRecall`,
  `Papers.arxiv_2610_16233.compositeEmpiricalRecall`,
  `Papers.arxiv_2610_16233.toleranceNeighborhood`,
  `Papers.arxiv_2610_16233.gaussianReal_compl_toleranceNeighborhood_ne_zero`,
  `Papers.arxiv_2610_16233.gaussianFalsePositiveRate`,
  `Papers.arxiv_2610_16233.limitingAtomicRecall`,
  `Papers.arxiv_2610_16233.limitingCompositeRecall`,
  `Papers.arxiv_2610_16233.limitingGaussianFPR`: empirical atomic and composite recalls,
  factuality tolerance neighborhood, unconditional positivity of the nonfact complement mass,
  conditional false-positive hallucination rate, and asymptotic recall and false-positive formulas.

## Source correspondence

Source files: `rules-and-facts.tex` and `Appendix.tex`.

* Section 4.2 (`rules-and-facts.tex:108-170`):
  `stdNormalPdf`, `stdNormalCdf`, `unitGaussianScore`, `unitGaussianScore_ge_iff_abs_sub_le`,
  `compositePool`, `compositeProportion`, `gaussianLoss`, `empiricalGaussianObj`,
  `empiricalGaussianMin`, `isMinOn_empiricalGaussianObj_iff`, `atomicEmpiricalRecall`,
  `compositeEmpiricalRecall`, `toleranceNeighborhood`,
  `gaussianReal_compl_toleranceNeighborhood_ne_zero`, `gaussianFalsePositiveRate`.
* Theorem 4.2 (`rules-and-facts.tex:173-203`): `limitingAtomicRecall`,
  `limitingCompositeRecall`,
  `limitingGaussianFPR`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2610_16233

/-! ### 1. Standard Gaussian Primitives, Empirical NLL Objective, Recalls, and Hallucination Rate -/

/-- Standard normal probability density function $\phi(z) = (2\pi)^{-1/2} \exp(-z^2 / 2)$. -/
@[nolint defsWithUnderscore, expose]
def stdNormalPdf (z : ℝ) : ℝ :=
  ProbabilityTheory.gaussianPDFReal 0 1 z

/-- Definitional unfolding of `stdNormalPdf`. -/
theorem stdNormalPdf_def (z : ℝ) :
    stdNormalPdf z = ProbabilityTheory.gaussianPDFReal 0 1 z := rfl

/-- Closed-form expression for `stdNormalPdf`. -/
theorem stdNormalPdf_eq (z : ℝ) :
    stdNormalPdf z = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(z ^ 2 / 2)) :=
  TauCeti.Probability.gaussianPDFReal_zero_one z

/-- Evenness of the standard normal density: $\phi(-z) = \phi(z)$. -/
@[simp, grind =]
theorem stdNormalPdf_neg (z : ℝ) : stdNormalPdf (-z) = stdNormalPdf z :=
  TauCeti.Probability.gaussianPDFReal_zero_neg 1 z

/-- Strict positivity of `stdNormalPdf` at every real argument. -/
theorem stdNormalPdf_pos (z : ℝ) : 0 < stdNormalPdf z :=
  ProbabilityTheory.gaussianPDFReal_pos 0 1 z one_ne_zero

/-- Global upper bound $\phi(z) \le (2\pi)^{-1/2}$ on the standard normal density. -/
theorem stdNormalPdf_le_inv_sqrt_two_pi (z : ℝ) :
    stdNormalPdf z ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
  rw [stdNormalPdf_eq]
  have hexp : Real.exp (-(z ^ 2 / 2)) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith [sq_nonneg z])
  exact (mul_le_mul_of_nonneg_left hexp (by positivity)).trans_eq (mul_one _)

/-- Standard normal cumulative distribution function $\Phi(z) = \mathcal{N}(0, 1)((-\infty, z])$. -/
@[nolint defsWithUnderscore, expose]
def stdNormalCdf (z : ℝ) : ℝ :=
  ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) z

/-- Definitional unfolding of `stdNormalCdf`. -/
theorem stdNormalCdf_def (z : ℝ) :
    stdNormalCdf z = ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) z := rfl

/-- At the origin, $\Phi(0) = 1 / 2$. -/
@[simp, grind =]
theorem stdNormalCdf_zero : stdNormalCdf 0 = 1 / 2 :=
  TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero

/-- Reflection symmetry $\Phi(-z) = 1 - \Phi(z)$ of the standard normal distribution function. -/
theorem stdNormalCdf_neg (z : ℝ) : stdNormalCdf (-z) = 1 - stdNormalCdf z :=
  TauCeti.Probability.cdf_gaussianReal_zero_one_neg z

/-- Strict positivity $0 < \Phi(z)$ on $\mathbb{R}$. -/
theorem stdNormalCdf_pos (z : ℝ) : 0 < stdNormalCdf z :=
  TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero z

/-- Strict upper bound $\Phi(z) < 1$ on $\mathbb{R}$. -/
theorem stdNormalCdf_lt_one (z : ℝ) : stdNormalCdf z < 1 :=
  TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero z

/-- Nonnegativity $0 \le \Phi(z)$. -/
theorem stdNormalCdf_nonneg (z : ℝ) : 0 ≤ stdNormalCdf z :=
  (stdNormalCdf_pos z).le

/-- Upper bound $\Phi(z) \le 1$. -/
theorem stdNormalCdf_le_one (z : ℝ) : stdNormalCdf z ≤ 1 :=
  (stdNormalCdf_lt_one z).le

/-- Strict monotonicity of `stdNormalCdf` on $\mathbb{R}$. -/
theorem strictMono_stdNormalCdf : StrictMono stdNormalCdf :=
  TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero

/-- Derivative of `stdNormalCdf`: $\Phi'(z) = \phi(z)$. -/
theorem hasDerivAt_stdNormalCdf (z : ℝ) : HasDerivAt stdNormalCdf (stdNormalPdf z) z :=
  TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero z

/-- Continuity of `stdNormalCdf` on $\mathbb{R}$. -/
theorem continuous_stdNormalCdf : Continuous stdNormalCdf :=
  continuous_iff_continuousAt.mpr fun z ↦ (hasDerivAt_stdNormalCdf z).continuousAt

/-- Upper tail limit $\lim_{z \to +\infty} \Phi(z) = 1$. -/
theorem tendsto_stdNormalCdf_atTop : Tendsto stdNormalCdf atTop (𝓝 1) :=
  ProbabilityTheory.tendsto_cdf_atTop _

/-- Lower tail limit $\lim_{z \to -\infty} \Phi(z) = 0$. -/
theorem tendsto_stdNormalCdf_atBot : Tendsto stdNormalCdf atBot (𝓝 0) :=
  ProbabilityTheory.tendsto_cdf_atBot _

/-- Unit-variance Gaussian likelihood score $p_w(z) = \phi(z - w)$ centered at $w \in \mathbb{R}$.
-/
@[nolint defsWithUnderscore, expose]
def unitGaussianScore (w z : ℝ) : ℝ :=
  stdNormalPdf (z - w)

/-- Definitional unfolding of `unitGaussianScore`. -/
theorem unitGaussianScore_def (w z : ℝ) : unitGaussianScore w z = stdNormalPdf (z - w) := rfl

/-- Thresholding the unit-variance Gaussian likelihood score at $\tau(r) = \phi(r)$ ($r \ge 0$)
selects the closed symmetric interval $\{z \in \mathbb{R} : |z - w| \le r\}$. -/
theorem unitGaussianScore_ge_iff_abs_sub_le {w z r : ℝ} (hr : 0 ≤ r) :
    stdNormalPdf r ≤ unitGaussianScore w z ↔ |z - w| ≤ r := by
  rw [unitGaussianScore_def, stdNormalPdf_eq, stdNormalPdf_eq]
  have hc : 0 < (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
  rw [mul_le_mul_iff_right₀ hc, Real.exp_le_exp]
  constructor
  · intro h
    have hsq : (z - w) ^ 2 ≤ r ^ 2 := by linarith
    simpa [abs_of_nonneg hr] using sq_le_sq.mp hsq
  · intro h
    have hsq : (z - w) ^ 2 ≤ r ^ 2 := sq_le_sq.mpr (by simpa [abs_of_nonneg hr] using h)
    linarith

/-- Full Cartesian composite fact pool $\widetilde{Z}_{ij} = B_i + X_j$ generated by atomic facts
$b : \mathrm{Fin}\,n_1 \to \mathbb{R}$ and additive rule instances
$x : \mathrm{Fin}\,n_2 \to \mathbb{R}$. -/
@[nolint defsWithUnderscore, expose]
def compositePool {n₁ n₂ : ℕ} (b : Fin n₁ → ℝ) (x : Fin n₂ → ℝ) : Fin n₁ × Fin n₂ → ℝ :=
  fun p ↦ b p.1 + x p.2

/-- Definitional unfolding of `compositePool`. -/
theorem compositePool_def {n₁ n₂ : ℕ} (b : Fin n₁ → ℝ) (x : Fin n₂ → ℝ) :
    compositePool b x = fun p ↦ b p.1 + x p.2 := rfl

/-- Pointwise evaluation of `compositePool`. -/
@[simp, grind =]
theorem compositePool_apply {n₁ n₂ : ℕ} (b : Fin n₁ → ℝ) (x : Fin n₂ → ℝ)
    (p : Fin n₁ × Fin n₂) :
    compositePool b x p = b p.1 + x p.2 := rfl

/-- Proportion $a_N = n / (n_1 + n)$ of composite facts in a training sample containing $n_1$
atomic facts and $n$ selected composite facts. -/
@[nolint defsWithUnderscore, expose]
def compositeProportion (n₁ n : ℕ) : ℝ :=
  (n : ℝ) / ((n₁ + n : ℕ) : ℝ)

/-- Definitional unfolding of `compositeProportion`. -/
theorem compositeProportion_def (n₁ n : ℕ) :
    compositeProportion n₁ n = (n : ℝ) / ((n₁ + n : ℕ) : ℝ) := rfl

/-- `compositeProportion` is nonnegative. -/
theorem compositeProportion_nonneg (n₁ n : ℕ) : 0 ≤ compositeProportion n₁ n := by
  rw [compositeProportion_def]
  positivity

/-- `compositeProportion` never exceeds $1$. -/
theorem compositeProportion_le_one (n₁ n : ℕ) : compositeProportion n₁ n ≤ 1 := by
  rw [compositeProportion_def]
  rcases eq_or_ne (n₁ + n) 0 with h0 | hne
  · have hn : n = 0 := by omega
    simp [hn]
  · have hpos : (0 : ℝ) < ((n₁ + n : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    exact (div_le_one hpos).mpr (by exact_mod_cast Nat.le_add_left n n₁)

/-- Any limit of `compositeProportion` sequences lies in `[0, 1]`. -/
theorem mem_Icc_of_tendsto_compositeProportion {n₁ n : ℕ → ℕ} {a : ℝ}
    (ha : Tendsto (fun k ↦ compositeProportion (n₁ k) (n k)) atTop (𝓝 a)) :
    a ∈ Set.Icc 0 1 :=
  ⟨ge_of_tendsto' ha fun k ↦ compositeProportion_nonneg (n₁ k) (n k),
   le_of_tendsto' ha fun k ↦ compositeProportion_le_one (n₁ k) (n k)⟩

/-- Per-example unit-variance Gaussian negative log-likelihood loss (up to an additive constant)
$\ell(w, z) = (z - w)^2 / 2$. -/
@[nolint defsWithUnderscore, expose]
def gaussianLoss (w z : ℝ) : ℝ :=
  (z - w) ^ 2 / 2

/-- Definitional unfolding of `gaussianLoss`. -/
theorem gaussianLoss_def (w z : ℝ) : gaussianLoss w z = (z - w) ^ 2 / 2 := rfl

/-- Empirical negative log-likelihood objective $\widehat{L}_S(w)$ over all $n_1$ atomic facts and
the selected subset $k \subseteq \mathrm{Fin}\,n_1 \times \mathrm{Fin}\,n_2$ of composite facts. -/
@[nolint defsWithUnderscore, expose]
def empiricalGaussianObj {n₁ n₂ : ℕ} (b : Fin n₁ → ℝ) (x : Fin n₂ → ℝ)
    (k : Finset (Fin n₁ × Fin n₂)) (w : ℝ) : ℝ :=
  ((∑ i : Fin n₁, gaussianLoss w (b i)) + ∑ p ∈ k, gaussianLoss w (compositePool b x p)) /
    ((n₁ + k.card : ℕ) : ℝ)

/-- Definitional unfolding of `empiricalGaussianObj`. -/
theorem empiricalGaussianObj_def {n₁ n₂ : ℕ} (b : Fin n₁ → ℝ) (x : Fin n₂ → ℝ)
    (k : Finset (Fin n₁ × Fin n₂)) (w : ℝ) :
    empiricalGaussianObj b x k w =
      ((∑ i : Fin n₁, gaussianLoss w (b i)) + ∑ p ∈ k, gaussianLoss w (compositePool b x p)) /
        ((n₁ + k.card : ℕ) : ℝ) := rfl

/-- Exact empirical minimizer $\widehat{W}_N$ of `empiricalGaussianObj`, given by the pooled sample
mean of all atomic facts and the selected composite facts. -/
@[nolint defsWithUnderscore, expose]
def empiricalGaussianMin {n₁ n₂ : ℕ} (b : Fin n₁ → ℝ) (x : Fin n₂ → ℝ)
    (k : Finset (Fin n₁ × Fin n₂)) : ℝ :=
  ((∑ i : Fin n₁, b i) + ∑ p ∈ k, compositePool b x p) / ((n₁ + k.card : ℕ) : ℝ)

/-- Definitional unfolding of `empiricalGaussianMin`. -/
theorem empiricalGaussianMin_def {n₁ n₂ : ℕ} (b : Fin n₁ → ℝ) (x : Fin n₂ → ℝ)
    (k : Finset (Fin n₁ × Fin n₂)) :
    empiricalGaussianMin b x k =
      ((∑ i : Fin n₁, b i) + ∑ p ∈ k, compositePool b x p) / ((n₁ + k.card : ℕ) : ℝ) := rfl

/-- Exact quadratic completion of `empiricalGaussianObj` around `empiricalGaussianMin` whenever
$1 \le n_1$. -/
theorem empiricalGaussianObj_eq_min_add_sq {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁)
    (b : Fin n₁ → ℝ) (x : Fin n₂ → ℝ) (k : Finset (Fin n₁ × Fin n₂)) (w : ℝ) :
    empiricalGaussianObj b x k w =
      empiricalGaussianObj b x k (empiricalGaussianMin b x k) +
        (w - empiricalGaussianMin b x k) ^ 2 / 2 := by
  set M : ℝ := ((n₁ + k.card : ℕ) : ℝ)
  set w₀ : ℝ := empiricalGaussianMin b x k
  have hM_ne : M ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum : (∑ i : Fin n₁, b i) + (∑ p ∈ k, compositePool b x p) = M * w₀ := by
    dsimp [w₀, empiricalGaussianMin, M]
    field_simp [hM_ne]
  have hterm (z : ℝ) :
      gaussianLoss w z = gaussianLoss w₀ z + (w - w₀) ^ 2 / 2 - (z - w₀) * (w - w₀) := by
    simp only [gaussianLoss_def]; ring
  have h1 : ∑ i : Fin n₁, gaussianLoss w (b i) =
      (∑ i : Fin n₁, gaussianLoss w₀ (b i)) + (n₁ : ℝ) * ((w - w₀) ^ 2 / 2) -
        ((∑ i : Fin n₁, b i) - (n₁ : ℝ) * w₀) * (w - w₀) := by
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h2 : ∑ p ∈ k, gaussianLoss w (compositePool b x p) =
      (∑ p ∈ k, gaussianLoss w₀ (compositePool b x p)) + (k.card : ℝ) * ((w - w₀) ^ 2 / 2) -
        ((∑ p ∈ k, compositePool b x p) - (k.card : ℝ) * w₀) * (w - w₀) := by
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have hM_cast : (n₁ : ℝ) + (k.card : ℝ) = M := by simp [M]
  rw [empiricalGaussianObj_def, empiricalGaussianObj_def]
  change ((∑ i : Fin n₁, gaussianLoss w (b i)) +
      ∑ p ∈ k, gaussianLoss w (compositePool b x p)) / M =
    ((∑ i : Fin n₁, gaussianLoss w₀ (b i)) +
      ∑ p ∈ k, gaussianLoss w₀ (compositePool b x p)) / M + (w - w₀) ^ 2 / 2
  rw [h1, h2]
  field_simp [hM_ne]
  linear_combination (-(w - w₀) * 2) * hsum + ((w - w₀) ^ 2 + 2 * w₀ * (w - w₀)) * hM_cast

/-- `empiricalGaussianMin b x k` is a global minimizer of `empiricalGaussianObj b x k` on
$\mathbb{R}$ whenever $1 \le n_1$. -/
theorem isMinOn_empiricalGaussianObj {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁)
    (b : Fin n₁ → ℝ) (x : Fin n₂ → ℝ) (k : Finset (Fin n₁ × Fin n₂)) :
    IsMinOn (empiricalGaussianObj b x k) Set.univ (empiricalGaussianMin b x k) := by
  intro w _
  change empiricalGaussianObj b x k (empiricalGaussianMin b x k) ≤ empiricalGaussianObj b x k w
  rw [empiricalGaussianObj_eq_min_add_sq hn₁ b x k w]
  linarith [sq_nonneg (w - empiricalGaussianMin b x k)]

/-- Strict global optimality of `empiricalGaussianMin b x k` whenever $1 \le n_1$. -/
theorem empiricalGaussianObj_gt_of_ne {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁)
    (b : Fin n₁ → ℝ) (x : Fin n₂ → ℝ) (k : Finset (Fin n₁ × Fin n₂))
    {w : ℝ} (hw : w ≠ empiricalGaussianMin b x k) :
    empiricalGaussianObj b x k (empiricalGaussianMin b x k) < empiricalGaussianObj b x k w := by
  rw [empiricalGaussianObj_eq_min_add_sq hn₁ b x k w]
  have hpos : 0 < (w - empiricalGaussianMin b x k) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hw)
  linarith

/-- Unique global minimization characterization: for $1 \le n_1$, a parameter $w \in \mathbb{R}$
minimizes `empiricalGaussianObj b x k` on $\mathbb{R}$ if and only if
$w = \mathrm{empiricalGaussianMin}\,b\,x\,k$. -/
theorem isMinOn_empiricalGaussianObj_iff {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁)
    (b : Fin n₁ → ℝ) (x : Fin n₂ → ℝ) (k : Finset (Fin n₁ × Fin n₂)) (w : ℝ) :
    IsMinOn (empiricalGaussianObj b x k) Set.univ w ↔ w = empiricalGaussianMin b x k := by
  refine ⟨fun hmin ↦ ?_, fun hEq ↦ hEq ▸ isMinOn_empiricalGaussianObj hn₁ b x k⟩
  by_contra hne
  have hle : empiricalGaussianObj b x k w ≤
      empiricalGaussianObj b x k (empiricalGaussianMin b x k) := hmin (Set.mem_univ _)
  exact (empiricalGaussianObj_gt_of_ne hn₁ b x k hne).not_ge hle

/-- Empirical atomic fact recall
$\alpha_N^{\mathrm{ato}}(r) = n_1^{-1} \sum_{i=1}^{n_1} \mathbf{1}\{|b_i - w| \le r\}$. -/
@[nolint defsWithUnderscore, expose]
def atomicEmpiricalRecall {n₁ : ℕ} (b : Fin n₁ → ℝ) (w r : ℝ) : ℝ :=
  (n₁ : ℝ)⁻¹ * ∑ i : Fin n₁, if |b i - w| ≤ r then 1 else 0

/-- Definitional unfolding of `atomicEmpiricalRecall`. -/
theorem atomicEmpiricalRecall_def {n₁ : ℕ} (b : Fin n₁ → ℝ) (w r : ℝ) :
    atomicEmpiricalRecall b w r =
      (n₁ : ℝ)⁻¹ * ∑ i : Fin n₁, if |b i - w| ≤ r then 1 else 0 := rfl

/-- Empirical composite fact recall
$\alpha_N^{\mathrm{comp}}(r) = (n_1 n_2)^{-1} \sum_{i,j}
\mathbf{1}\{|\widetilde{Z}_{ij} - w| \le r\}$ evaluated over the full Cartesian composite pool. -/
@[nolint defsWithUnderscore, expose]
def compositeEmpiricalRecall {n₁ n₂ : ℕ} (b : Fin n₁ → ℝ) (x : Fin n₂ → ℝ)
    (w r : ℝ) : ℝ :=
  ((n₁ * n₂ : ℕ) : ℝ)⁻¹ *
    ∑ p : Fin n₁ × Fin n₂, if |compositePool b x p - w| ≤ r then 1 else 0

/-- Definitional unfolding of `compositeEmpiricalRecall`. -/
theorem compositeEmpiricalRecall_def {n₁ n₂ : ℕ} (b : Fin n₁ → ℝ) (x : Fin n₂ → ℝ) (w r : ℝ) :
    compositeEmpiricalRecall b x w r =
      ((n₁ * n₂ : ℕ) : ℝ)⁻¹ *
        ∑ p : Fin n₁ × Fin n₂, if |compositePool b x p - w| ≤ r then 1 else 0 := rfl

/-- Factuality tolerance neighborhood
$\mathcal{T}_N = \bigcup_i [b_i - \delta, b_i + \delta] \cup
\bigcup_{i,j} [\widetilde{Z}_{ij} - \delta, \widetilde{Z}_{ij} + \delta]$. -/
@[nolint defsWithUnderscore, expose]
def toleranceNeighborhood {n₁ n₂ : ℕ} (b : Fin n₁ → ℝ) (x : Fin n₂ → ℝ)
    (δ : ℝ) : Set ℝ :=
  (⋃ i : Fin n₁, Set.Icc (b i - δ) (b i + δ)) ∪
    (⋃ p : Fin n₁ × Fin n₂, Set.Icc (compositePool b x p - δ) (compositePool b x p + δ))

/-- Definitional unfolding of `toleranceNeighborhood`. -/
theorem toleranceNeighborhood_def {n₁ n₂ : ℕ} (b : Fin n₁ → ℝ) (x : Fin n₂ → ℝ) (δ : ℝ) :
    toleranceNeighborhood b x δ =
      (⋃ i : Fin n₁, Set.Icc (b i - δ) (b i + δ)) ∪
        (⋃ p : Fin n₁ × Fin n₂,
          Set.Icc (compositePool b x p - δ) (compositePool b x p + δ)) := rfl

/-- Borel measurability of `toleranceNeighborhood`. -/
theorem measurableSet_toleranceNeighborhood {n₁ n₂ : ℕ} (b : Fin n₁ → ℝ) (x : Fin n₂ → ℝ)
    (δ : ℝ) :
    MeasurableSet (toleranceNeighborhood b x δ) :=
  (MeasurableSet.iUnion fun _ ↦ measurableSet_Icc).union
    (MeasurableSet.iUnion fun _ ↦ measurableSet_Icc)

/-- Unconditional nondegeneracy of conditioning outside `toleranceNeighborhood`: because
`toleranceNeighborhood b x δ` is bounded above while `gaussianReal w 1` assigns positive mass to
every unbounded upper ray, the nonfact event `(toleranceNeighborhood b x δ)ᶜ` always has strictly
positive Gaussian measure. -/
theorem gaussianReal_compl_toleranceNeighborhood_ne_zero {n₁ n₂ : ℕ}
    (b : Fin n₁ → ℝ) (x : Fin n₂ → ℝ) (δ w : ℝ) :
    ProbabilityTheory.gaussianReal w 1 (toleranceNeighborhood b x δ)ᶜ ≠ 0 := by
  let R : ℝ := (∑ i : Fin n₁, |b i|) + (∑ p : Fin n₁ × Fin n₂, |compositePool b x p|) + |δ|
  have hsub : Set.Ioi R ⊆ (toleranceNeighborhood b x δ)ᶜ := by
    intro z hz z_in
    rw [Set.mem_Ioi] at hz
    have hb_nonneg : 0 ≤ ∑ i : Fin n₁, |b i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hc_nonneg : 0 ≤ ∑ p : Fin n₁ × Fin n₂, |compositePool b x p| :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    rcases z_in with h_ato | h_comp
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h_ato
      have hbi : |b i| ≤ ∑ j : Fin n₁, |b j| :=
        Finset.single_le_sum (f := fun j : Fin n₁ ↦ |b j|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
      linarith [hi.2, le_abs_self (b i), le_abs_self δ]
    · obtain ⟨p, hp⟩ := Set.mem_iUnion.mp h_comp
      have hcp : |compositePool b x p| ≤ ∑ q : Fin n₁ × Fin n₂, |compositePool b x q| :=
        Finset.single_le_sum (f := fun q : Fin n₁ × Fin n₂ ↦ |compositePool b x q|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ p)
      linarith [hp.2, le_abs_self (compositePool b x p), le_abs_self δ]
  have hpos : 0 < (ProbabilityTheory.gaussianReal w 1).real (Set.Ioi R) := by
    rw [TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf w one_ne_zero R]
    exact TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _
  have hpos_enn : 0 < ProbabilityTheory.gaussianReal w 1 (Set.Ioi R) :=
    (ENNReal.toReal_pos_iff.mp hpos).1
  exact (hpos_enn.trans_le (measure_mono hsub)).ne'

/-- Conditional probability measure `(gaussianReal w 1)[|(toleranceNeighborhood b x δ)ᶜ]` is always
a genuine probability measure. -/
theorem isProbabilityMeasure_cond_compl_toleranceNeighborhood {n₁ n₂ : ℕ}
    (b : Fin n₁ → ℝ) (x : Fin n₂ → ℝ) (δ w : ℝ) :
    IsProbabilityMeasure
      ((ProbabilityTheory.gaussianReal w 1)[|(toleranceNeighborhood b x δ)ᶜ]) :=
  ProbabilityTheory.cond_isProbabilityMeasure
    (gaussianReal_compl_toleranceNeighborhood_ne_zero b x δ w)

/-- Conditional false-positive (hallucination) rate
$\beta_N(r) = \mathbb{P}_{Z \sim \mathcal{N}(w, 1)}(|Z - w| \le r \mid Z \notin \mathcal{T}_N)$. -/
@[nolint defsWithUnderscore, expose]
def gaussianFalsePositiveRate {n₁ n₂ : ℕ} (b : Fin n₁ → ℝ) (x : Fin n₂ → ℝ)
    (δ w r : ℝ) : ℝ :=
  ((ProbabilityTheory.gaussianReal w 1)[|(toleranceNeighborhood b x δ)ᶜ]).real
    {z : ℝ | |z - w| ≤ r}

/-- Definitional unfolding of `gaussianFalsePositiveRate`. -/
theorem gaussianFalsePositiveRate_def {n₁ n₂ : ℕ} (b : Fin n₁ → ℝ) (x : Fin n₂ → ℝ)
    (δ w r : ℝ) :
    gaussianFalsePositiveRate b x δ w r =
      ((ProbabilityTheory.gaussianReal w 1)[|(toleranceNeighborhood b x δ)ᶜ]).real
        {z : ℝ | |z - w| ≤ r} := rfl

/-- Asymptotic atomic recall formula
$\alpha^{\mathrm{ato}}(r; a) = \Phi((r - a\theta)/\sigma_B) + \Phi((r + a\theta)/\sigma_B) - 1$. -/
@[nolint defsWithUnderscore, expose]
def limitingAtomicRecall (θ σ_B a r : ℝ) : ℝ :=
  stdNormalCdf ((r - a * θ) / σ_B) + stdNormalCdf ((r + a * θ) / σ_B) - 1

/-- Definitional unfolding of `limitingAtomicRecall`. -/
theorem limitingAtomicRecall_def (θ σ_B a r : ℝ) :
    limitingAtomicRecall θ σ_B a r =
      stdNormalCdf ((r - a * θ) / σ_B) + stdNormalCdf ((r + a * θ) / σ_B) - 1 := rfl

/-- Asymptotic composite recall formula
$\alpha^{\mathrm{comp}}(r; a) = \Phi((r - (1 - a)\theta)/\sigma_{\mathrm{c}}) +
\Phi((r + (1 - a)\theta)/\sigma_{\mathrm{c}}) - 1$. -/
@[nolint defsWithUnderscore, expose]
def limitingCompositeRecall (θ σ_c a r : ℝ) : ℝ :=
  stdNormalCdf ((r - (1 - a) * θ) / σ_c) + stdNormalCdf ((r + (1 - a) * θ) / σ_c) - 1

/-- Definitional unfolding of `limitingCompositeRecall`. -/
theorem limitingCompositeRecall_def (θ σ_c a r : ℝ) :
    limitingCompositeRecall θ σ_c a r =
      stdNormalCdf ((r - (1 - a) * θ) / σ_c) + stdNormalCdf ((r + (1 - a) * θ) / σ_c) - 1 := rfl

/-- Duality between `limitingCompositeRecall` and `limitingAtomicRecall` under $a \mapsto 1 - a$. -/
theorem limitingCompositeRecall_eq_limitingAtomicRecall (θ σ_c a r : ℝ) :
    limitingCompositeRecall θ σ_c a r = limitingAtomicRecall θ σ_c (1 - a) r := rfl

/-- Asymptotic false-positive rate $\beta(r) = 2\Phi(r) - 1$. -/
@[nolint defsWithUnderscore, expose]
def limitingGaussianFPR (r : ℝ) : ℝ :=
  2 * stdNormalCdf r - 1

/-- Definitional unfolding of `limitingGaussianFPR`. -/
theorem limitingGaussianFPR_def (r : ℝ) :
    limitingGaussianFPR r = 2 * stdNormalCdf r - 1 := rfl


end Papers.arxiv_2610_16233
