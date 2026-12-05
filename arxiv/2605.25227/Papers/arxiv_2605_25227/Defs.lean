module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Labouriau, "From Coefficients to
   Distributions: De~Moivre and the Operational View of Probability", arXiv:2605.25227 (v1),
   https://arxiv.org/abs/2605.25227v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Distribution.TemperedDistribution
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Cauchy
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Binomial.Basic

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Operational Probability Probes and Distributional Pairings for De Moivre's Theorem

This module formalizes the definitions, algebraic identities, probe pairings, moment identities,
and distributional structures from R. Labouriau, *"From Coefficients to Distributions: De Moivre
and the Operational View of Probability"* (`arXiv:2605.25227v1`).

## Main definitions and results

- **Section "The pamphlet" & Appendix B ("Guide to the *Approximatio*")**:
  - `symmetric_binomial_total_sum`, `symmetric_middle_choose_max`: total sum `∑ k, n.choose k = 2^n`
    and maximality of the middle binomial coefficient `(2 * m).choose k ≤ (2 * m).choose m`.
  - `deMoivre_gaussian_exponent_substitution`: substitution `x = 2 * l / √n` transforming the
    symmetric De Moivre exponent `exp (-2 * l^2 / n) = exp (-x^2 / 2)`.
  - `stirling_normalizing_factor_symmetric`: with Stirling's constant `B = √(2 * π)` and unit-circle
    circumference `c = 2 * π`, `2 / (B * √n) = 2 / √(n * c) = 1 / √(π * n / 2)`
    `= 1 / √(2 * π * (n / 4))`.
  - `deMoivre_normalizing_factor_literal_ne`,
    `deMoivre_symmetric_density_mean_zero_counterexample`,
    `deMoivre_symmetric_density_eq_gaussianPDFReal`: counterexamples to two errata in
    `arXiv:2605.25227v1` (the literal expression `2 * B / √(n * c)` and the mean-`0` density
    attribution at `n / 2 + l`), together with the repaired identification of
    `(1 / √(π * n / 2)) * exp (-2 * l^2 / n)` with `gaussianPDFReal (n / 2) (n / 4) (n / 2 + l)`
    and `gaussianPDFReal 0 (n / 4) l`.
  - `deMoivre_general_variance_eq`, `deMoivre_general_normalizing_const_eq`,
    `deMoivre_general_exponent_eq`: Corollaries 8 and 9 for `(a + b)^n` with `p = a / (a + b)` and
    `q = b / (a + b)`, proving `a * b * n / (a + b)^2 = n * p * q`,
    `(a + b) / √(a * b * n * (2 * π)) = 1 / √(2 * π * n * p * q)`, and
    `-(a + b)^2 * l^2 / (2 * a * b * n) = -l^2 / (2 * n * p * q)`.
- **Section "Coefficients as probes"**:
  - `binomialWeight`, `standardizedArg`, `gridSpacing`: the binomial weight
    `w_k = n.choose k * p^k * (1 - p)^(n - k)`, standardized grid point
    `x_k = (k - n * p) / √(n * p * (1 - p))`, and grid spacing `Δx = 1 / √(n * p * (1 - p))`.
  - `binomial_expansion_probe`, `sum_binomialWeight_eq_one`, `pgf_probe_eq`,
    `charFun_probe_eq_integral`: polynomial expansion `(p + q)^n`, probability generating function
    `(p * z + q)^n`, and characteristic function pairing `(p * e^{i t} + q)^n = ∫ e^{i t x} dμ_n`.
  - `intervalIndicatorProbe`, `symmetricSigmaProbe`: De Moivre's interval indicator pairing
    `∑ k, w_k * 1_{[a, b]}(x_k)` and symmetric `s`-`σ` pairing `⟨T_n, 1_{[-s, s]}⟩`.
- **Section "De Moivre's theorem in distributional language" (Carriers)**:
  - `standardizedBinomialPairing`, `standardizedBinomialCLM`, `standardizedBinomialDist`,
    `standardizedBinomialMeasure`, `standardizedBinomialTemperedDist`: the standardized binomial
    distribution `T_n` acting on functions, on real Schwartz space `𝓢(ℝ, ℝ)` (`→L[ℝ]` and
    `→Lₚₜ[ℝ]`), and as a complex tempered distribution in `𝓢'(ℝ, ℂ)`.
  - `standardGaussianPairing`, `standardGaussianCLM`, `standardGaussianDist`,
    `standardGaussianTemperedDist`: the standard Gaussian distribution `T_𝓝` acting by
    `(2 * π)^(-1/2) * ∫ φ(x) * exp (-x^2 / 2) dx = ∫ φ d(gaussianReal 0 1)`.
- **Sections "Enlarging the probe family", "Two ways of knowing a probability law", and
  "A puzzle and its geometric resolution"**:
  - `binomialMomentProbe`, `binomialMomentProbe_zero`, `binomialMomentProbe_one`,
    `binomialMomentProbe_two`, `sum_binomialWeight_centered_sq`,
    `sum_binomialWeight_standardizedArg_sq`: raw moments `m_r = ∑ k^r w_k`, centered variance `npq`,
    and unit standardized second moment `∑ w_k x_k^2 = 1`.
  - `monomialSchwartzCLM`, `weakMomentPairing`, `expModulationSchwartzCLM`,
    `regularizedCharFun`: closure of Schwartz space under polynomial multiplication `x^r φ(x)` and
    exponential modulation `e^{i t x} φ(x)`, defining weak moments and the regularized
    characteristic function for arbitrary tempered distributions.
  - `not_integrable_abs_cauchyMeasure`, `hasTemperateGrowth_cauchyPDFReal`, `cauchyCLM`,
    `cauchyTemperedDist`: divergence of the classical first absolute moment
    `∫ |x| ∂(cauchyMeasure 0 1)` of the standard Cauchy distribution contrasted with the existence
    of all weak moments `⟨T_Cauchy, x^r φ⟩`.
  - `toTemperedDistribution_eq_expectation`: consistency of the measure-theoretic expectation and
    distributional pairing `⟨μ.toTemperedDistribution, φ⟩ = ∫ φ dμ`.
  - `binomial_moment_determinate_on_Iic`, `binomial_moment_determinate`,
    `gaussian_integrableExpSet_univ`: finite-support and full probability-measure moment
    determinacy of `Bin(ℝ, n, p)`, and global convergence of the Gaussian moment generating
    function.
-/

public section

namespace Papers.arxiv_2605_25227

open Filter MeasureTheory ProbabilityTheory Real SchwartzMap Set
open scoped Complex ENNReal Matrix NNReal ProbabilityTheory SchwartzMap PointwiseConvergenceCLM
  Topology unitInterval

/-! ### Section 1 & Appendix B: De Moivre's *Approximatio* Identities -/

/-- Total sum of the symmetric binomial expansion `(1 + 1)^n = ∑_{k=0}^n n.choose k = 2^n`. -/
theorem symmetric_binomial_total_sum (n : ℕ) :
    ∑ k ∈ Finset.Iic n, n.choose k = 2 ^ n := by
  rw [← Nat.range_succ_eq_Iic, Nat.sum_range_choose]

/-- The middle binomial coefficient `(2 * m).choose m` maximizes `(2 * m).choose k` over all `k`. -/
theorem symmetric_middle_choose_max (m k : ℕ) :
    (2 * m).choose k ≤ (2 * m).choose m := by
  have h := Nat.choose_le_middle k (2 * m)
  rwa [Nat.mul_div_right m zero_lt_two] at h

/-- Substitution `x = 2 * l / √n` transforms De Moivre's symmetric exponent `-2 * l^2 / n`
into the standard Gaussian exponent `-x^2 / 2`. -/
theorem deMoivre_gaussian_exponent_substitution {n : ℝ} (hn : 0 < n) (l : ℝ) :
    let x := 2 * l / √n
    Real.exp (-(2 * l ^ 2 / n)) = Real.exp (-x ^ 2 / 2) := by
  intro x
  congr 1
  dsimp only [x]
  rw [div_pow, mul_pow, Real.sq_sqrt hn.le]
  ring

/-- Stirling's identification `B = √(2 * π)` with unit-circle circumference `c = 2 * π` yields
De Moivre's symmetric normalizing factor `2 / (B * √n) = 2 / √(n * c) = 1 / √(π * n / 2)`
`= 1 / √(2 * π * (n / 4))`. -/
theorem stirling_normalizing_factor_symmetric {n : ℝ} (hn : 0 < n) :
    let B := √(2 * Real.pi)
    let c := 2 * Real.pi
    2 / (B * √n) = 1 / √(Real.pi * n / 2) ∧
    2 / √(n * c) = 1 / √(Real.pi * n / 2) ∧
    1 / √(Real.pi * n / 2) = 1 / √(2 * Real.pi * (n / 4)) := by
  intro B c
  dsimp only [B, c]
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1 : √(n * (2 * Real.pi)) = √n * √(2 * Real.pi) := Real.sqrt_mul hn.le (2 * Real.pi)
  have h2 : √(Real.pi * n / 2) = √(2 * Real.pi) * √n / 2 := by
    calc √(Real.pi * n / 2)
        = √((2 * Real.pi) * n / 4) := by
          congr 1; ring
      _ = √((2 * Real.pi) * n) / √4 := Real.sqrt_div (by positivity) 4
      _ = √(2 * Real.pi) * √n / 2 := by
          rw [Real.sqrt_mul (by positivity) n,
            show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsq2pi : √(2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsqn : √n ≠ 0 := (Real.sqrt_pos.mpr hn).ne'
  refine ⟨?_, ?_, ?_⟩
  · rw [h2]
    field_simp [hsq2pi, hsqn]
  · rw [h1, h2]
    field_simp [hsq2pi, hsqn]
  · congr 2
    ring

/-- Counterexample to the literal formula `2 * B / √(n * c)` in the symmetric normalizing step
of `arXiv:2605.25227v1` (Section "The pamphlet" / Appendix B): with `B = √(2 * π)` and
`c = 2 * π`, `2 * B / √(n * c) = 2 / √n ≠ 1 / √(π * n / 2)` for every `n > 0`. -/
theorem deMoivre_normalizing_factor_literal_ne {n : ℝ} (hn : 0 < n) :
    let B := √(2 * Real.pi)
    let c := 2 * Real.pi
    2 * B / √(n * c) ≠ 1 / √(Real.pi * n / 2) := by
  intro B c heq
  dsimp only [B, c] at heq
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsq2pi : 0 < √(2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hsqn : 0 < √n := Real.sqrt_pos.mpr hn
  have h1 : √(n * (2 * Real.pi)) = √n * √(2 * Real.pi) := Real.sqrt_mul hn.le (2 * Real.pi)
  have h2 : √(Real.pi * n / 2) = √(2 * Real.pi) * √n / 2 := by
    calc √(Real.pi * n / 2)
        = √((2 * Real.pi) * n / 4) := by congr 1; ring
      _ = √((2 * Real.pi) * n) / √4 := Real.sqrt_div (by positivity) 4
      _ = √(2 * Real.pi) * √n / 2 := by
          rw [Real.sqrt_mul (by positivity) n,
            show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h1, h2] at heq
  have hsq_eq : √(2 * Real.pi) = 1 := by
    have hmul : 2 * √(2 * Real.pi) * (√(2 * Real.pi) * √n / 2) =
        1 * (√n * √(2 * Real.pi)) := by
      have hden1 : √n * √(2 * Real.pi) ≠ 0 := by positivity
      have hden2 : √(2 * Real.pi) * √n / 2 ≠ 0 := by positivity
      exact (div_eq_div_iff hden1 hden2).mp heq
    have hpos : 0 < √(2 * Real.pi) * √n := by positivity
    nlinarith
  have h2pi : 2 * Real.pi = 1 := by
    rw [← Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * Real.pi), hsq_eq]
    norm_num
  linarith [Real.two_le_pi]

/-- Counterexample to the mean-`0` attribution at `x = n / 2 + l` in `arXiv:2605.25227v1`
(Section "The pamphlet"): for `n = 4` and `l = 0`, evaluating the `N(0, n / 4)` density at
`n / 2 + l = 2` gives `exp (-2) / √(2 * π) ≠ 1 / √(2 * π)`. -/
theorem deMoivre_symmetric_density_mean_zero_counterexample :
    ProbabilityTheory.gaussianPDFReal 0 ⟨4 / 4, by norm_num⟩ (4 / 2 + 0) ≠
      (1 / √(Real.pi * 4 / 2)) * Real.exp (-(2 * 0 ^ 2 / 4)) := by
  intro heq
  let v : ℝ≥0 := ⟨4 / 4, by norm_num⟩
  change ProbabilityTheory.gaussianPDFReal 0 v (4 / 2 + 0) = _ at heq
  have hv : (v : ℝ) = 1 := show (4 / 4 : ℝ) = 1 by norm_num
  have hden : √(2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hlhs : ProbabilityTheory.gaussianPDFReal 0 v (4 / 2 + 0) =
      (√(2 * Real.pi))⁻¹ * Real.exp (-2) := by
    simp only [ProbabilityTheory.gaussianPDFReal_def, hv]
    congr 1
    · congr 1; congr 1; ring
    · congr 1; norm_num
  have hrhs : (1 / √(Real.pi * 4 / 2)) * Real.exp (-(2 * 0 ^ 2 / 4)) =
      (√(2 * Real.pi))⁻¹ * 1 := by
    have hnorm : Real.pi * 4 / 2 = 2 * Real.pi := by ring
    rw [hnorm, one_div]
    simp
  rw [hlhs, hrhs] at heq
  have hexp : Real.exp (-2) = 1 := mul_left_cancel₀ (inv_ne_zero hden) heq
  have hlt : Real.exp (-2 : ℝ) < Real.exp 0 := Real.exp_lt_exp.mpr (by norm_num)
  rw [Real.exp_zero] at hlt
  linarith

/-- Repaired Gaussian density identification for De Moivre's symmetric approximation: for `n > 0`
and variance `v = n / 4`, `(1 / √(π * n / 2)) * exp (-2 * l^2 / n)` is the density of
`N(n / 2, n / 4)` evaluated at `n / 2 + l`, equivalently the density of `N(0, n / 4)` evaluated
at the centered deviation `l`. -/
theorem deMoivre_symmetric_density_eq_gaussianPDFReal {n : ℝ} (hn : 0 < n) (l : ℝ) :
    let v : ℝ≥0 := ⟨n / 4, by positivity⟩
    (1 / √(Real.pi * n / 2)) * Real.exp (-(2 * l ^ 2 / n)) =
      ProbabilityTheory.gaussianPDFReal (n / 2) v (n / 2 + l) ∧
    (1 / √(Real.pi * n / 2)) * Real.exp (-(2 * l ^ 2 / n)) =
      ProbabilityTheory.gaussianPDFReal 0 v l := by
  intro v
  have hv : (v : ℝ) = n / 4 := rfl
  have hrad : 2 * Real.pi * (n / 4) = Real.pi * n / 2 := by ring
  have hexp : -(l ^ 2) / (2 * (n / 4)) = -(2 * l ^ 2 / n) := by
    field_simp [hn.ne']
    ring
  constructor
  · simp only [ProbabilityTheory.gaussianPDFReal_def, hv, hrad, add_sub_cancel_left, hexp, one_div]
  · simp only [ProbabilityTheory.gaussianPDFReal_def, hv, hrad, sub_zero, hexp, one_div]

/-- In De Moivre's general binomial `(a + b)^n` (Corollary 9), the variance `a * b * n / (a + b)^2`
equals `n * p * q` for `p = a / (a + b)` and `q = b / (a + b)`. -/
theorem deMoivre_general_variance_eq {a b : ℝ} (hab : a + b ≠ 0) (n : ℝ) :
    let p := a / (a + b)
    let q := b / (a + b)
    a * b * n / (a + b) ^ 2 = n * p * q := by
  intro p q
  dsimp only [p, q]
  field_simp [hab]

/-- In De Moivre's Corollary 8, the normalizing constant `(a + b) / √(a * b * n * c)` with
`c = 2 * π` equals `1 / √(2 * π * n * p * q)` for `p = a / (a + b)` and `q = b / (a + b)`. -/
theorem deMoivre_general_normalizing_const_eq {a b n : ℝ} (ha : 0 < a) (hb : 0 < b) (hn : 0 < n) :
    let p := a / (a + b)
    let q := b / (a + b)
    let c := 2 * Real.pi
    (a + b) / √(a * b * n * c) = 1 / √(2 * Real.pi * n * p * q) := by
  intro p q c
  dsimp only [p, q, c]
  have hab : 0 < a + b := add_pos ha hb
  have hrad : 2 * Real.pi * n * (a / (a + b)) * (b / (a + b)) =
      (a * b * n * (2 * Real.pi)) / (a + b) ^ 2 := by
    field_simp [hab.ne']
  rw [hrad, Real.sqrt_div (by positivity) ((a + b) ^ 2), Real.sqrt_sq hab.le]
  have hsq : √(a * b * n * (2 * Real.pi)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hab.ne', hsq]

/-- In De Moivre's Corollary 9, the general Gaussian log-ratio `-(a + b)^2 * l^2 / (2 * a * b * n)`
equals `-l^2 / (2 * n * p * q)` for `p = a / (a + b)` and `q = b / (a + b)`. -/
theorem deMoivre_general_exponent_eq {a b n : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a + b ≠ 0)
    (hn : n ≠ 0) (l : ℝ) :
    let p := a / (a + b)
    let q := b / (a + b)
    (-(a + b) ^ 2 * l ^ 2) / (2 * a * b * n) = -l ^ 2 / (2 * (n * p * q)) := by
  intro p q
  dsimp only [p, q]
  field_simp [ha, hb, hab, hn]

/-! ### Section 2: Coefficients as Probes and Standardized Grid Setup -/

/-- The binomial weight `w_k(n, p) = Bin(n, p).real {k} = n.choose k * p^k * (1 - p)^(n - k)`. -/
noncomputable def binomialWeight (n : ℕ) (p : unitInterval) (k : ℕ) : ℝ :=
  (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k)

@[simp]
theorem binomialWeight_apply (n : ℕ) (p : unitInterval) (k : ℕ) :
    binomialWeight n p k = (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k) := by
  rfl

theorem binomialWeight_def (n : ℕ) (p : unitInterval) :
    binomialWeight n p =
      fun k : ℕ ↦ (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k) := by
  rfl

/-- `binomialWeight n p k` coincides with the real singleton measure `Bin(n, p).real {k}`. -/
theorem binomialWeight_eq_binomial_real_singleton (n : ℕ) (p : unitInterval) (k : ℕ) :
    binomialWeight n p k = (Bin(n, p)).real {k} :=
  (ProbabilityTheory.binomial_real_singleton n k p).symm

/-- `binomialWeight n p k` is always non-negative. -/
theorem binomialWeight_nonneg (n : ℕ) (p : unitInterval) (k : ℕ) :
    0 ≤ binomialWeight n p k := by
  rw [binomialWeight_eq_binomial_real_singleton]
  exact measureReal_nonneg

/-- For `k > n`, `binomialWeight n p k = 0`. -/
theorem binomialWeight_eq_zero_of_lt {n k : ℕ} (p : unitInterval) (h : n < k) :
    binomialWeight n p k = 0 := by
  simp [binomialWeight_apply, Nat.choose_eq_zero_of_lt h]

/-- The standardized argument `x_k = (k - n * p) / √(n * p * (1 - p))` from Appendix A. -/
noncomputable def standardizedArg (n : ℕ) (p : unitInterval) (k : ℕ) : ℝ :=
  ((k : ℝ) - (n : ℝ) * (p : ℝ)) / Real.sqrt ((n : ℝ) * (p : ℝ) * (1 - (p : ℝ)))

@[simp]
theorem standardizedArg_apply (n : ℕ) (p : unitInterval) (k : ℕ) :
    standardizedArg n p k =
      ((k : ℝ) - (n : ℝ) * (p : ℝ)) / Real.sqrt ((n : ℝ) * (p : ℝ) * (1 - (p : ℝ))) := by
  rfl

theorem standardizedArg_def (n : ℕ) (p : unitInterval) :
    standardizedArg n p =
      fun k : ℕ ↦
        ((k : ℝ) - (n : ℝ) * (p : ℝ)) / Real.sqrt ((n : ℝ) * (p : ℝ) * (1 - (p : ℝ))) := by
  rfl

/-- The grid spacing `Δx = 1 / √(n * p * (1 - p))` between consecutive `standardizedArg` values. -/
noncomputable def gridSpacing (n : ℕ) (p : unitInterval) : ℝ :=
  1 / Real.sqrt ((n : ℝ) * (p : ℝ) * (1 - (p : ℝ)))

@[simp]
theorem gridSpacing_apply (n : ℕ) (p : unitInterval) :
    gridSpacing n p = 1 / Real.sqrt ((n : ℝ) * (p : ℝ) * (1 - (p : ℝ))) := by
  rfl

/-- Consecutive standardized grid points are separated by `gridSpacing n p`. -/
theorem standardizedArg_succ_sub (n : ℕ) (p : unitInterval) (k : ℕ) :
    standardizedArg n p (k + 1) - standardizedArg n p k = gridSpacing n p := by
  simp only [standardizedArg_apply, gridSpacing_apply, Nat.cast_add, Nat.cast_one]
  ring

/-- Polynomial expansion `(p + q)^n = ∑_{k=0}^n n.choose k * p^k * q^(n - k)`. -/
theorem binomial_expansion_probe (p q : ℝ) (n : ℕ) :
    (p + q) ^ n = ∑ k ∈ Finset.Iic n, (n.choose k : ℝ) * p ^ k * q ^ (n - k) := by
  rw [← Nat.range_succ_eq_Iic, add_pow]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- The binomial weights sum to `1`: `∑_{k=0}^n w_k = 1`. -/
theorem sum_binomialWeight_eq_one (n : ℕ) (p : unitInterval) :
    ∑ k ∈ Finset.Iic n, binomialWeight n p k = 1 := by
  simp only [binomialWeight_apply]
  rw [← binomial_expansion_probe (p : ℝ) (1 - (p : ℝ)) n, add_sub_cancel, one_pow]

/-- The probability generating function probe `∑_{k=0}^n w_k z^k = (p * z + (1 - p))^n`, agreeing
with `TauCeti.Probability.pgf id (Bin(n, p)) z`. -/
theorem pgf_probe_eq (n : ℕ) (p : unitInterval) (z : ℝ) :
    ∑ k ∈ Finset.Iic n, binomialWeight n p k * z ^ k =
      ((p : ℝ) * z + (1 - (p : ℝ))) ^ n ∧
    TauCeti.Probability.pgf id (Bin(n, p)) z = ((p : ℝ) * z + (1 - (p : ℝ))) ^ n := by
  constructor
  · rw [binomial_expansion_probe ((p : ℝ) * z) (1 - (p : ℝ)) n]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [binomialWeight_apply, mul_pow]
    ring
  · rw [TauCeti.Probability.pgf_binomial]
    ring

/-- The characteristic function probe `(p * e^{i t} + (1 - p))^n` equals both the coefficient sum
`∑_{k=0}^n w_k e^{i t k}` and the measure pairing `∫ e^{i t x} d(Bin(ℝ, n, p))(x)`. -/
theorem charFun_probe_eq_integral (n : ℕ) (p : unitInterval) (t : ℝ) :
    ∑ k ∈ Finset.Iic n, (binomialWeight n p k : ℂ) * Complex.exp (Complex.I * t * (k : ℂ)) =
      ((p : ℂ) * Complex.exp (Complex.I * t) + (1 - (p : ℂ))) ^ n ∧
    ∫ x : ℝ, Complex.exp (Complex.I * t * (x : ℂ)) ∂(Bin(ℝ, n, p)) =
      ((p : ℂ) * Complex.exp (Complex.I * t) + (1 - (p : ℂ))) ^ n := by
  have hchar := TauCeti.Probability.charFun_map_cast_binomial n p t
  rw [MeasureTheory.charFun_apply_real] at hchar
  constructor
  · have hexp : ((p : ℂ) * Complex.exp (Complex.I * t) + (1 - (p : ℂ))) ^ n =
        ∑ k ∈ Finset.Iic n,
          (n.choose k : ℂ) * ((p : ℂ) * Complex.exp (Complex.I * t)) ^ k *
            (1 - (p : ℂ)) ^ (n - k) := by
      rw [← Nat.range_succ_eq_Iic, add_pow]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hexp]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [binomialWeight_apply, Complex.ofReal_mul, Complex.ofReal_natCast,
      Complex.ofReal_pow, Complex.ofReal_sub, Complex.ofReal_one, mul_pow, ← Complex.exp_nat_mul]
    ring_nf
  · convert hchar using 2
    · ext x
      congr 1
      ring
    · ring

/-! ### Section 3: Standardized Binomial and Gaussian Distributional Pairings -/

/-- The action `⟨T_n, φ⟩ = ∑_{k=0}^n w_k φ((k - n * p) / √(n * p * (1 - p)))` of the standardized
binomial distribution on any test function `φ : ℝ → ℝ`. -/
noncomputable def standardizedBinomialPairing (n : ℕ) (p : unitInterval) (φ : ℝ → ℝ) : ℝ :=
  ∑ k ∈ Finset.Iic n, binomialWeight n p k * φ (standardizedArg n p k)

@[simp]
theorem standardizedBinomialPairing_apply (n : ℕ) (p : unitInterval) (φ : ℝ → ℝ) :
    standardizedBinomialPairing n p φ =
      ∑ k ∈ Finset.Iic n, binomialWeight n p k * φ (standardizedArg n p k) := by
  rfl

theorem standardizedBinomialPairing_def (n : ℕ) (p : unitInterval) :
    standardizedBinomialPairing n p =
      fun φ ↦ ∑ k ∈ Finset.Iic n, binomialWeight n p k * φ (standardizedArg n p k) := by
  rfl

/-- De Moivre's interval indicator probe pairing
`∑_{k=0}^n w_k 1_{[a, b]}((k - n * p) / √(n * p * (1 - p))) = ⟨T_n, 1_{[a, b]}⟩`. -/
noncomputable def intervalIndicatorProbe (n : ℕ) (p : unitInterval) (a b : ℝ) : ℝ :=
  standardizedBinomialPairing n p ((Set.Icc a b).indicator fun _ ↦ (1 : ℝ))

@[simp]
theorem intervalIndicatorProbe_apply (n : ℕ) (p : unitInterval) (a b : ℝ) :
    intervalIndicatorProbe n p a b =
      standardizedBinomialPairing n p ((Set.Icc a b).indicator fun _ ↦ (1 : ℝ)) := by
  rfl

/-- De Moivre's symmetric `s`-`σ` interval pairing `⟨T_n, 1_{[-s, s]}⟩` (Corollaries 3--5 for
`s = 1, 2, 3`). -/
noncomputable def symmetricSigmaProbe (n : ℕ) (p : unitInterval) (s : ℝ) : ℝ :=
  intervalIndicatorProbe n p (-s) s

@[simp]
theorem symmetricSigmaProbe_apply (n : ℕ) (p : unitInterval) (s : ℝ) :
    symmetricSigmaProbe n p s = intervalIndicatorProbe n p (-s) s := by
  rfl

/-- The interval indicator probe equals the integral of the interval indicator against
`Bin(ℝ, n, p)`. -/
theorem intervalIndicatorProbe_eq_integral_binomial (n : ℕ) (p : unitInterval) (a b : ℝ) :
    intervalIndicatorProbe n p a b =
      ∫ x : ℝ,
        ((Set.Icc a b).indicator (fun _ ↦ (1 : ℝ))
          ((x - (n : ℝ) * (p : ℝ)) / Real.sqrt ((n : ℝ) * (p : ℝ) * (1 - (p : ℝ)))))
        ∂(Bin(ℝ, n, p)) := by
  rw [ProbabilityTheory.integral_map_cast_binomial]
  simp [intervalIndicatorProbe_apply, standardizedBinomialPairing_apply, binomialWeight_apply,
    standardizedArg_apply]

/-- If `X_1, ..., X_n` are independent Bernoulli random variables with success probability `p`
and `S_n = ∑_i X_i`, then the expectation of `φ((S_n - n * p) / √(n * p * (1 - p)))` equals the
distributional pairing `⟨T_n, φ⟩`. -/
theorem expectation_sum_bernoulli_eq_standardizedBinomialPairing {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ} {p : unitInterval}
    {X : Fin n → Ω → ℕ} (hindep : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (Ber((1 : ℕ), 0, p)) P) (φ : ℝ → ℝ) :
    ∫ ω, φ ((((∑ i, X i ω : ℕ) : ℝ) - (n : ℝ) * (p : ℝ)) /
        Real.sqrt ((n : ℝ) * (p : ℝ) * (1 - (p : ℝ)))) ∂P =
      standardizedBinomialPairing n p φ := by
  have hLaw : HasLaw (fun ω ↦ ∑ i, X i ω) (Bin(n, p)) P := by
    simpa [Fintype.card_fin] using TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hindep hX
  let g : ℕ → ℝ := fun k ↦ φ (standardizedArg n p k)
  change ∫ ω, (g ∘ fun ω ↦ ∑ i, X i ω) ω ∂P = standardizedBinomialPairing n p φ
  rw [hLaw.integral_comp (ProbabilityTheory.integrable_binomial g).aestronglyMeasurable,
    ProbabilityTheory.integral_binomial]
  simp [g, standardizedBinomialPairing_apply, binomialWeight_apply]

/-- The standardized binomial distribution `T_n` as a continuous linear functional on the real
Schwartz space `𝓢(ℝ, ℝ)`. -/
noncomputable def standardizedBinomialCLM (n : ℕ) (p : unitInterval) : 𝓢(ℝ, ℝ) →L[ℝ] ℝ :=
  SchwartzMap.mkCLMtoNormedSpace (fun φ : 𝓢(ℝ, ℝ) ↦ standardizedBinomialPairing n p φ)
    (fun φ ψ ↦ by
      simp only [standardizedBinomialPairing_apply, add_apply, mul_add,
        Finset.sum_add_distrib])
    (fun c φ ↦ by
      simp only [standardizedBinomialPairing_apply, smul_apply, smul_eq_mul,
        RingHom.id_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring)
    ⟨{(0, 0)}, 1, zero_le_one, fun φ ↦ by
      simp only [Finset.sup_singleton, schwartzSeminormFamily_apply, one_mul, Real.norm_eq_abs,
        standardizedBinomialPairing_apply]
      calc |∑ k ∈ Finset.Iic n, binomialWeight n p k * φ (standardizedArg n p k)|
          ≤ ∑ k ∈ Finset.Iic n, |binomialWeight n p k * φ (standardizedArg n p k)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.Iic n, binomialWeight n p k * SchwartzMap.seminorm ℝ 0 0 φ := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (binomialWeight_nonneg n p k)]
            exact mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℝ φ _)
              (binomialWeight_nonneg n p k)
        _ = (∑ k ∈ Finset.Iic n, binomialWeight n p k) * SchwartzMap.seminorm ℝ 0 0 φ :=
            (Finset.sum_mul _ _ _).symm
        _ = SchwartzMap.seminorm ℝ 0 0 φ := by
            rw [sum_binomialWeight_eq_one, one_mul]⟩

@[simp]
theorem standardizedBinomialCLM_apply (n : ℕ) (p : unitInterval) (φ : 𝓢(ℝ, ℝ)) :
    standardizedBinomialCLM n p φ = standardizedBinomialPairing n p φ := by
  rfl

/-- The standardized binomial distribution `T_n` equipped with the weak-* (pointwise convergence)
topology `𝓢(ℝ, ℝ) →Lₚₜ[ℝ] ℝ`. -/
noncomputable def standardizedBinomialDist (n : ℕ) (p : unitInterval) : 𝓢(ℝ, ℝ) →Lₚₜ[ℝ] ℝ :=
  ContinuousLinearMap.toPointwiseConvergenceCLM ℝ (RingHom.id ℝ) (𝓢(ℝ, ℝ)) ℝ
    (standardizedBinomialCLM n p)

@[simp]
theorem standardizedBinomialDist_apply (n : ℕ) (p : unitInterval) (φ : 𝓢(ℝ, ℝ)) :
    standardizedBinomialDist n p φ = standardizedBinomialPairing n p φ := by
  rfl

/-- The standardized binomial probability measure on `ℝ`, pushing forward `Bin(ℝ, n, p)` under
`x ↦ (x - n * p) / √(n * p * (1 - p))`. -/
noncomputable def standardizedBinomialMeasure (n : ℕ) (p : unitInterval) : Measure ℝ :=
  (Bin(ℝ, n, p)).map
    (fun x : ℝ ↦ (x - (n : ℝ) * (p : ℝ)) / Real.sqrt ((n : ℝ) * (p : ℝ) * (1 - (p : ℝ))))

instance isProbabilityMeasure_standardizedBinomialMeasure (n : ℕ) (p : unitInterval) :
    IsProbabilityMeasure (standardizedBinomialMeasure n p) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

/-- The standardized binomial distribution `T_n` as a complex tempered distribution in
`𝓢'(ℝ, ℂ)`. -/
noncomputable def standardizedBinomialTemperedDist (n : ℕ) (p : unitInterval) : 𝓢'(ℝ, ℂ) :=
  (standardizedBinomialMeasure n p).toTemperedDistribution

@[simp]
theorem standardizedBinomialTemperedDist_apply (n : ℕ) (p : unitInterval) (φ : 𝓢(ℝ, ℂ)) :
    standardizedBinomialTemperedDist n p φ =
      ∑ k ∈ Finset.Iic n, (binomialWeight n p k : ℂ) * φ (standardizedArg n p k) := by
  rw [standardizedBinomialTemperedDist,
    Measure.toTemperedDistribution_apply (standardizedBinomialMeasure n p),
    standardizedBinomialMeasure,
    integral_map (by fun_prop) φ.continuous.aestronglyMeasurable,
    ProbabilityTheory.integral_map_cast_binomial]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [binomialWeight_apply, standardizedArg_apply, Complex.real_smul]

/-- The standard Gaussian pairing `⟨T_𝓝, φ⟩ = (1 / √(2 * π)) * ∫_ℝ φ(x) * exp (-x^2 / 2) dx`. -/
noncomputable def standardGaussianPairing (φ : ℝ → ℝ) : ℝ :=
  (1 / Real.sqrt (2 * Real.pi)) * ∫ x : ℝ, φ x * Real.exp (-x ^ 2 / 2)

@[simp]
theorem standardGaussianPairing_apply (φ : ℝ → ℝ) :
    standardGaussianPairing φ =
      (1 / Real.sqrt (2 * Real.pi)) * ∫ x : ℝ, φ x * Real.exp (-x ^ 2 / 2) := by
  rfl

theorem standardGaussianPairing_def :
    standardGaussianPairing =
      fun φ : ℝ → ℝ ↦ (1 / Real.sqrt (2 * Real.pi)) * ∫ x : ℝ, φ x * Real.exp (-x ^ 2 / 2) := by
  rfl

/-- `standardGaussianPairing φ` coincides with the expectation `∫ x, φ x ∂(gaussianReal 0 1)`. -/
theorem standardGaussianPairing_eq_integral_gaussianReal (φ : ℝ → ℝ) :
    standardGaussianPairing φ = ∫ x : ℝ, φ x ∂(gaussianReal 0 1) := by
  rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [standardGaussianPairing_apply, ProbabilityTheory.gaussianPDFReal_def,
    NNReal.coe_one, mul_one, sub_zero, smul_eq_mul, one_div, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  ring

/-- The standard Gaussian distribution `T_𝓝` as a continuous linear functional on `𝓢(ℝ, ℝ)`. -/
noncomputable def standardGaussianCLM : 𝓢(ℝ, ℝ) →L[ℝ] ℝ :=
  SchwartzMap.mkCLMtoNormedSpace (fun φ : 𝓢(ℝ, ℝ) ↦ standardGaussianPairing φ)
    (fun φ ψ ↦ by
      rw [standardGaussianPairing_eq_integral_gaussianReal,
        standardGaussianPairing_eq_integral_gaussianReal,
        standardGaussianPairing_eq_integral_gaussianReal]
      exact integral_add φ.integrable ψ.integrable)
    (fun c φ ↦ by
      rw [standardGaussianPairing_eq_integral_gaussianReal,
        standardGaussianPairing_eq_integral_gaussianReal]
      exact integral_smul c φ)
    ⟨{(0, 0)}, 1, zero_le_one, fun φ ↦ by
      simp only [Finset.sup_singleton, schwartzSeminormFamily_apply, one_mul, Real.norm_eq_abs,
        standardGaussianPairing_eq_integral_gaussianReal]
      calc |∫ x : ℝ, φ x ∂(gaussianReal 0 1)|
          ≤ ∫ x : ℝ, |φ x| ∂(gaussianReal 0 1) := abs_integral_le_integral_abs
        _ ≤ ∫ _ : ℝ, SchwartzMap.seminorm ℝ 0 0 φ ∂(gaussianReal 0 1) := by
            refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
              (integrable_const _) (Filter.Eventually.of_forall fun x ↦ ?_)
            exact SchwartzMap.norm_le_seminorm ℝ φ x
        _ = SchwartzMap.seminorm ℝ 0 0 φ := by
            simp⟩

@[simp]
theorem standardGaussianCLM_apply (φ : 𝓢(ℝ, ℝ)) :
    standardGaussianCLM φ = standardGaussianPairing φ := by
  rfl

/-- The standard Gaussian distribution `T_𝓝` in the weak-* (pointwise convergence) space
`𝓢(ℝ, ℝ) →Lₚₜ[ℝ] ℝ`. -/
noncomputable def standardGaussianDist : 𝓢(ℝ, ℝ) →Lₚₜ[ℝ] ℝ :=
  ContinuousLinearMap.toPointwiseConvergenceCLM ℝ (RingHom.id ℝ) (𝓢(ℝ, ℝ)) ℝ standardGaussianCLM

@[simp]
theorem standardGaussianDist_apply (φ : 𝓢(ℝ, ℝ)) :
    standardGaussianDist φ = standardGaussianPairing φ := by
  rfl

/-- The standard Gaussian distribution `T_𝓝` as a complex tempered distribution in `𝓢'(ℝ, ℂ)`. -/
noncomputable def standardGaussianTemperedDist : 𝓢'(ℝ, ℂ) :=
  (gaussianReal 0 1).toTemperedDistribution

@[simp]
theorem standardGaussianTemperedDist_apply (φ : 𝓢(ℝ, ℂ)) :
    standardGaussianTemperedDist φ =
      (1 / (Real.sqrt (2 * Real.pi) : ℂ)) *
        ∫ x : ℝ, φ x * (Real.exp (-x ^ 2 / 2) : ℂ) := by
  rw [standardGaussianTemperedDist, Measure.toTemperedDistribution_apply (gaussianReal 0 1),
    ProbabilityTheory.integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [ProbabilityTheory.gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero, one_div,
    ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_inv]
  ring

/-! ### Sections 4--6: Moment Probes, Weak Moments, Cauchy Counterexample, and Determinacy -/

/-- The `r`-th discrete binomial moment `m_r = ∑_{k=0}^n k^r w_k` (probing against `x^r`). -/
noncomputable def binomialMomentProbe (n : ℕ) (p : unitInterval) (r : ℕ) : ℝ :=
  ∑ k ∈ Finset.Iic n, (k : ℝ) ^ r * binomialWeight n p k

@[simp]
theorem binomialMomentProbe_apply (n : ℕ) (p : unitInterval) (r : ℕ) :
    binomialMomentProbe n p r = ∑ k ∈ Finset.Iic n, (k : ℝ) ^ r * binomialWeight n p k := by
  rfl

/-- `binomialMomentProbe n p r` equals the measure-theoretic moment `∫ x, x^r ∂(Bin(ℝ, n, p))`. -/
theorem binomialMomentProbe_eq_integral (n : ℕ) (p : unitInterval) (r : ℕ) :
    binomialMomentProbe n p r = ∫ x : ℝ, x ^ r ∂(Bin(ℝ, n, p)) := by
  rw [ProbabilityTheory.integral_map_cast_binomial]
  simp only [binomialMomentProbe_apply, binomialWeight_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- The zeroth binomial moment is `m_0 = 1`. -/
theorem binomialMomentProbe_zero (n : ℕ) (p : unitInterval) :
    binomialMomentProbe n p 0 = 1 := by
  rw [binomialMomentProbe_apply]
  simpa using sum_binomialWeight_eq_one n p

/-- The first binomial moment is `m_1 = n * p`. -/
theorem binomialMomentProbe_one (n : ℕ) (p : unitInterval) :
    binomialMomentProbe n p 1 = (n : ℝ) * (p : ℝ) := by
  rw [binomialMomentProbe_eq_integral]
  simpa [mul_comm] using
    (ProbabilityTheory.integral_of_hasLaw_binomial (HasLaw.id (μ := Bin(ℝ, n, p))))

/-- The second binomial moment is `m_2 = n * p * (1 - p) + (n * p)^2`. -/
theorem binomialMomentProbe_two (n : ℕ) (p : unitInterval) :
    binomialMomentProbe n p 2 = (n : ℝ) * (p : ℝ) * (1 - (p : ℝ)) + ((n : ℝ) * (p : ℝ)) ^ 2 := by
  rw [binomialMomentProbe_eq_integral]
  have h := TauCeti.Probability.integral_sq_id_map_cast_binomial n p
  linarith

/-- The centered second binomial moment equals `n * p * (1 - p)`. -/
theorem sum_binomialWeight_centered_sq (n : ℕ) (p : unitInterval) :
    ∑ k ∈ Finset.Iic n, binomialWeight n p k * ((k : ℝ) - (n : ℝ) * (p : ℝ)) ^ 2 =
      (n : ℝ) * (p : ℝ) * (1 - (p : ℝ)) := by
  have hvar := TauCeti.Probability.variance_id_map_cast_binomial n p
  have hmean : ∫ x : ℝ, x ∂(Bin(ℝ, n, p)) = (p : ℝ) * (n : ℝ) :=
    ProbabilityTheory.integral_of_hasLaw_binomial (HasLaw.id (μ := Bin(ℝ, n, p)))
  rw [ProbabilityTheory.variance_eq_integral (Measurable.aemeasurable measurable_id)] at hvar
  simp only [id_eq, hmean] at hvar
  rw [ProbabilityTheory.integral_map_cast_binomial] at hvar
  calc ∑ k ∈ Finset.Iic n, binomialWeight n p k * ((k : ℝ) - (n : ℝ) * (p : ℝ)) ^ 2
      = ∑ k ∈ Finset.Iic n,
          ((n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k)) •
            ((k : ℝ) - (p : ℝ) * (n : ℝ)) ^ 2 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [binomialWeight_apply, smul_eq_mul]
        ring
    _ = (n : ℝ) * (p : ℝ) * (1 - (p : ℝ)) := by
        linarith

/-- The standardized second moment `∑_{k=0}^n w_k x_k^2` equals `1` whenever `n ≥ 1` and
`p ∈ (0, 1)`. -/
theorem sum_binomialWeight_standardizedArg_sq {n : ℕ} (hn : 1 ≤ n) {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    ∑ k ∈ Finset.Iic n, binomialWeight n p k * (standardizedArg n p k) ^ 2 = 1 := by
  set var : ℝ := (n : ℝ) * (p : ℝ) * (1 - (p : ℝ))
  have hvar_pos : 0 < var := mul_pos (mul_pos (Nat.cast_pos.mpr hn) hp0) (sub_pos.mpr hp1)
  have hrewrite :
      ∑ k ∈ Finset.Iic n, binomialWeight n p k * (standardizedArg n p k) ^ 2 =
        (∑ k ∈ Finset.Iic n, binomialWeight n p k * ((k : ℝ) - (n : ℝ) * (p : ℝ)) ^ 2) / var := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [standardizedArg_apply, div_pow, Real.sq_sqrt hvar_pos.le, var]
    ring
  rw [hrewrite, sum_binomialWeight_centered_sq]
  exact div_self hvar_pos.ne'

/-- Polynomial multiplication `φ ↦ (x ↦ x^r φ(x))` on `𝓢(ℝ, ℝ)` as a continuous linear map,
showing that Schwartz space is closed under multiplication by monomials `x^r`. -/
noncomputable def monomialSchwartzCLM (r : ℕ) : 𝓢(ℝ, ℝ) →L[ℝ] 𝓢(ℝ, ℝ) :=
  SchwartzMap.smulLeftCLM ℝ (fun x : ℝ ↦ x ^ r)

@[simp]
theorem monomialSchwartzCLM_apply (r : ℕ) (φ : 𝓢(ℝ, ℝ)) (x : ℝ) :
    monomialSchwartzCLM r φ x = x ^ r * φ x := by
  have htg : (fun x : ℝ ↦ x ^ r).HasTemperateGrowth := Function.HasTemperateGrowth.id'.pow r
  simp [monomialSchwartzCLM, htg]

/-- The weak (regularized) `r`-th moment `⟨T, x^r φ⟩` of a distribution `T : 𝓢(ℝ, ℝ) →L[ℝ] ℝ`
with respect to a Schwartz kernel `φ ∈ 𝓢(ℝ, ℝ)`. -/
noncomputable def weakMomentPairing (T : 𝓢(ℝ, ℝ) →L[ℝ] ℝ) (φ : 𝓢(ℝ, ℝ)) (r : ℕ) : ℝ :=
  T (monomialSchwartzCLM r φ)

@[simp]
theorem weakMomentPairing_apply (T : 𝓢(ℝ, ℝ) →L[ℝ] ℝ) (φ : 𝓢(ℝ, ℝ)) (r : ℕ) :
    weakMomentPairing T φ r = T (monomialSchwartzCLM r φ) := by
  rfl

/-- Exponential modulation `φ ↦ (x ↦ e^{i t x} φ(x))` on `𝓢(ℝ, ℂ)` as a continuous linear map. -/
noncomputable def expModulationSchwartzCLM (t : ℝ) : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)))

@[simp]
theorem expModulationSchwartzCLM_apply (t : ℝ) (φ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    expModulationSchwartzCLM t φ x = Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * φ x := by
  have htg : (fun x : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))).HasTemperateGrowth := by
    have h1 := Complex.hasTemperateGrowth_exp_mul_I
    have h2 : (fun x : ℝ ↦ t * x).HasTemperateGrowth :=
      (Function.HasTemperateGrowth.const t).mul Function.HasTemperateGrowth.id'
    convert h1.comp h2 using 1
    ext y
    simp only [Function.comp_apply, Complex.ofReal_mul]
    ring_nf
  simp [expModulationSchwartzCLM, htg]

/-- The regularized (weak) characteristic function `t ↦ ⟨T, e^{i t x} φ(x)⟩` of a tempered
distribution `T ∈ 𝓢'(ℝ, ℂ)` and Schwartz probe `φ ∈ 𝓢(ℝ, ℂ)`. -/
noncomputable def regularizedCharFun (T : 𝓢'(ℝ, ℂ)) (φ : 𝓢(ℝ, ℂ)) (t : ℝ) : ℂ :=
  T (expModulationSchwartzCLM t φ)

@[simp]
theorem regularizedCharFun_apply (T : 𝓢'(ℝ, ℂ)) (φ : 𝓢(ℝ, ℂ)) (t : ℝ) :
    regularizedCharFun T φ t = T (expModulationSchwartzCLM t φ) := by
  rfl

/-- The classical first absolute moment `∫_ℝ |x| ∂(cauchyMeasure 0 1)` of the standard Cauchy
distribution fails to be integrable (`𝔼[|X|] = ∞`). -/
theorem not_integrable_abs_cauchyMeasure :
    ¬ Integrable (fun x : ℝ ↦ |x|) (ProbabilityTheory.cauchyMeasure 0 1) := by
  rw [ProbabilityTheory.cauchyMeasure_of_scale_ne_zero 0 one_ne_zero]
  have hlt : ∀ᵐ x ∂(volume : Measure ℝ), ProbabilityTheory.cauchyPDF 0 1 x < ⊤ :=
    Filter.Eventually.of_forall fun x ↦ by
      rw [ProbabilityTheory.cauchyPDF_def]
      exact ENNReal.ofReal_lt_top
  rw [MeasureTheory.integrable_withDensity_iff_integrable_smul'
    (ProbabilityTheory.measurable_cauchyPDF 0 1) hlt]
  intro hint
  have hint_real : Integrable (fun x : ℝ ↦ ProbabilityTheory.cauchyPDFReal 0 1 x * |x|) volume := by
    refine hint.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [smul_eq_mul, ProbabilityTheory.cauchyPDF_def,
      ENNReal.toReal_ofReal (ProbabilityTheory.cauchyPDF_pos 0 one_ne_zero x).le]
  have hint_Ioi :
      IntegrableOn (fun x : ℝ ↦ ProbabilityTheory.cauchyPDFReal 0 1 x * |x|) (Set.Ioi 1) volume :=
    hint_real.integrableOn
  have hnot_inv : ¬ IntegrableOn (fun x : ℝ ↦ (2 * Real.pi)⁻¹ * x⁻¹) (Set.Ioi 1) volume := by
    intro h
    have h1 : IntegrableOn (fun x : ℝ ↦ x ^ (-1 : ℝ)) (Set.Ioi (1 : ℝ)) volume := by
      have hmul : IntegrableOn (fun x : ℝ ↦ 2 * Real.pi * ((2 * Real.pi)⁻¹ * x⁻¹))
          (Set.Ioi (1 : ℝ)) volume := h.const_mul (2 * Real.pi)
      refine hmul.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
      rw [Set.mem_Ioi] at hx
      have hx_pos : 0 < x := zero_lt_one.trans hx
      have hpi : 2 * Real.pi ≠ 0 := by positivity
      rw [Real.rpow_neg_one]
      field_simp [hpi, hx_pos.ne']
    have hiff := (integrableOn_Ioi_rpow_iff (s := (-1 : ℝ)) zero_lt_one).mp h1
    linarith
  apply hnot_inv
  refine hint_Ioi.mono' (by fun_prop) ?_
  rw [eventually_iff_exists_mem]
  refine ⟨Set.Ioi 1, self_mem_ae_restrict measurableSet_Ioi, fun x hx ↦ ?_⟩
  rw [Set.mem_Ioi] at hx
  have hx_pos : 0 < x := zero_lt_one.trans hx
  rw [Real.norm_eq_abs, abs_of_pos (by positivity), ProbabilityTheory.cauchyPDFReal_def,
    abs_of_pos hx_pos]
  simp only [NNReal.coe_one, sub_zero, mul_one, one_pow]
  have hx_sq : 1 ≤ x ^ 2 := by nlinarith
  have hdenom : Real.pi * (x ^ 2 + 1) ≤ 2 * Real.pi * x ^ 2 := by
    nlinarith [Real.pi_pos]
  calc (2 * Real.pi)⁻¹ * x⁻¹
      = x / (2 * Real.pi * x ^ 2) := by
        field_simp [Real.pi_pos.ne', hx_pos.ne']
    _ ≤ x / (Real.pi * (x ^ 2 + 1)) :=
        div_le_div_of_nonneg_left hx_pos.le (by positivity) hdenom
    _ = Real.pi⁻¹ * (x ^ 2 + 1)⁻¹ * x := by
        rw [div_eq_mul_inv, mul_inv]
        ring

/-- By contrast, `ProbabilityTheory.cauchyPDFReal 0 1` has temperate growth and therefore defines
a tempered distribution on `𝓢(ℝ, ℝ)` whose weak moments `⟨T_Cauchy, x^r φ⟩` are finite for every
order `r : ℕ`. -/
theorem hasTemperateGrowth_cauchyPDFReal :
    Function.HasTemperateGrowth (ProbabilityTheory.cauchyPDFReal 0 1) := by
  have h1 : (fun x : ℝ ↦ (1 + ‖x‖ ^ 2) ^ (-1 : ℝ)).HasTemperateGrowth :=
    Function.hasTemperateGrowth_one_add_norm_sq_rpow ℝ (-1 : ℝ)
  have h2 : (fun x : ℝ ↦ (Real.pi)⁻¹ * (1 + ‖x‖ ^ 2) ^ (-1 : ℝ)).HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const (Real.pi)⁻¹).mul h1
  convert h2 using 1
  ext x
  simp only [ProbabilityTheory.cauchyPDFReal_def, NNReal.coe_one, sub_zero, mul_one, one_pow,
    Real.norm_eq_abs, sq_abs, Real.rpow_neg_one, add_comm]

/-- The Cauchy continuous linear functional `φ ↦ ∫ x, φ x ∂(cauchyMeasure 0 1)` on `𝓢(ℝ, ℝ)`, for
which `weakMomentPairing cauchyCLM φ r` is a well-defined real number for all `r : ℕ`. -/
noncomputable def cauchyCLM : 𝓢(ℝ, ℝ) →L[ℝ] ℝ :=
  (SchwartzMap.integralCLM ℝ (volume : Measure ℝ)) ∘L
    (SchwartzMap.smulLeftCLM ℝ (ProbabilityTheory.cauchyPDFReal 0 1))

@[simp]
theorem cauchyCLM_apply (φ : 𝓢(ℝ, ℝ)) :
    cauchyCLM φ = ∫ x : ℝ, φ x ∂(ProbabilityTheory.cauchyMeasure 0 1) := by
  have hlt : ∀ᵐ x ∂(volume : Measure ℝ), ProbabilityTheory.cauchyPDF 0 1 x < ⊤ :=
    Filter.Eventually.of_forall fun x ↦ by
      rw [ProbabilityTheory.cauchyPDF_def]
      exact ENNReal.ofReal_lt_top
  rw [ProbabilityTheory.cauchyMeasure_of_scale_ne_zero 0 one_ne_zero,
    integral_withDensity_eq_integral_toReal_smul (ProbabilityTheory.measurable_cauchyPDF 0 1) hlt]
  simp only [cauchyCLM, ContinuousLinearMap.comp_apply, SchwartzMap.integralCLM_apply,
    SchwartzMap.smulLeftCLM_apply_apply hasTemperateGrowth_cauchyPDFReal, smul_eq_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [ProbabilityTheory.cauchyPDF_def,
    ENNReal.toReal_ofReal (ProbabilityTheory.cauchyPDF_pos 0 one_ne_zero x).le]

/-- The standard Cauchy distribution as a complex tempered distribution in `𝓢'(ℝ, ℂ)`. -/
noncomputable def cauchyTemperedDist : 𝓢'(ℝ, ℂ) :=
  (ProbabilityTheory.cauchyMeasure 0 1).toTemperedDistribution

@[simp]
theorem cauchyTemperedDist_apply (φ : 𝓢(ℝ, ℂ)) :
    cauchyTemperedDist φ = ∫ x : ℝ, φ x ∂(ProbabilityTheory.cauchyMeasure 0 1) := by
  rfl

/-- Two ways of knowing a probability law agree whenever both are defined: for every probability
measure `μ` on `ℝ` and Schwartz test function `φ ∈ 𝓢(ℝ, ℂ)`, the distributional pairing
`⟨μ.toTemperedDistribution, φ⟩` equals the measure-theoretic expectation `∫ x, φ x ∂μ`. -/
theorem toTemperedDistribution_eq_expectation (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (φ : 𝓢(ℝ, ℂ)) :
    μ.toTemperedDistribution φ = ∫ x : ℝ, φ x ∂μ := by
  rfl

/-- Finite-support moment determinacy (Section "A puzzle and its geometric resolution"): any two
weights `w₁, w₂ : ℕ → ℝ` supported on `{0, ..., n}` with identical moments `m_0, ..., m_n` are
identical on `{0, ..., n}`, so De Moivre's binomial distribution is uniquely determined among
measures on `{0, ..., n}` by its first `n + 1` moments. -/
theorem binomial_moment_determinate_on_Iic (n : ℕ) (w₁ w₂ : ℕ → ℝ)
    (hmom : ∀ r ≤ n,
      ∑ k ∈ Finset.Iic n, (k : ℝ) ^ r * w₁ k = ∑ k ∈ Finset.Iic n, (k : ℝ) ^ r * w₂ k) :
    ∀ k ≤ n, w₁ k = w₂ k := by
  let v : Fin (n + 1) → ℝ := fun i ↦ (i.val : ℝ)
  have hinj : Function.Injective v := fun i j hij ↦
    Fin.ext (Nat.cast_injective (R := ℝ) hij)
  let diff : Fin (n + 1) → ℝ := fun i ↦ w₁ i.val - w₂ i.val
  have hmul : ((Matrix.vandermonde v)ᵀ).mulVec diff = 0 := by
    ext r
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Matrix.vandermonde_apply, Pi.zero_apply, v, diff]
    have hr : r.val ≤ n := Nat.lt_succ_iff.mp r.isLt
    have hsum_eq :
        ∑ i : Fin (n + 1), (i.val : ℝ) ^ r.val * (w₁ i.val - w₂ i.val) =
          (∑ k ∈ Finset.Iic n, (k : ℝ) ^ r.val * w₁ k) -
            (∑ k ∈ Finset.Iic n, (k : ℝ) ^ r.val * w₂ k) := by
      rw [← Finset.sum_sub_distrib, ← Nat.range_succ_eq_Iic, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum_eq, hmom r.val hr, sub_self]
  have hdet : ((Matrix.vandermonde v)ᵀ).det ≠ 0 := by
    rw [Matrix.det_transpose, Matrix.det_vandermonde]
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
    rw [Finset.mem_Ioi] at hj
    exact sub_ne_zero.mpr (hinj.ne hj.ne')
  have hdiff_zero : diff = 0 := Matrix.eq_zero_of_mulVec_eq_zero hdet hmul
  intro k hk
  have hk_lt : k < n + 1 := Nat.lt_succ_of_le hk
  have h0 := congrFun hdiff_zero ⟨k, hk_lt⟩
  dsimp only [diff, Pi.zero_apply] at h0
  linarith

/-- Full M-determinacy of the binomial distribution (Section "A puzzle and its geometric
resolution"): any probability measure `ν` on `ℝ` whose moments of orders `0, ..., 2 * n + 2`
are integrable and match those of `Bin(ℝ, n, p)` equals `Bin(ℝ, n, p)`. -/
theorem binomial_moment_determinate (n : ℕ) (p : unitInterval) (ν : Measure ℝ)
    [IsProbabilityMeasure ν]
    (hint : ∀ r ≤ 2 * n + 2, Integrable (fun x : ℝ ↦ x ^ r) ν)
    (hmom : ∀ r ≤ 2 * n + 2,
      ∫ x : ℝ, x ^ r ∂ν = ∫ x : ℝ, x ^ r ∂(Bin(ℝ, n, p))) :
    ν = Bin(ℝ, n, p) := by
  let P : Polynomial ℝ := ∏ k ∈ Finset.Iic n, (Polynomial.X - Polynomial.C (k : ℝ)) ^ 2
  have hP_deg : P.natDegree ≤ 2 * n + 2 := by
    calc P.natDegree
        ≤ ∑ k ∈ Finset.Iic n, ((Polynomial.X - Polynomial.C (k : ℝ)) ^ 2).natDegree :=
          Polynomial.natDegree_prod_le _ _
      _ ≤ ∑ _k ∈ Finset.Iic n, 2 := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have h1 := Polynomial.natDegree_X_sub_C_le (k : ℝ)
          exact (Polynomial.natDegree_pow_le).trans (by omega)
      _ = 2 * n + 2 := by
          rw [Finset.sum_const, ← Nat.range_succ_eq_Iic, Finset.card_range, smul_eq_mul]; ring
  have hP_eval : ∀ x : ℝ, P.eval x = ∏ k ∈ Finset.Iic n, (x - (k : ℝ)) ^ 2 := fun x ↦ by
    simp [P, Polynomial.eval_prod]
  have hP_sum : ∀ x : ℝ, P.eval x = ∑ r ∈ Finset.range (2 * n + 3), P.coeff r * x ^ r := fun x ↦
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP_deg) x
  have hsum_step : ∀ m ≤ 2 * n + 3,
      Integrable (fun x : ℝ ↦ ∑ r ∈ Finset.range m, P.coeff r * x ^ r) ν ∧
      ∫ x : ℝ, (∑ r ∈ Finset.range m, P.coeff r * x ^ r) ∂ν =
        ∑ r ∈ Finset.range m, P.coeff r * ∫ x : ℝ, x ^ r ∂ν := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      rcases ih (Nat.le_of_succ_le hm) with ⟨hmi, hmeq⟩
      have hterm : Integrable (fun x : ℝ ↦ P.coeff m * x ^ m) ν :=
        (hint m (by omega)).const_mul _
      simp_rw [Finset.sum_range_succ]
      refine ⟨hmi.add hterm, ?_⟩
      rw [integral_add hmi hterm, hmeq, integral_const_mul]
  rcases hsum_step (2 * n + 3) le_rfl with ⟨hP_int_sum, hP_eq_sum⟩
  have hP_int : Integrable (fun x : ℝ ↦ P.eval x) ν := by simpa only [hP_sum] using hP_int_sum
  have hP_int_zero : ∫ x : ℝ, P.eval x ∂ν = 0 := by
    calc ∫ x : ℝ, P.eval x ∂ν
        = ∑ r ∈ Finset.range (2 * n + 3), P.coeff r * ∫ x : ℝ, x ^ r ∂ν := by
          simpa only [hP_sum] using hP_eq_sum
      _ = ∑ r ∈ Finset.range (2 * n + 3), P.coeff r * binomialMomentProbe n p r :=
          Finset.sum_congr rfl fun r hr ↦ by
            rw [hmom r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)),
              binomialMomentProbe_eq_integral]
      _ = ∑ k ∈ Finset.Iic n, binomialWeight n p k * P.eval (k : ℝ) := by
          simp_rw [binomialMomentProbe_apply, hP_sum, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = 0 := Finset.sum_eq_zero fun k hk ↦ by
          rw [hP_eval, Finset.prod_eq_zero hk (by simp), mul_zero]
  have hP_ae_zero : (fun x : ℝ ↦ P.eval x) =ᵐ[ν] 0 :=
    (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall fun x ↦ by
        rw [hP_eval]; exact Finset.prod_nonneg fun _ _ ↦ sq_nonneg _) hP_int).mp hP_int_zero
  let S : Set ℝ := ⋃ k ∈ Finset.Iic n, {(k : ℝ)}
  have hcompl : ν Sᶜ = 0 := by
    have hsub : Sᶜ ⊆ {x : ℝ | P.eval x ≠ 0} := by
      intro x hx h0
      rw [hP_eval, Finset.prod_eq_zero_iff] at h0
      rcases h0 with ⟨k, hk, hk0⟩
      have hxk : x = (k : ℝ) := sub_eq_zero.mp (sq_eq_zero_iff.mp hk0)
      exact hx (Set.mem_biUnion hk (Set.mem_singleton_iff.mpr hxk))
    exact measure_mono_null hsub (ae_iff.mp hP_ae_zero)
  have hν_eq :
      ν = Measure.sum (fun k : Finset.Iic n ↦ ν {(k.1 : ℝ)} • Measure.dirac (k.1 : ℝ)) := by
    ext A hA
    rw [Measure.sum_apply _ hA, tsum_fintype,
      Finset.sum_coe_sort (Finset.Iic n) (fun k ↦ (ν {(k : ℝ)} • Measure.dirac (k : ℝ)) A)]
    have hS_meas : MeasurableSet S :=
      Finset.measurableSet_biUnion _ fun _ _ ↦ measurableSet_singleton _
    have hA_split : ν A = ν (A ∩ S) := by
      rw [← measure_inter_add_sdiff A hS_meas,
        measure_mono_null (Set.sdiff_subset_compl A S) hcompl, add_zero]
    rw [hA_split, show A ∩ S = ⋃ k ∈ Finset.Iic n, A ∩ {(k : ℝ)} by simp [S, Set.inter_iUnion],
      measure_biUnion_finset]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hA]
      by_cases hkA : (k : ℝ) ∈ A
      · rw [Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hkA),
          Set.indicator_of_mem hkA, Pi.one_apply, mul_one]
      · rw [(Set.disjoint_singleton_right.mpr hkA).inter_eq, measure_empty,
          Set.indicator_of_notMem hkA, mul_zero]
    · intro i _ j _ hij
      exact (Set.disjoint_singleton.mpr (Nat.cast_injective.ne hij)).mono
        Set.inter_subset_right Set.inter_subset_right
    · intro k _; exact hA.inter (measurableSet_singleton _)
  have hν_int : ∀ f : ℝ → ℝ, ∫ x : ℝ, f x ∂ν =
      ∑ k ∈ Finset.Iic n, ν.real {(k : ℝ)} * f (k : ℝ) := fun f ↦ by
    conv_lhs => rw [hν_eq]
    rw [MeasureTheory.integral_sum_dirac (fun k ↦ measure_ne_top ν _), tsum_fintype,
      Finset.sum_coe_sort (Finset.Iic n) (fun k ↦ (ν {(k : ℝ)}).toReal • f (k : ℝ))]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_eq_mul, measureReal_def]
  have hweights : ∀ k ≤ n, ν.real {(k : ℝ)} = binomialWeight n p k := by
    refine binomial_moment_determinate_on_Iic n (fun k ↦ ν.real {(k : ℝ)})
      (binomialWeight n p) fun r hr ↦ ?_
    have h1 := hmom r (by omega)
    rw [hν_int, ← binomialMomentProbe_eq_integral, binomialMomentProbe_apply] at h1
    simpa only [mul_comm] using h1
  ext A hA
  have hreal_eq : ν.real A = (Bin(ℝ, n, p)).real A := by
    rw [← integral_indicator_one hA, ← integral_indicator_one hA, hν_int,
      ProbabilityTheory.integral_map_cast_binomial]
    exact Finset.sum_congr rfl fun k hk ↦ by
      rw [hweights k (Finset.mem_Iic.mp hk), binomialWeight_apply, smul_eq_mul]
  rw [← ENNReal.ofReal_toReal (measure_ne_top ν A),
    ← ENNReal.ofReal_toReal (measure_ne_top (Bin(ℝ, n, p)) A)]
  simpa only [measureReal_def] using congrArg ENNReal.ofReal hreal_eq

/-- For the Gaussian limit `gaussianReal 0 1`, the moment generating function converges on all of
`ℝ` (`integrableExpSet id (gaussianReal 0 1) = Set.univ`, Carleman's sufficient condition via
exponential tail decay). -/
theorem gaussian_integrableExpSet_univ :
    ProbabilityTheory.integrableExpSet id (gaussianReal 0 1) = Set.univ ∧
    ∀ t : ℝ, ProbabilityTheory.mgf id (gaussianReal 0 1) t = Real.exp (t ^ 2 / 2) := by
  refine ⟨ProbabilityTheory.integrableExpSet_id_gaussianReal, fun t ↦ ?_⟩
  have h := congrFun (ProbabilityTheory.mgf_id_gaussianReal (μ := 0) (v := 1)) t
  simpa using h

end Papers.arxiv_2605_25227
