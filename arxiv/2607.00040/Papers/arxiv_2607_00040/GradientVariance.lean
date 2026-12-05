module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raffaele Sarno, "Quantum Amplitude
   Estimation in Gradient-Based Stochastic Optimization", arXiv:2607.00040,
   https://arxiv.org/abs/2607.00040. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Probability.ConditionalProbability
public import Papers.arxiv_2607_00040.MonteCarlo
public import Papers.arxiv_2607_00040.QAEConcentration

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Asymptotics.Theta
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Gradient Variance Reduction, Exact QAE Moments, and Quadratic Speed-Up

This module formalizes Section 4 ("Impact on Gradient Estimation") — Theorem 4.1 (`thm:main`) and
Corollary 4.2 (`cor:speedup`) — together with the exact QAE moment analysis and concrete
optimization witness from Section 5.4 (`main.tex:826-830`) of Raffaele Sarno,
*Quantum Amplitude Estimation in Gradient-Based Stochastic Optimization* (`arXiv:2607.00040`):

* **Theorem 4.1, Part 1 (`eq:grad_var_gen`, `main.tex:549-558`)**: for `L(θ) = (μ(θ) - c)²` and
  stochastic gradient `∇_θ L̂ = 2 (μ̂ - c) μ'(θ)` with `μ̂ = μ(θ) + η`,
  `Var[∇_θ L̂] = 4 (μ'(θ))² Var[η]`.
* **Theorem 4.1, Part 2 (`eq:grad_var_mc`, `main.tex:559-565`)**: for `N`-shot Monte Carlo
  estimation, `Var[∇_θ L̂]_MC = 4 (μ'(θ))² σ² / N = O(1 / N)`.
* **Exact QAE moments & Formalization Note 3 (Disproof of unconditional `eq:grad_var` and
  `cor:speedup`)**: for every `M ≥ 3` and `θ : ℝ`, we derive exact closed-form formulas for
  `E[sin²(π Y / M)]` and `Var[sin²(π Y / M)]` under the QAE circuit distribution. At `a = 3/4`
  (`θ = π/3`, instantiated by `ryGate (π/3)` and `L(p) = (sin² p - 3/10)²`) and every
  `M = 2^(2k+1)` (`k ≥ 1`), the single-shot QAE estimator is *strictly unbiased* (`E[ã] = 3/4`),
  yet its exact unconditional variance is `3 / (8 M)`, so the unconditional gradient variance is
  `3 (μ'(θ))² / (2 M) ≠ O(1 / M²)` (`unconditional_qae_grad_variance_not_isBigO_inv_sq`) and the
  unconditional MC-to-QAE variance ratio is identically `1/2`
  (`unconditional_qae_speedup_ratio_eq_half`), aligning with Section 5.2 (`main.tex:711-715`).
* **Theorem 4.1, Part 3 (Repaired, `eq:grad_var`, `main.tex:566-572`)**: conditioned on the
  high-probability bracketing event `Y ∈ qaeGoodOutcomes M θ` (which has probability
  `≥ 8 / π² > 0.81` by repaired Proposition 3.2), the conditional gradient variance satisfies
  `Var[∇_θ L̂ | Y ∈ G] ≤ 4 (μ'(θ))² (qaeErrorBound M a)² = O(1 / M²)`
  (`variance_stochasticGrad_qae_cond_le`, `isBigO_variance_stochasticGrad_qae_cond`), and with
  probability `≥ 8 / π² > 1/2` the squared gradient error is bounded by
  `4 (μ'(θ))² (qaeErrorBound M a)² = O(1 / M²)` (`qae_high_prob_grad_sq_error`, matching
  Table 4 in `main.tex:790`).
* **Corollary 4.2 (Repaired, `cor:speedup`, `main.tex:592-603`)**: for equal oracle budget `N = M`,
  whenever `Var[∇_θ L̂ | Y ∈ G] > 0`, the ratio `Var_MC / Var[∇_θ L̂ | Y ∈ G]` grows at least
  linearly in `N` (`qae_cond_speedup_linear_lower_bound`), and the ratio of `Var_MC` to the QAE
  high-probability squared-error bound `4 (μ'(θ))² (qaeErrorBound N a)²` is `Θ(N)` and diverges
  linearly to `+∞` (`qae_bound_speedup_ratio_isTheta`, `qae_bound_speedup_ratio_tendsto_atTop`).

## Main definitions

* `Papers.arxiv_2607_00040.squaredLoss`: objective `L(θ) = (μ(θ) - c)²`.
* `Papers.arxiv_2607_00040.stochasticGrad`: stochastic gradient estimator `2 (μ̂ - c) dμ`.
* `Papers.arxiv_2607_00040.qaeProbPMF`: `PMF (ZMod M)` with probability mass `qaeProb M θ y`.
* `Papers.arxiv_2607_00040.qaeCondMeasure`: QAE outcome distribution conditioned on
  `qaeGoodOutcomes M θ`.
* `Papers.arxiv_2607_00040.qaeGradSqErrorBound`: high-probability QAE squared gradient error
  bound `4 dμ² (qaeErrorBound M a)²`.

## Main results

* `Papers.arxiv_2607_00040.hasDerivAt_squaredLoss`, `integral_stochasticGrad`: exact loss
  derivative and unbiasedness of the stochastic gradient.
* `Papers.arxiv_2607_00040.variance_stochasticGrad`: **Theorem 4.1 (`eq:grad_var_gen`)**.
* `Papers.arxiv_2607_00040.variance_stochasticGrad_mc`,
  `isBigO_variance_stochasticGrad_mc`: **Theorem 4.1 (`eq:grad_var_mc`)**.
* `Papers.arxiv_2607_00040.integral_qaeEstimator`, `variance_qaeEstimator`: exact closed-form
  mean and variance of single-shot QAE.
* `Papers.arxiv_2607_00040.unconditional_qae_grad_variance_not_isBigO_inv_sq`,
  `unconditional_qae_speedup_ratio_eq_half`: disproofs of unconditional single-shot QAE `O(1/M²)`
  variance and unconditional speedup ratio at `a = 3/4`, `M = 2^(2k+1)`.
* `Papers.arxiv_2607_00040.variance_stochasticGrad_qae_cond_le`,
  `isBigO_variance_stochasticGrad_qae_cond`, `qae_high_prob_grad_sq_error`: **Repaired
  Theorem 4.1 (`eq:grad_var`)**.
* `Papers.arxiv_2607_00040.qae_cond_speedup_linear_lower_bound`,
  `qae_bound_speedup_ratio_isTheta`, `qae_bound_speedup_ratio_tendsto_atTop`: **Repaired
  Corollary 4.2 (`cor:speedup`)**.
* `Papers.arxiv_2607_00040.section_five_objective_witness`: joint non-vacuity witness on
  `L(p) = (sin² p - 3/10)²` (`main.tex:827`).
-/

public section

namespace Papers.arxiv_2607_00040

open Cslib.Quantum Matrix MeasureTheory ProbabilityTheory Finset Filter Asymptotics
open scoped Real unitInterval ProbabilityTheory

section GeneralGradientVariance

/-- Squared-error objective `L(θ) = (μ(θ) - c)²` (`main.tex:545`). -/
def squaredLoss (μ : ℝ → ℝ) (c θ : ℝ) : ℝ :=
  (μ θ - c) ^ 2

/-- Exact gradient of `L(θ) = (μ(θ) - c)²`: `L'(θ) = 2 (μ(θ) - c) μ'(θ)` (`main.tex:576`). -/
theorem hasDerivAt_squaredLoss {μ : ℝ → ℝ} {c θ dμ : ℝ} (hμ : HasDerivAt μ dμ θ) :
    HasDerivAt (squaredLoss μ c) (2 * (μ θ - c) * dμ) θ := by
  have hsub : HasDerivAt (fun t => μ t - c) dμ θ := hμ.sub_const c
  have hpow : HasDerivAt (fun t => (μ t - c) ^ 2) (2 * (μ θ - c) * dμ) θ := by
    simpa [mul_assoc] using hsub.fun_pow 2
  exact hpow

/-- Stochastic gradient estimator `∇_θ L̂ = 2 (μ̂ - c) dμ` (`main.tex:552`). -/
def stochasticGrad {Ω : Type*} (dμ c : ℝ) (μhat : Ω → ℝ) (ω : Ω) : ℝ :=
  2 * (μhat ω - c) * dμ

/-- Unbiasedness of the stochastic gradient when `μ̂ = μ(θ) + η` with `E[η] = 0`
(`main.tex:577-579`). -/
theorem integral_stochasticGrad {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μθ dμ c : ℝ} {η : Ω → ℝ}
    (hInt : Integrable η P) (hZero : ∫ ω, η ω ∂P = 0) :
    ∫ ω, stochasticGrad dμ c (fun ω => μθ + η ω) ω ∂P = 2 * (μθ - c) * dμ := by
  have hfun : stochasticGrad dμ c (fun ω => μθ + η ω) =
      fun ω => (2 * dμ) * η ω + 2 * (μθ - c) * dμ := by
    ext ω; unfold stochasticGrad; ring
  rw [hfun, integral_add (hInt.const_mul _) (integrable_const _), integral_const_mul, hZero,
    mul_zero, zero_add, integral_const, probReal_univ, one_smul]

/-- **Theorem 4.1, Part 1 (`eq:grad_var_gen`, `main.tex:549-558, 575-587`)**:
for `μ̂ = μ(θ) + η` with deterministic `μ(θ), dμ, c`,
`Var[∇_θ L̂] = 4 dμ² Var[η]`. -/
theorem variance_stochasticGrad {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (μθ dμ c : ℝ) {η : Ω → ℝ}
    (hMeas : AEStronglyMeasurable η P) :
    variance (stochasticGrad dμ c (fun ω => μθ + η ω)) P =
      4 * dμ ^ 2 * variance η P := by
  have hfun : stochasticGrad dμ c (fun ω => μθ + η ω) =
      fun ω => (2 * dμ) * (η ω + (μθ - c)) := by
    ext ω; unfold stochasticGrad; ring
  rw [hfun, variance_const_mul, variance_add_const hMeas (μθ - c)]
  ring

/-- Equivalent form of Theorem 4.1, Part 1 directly in terms of any estimator `μhat`. -/
theorem variance_stochasticGrad_estimator {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (dμ c : ℝ) {μhat : Ω → ℝ}
    (hMeas : AEStronglyMeasurable μhat P) :
    variance (stochasticGrad dμ c μhat) P = 4 * dμ ^ 2 * variance μhat P := by
  have hfun : stochasticGrad dμ c μhat = fun ω => (2 * dμ) * (μhat ω - c) := by
    ext ω; unfold stochasticGrad; ring
  rw [hfun, variance_const_mul, variance_sub_const hMeas c]
  ring

/-- **Theorem 4.1, Part 2 (`eq:grad_var_mc`, exact finite-`N` formula, `main.tex:559-565`)**:
for an `N`-shot Monte Carlo sample mean of independent random variables with common variance `σ²`,
`Var[∇_θ L̂]_MC = 4 dμ² σ² / N`. -/
theorem variance_stochasticGrad_mc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℕ} (hN : 0 < N) (dμ c s : ℝ) {X : Fin N → Ω → ℝ}
    (hIndep : iIndepFun X P) (hMem : ∀ i, MemLp (X i) 2 P)
    (hVar : ∀ i, variance (X i) P = s ^ 2) :
    variance (stochasticGrad dμ c (sampleMean X)) P = 4 * dμ ^ 2 * s ^ 2 / N := by
  have hMeas : AEStronglyMeasurable (sampleMean X) P :=
    aestronglyMeasurable_sampleMean fun i => (hMem i).aestronglyMeasurable
  rw [variance_stochasticGrad_estimator dμ c hMeas, variance_sampleMean hN hIndep hMem hVar]
  ring

/-- Exact Bernoulli Monte Carlo gradient variance on `bernoulliProdMeasure N p`. -/
theorem variance_stochasticGrad_mc_bernoulli {N : ℕ} (hN : 0 < N) (dμ c : ℝ) (p : I) :
    variance (stochasticGrad dμ c (bernoulliSampleMean N)) (bernoulliProdMeasure N p) =
      4 * dμ ^ 2 * ((p : ℝ) * (1 - p)) / N := by
  rw [variance_stochasticGrad_estimator dμ c Measurable.of_discrete.aestronglyMeasurable,
    variance_bernoulliSampleMean hN p]
  ring

/-- **Theorem 4.1, Part 2 (`eq:grad_var_mc`, asymptotic `O(1 / N)` form, `main.tex:561-565`)**. -/
theorem isBigO_variance_stochasticGrad_mc {Ω_seq : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω_seq N)] {P : ∀ N, Measure (Ω_seq N)}
    [∀ N, IsProbabilityMeasure (P N)] {X : ∀ N, Fin N → Ω_seq N → ℝ} (dμ c s : ℝ)
    (hIndep : ∀ N, 0 < N → iIndepFun (X N) (P N))
    (hMem : ∀ N, 0 < N → ∀ i, MemLp (X N i) 2 (P N))
    (hVar : ∀ N, 0 < N → ∀ i, variance (X N i) (P N) = s ^ 2) :
    (fun N : ℕ => variance (stochasticGrad dμ c (sampleMean (X N))) (P N)) =O[atTop]
      (fun N : ℕ => (N : ℝ)⁻¹) := by
  refine IsBigO.of_bound (4 * dμ ^ 2 * s ^ 2) ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hNpos : 0 < N := Nat.succ_le_iff.mp hN
  rw [variance_stochasticGrad_mc hNpos dμ c s (hIndep N hNpos) (hMem N hNpos) (hVar N hNpos),
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity), div_eq_mul_inv]

/-- General variance-scaling transfer: any estimator family with `Var[η M] = O(1 / M²)` yields
`Var[∇_θ L̂] = O(1 / M²)`. -/
theorem isBigO_variance_stochasticGrad_of_isBigO {Ω_seq : ℕ → Type*}
    [∀ M, MeasurableSpace (Ω_seq M)] {P : ∀ M, Measure (Ω_seq M)}
    [∀ M, IsProbabilityMeasure (P M)] (μθ dμ c : ℝ) {η : ∀ M, Ω_seq M → ℝ}
    (hMeas : ∀ M, AEStronglyMeasurable (η M) (P M))
    (hVar : (fun M : ℕ => variance (η M) (P M)) =O[atTop] (fun M : ℕ => ((M : ℝ) ^ 2)⁻¹)) :
    (fun M : ℕ => variance (stochasticGrad dμ c (fun ω => μθ + η M ω)) (P M)) =O[atTop]
      (fun M : ℕ => ((M : ℝ) ^ 2)⁻¹) := by
  have hEq : (fun M : ℕ => variance (stochasticGrad dμ c (fun ω => μθ + η M ω)) (P M)) =
      fun M : ℕ => (4 * dμ ^ 2) * variance (η M) (P M) := by
    ext M; exact variance_stochasticGrad μθ dμ c (hMeas M)
  rw [hEq]
  exact hVar.const_mul_left (4 * dμ ^ 2)

end GeneralGradientVariance

section ExactQAEMoments

/-- The normalized QAE probability mass function on `ZMod M` for angle `θ : ℝ`. -/
noncomputable def qaeProbPMF (M : ℕ) [NeZero M] (θ : ℝ) : PMF (ZMod M) :=
  ⟨fun y => ENNReal.ofReal (qaeProb M θ y), by
    have hsum : ∑ y : ZMod M, ENNReal.ofReal (qaeProb M θ y) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ => qaeProb_nonneg M θ y),
        sum_qaeProb_eq_one, ENNReal.ofReal_one]
    rw [← hsum]
    exact hasSum_fintype _⟩

@[simp]
theorem qaeProbPMF_apply (M : ℕ) [NeZero M] (θ : ℝ) (y : ZMod M) :
    qaeProbPMF M θ y = ENNReal.ofReal (qaeProb M θ y) := by
  rfl

/-- Every QAE quantum circuit `(A, s₀, good)` with amplitude `a ∈ (0, 1)` induces the exact
distribution `qaeProbPMF M (qaeAngle a)`. -/
theorem qaeOutcomePMF_eq_qaeProbPMF {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : ℕ) [NeZero M] (A : unitaryGroup κ ℂ) (s₀ : κ)
    (good : κ → Prop) [DecidablePred good]
    (ha0 : 0 < goodAmplitude good (unitaryEquiv A (ket s₀)))
    (ha1 : goodAmplitude good (unitaryEquiv A (ket s₀)) < 1) :
    qaeOutcomePMF M A s₀ good =
      qaeProbPMF M (qaeAngle (goodAmplitude good (unitaryEquiv A (ket s₀)))) := by
  ext y
  exact qaeOutcomePMF_apply M A s₀ good ha0 ha1 y

private lemma integral_qaeProbPMF (M : ℕ) [NeZero M] (θ : ℝ) (f : ZMod M → ℝ) :
    ∫ y, f y ∂(qaeProbPMF M θ).toMeasure = ∑ y : ZMod M, qaeProb M θ y * f y := by
  rw [PMF.integral_eq_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [qaeProbPMF_apply, ENNReal.toReal_ofReal (qaeProb_nonneg M θ y), smul_eq_mul]

private lemma variance_qaeProbPMF (M : ℕ) [NeZero M] (θ : ℝ) (f : ZMod M → ℝ) :
    variance f (qaeProbPMF M θ).toMeasure =
      (∑ y : ZMod M, qaeProb M θ y * f y ^ 2) - (∑ y : ZMod M, qaeProb M θ y * f y) ^ 2 := by
  rw [variance_eq_sub (MemLp.of_discrete), integral_qaeProbPMF, integral_qaeProbPMF]
  rfl

/-- Exact complex Fourier moment of `dirichletKernelSq M (θ - π y / M)` for `1 ≤ r < M`. -/
private lemma sum_dirichletKernelSq_sub_mul_stdAddChar (M : ℕ) [NeZero M] (θ : ℝ) {r : ℕ}
    (hr1 : 1 ≤ r) (hrM : r < M) :
    ∑ y : ZMod M, (dirichletKernelSq M (θ - π * y.val / M) : ℂ) *
        (ZMod.stdAddChar ((r : ZMod M) * y) : ℂ) =
      (M : ℂ) * (((M - r : ℕ) : ℂ) * Complex.exp (2 * Complex.I * r * θ) +
        (r : ℂ) * Complex.exp (-(2 * Complex.I * ((M - r : ℕ) : ℂ) * θ))) := by
  have hterm : ∀ y : ZMod M,
      (dirichletKernelSq M (θ - π * y.val / M) : ℂ) * (ZMod.stdAddChar ((r : ZMod M) * y) : ℂ) =
      ∑ j ∈ Finset.range M, ∑ k ∈ Finset.range M,
        Complex.exp (2 * Complex.I * ((j : ℂ) - k) * θ) *
          (ZMod.stdAddChar ((((k : ℤ) - j + r : ℤ) : ZMod M) * y) : ℂ) := by
    intro y
    rw [← norm_geom_sum_exp_sq, Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Complex.exp_conj, ← Complex.exp_add]
    have hconj : (starRingEnd ℂ) (2 * Complex.I * (k : ℂ) * ((θ - π * y.val / M : ℝ) : ℂ)) =
        -(2 * Complex.I * (k : ℂ) * ((θ - π * y.val / M : ℝ) : ℂ)) := by
      simp only [map_mul, map_ofNat, Complex.conj_I, map_natCast, Complex.conj_ofReal]
      ring
    rw [hconj]
    have hstd1 : (ZMod.stdAddChar (((k : ℤ) - j : ZMod M) * y) : ℂ) =
        Complex.exp (2 * π * Complex.I * ((k : ℂ) - j) * y.val / M) := by
      have hz : (((k : ℤ) - j : ZMod M) * y) = ((((k : ℤ) - j) * (y.val : ℤ) : ℤ) : ZMod M) := by
        simp
      rw [ZMod.stdAddChar_apply, hz, ZMod.toCircle_intCast]
      push_cast; congr 1; ring
    have hstd2 : (ZMod.stdAddChar (((k : ℤ) - j : ZMod M) * y) : ℂ) *
        (ZMod.stdAddChar ((r : ZMod M) * y) : ℂ) =
        (ZMod.stdAddChar ((((k : ℤ) - j + r : ℤ) : ZMod M) * y) : ℂ) := by
      rw [← AddChar.map_add_eq_mul]
      congr 2; push_cast; ring
    rw [← hstd2, hstd1, ← mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [Finset.sum_congr rfl fun y _ => hterm y, Finset.sum_comm]
  have hinner : ∀ j ∈ Finset.range M,
      ∑ y : ZMod M, ∑ k ∈ Finset.range M,
        Complex.exp (2 * Complex.I * ((j : ℂ) - k) * θ) *
          (ZMod.stdAddChar ((((k : ℤ) - j + r : ℤ) : ZMod M) * y) : ℂ) =
      (M : ℂ) * (if r ≤ j then Complex.exp (2 * Complex.I * r * θ)
        else Complex.exp (-(2 * Complex.I * ((M - r : ℕ) : ℂ) * θ))) := by
    intro j hj
    have hjlt : j < M := Finset.mem_range.mp hj
    rw [Finset.sum_comm]
    let k₀ : ℕ := if r ≤ j then j - r else j + M - r
    have hk₀_mem : k₀ ∈ Finset.range M := by
      rw [Finset.mem_range]; dsimp only [k₀]; split_ifs <;> omega
    have hk₀_zero : ((((k₀ : ℤ) - j + r : ℤ) : ZMod M)) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      dsimp only [k₀]
      split_ifs with hle
      · have h1 : ((j - r : ℕ) : ℤ) - j + r = 0 := by omega
        rw [h1]; exact dvd_zero _
      · have h1 : ((j + M - r : ℕ) : ℤ) - j + r = (M : ℤ) := by omega
        rw [h1]
    rw [Finset.sum_eq_single k₀]
    · simp only [hk₀_zero, zero_mul, AddChar.map_zero_eq_one, mul_one, Finset.sum_const,
        Finset.card_univ, ZMod.card, nsmul_eq_mul]
      congr 1
      dsimp only [k₀]
      split_ifs with hle
      · congr 1
        have h1 : ((j : ℂ) - ((j - r : ℕ) : ℂ)) = (r : ℂ) := by
          have : (j : ℕ) = (j - r) + r := by omega
          have hC : (j : ℂ) = ((j - r : ℕ) : ℂ) + (r : ℂ) := by exact_mod_cast this
          linear_combination hC
        rw [h1]
      · congr 1
        have h1 : ((j : ℂ) - ((j + M - r : ℕ) : ℂ)) = -((M - r : ℕ) : ℂ) := by
          have : (j + M - r : ℕ) = j + (M - r) := by omega
          have hC : ((j + M - r : ℕ) : ℂ) = (j : ℂ) + ((M - r : ℕ) : ℂ) := by exact_mod_cast this
          linear_combination -hC
        rw [h1]; ring
    · intro k hk hkk₀
      rw [← Finset.mul_sum]
      have hklt : k < M := Finset.mem_range.mp hk
      have hne : ((((k : ℤ) - j + r : ℤ) : ZMod M)) ≠ 0 := by
        intro h0
        have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
        obtain ⟨q, hq⟩ := hdvd
        have hMpos : (0 : ℤ) < (M : ℤ) := Nat.cast_pos.mpr (NeZero.pos M)
        have hlow : -(M : ℤ) < (k : ℤ) - j + r := by omega
        have hhigh : (k : ℤ) - j + r < 2 * (M : ℤ) := by omega
        have hq_ge : 0 ≤ q := by nlinarith
        have hq_le : q ≤ 1 := by nlinarith
        have hq_range : q = 0 ∨ q = 1 := by omega
        rcases hq_range with rfl | rfl
        · apply hkk₀; dsimp only [k₀]; split_ifs <;> omega
        · apply hkk₀; dsimp only [k₀]; split_ifs <;> omega
      have hchar : ∑ y : ZMod M,
          (ZMod.stdAddChar ((((k : ℤ) - j + r : ℤ) : ZMod M) * y) : ℂ) = 0 := by
        have hsum := AddChar.sum_mulShift ((((k : ℤ) - j + r : ℤ) : ZMod M))
          (ZMod.isPrimitive_stdAddChar M)
        have hne' : (k : ZMod M) - (j : ZMod M) + (r : ZMod M) ≠ 0 := by simpa using hne
        simpa [hne', mul_comm] using hsum
      rw [hchar, mul_zero]
    · intro h; exact absurd hk₀_mem h
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have hcard1 : (Finset.filter (fun j => r ≤ j) (Finset.range M)).card = M - r := by
    have hset : Finset.filter (fun j => r ≤ j) (Finset.range M) = Finset.Ico r M := by
      ext j; simp [Finset.mem_Ico]; omega
    rw [hset, Nat.card_Ico]
  have hcard2 : (Finset.filter (fun j => ¬ r ≤ j) (Finset.range M)).card = r := by
    have hset : Finset.filter (fun j => ¬ r ≤ j) (Finset.range M) = Finset.range r := by
      ext j; simp; omega
    rw [hset, Finset.card_range]
  rw [hcard1, hcard2]

/-- Exact real cosine Fourier moment of `qaeProb M θ` for any `1 ≤ r < M` and `θ : ℝ`:
`∑ y, qaeProb M θ y * cos(2π r y / M) = ((M - r)/M) cos(2 r θ) + (r/M) cos(2(M - r)θ)`. -/
theorem sum_qaeProb_mul_cos (M : ℕ) [NeZero M] (θ : ℝ) {r : ℕ} (hr1 : 1 ≤ r) (hrM : r < M) :
    ∑ y : ZMod M, qaeProb M θ y * Real.cos (2 * π * r * y.val / M) =
      (((M - r : ℕ) : ℝ) / M) * Real.cos (2 * r * θ) +
        ((r : ℝ) / M) * Real.cos (2 * ((M - r : ℕ) : ℝ) * θ) := by
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hre_sub : ∀ φ : ℝ,
      ∑ y : ZMod M, dirichletKernelSq M (φ - π * y.val / M) * Real.cos (2 * π * r * y.val / M) =
      (M : ℝ) * (((M - r : ℕ) : ℝ) * Real.cos (2 * r * φ) +
        (r : ℝ) * Real.cos (2 * ((M - r : ℕ) : ℝ) * φ)) := by
    intro φ
    have hC := congrArg Complex.re (sum_dirichletKernelSq_sub_mul_stdAddChar M φ hr1 hrM)
    have hstd_re : ∀ y : ZMod M,
        ((ZMod.stdAddChar ((r : ZMod M) * y) : ℂ)).re = Real.cos (2 * π * r * y.val / M) := by
      intro y
      rw [ZMod.stdAddChar_apply,
        show (r : ZMod M) * y = ((r * y.val : ℕ) : ZMod M) by simp,
        ZMod.toCircle_natCast]
      have harg : (2 : ℂ) * ↑π * Complex.I * ↑(r * y.val) / ↑M =
          ((2 * π * r * y.val / M : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [harg, Complex.exp_ofReal_mul_I_re]
    rw [Complex.re_sum] at hC
    have hLHS : ∑ y : ZMod M,
        ((dirichletKernelSq M (φ - π * y.val / M) : ℂ) *
          (ZMod.stdAddChar ((r : ZMod M) * y) : ℂ)).re =
        ∑ y : ZMod M, dirichletKernelSq M (φ - π * y.val / M) *
          Real.cos (2 * π * r * y.val / M) := by
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Complex.re_ofReal_mul, hstd_re y]
    have hexp1 : (Complex.exp (2 * Complex.I * r * φ)).re = Real.cos (2 * r * φ) := by
      rw [show 2 * Complex.I * (r : ℂ) * (φ : ℂ) = ((2 * r * φ : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_ofReal_mul_I_re]
    have hexp2 : (Complex.exp (-(2 * Complex.I * ((M - r : ℕ) : ℂ) * φ))).re =
        Real.cos (2 * ((M - r : ℕ) : ℝ) * φ) := by
      rw [show -(2 * Complex.I * ((M - r : ℕ) : ℂ) * (φ : ℂ)) =
          ((-(2 * ((M - r : ℕ) : ℝ) * φ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    rw [hLHS] at hC
    rw [hC]
    have hRHS : ((M : ℂ) * (((M - r : ℕ) : ℂ) * Complex.exp (2 * Complex.I * r * φ) +
        (r : ℂ) * Complex.exp (-(2 * Complex.I * ((M - r : ℕ) : ℂ) * φ)))).re =
      (M : ℝ) * (((M - r : ℕ) : ℝ) * Real.cos (2 * r * φ) +
        (r : ℝ) * Real.cos (2 * ((M - r : ℕ) : ℝ) * φ)) := by
      simp only [Complex.mul_re, Complex.add_re, Complex.natCast_re, Complex.natCast_im,
        zero_mul, sub_zero, hexp1, hexp2]
    exact hRHS
  have hre_add : ∑ y : ZMod M,
      dirichletKernelSq M (θ + π * y.val / M) * Real.cos (2 * π * r * y.val / M) =
      (M : ℝ) * (((M - r : ℕ) : ℝ) * Real.cos (2 * r * θ) +
        (r : ℝ) * Real.cos (2 * ((M - r : ℕ) : ℝ) * θ)) := by
    have h := hre_sub (-θ)
    simp only [mul_neg, Real.cos_neg] at h
    convert h using 1
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← dirichletKernelSq_neg]
    congr 2; ring
  rw [sum_qaeProb_mul, hre_sub θ, hre_add]
  field_simp [hMne]
  ring

/-- Exact closed-form expectation of the single-shot QAE estimator `sin²(π Y / M)` for `M ≥ 2`. -/
theorem integral_qaeEstimator (M : ℕ) [NeZero M] (hM : 2 ≤ M) (θ : ℝ) :
    ∫ y, qaeEstimator M y ∂(qaeProbPMF M θ).toMeasure =
      (1 - ((((M - 1 : ℕ) : ℝ) / M) * Real.cos (2 * θ) +
        ((1 : ℝ) / M) * Real.cos (2 * ((M - 1 : ℕ) : ℝ) * θ))) / 2 := by
  rw [integral_qaeProbPMF]
  have hsum : ∑ y : ZMod M, qaeProb M θ y * qaeEstimator M y =
      ((∑ y : ZMod M, qaeProb M θ y) -
        ∑ y : ZMod M, qaeProb M θ y * Real.cos (2 * π * (1 : ℕ) * y.val / M)) / 2 := by
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [qaeEstimator_eq_one_sub_cos_div_two M y]; ring
  rw [hsum, sum_qaeProb_eq_one, sum_qaeProb_mul_cos M θ le_rfl (by omega)]
  simp

/-- Exact closed-form variance of the single-shot QAE estimator `sin²(π Y / M)` for `M ≥ 3`. -/
theorem variance_qaeEstimator (M : ℕ) [NeZero M] (hM : 3 ≤ M) (θ : ℝ) :
    let c₁ := (((M - 1 : ℕ) : ℝ) / M) * Real.cos (2 * θ) +
        ((1 : ℝ) / M) * Real.cos (2 * ((M - 1 : ℕ) : ℝ) * θ)
    let c₂ := (((M - 2 : ℕ) : ℝ) / M) * Real.cos (4 * θ) +
        ((2 : ℝ) / M) * Real.cos (2 * ((M - 2 : ℕ) : ℝ) * θ)
    variance (qaeEstimator M) (qaeProbPMF M θ).toMeasure =
      (1 + c₂ - 2 * c₁ ^ 2) / 8 := by
  intro c₁ c₂
  rw [variance_qaeProbPMF]
  have h1 : ∑ y : ZMod M, qaeProb M θ y * qaeEstimator M y = (1 - c₁) / 2 := by
    rw [← integral_qaeProbPMF, integral_qaeEstimator M (by omega) θ]
  have hsq : ∀ y : ZMod M,
      qaeEstimator M y ^ 2 =
        (3 - 4 * Real.cos (2 * π * (1 : ℕ) * y.val / M) +
          Real.cos (2 * π * (2 : ℕ) * y.val / M)) / 8 := by
    intro y
    have hc1 := qaeEstimator_eq_one_sub_cos_div_two M y
    have hc2 : Real.cos (2 * π * (2 : ℕ) * y.val / M) =
        2 * Real.cos (2 * π * (1 : ℕ) * y.val / M) ^ 2 - 1 := by
      have h := Real.cos_two_mul (2 * π * (1 : ℕ) * y.val / M)
      have h2 : 2 * (2 * π * (1 : ℕ) * y.val / M) = 2 * π * (2 : ℕ) * y.val / M := by
        push_cast; ring
      rw [h2] at h
      exact h
    rw [hc1]
    nlinarith [hc2]
  have hm1 : ∑ y : ZMod M, qaeProb M θ y * Real.cos (2 * π * (1 : ℕ) * y.val / M) = c₁ := by
    simpa [c₁] using sum_qaeProb_mul_cos M θ le_rfl (by omega)
  have hm2 : ∑ y : ZMod M, qaeProb M θ y * Real.cos (2 * π * (2 : ℕ) * y.val / M) = c₂ := by
    have h := sum_qaeProb_mul_cos M θ (r := 2) (by omega) (by omega)
    rw [show (2 : ℝ) * ((2 : ℕ) : ℝ) * θ = 4 * θ by push_cast; ring] at h
    simpa [c₂] using h
  have h2 : ∑ y : ZMod M, qaeProb M θ y * qaeEstimator M y ^ 2 = (3 - 4 * c₁ + c₂) / 8 := by
    have hsplit : ∑ y : ZMod M, qaeProb M θ y * qaeEstimator M y ^ 2 =
        (3 * (∑ y : ZMod M, qaeProb M θ y) -
          4 * (∑ y : ZMod M, qaeProb M θ y * Real.cos (2 * π * (1 : ℕ) * y.val / M)) +
          (∑ y : ZMod M, qaeProb M θ y * Real.cos (2 * π * (2 : ℕ) * y.val / M))) / 8 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
        Finset.sum_div]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [hsq y]; ring
    rw [hsplit, sum_qaeProb_eq_one, hm1, hm2]; ring
  rw [h1, h2]; ring

/-- At `a = 3/4` (`θ = π/3`), for every `M ≥ 3` with `M % 3 = 2` (in particular every odd power
of two `M = 2^(2k+1)` with `k ≥ 1`), the single-shot QAE estimator is *strictly unbiased*
(`E[ã] = 3/4`) yet has exact variance `3 / (8 M)`. -/
theorem qaeEstimator_three_quarters_exact {M : ℕ} [NeZero M] (hM : 3 ≤ M) (hmod : M % 3 = 2) :
    ∫ y, qaeEstimator M y ∂(qaeProbPMF M (π / 3)).toMeasure = 3 / 4 ∧
      variance (qaeEstimator M) (qaeProbPMF M (π / 3)).toMeasure = 3 / (8 * (M : ℝ)) := by
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hq : ∃ q : ℕ, M = 3 * q + 2 := ⟨M / 3, by omega⟩
  obtain ⟨q, hMq⟩ := hq
  have hcos2 : Real.cos (2 * (π / 3)) = -(1 / 2) := by
    rw [show 2 * (π / 3) = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  have hcos4 : Real.cos (4 * (π / 3)) = -(1 / 2) := by
    rw [show 4 * (π / 3) = π / 3 + π by ring, Real.cos_add_pi, Real.cos_pi_div_three]
  have hcos_m1 : Real.cos (2 * ((M - 1 : ℕ) : ℝ) * (π / 3)) = -(1 / 2) := by
    have h1 : M - 1 = 3 * q + 1 := by omega
    rw [h1]
    have harg : 2 * (((3 * q + 1 : ℕ) : ℝ)) * (π / 3) = 2 * (π / 3) + (q : ℕ) * (2 * π) := by
      push_cast; ring
    rw [harg, Real.cos_add_nat_mul_two_pi, hcos2]
  have hcos_m2 : Real.cos (2 * ((M - 2 : ℕ) : ℝ) * (π / 3)) = 1 := by
    have h2 : M - 2 = 3 * q := by omega
    rw [h2]
    have harg : 2 * (((3 * q : ℕ) : ℝ)) * (π / 3) = 0 + (q : ℕ) * (2 * π) := by
      push_cast; ring
    rw [harg, Real.cos_add_nat_mul_two_pi, Real.cos_zero]
  have hcast1 : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
    simpa using (Nat.cast_sub (by omega : 1 ≤ M) (R := ℝ))
  have hcast2 : ((M - 2 : ℕ) : ℝ) = (M : ℝ) - 2 := by
    simpa using (Nat.cast_sub (by omega : 2 ≤ M) (R := ℝ))
  have hc1 : (((M - 1 : ℕ) : ℝ) / M) * Real.cos (2 * (π / 3)) +
      ((1 : ℝ) / M) * Real.cos (2 * ((M - 1 : ℕ) : ℝ) * (π / 3)) = -(1 / 2) := by
    rw [hcos2, hcos_m1, hcast1]; field_simp [hMne]; ring
  have hc2 : (((M - 2 : ℕ) : ℝ) / M) * Real.cos (4 * (π / 3)) +
      ((2 : ℝ) / M) * Real.cos (2 * ((M - 2 : ℕ) : ℝ) * (π / 3)) = -(1 / 2) + 3 / (M : ℝ) := by
    rw [hcos4, hcos_m2, hcast2]; field_simp [hMne]; ring
  constructor
  · rw [integral_qaeEstimator M (by omega) (π / 3), hc1]; norm_num
  · have hvar := variance_qaeEstimator M hM (π / 3)
    dsimp only at hvar
    rw [hvar, hc1, hc2]
    field_simp [hMne]; ring

private lemma two_pow_odd_mod_three (k : ℕ) : 2 ^ (2 * k + 1) % 3 = 2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have : 2 ^ (2 * (k + 1) + 1) = 4 * 2 ^ (2 * k + 1) := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add]; ring
    rw [this]
    omega

/-- **Formalization Note 3 (Disproof of literal unconditional Theorem 4.1 `eq:grad_var`)**
(`main.tex:566-572`): at `a = 3/4` (realized by the single-qubit QAE circuit `ryGate (π/3)`),
for every `k ≥ 1` and `M = 2^(2k+1)`, the single-shot QAE estimator is unbiased (`E[ã] = 3/4`),
its unconditional gradient variance equals `3 dμ² / (2 M)`, and consequently for any `dμ ≠ 0`
the unconditional single-shot QAE gradient variance is *not* `O(1 / M²)`. -/
theorem unconditional_qae_grad_variance_not_isBigO_inv_sq {dμ : ℝ} (hdμ : dμ ≠ 0) (c : ℝ) :
    (∀ k : ℕ, 1 ≤ k →
      let M := 2 ^ (2 * k + 1)
      have : NeZero M := ⟨by positivity⟩
      ∫ y, qaeEstimator M y ∂(qaeOutcomePMF M (ryGate (π / 3)) false (· = true)).toMeasure =
          3 / 4 ∧
        variance (stochasticGrad dμ c (qaeEstimator M))
          (qaeOutcomePMF M (ryGate (π / 3)) false (· = true)).toMeasure =
          3 * dμ ^ 2 / (2 * (M : ℝ))) ∧
    ¬ ((fun M : ℕ =>
          if hM : M = 0 then (0 : ℝ)
          else
            have : NeZero M := ⟨hM⟩
            variance (stochasticGrad dμ c (qaeEstimator M))
              (qaeOutcomePMF M (ryGate (π / 3)) false (· = true)).toMeasure)
        =O[atTop] (fun M : ℕ => ((M : ℝ) ^ 2)⁻¹)) := by
  have ha_sin : goodAmplitude (fun b : Bool => b = true)
      (unitaryEquiv (ryGate (π / 3)) (ket false)) = Real.sin (π / 3) ^ 2 :=
    goodAmplitude_ryGate (π / 3)
  have ha : goodAmplitude (fun b : Bool => b = true)
      (unitaryEquiv (ryGate (π / 3)) (ket false)) = 3 / 4 := by
    rw [ha_sin, Real.sin_pi_div_three, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have ha0 : 0 < goodAmplitude (fun b : Bool => b = true)
      (unitaryEquiv (ryGate (π / 3)) (ket false)) := by linarith
  have ha1 : goodAmplitude (fun b : Bool => b = true)
      (unitaryEquiv (ryGate (π / 3)) (ket false)) < 1 := by linarith
  have hθ : qaeAngle (goodAmplitude (fun b : Bool => b = true)
      (unitaryEquiv (ryGate (π / 3)) (ket false))) = π / 3 := by
    rw [ha_sin]
    exact qaeAngle_sin_sq (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hExact : ∀ k : ℕ, 1 ≤ k →
      let M := 2 ^ (2 * k + 1)
      have : NeZero M := ⟨by positivity⟩
      ∫ y, qaeEstimator M y ∂(qaeOutcomePMF M (ryGate (π / 3)) false (· = true)).toMeasure =
          3 / 4 ∧
        variance (stochasticGrad dμ c (qaeEstimator M))
          (qaeOutcomePMF M (ryGate (π / 3)) false (· = true)).toMeasure =
          3 * dμ ^ 2 / (2 * (M : ℝ)) := by
    intro k hk M
    have : NeZero M := ⟨by positivity⟩
    have hM3 : 3 ≤ M := by
      have hpow : 8 ≤ M := by
        calc 8 = 2 ^ 3 := by norm_num
          _ ≤ 2 ^ (2 * k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hpmf : qaeOutcomePMF M (ryGate (π / 3)) false (· = true) = qaeProbPMF M (π / 3) := by
      rw [qaeOutcomePMF_eq_qaeProbPMF M (ryGate (π / 3)) false (· = true) ha0 ha1, hθ]
    have ⟨hInt, hVar⟩ := qaeEstimator_three_quarters_exact (M := M) hM3 (two_pow_odd_mod_three k)
    refine ⟨by rw [hpmf]; exact hInt, ?_⟩
    rw [hpmf, variance_stochasticGrad_estimator dμ c Measurable.of_discrete.aestronglyMeasurable,
      hVar]
    ring
  refine ⟨hExact, ?_⟩
  intro hBigO
  rw [Asymptotics.isBigO_iff] at hBigO
  obtain ⟨C, hC⟩ := hBigO
  rw [Filter.eventually_atTop] at hC
  obtain ⟨N₀, hN₀⟩ := hC
  have hdμ_pos : 0 < dμ ^ 2 := sq_pos_of_ne_zero hdμ
  obtain ⟨k, hk⟩ := exists_nat_gt (max (max N₀ 1 : ℝ) (2 * |C| / (3 * dμ ^ 2)))
  have hk1 : 1 ≤ k := by
    have : (1 : ℝ) < k := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hk
    exact_mod_cast this.le
  set M := 2 ^ (2 * k + 1)
  have hM_gt_k : k < M := lt_of_lt_of_le (by omega : k < 2 * k + 1) Nat.lt_two_pow_self.le
  have hM_ge_N₀ : N₀ ≤ M := by
    have : (N₀ : ℝ) < k := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hk
    have : N₀ < k := by exact_mod_cast this
    omega
  have hMne0 : M ≠ 0 := by positivity
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hMne0)
  have hspec := hN₀ M hM_ge_N₀
  simp only [hMne0, ↓reduceDIte] at hspec
  have hvarM := (hExact k hk1).2
  rw [hvarM] at hspec
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity)] at hspec
  have hM_le_C : (M : ℝ) ≤ 2 * |C| / (3 * dμ ^ 2) := by
    have h1 : 3 * dμ ^ 2 / (2 * (M : ℝ)) ≤ |C| * ((M : ℝ) ^ 2)⁻¹ :=
      hspec.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
    have h2 : 3 * dμ ^ 2 * (M : ℝ) ≤ 2 * |C| := by
      have hmul := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 2 * (M : ℝ) ^ 2)
      have hL : 3 * dμ ^ 2 / (2 * (M : ℝ)) * (2 * (M : ℝ) ^ 2) = 3 * dμ ^ 2 * (M : ℝ) := by
        field_simp [hMpos.ne']
      have hR : |C| * ((M : ℝ) ^ 2)⁻¹ * (2 * (M : ℝ) ^ 2) = 2 * |C| := by
        field_simp [hMpos.ne']
      linarith
    exact (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hgt : 2 * |C| / (3 * dμ ^ 2) < (M : ℝ) := by
    have hk_gt : 2 * |C| / (3 * dμ ^ 2) < (k : ℝ) := lt_of_le_of_lt (le_max_right _ _) hk
    have hk_lt_M : (k : ℝ) < (M : ℝ) := by exact_mod_cast hM_gt_k
    linarith
  linarith

/-- **Formalization Note 3 (Disproof of literal unconditional Corollary 4.2)**
(`main.tex:592-603`): at `a = 3/4` and equal oracle budget `N = M = 2^(2k+1)` (`k ≥ 1`), the
ratio of Bernoulli MC gradient variance to unconditional single-shot QAE gradient variance equals
`1/2` identically — constant and bounded rather than unbounded and growing linearly with `N`. -/
theorem unconditional_qae_speedup_ratio_eq_half {dμ : ℝ} (hdμ : dμ ≠ 0) (c : ℝ)
    {k : ℕ} (hk : 1 ≤ k) :
    let N := 2 ^ (2 * k + 1)
    have : NeZero N := ⟨by positivity⟩
    let p : I := ⟨3 / 4, by norm_num, by norm_num⟩
    variance (stochasticGrad dμ c (bernoulliSampleMean N)) (bernoulliProdMeasure N p) /
      variance (stochasticGrad dμ c (qaeEstimator N))
        (qaeOutcomePMF N (ryGate (π / 3)) false (· = true)).toMeasure = 1 / 2 := by
  intro N _ p
  have hNpos : 0 < N := by positivity
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
  have hMC := variance_stochasticGrad_mc_bernoulli hNpos dμ c p
  have hQAE := (unconditional_qae_grad_variance_not_isBigO_inv_sq hdμ c).1 k hk
  rw [hMC, hQAE.2]
  have hdμ2 : dμ ^ 2 ≠ 0 := pow_ne_zero 2 hdμ
  change 4 * dμ ^ 2 * ((3 / 4 : ℝ) * (1 - 3 / 4)) / (N : ℝ) / (3 * dμ ^ 2 / (2 * (N : ℝ))) = 1 / 2
  field_simp [hNne, hdμ2]
  ring

end ExactQAEMoments

section RepairedGradientTheoremAndSpeedup

/-- The QAE counting-register distribution conditioned on the high-probability bracketing event
`qaeGoodOutcomes M θ` (which has probability `≥ 8 / π² > 0.81`). -/
noncomputable def qaeCondMeasure {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : ℕ) [NeZero M] (A : unitaryGroup κ ℂ) (s₀ : κ)
    (good : κ → Prop) [DecidablePred good] : Measure (ZMod M) :=
  let θ := qaeAngle (goodAmplitude good (unitaryEquiv A (ket s₀)))
  ((qaeOutcomePMF M A s₀ good).toMeasure)[| (qaeGoodOutcomes M θ : Set (ZMod M))]

/-- High-probability QAE squared gradient error bound `4 dμ² (qaeErrorBound M a)²`. -/
noncomputable def qaeGradSqErrorBound (M : ℕ) (dμ a : ℝ) : ℝ :=
  4 * dμ ^ 2 * qaeErrorBound M a ^ 2

private lemma qaeGoodOutcomes_measure_ne_zero {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : ℕ) [NeZero M] (A : unitaryGroup κ ℂ) (s₀ : κ)
    (good : κ → Prop) [DecidablePred good]
    (ha0 : 0 < goodAmplitude good (unitaryEquiv A (ket s₀)))
    (ha1 : goodAmplitude good (unitaryEquiv A (ket s₀)) < 1) :
    (qaeOutcomePMF M A s₀ good).toMeasure
      (qaeGoodOutcomes M (qaeAngle (goodAmplitude good (unitaryEquiv A (ket s₀)))) :
        Set (ZMod M)) ≠ 0 := by
  have hge := qaeOutcomePMF_goodOutcomes_ge M A s₀ good ha0 ha1
  rw [← PMF.toMeasure_apply_eq_toOuterMeasure_apply _ MeasurableSet.of_discrete] at hge
  have hpos : (0 : ENNReal) < ENNReal.ofReal (8 / π ^ 2) :=
    ENNReal.ofReal_pos.mpr (by positivity)
  exact (lt_of_lt_of_le hpos hge).ne'

/-- Conditioned on `qaeGoodOutcomes M θ`, `qaeCondMeasure` is a probability measure. -/
theorem isProbabilityMeasure_qaeCondMeasure {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : ℕ) [NeZero M] (A : unitaryGroup κ ℂ) (s₀ : κ)
    (good : κ → Prop) [DecidablePred good]
    (ha0 : 0 < goodAmplitude good (unitaryEquiv A (ket s₀)))
    (ha1 : goodAmplitude good (unitaryEquiv A (ket s₀)) < 1) :
    IsProbabilityMeasure (qaeCondMeasure M A s₀ good) :=
  cond_isProbabilityMeasure (qaeGoodOutcomes_measure_ne_zero M A s₀ good ha0 ha1)

/-- Conditional variance of `qaeEstimator M` given `Y ∈ qaeGoodOutcomes M θ` is bounded by
`qaeErrorBound M a ^ 2`. -/
theorem variance_qaeEstimator_cond_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : ℕ) [NeZero M] (A : unitaryGroup κ ℂ) (s₀ : κ)
    (good : κ → Prop) [DecidablePred good]
    (ha0 : 0 < goodAmplitude good (unitaryEquiv A (ket s₀)))
    (ha1 : goodAmplitude good (unitaryEquiv A (ket s₀)) < 1) :
    variance (qaeEstimator M) (qaeCondMeasure M A s₀ good) ≤
      qaeErrorBound M (goodAmplitude good (unitaryEquiv A (ket s₀))) ^ 2 := by
  set a := goodAmplitude good (unitaryEquiv A (ket s₀))
  set θ := qaeAngle a
  set ν := qaeCondMeasure M A s₀ good
  have : IsProbabilityMeasure ν :=
    isProbabilityMeasure_qaeCondMeasure M A s₀ good ha0 ha1
  have h1 : variance (qaeEstimator M) ν = variance (fun y => qaeEstimator M y - a) ν :=
    (variance_sub_const Measurable.of_discrete.aestronglyMeasurable a).symm
  have h2 : variance (fun y => qaeEstimator M y - a) ν ≤
      ∫ y, (qaeEstimator M y - a) ^ 2 ∂ν := by
    simpa [Pi.pow_apply] using
      variance_le_expectation_sq (μ := ν) (X := fun y => qaeEstimator M y - a)
        Measurable.of_discrete.aestronglyMeasurable
  have hae : ∀ᵐ y ∂ν, (qaeEstimator M y - a) ^ 2 ≤ qaeErrorBound M a ^ 2 := by
    have hmem : ∀ᵐ y ∂ν, y ∈ (qaeGoodOutcomes M θ : Set (ZMod M)) :=
      ae_cond_mem MeasurableSet.of_discrete
    filter_upwards [hmem] with y hy
    have hbd : |a - qaeEstimator M y| ≤ qaeErrorBound M a :=
      qae_error_bound M ha0 ha1 hy
    rw [abs_sub_comm] at hbd
    rw [← sq_abs (qaeEstimator M y - a)]
    exact pow_le_pow_left₀ (abs_nonneg _) hbd 2
  have h3 : ∫ y, (qaeEstimator M y - a) ^ 2 ∂ν ≤ qaeErrorBound M a ^ 2 := by
    calc ∫ y, (qaeEstimator M y - a) ^ 2 ∂ν
        ≤ ∫ _y, qaeErrorBound M a ^ 2 ∂ν :=
          integral_mono_ae Integrable.of_finite (integrable_const _) hae
      _ = qaeErrorBound M a ^ 2 := by rw [integral_const, probReal_univ, one_smul]
  linarith

/-- **Repaired Theorem 4.1, Part 3 (`eq:grad_var`, finite-`M` conditional variance bound,
`main.tex:566-572`)**: conditioned on the high-probability good event `Y ∈ qaeGoodOutcomes M θ`
(probability `≥ 8 / π²`), the QAE stochastic gradient variance is at most
`4 dμ² (qaeErrorBound M a)²`. -/
theorem variance_stochasticGrad_qae_cond_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : ℕ) [NeZero M] (A : unitaryGroup κ ℂ) (s₀ : κ)
    (good : κ → Prop) [DecidablePred good]
    (ha0 : 0 < goodAmplitude good (unitaryEquiv A (ket s₀)))
    (ha1 : goodAmplitude good (unitaryEquiv A (ket s₀)) < 1) (dμ c : ℝ) :
    variance (stochasticGrad dμ c (qaeEstimator M)) (qaeCondMeasure M A s₀ good) ≤
      qaeGradSqErrorBound M dμ (goodAmplitude good (unitaryEquiv A (ket s₀))) := by
  have : IsProbabilityMeasure (qaeCondMeasure M A s₀ good) :=
    isProbabilityMeasure_qaeCondMeasure M A s₀ good ha0 ha1
  rw [variance_stochasticGrad_estimator dμ c Measurable.of_discrete.aestronglyMeasurable]
  unfold qaeGradSqErrorBound
  exact mul_le_mul_of_nonneg_left
    (variance_qaeEstimator_cond_le M A s₀ good ha0 ha1) (by positivity)

/-- **Repaired Theorem 4.1, Part 3 (`eq:grad_var`, asymptotic `O(1 / M²)` form,
`main.tex:566-572`)**: conditioned on the high-probability good event `Y ∈ qaeGoodOutcomes M θ`
(which holds with probability `≥ 8 / π² > 0.81`), the QAE gradient variance is `O(1 / M²)`. -/
theorem isBigO_variance_stochasticGrad_qae_cond {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : unitaryGroup κ ℂ) (s₀ : κ) (good : κ → Prop) [DecidablePred good]
    (ha0 : 0 < goodAmplitude good (unitaryEquiv A (ket s₀)))
    (ha1 : goodAmplitude good (unitaryEquiv A (ket s₀)) < 1) (dμ c : ℝ) :
    (fun M : ℕ =>
        if hM : M = 0 then (0 : ℝ)
        else
          have : NeZero M := ⟨hM⟩
          variance (stochasticGrad dμ c (qaeEstimator M)) (qaeCondMeasure M A s₀ good))
      =O[atTop] (fun M : ℕ => ((M : ℝ) ^ 2)⁻¹) := by
  set a := goodAmplitude good (unitaryEquiv A (ket s₀))
  have hErrSq : (fun M : ℕ => qaeErrorBound M a ^ 2) =O[atTop] (fun M : ℕ => ((M : ℝ) ^ 2)⁻¹) := by
    have h1 := (isBigO_qaeErrorBound a).pow 2
    simpa [inv_pow] using h1
  have hBnd : (fun M : ℕ => qaeGradSqErrorBound M dμ a) =O[atTop]
      (fun M : ℕ => ((M : ℝ) ^ 2)⁻¹) := by
    unfold qaeGradSqErrorBound
    exact hErrSq.const_mul_left (4 * dμ ^ 2)
  refine IsBigO.trans ?_ hBnd
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop 1] with M hM
  have hMne : M ≠ 0 := by omega
  have : NeZero M := ⟨hMne⟩
  simp only [hMne, ↓reduceDIte]
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (variance_nonneg _ _), abs_of_nonneg (by unfold qaeGradSqErrorBound; positivity)]
  exact variance_stochasticGrad_qae_cond_le M A s₀ good ha0 ha1 dμ c

/-- **High-probability / median squared gradient error bound** (`main.tex:566-572, 648-658, 790`):
with probability at least `8 / π² > 0.81 > 1/2`, the squared error of the QAE stochastic gradient
satisfies `(∇_θ L̂ - ∇_θ L)² ≤ 4 dμ² (qaeErrorBound M a)² = O(1 / M²)`. -/
theorem qae_high_prob_grad_sq_error {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : ℕ) [NeZero M] (A : unitaryGroup κ ℂ) (s₀ : κ)
    (good : κ → Prop) [DecidablePred good]
    (ha0 : 0 < goodAmplitude good (unitaryEquiv A (ket s₀)))
    (ha1 : goodAmplitude good (unitaryEquiv A (ket s₀)) < 1) (dμ c : ℝ) :
    let a := goodAmplitude good (unitaryEquiv A (ket s₀))
    ENNReal.ofReal (8 / π ^ 2) ≤
      (qaeOutcomePMF M A s₀ good).toOuterMeasure
        {y : ZMod M |
          (stochasticGrad dμ c (qaeEstimator M) y - 2 * (a - c) * dμ) ^ 2 ≤
            qaeGradSqErrorBound M dμ a} := by
  intro a
  refine (qae_error_bound_high_prob M A s₀ good ha0 ha1).trans ?_
  refine (qaeOutcomePMF M A s₀ good).toOuterMeasure.mono ?_
  intro y hy
  change (stochasticGrad dμ c (qaeEstimator M) y - 2 * (a - c) * dμ) ^ 2 ≤
      qaeGradSqErrorBound M dμ a
  have hdiff : stochasticGrad dμ c (qaeEstimator M) y - 2 * (a - c) * dμ =
      (2 * dμ) * (qaeEstimator M y - a) := by
    unfold stochasticGrad; ring
  rw [hdiff, mul_pow]
  unfold qaeGradSqErrorBound
  have hsq : (qaeEstimator M y - a) ^ 2 ≤ qaeErrorBound M a ^ 2 := by
    rw [← sq_abs, abs_sub_comm]
    exact pow_le_pow_left₀ (abs_nonneg _) hy 2
  have h4 : (2 * dμ) ^ 2 = 4 * dμ ^ 2 := by ring
  rw [h4]
  exact mul_le_mul_of_nonneg_left hsq (by positivity)

/-- **Repaired Corollary 4.2 (Linear lower bound on conditional variance speedup ratio)**
(`cor:speedup`, `main.tex:592-603`): for equal oracle cost `N = M ≥ 1`, `a ∈ (0, 1)`, `dμ ≠ 0`,
whenever the conditional QAE gradient variance is positive, the ratio of Bernoulli MC gradient
variance to conditional QAE gradient variance grows at least linearly with `N`. -/
theorem qae_cond_speedup_linear_lower_bound {κ : Type*} [Fintype κ] [DecidableEq κ]
    (N : ℕ) [NeZero N] (A : unitaryGroup κ ℂ) (s₀ : κ)
    (good : κ → Prop) [DecidablePred good]
    (ha0 : 0 < goodAmplitude good (unitaryEquiv A (ket s₀)))
    (ha1 : goodAmplitude good (unitaryEquiv A (ket s₀)) < 1) {dμ : ℝ} (hdμ : dμ ≠ 0) (c : ℝ)
    (hpos : 0 < variance (stochasticGrad dμ c (qaeEstimator N)) (qaeCondMeasure N A s₀ good)) :
    let a := goodAmplitude good (unitaryEquiv A (ket s₀))
    let p : I := ⟨a, ha0.le, ha1.le⟩
    (a * (1 - a) * N) / (2 * π * Real.sqrt (a * (1 - a)) + π ^ 2 / N) ^ 2 ≤
      variance (stochasticGrad dμ c (bernoulliSampleMean N)) (bernoulliProdMeasure N p) /
        variance (stochasticGrad dμ c (qaeEstimator N)) (qaeCondMeasure N A s₀ good) := by
  intro a p
  have hNpos : 0 < N := NeZero.pos N
  have hNreal : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
  have hNne : (N : ℝ) ≠ 0 := hNreal.ne'
  have hdμ2 : (0 : ℝ) < dμ ^ 2 := sq_pos_of_ne_zero hdμ
  have hMC := variance_stochasticGrad_mc_bernoulli hNpos dμ c p
  have hQAE := variance_stochasticGrad_qae_cond_le N A s₀ good ha0 ha1 dμ c
  have hEq : (a * (1 - a) * N) / (2 * π * Real.sqrt (a * (1 - a)) + π ^ 2 / N) ^ 2 =
      (4 * dμ ^ 2 * (a * (1 - a)) / N) / qaeGradSqErrorBound N dμ a := by
    unfold qaeGradSqErrorBound
    rw [qaeErrorBound_eq_div (NeZero.ne N) a, div_pow]
    have hsqrt_pos : 0 < 2 * π * Real.sqrt (a * (1 - a)) + π ^ 2 / N := by
      have : 0 < a * (1 - a) := mul_pos ha0 (sub_pos.mpr ha1)
      positivity
    have hden1 : (2 * π * Real.sqrt (a * (1 - a)) + π ^ 2 / N) ≠ 0 := hsqrt_pos.ne'
    field_simp [hNne, hden1, hdμ2.ne']
  rw [hEq, hMC]
  have hMC_nn : 0 ≤ 4 * dμ ^ 2 * ((p : ℝ) * (1 - p)) / N := by
    have ha_prod : 0 < a * (1 - a) := mul_pos ha0 (sub_pos.mpr ha1)
    change 0 ≤ 4 * dμ ^ 2 * (a * (1 - a)) / N
    positivity
  exact div_le_div_of_nonneg_left hMC_nn hpos hQAE

/-- **Repaired Corollary 4.2 (`Θ(N)` scaling of the MC-variance to QAE-bound ratio)**
(`cor:speedup`, `main.tex:592-603`): for `a ∈ (0, 1)` and `dμ ≠ 0`, the ratio of Bernoulli MC
gradient variance to the high-probability QAE squared gradient error bound `qaeGradSqErrorBound`
is `Θ(N)` (both `O(N)` and `Ω(N)`). -/
theorem qae_bound_speedup_ratio_isTheta {p : I} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {dμ : ℝ} (hdμ : dμ ≠ 0) (c : ℝ) :
    (fun N : ℕ =>
        variance (stochasticGrad dμ c (bernoulliSampleMean N)) (bernoulliProdMeasure N p) /
          qaeGradSqErrorBound N dμ p)
      =Θ[atTop] (fun N : ℕ => (N : ℝ)) := by
  set a : ℝ := (p : ℝ)
  have ha_prod : 0 < a * (1 - a) := mul_pos hp0 (sub_pos.mpr hp1)
  have hdμ2 : 0 < dμ ^ 2 := sq_pos_of_ne_zero hdμ
  have hformula : ∀ N : ℕ, 1 ≤ N →
      variance (stochasticGrad dμ c (bernoulliSampleMean N)) (bernoulliProdMeasure N p) /
        qaeGradSqErrorBound N dμ p =
      (a * (1 - a) * N) / (2 * π * Real.sqrt (a * (1 - a)) + π ^ 2 / N) ^ 2 := by
    intro N hN
    have hNpos : 0 < N := Nat.succ_le_iff.mp hN
    have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
    rw [variance_stochasticGrad_mc_bernoulli hNpos dμ c p]
    unfold qaeGradSqErrorBound
    rw [qaeErrorBound_eq_div hNpos.ne' a, div_pow]
    have hden_ne : (2 * π * Real.sqrt (a * (1 - a)) + π ^ 2 / N) ≠ 0 := by positivity
    change 4 * dμ ^ 2 * (a * (1 - a)) / ↑N /
        (4 * dμ ^ 2 * ((2 * π * Real.sqrt (a * (1 - a)) + π ^ 2 / ↑N) ^ 2 / ↑N ^ 2)) = _
    field_simp [hNne, hden_ne, hdμ2.ne']
  constructor
  · -- Upper bound `O(N)`
    refine IsBigO.of_bound ((4 * π ^ 2)⁻¹) ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [hformula N hN]
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hN)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      abs_of_nonneg hNpos.le]
    have hden_lb :
        4 * π ^ 2 * (a * (1 - a)) ≤ (2 * π * Real.sqrt (a * (1 - a)) + π ^ 2 / N) ^ 2 := by
      have h1 : 2 * π * Real.sqrt (a * (1 - a)) ≤ 2 * π * Real.sqrt (a * (1 - a)) + π ^ 2 / N := by
        linarith [show (0 : ℝ) ≤ π ^ 2 / N by positivity]
      have h2 := pow_le_pow_left₀ (by positivity) h1 2
      have h3 : (2 * π * Real.sqrt (a * (1 - a))) ^ 2 = 4 * π ^ 2 * (a * (1 - a)) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt ha_prod.le]; ring
      rw [h3] at h2
      exact h2
    have hden_pos : 0 < (2 * π * Real.sqrt (a * (1 - a)) + π ^ 2 / N) ^ 2 := by positivity
    rw [div_le_iff₀ hden_pos]
    calc a * (1 - a) * (N : ℝ) = (4 * π ^ 2)⁻¹ * (N : ℝ) * (4 * π ^ 2 * (a * (1 - a))) := by
          field_simp [Real.pi_pos.ne']
      _ ≤ (4 * π ^ 2)⁻¹ * (N : ℝ) * (2 * π * Real.sqrt (a * (1 - a)) + π ^ 2 / N) ^ 2 := by
          gcongr
  · -- Lower bound `Ω(N)`
    set C : ℝ := (2 * π * Real.sqrt (a * (1 - a)) + π ^ 2) ^ 2 / (a * (1 - a))
    refine IsBigO.of_bound C ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [hformula N hN]
    have hNge1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hNpos : (0 : ℝ) < N := by linarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hNpos.le,
      abs_of_nonneg (by positivity)]
    have hden_ub : (2 * π * Real.sqrt (a * (1 - a)) + π ^ 2 / N) ^ 2 ≤
        (2 * π * Real.sqrt (a * (1 - a)) + π ^ 2) ^ 2 := by
      have h1 : π ^ 2 / (N : ℝ) ≤ π ^ 2 := div_le_self (by positivity) hNge1
      exact pow_le_pow_left₀ (by positivity) (by linarith) 2
    have hden_pos : 0 < (2 * π * Real.sqrt (a * (1 - a)) + π ^ 2 / N) ^ 2 := by positivity
    have hmul : (N : ℝ) * (2 * π * Real.sqrt (a * (1 - a)) + π ^ 2 / N) ^ 2 ≤
        C * (a * (1 - a) * N) := by
      have hCeq : C * (a * (1 - a) * N) =
          (N : ℝ) * (2 * π * Real.sqrt (a * (1 - a)) + π ^ 2) ^ 2 := by
        dsimp only [C]; field_simp [ha_prod.ne']
      rw [hCeq]
      exact mul_le_mul_of_nonneg_left hden_ub hNpos.le
    rw [mul_div_assoc', le_div_iff₀ hden_pos]
    exact hmul

/-- **Repaired Corollary 4.2 (Unbounded linear growth)** (`cor:speedup`, `main.tex:599`):
the MC-to-QAE bound ratio tends to `+∞` linearly with `N`. -/
theorem qae_bound_speedup_ratio_tendsto_atTop {p : I} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {dμ : ℝ} (hdμ : dμ ≠ 0) (c : ℝ) :
    Tendsto (fun N : ℕ =>
        variance (stochasticGrad dμ c (bernoulliSampleMean N)) (bernoulliProdMeasure N p) /
          qaeGradSqErrorBound N dμ p)
      atTop atTop := by
  have hOmega := (qae_bound_speedup_ratio_isTheta hp0 hp1 hdμ c).isBigO_symm
  rw [Asymptotics.isBigO_iff] at hOmega
  obtain ⟨C, hC⟩ := hOmega
  have hCpos : 0 < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hle : ∀ᶠ N : ℕ in atTop,
      (max C 1)⁻¹ * (N : ℝ) ≤
        variance (stochasticGrad dμ c (bernoulliSampleMean N)) (bernoulliProdMeasure N p) /
          qaeGradSqErrorBound N dμ p := by
    filter_upwards [hC, eventually_ge_atTop 1] with N hCN hN
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hN)
    have hRatio_nn : 0 ≤
        variance (stochasticGrad dμ c (bernoulliSampleMean N)) (bernoulliProdMeasure N p) /
          qaeGradSqErrorBound N dμ p :=
      div_nonneg (variance_nonneg _ _) (by unfold qaeGradSqErrorBound; positivity)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hNpos.le,
      abs_of_nonneg hRatio_nn] at hCN
    have h1 : (N : ℝ) ≤ max C 1 *
        (variance (stochasticGrad dμ c (bernoulliSampleMean N)) (bernoulliProdMeasure N p) /
          qaeGradSqErrorBound N dμ p) :=
      hCN.trans (mul_le_mul_of_nonneg_right (le_max_left C 1) hRatio_nn)
    rw [inv_mul_le_iff₀ hCpos]
    exact h1
  have htend : Tendsto (fun N : ℕ => (max C 1)⁻¹ * (N : ℝ)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop (inv_pos.mpr hCpos) tendsto_natCast_atTop_atTop
  exact Filter.tendsto_atTop_mono' atTop hle htend

end RepairedGradientTheoremAndSpeedup

section NonVacuityWitness

/-- Joint non-vacuity witness on the paper's own Section 5.4 optimization problem
`L(p) = (sin² p - 3/10)²` (`main.tex:827`) at `p₀ = π / 3`:
`μ(p₀) = 3/4 ∈ (0, 1)`, `μ'(p₀) = √3 / 2 ≠ 0`, `L'(p₀) = (9 / 20) √3`, and the genuine
single-qubit QAE circuit `ryGate (π / 3)` prepares `a = 3/4` with `qaeCondMeasure` a probability
measure satisfying the conditional gradient variance bound and `8 / π²` high-probability bound. -/
theorem section_five_objective_witness (M : ℕ) [NeZero M] :
    let μ : ℝ → ℝ := fun p => Real.sin p ^ 2
    let c : ℝ := 3 / 10
    let p₀ : ℝ := π / 3
    let dμ : ℝ := Real.sqrt 3 / 2
    let A := ryGate p₀
    let a := goodAmplitude (fun b : Bool => b = true) (unitaryEquiv A (ket false))
    HasDerivAt (squaredLoss μ c) (2 * (μ p₀ - c) * dμ) p₀ ∧
      a = 3 / 4 ∧ 0 < a ∧ a < 1 ∧ dμ ≠ 0 ∧
      IsProbabilityMeasure (qaeCondMeasure M A false (fun b : Bool => b = true)) ∧
      variance (stochasticGrad dμ c (qaeEstimator M))
        (qaeCondMeasure M A false (fun b : Bool => b = true)) ≤
        qaeGradSqErrorBound M dμ a := by
  intro μ c p₀ dμ A a
  have hμ_deriv : HasDerivAt μ dμ p₀ := by
    have h1 := (Real.hasDerivAt_sin p₀).pow 2
    convert h1 using 1
    dsimp only [p₀, dμ]
    rw [Real.sin_pi_div_three, Real.cos_pi_div_three]
    ring
  have hL := hasDerivAt_squaredLoss (c := c) hμ_deriv
  have ha : a = 3 / 4 := by
    change goodAmplitude (fun b : Bool => b = true) (unitaryEquiv (ryGate (π / 3)) (ket false)) = _
    rw [goodAmplitude_ryGate, Real.sin_pi_div_three, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have ha0 : 0 < a := by linarith
  have ha1 : a < 1 := by linarith
  have hdμ_ne : dμ ≠ 0 := by dsimp only [dμ]; positivity
  refine ⟨hL, ha, ha0, ha1, hdμ_ne,
    isProbabilityMeasure_qaeCondMeasure M A false (fun b : Bool => b = true) ha0 ha1,
    variance_stochasticGrad_qae_cond_le M A false (fun b : Bool => b = true) ha0 ha1 dμ c⟩

end NonVacuityWitness

end Papers.arxiv_2607_00040
