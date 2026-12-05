module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roy R. Lederman, David Silva-Sánchez,
   Ziling Chen, Gilles Mordant, Amnon Balanov, Tamir Bendory, "The Catastrophic Failure of The
   k-Means Algorithm in High Dimensions, and How Hartigan's Algorithm Avoids It",
   arXiv:2602.09936 (v1), https://arxiv.org/abs/2602.09936. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_09936.Defs
public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import TauCeti.Probability.Distributions.ChiSquared.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.Moments.Variance

import PaperLib.Probability.Distributions.BinomialMoments
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Standard Statistical Results, Partition Counting, Wilson Interval, and NMI

Formalization under standard Lean axioms of the background statistical facts and definitions
collected in Appendix A (`\label{sec:standard_results}`) of `arXiv:2602.09936v1`, built on
`Mathlib`, `TauCeti`, and `PaperLib` canonical carriers.

## Source correspondence (`main.tex`)

- `\label{eq:sum:gaussian}`: `hasLaw_affine_add_gaussianReal`.
- `\label{fact:cochran}`, `\label{eq:cochran}`: `hasLaw_norm_sq_multivariateGaussian`.
- Gaussian quadratic MGF (`main.tex:832-838`): `integrable_exp_mul_sq_gaussianReal`,
  `mgf_sq_gaussianReal`, `erratum_gaussian_sq_mgf_counterexample`.
- `\label{eq:chi2:mgf}`: `integral_scaled_chiSquared`, `variance_scaled_chiSquared`,
  `integrable_exp_mul_scaled_chiSquared`, `mgf_scaled_chiSquared`,
  `erratum_chiSquared_mgf_counterexample`.
- `\label{eq:markov}`, `\label{eq:cs}`, `\label{fact:chebyshev}`, `\label{fact:hoeffding}`,
  `\label{eq:hoeffding}`, `\label{fact:union}`, `\label{eq:union}`:
  `markov_ineq`, `cauchy_schwarz_prob`, `chebyshev_ineq`, `hoeffding_ineq`, `union_bound_prob`.
- `\label{fact:binomial}`, `\label{fact:hoeffding:binomial}`, `\label{eq:hoeffding:binomial}`:
  `uniformPartitionMeasure`, `card_bipartitions`, `card_bipartitions_with_size`,
  `prob_cluster_card_eq`, `uniformPartitionMeasure_eq_pi`,
  `iIndepFun_cluster_indicator_uniform`, `hasLaw_cluster_card_uniform`,
  `integral_cluster_card_uniform`, `variance_cluster_card_uniform`,
  `prob_cluster_card_abs_sub_ge`, `card_approx_unbalanced_le`.
- `\label{def:Wilson_interval}`, `\label{results:eq:wilson_interval}`:
  `wilsonCenter`, `wilsonWidth`, `wilsonInterval`, `wilsonLower_eq_center_sub_width`,
  `wilsonUpper_eq_center_add_width`, `wilsonInterval_eq_center_sub_add`.
- `\label{def:preliminaries:nmi}`, `\label{eq:nmi_definition}`:
  `discreteMutualInfo`, `discreteMutualInfo_eq_sum`, `normalizedMutualInfo`,
  `normalizedMutualInfo_nonneg`, `normalizedMutualInfo_le_one`, `normalizedMutualInfo_comm`,
  `normalizedMutualInfo_eq_zero_iff_indepFun`, `normalizedMutualInfo_self`.

## Formalization notes

- Gaussian quadratic MGF (`main.tex:832-838`): the literal statement omits `σ ^ 2` from both
  `1 / √(1 - 2 * t)` and `t < 1 / 2`. Refuted by `erratum_gaussian_sq_mgf_counterexample`
  (`σ = 2`, `t = -1`) and repaired under `2 * t * σ ^ 2 < 1`.
- Scaled $\chi^2_d$ MGF (`main.tex:851-857`, `\label{eq:chi2:mgf}`): the literal statement omits
  the scale `a` from both `(1 - 2 * t) ^ (-d / 2)` and `t < 1 / 2`. Refuted by
  `erratum_chiSquared_mgf_counterexample` (`a = 2`, `d = 1`, `t = -1`) and repaired under
  `2 * a * t < 1`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2602_09936

/-! ### Adding Gaussian Variables and Cochran's Special Case -/

/-- Sum of affine transformations of two independent standard normal variables:
$a_1 + b_1 \xi_1 + a_2 + b_2 \xi_2 \sim \mathcal{N}(a_1 + a_2, b_1^2 + b_2^2)$. -/
theorem hasLaw_affine_add_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ₁ ξ₂ : Ω → ℝ} (hindep : IndepFun ξ₁ ξ₂ P)
    (hξ₁ : HasLaw ξ₁ (gaussianReal 0 1) P) (hξ₂ : HasLaw ξ₂ (gaussianReal 0 1) P)
    (a₁ a₂ b₁ b₂ : ℝ) :
    HasLaw (fun ω ↦ a₁ + b₁ * ξ₁ ω + a₂ + b₂ * ξ₂ ω)
      (gaussianReal (a₁ + a₂) ⟨b₁ ^ 2 + b₂ ^ 2, by positivity⟩) P := by
  have h1 : HasLaw (fun ω ↦ a₁ + b₁ * ξ₁ ω) (gaussianReal a₁ ⟨b₁ ^ 2, sq_nonneg b₁⟩) P := by
    have hadd := gaussianReal_const_add (gaussianReal_const_mul hξ₁ b₁) a₁
    rw [mul_zero, zero_add, mul_one] at hadd
    convert hadd
    ext; rfl
  have h2 : HasLaw (fun ω ↦ a₂ + b₂ * ξ₂ ω) (gaussianReal a₂ ⟨b₂ ^ 2, sq_nonneg b₂⟩) P := by
    have hadd := gaussianReal_const_add (gaussianReal_const_mul hξ₂ b₂) a₂
    rw [mul_zero, zero_add, mul_one] at hadd
    convert hadd
    ext; rfl
  have hind : IndepFun (fun ω ↦ a₁ + b₁ * ξ₁ ω) (fun ω ↦ a₂ + b₂ * ξ₂ ω) P :=
    hindep.comp (φ := fun x ↦ a₁ + b₁ * x) (ψ := fun x ↦ a₂ + b₂ * x) (by fun_prop) (by fun_prop)
  have hsum := gaussianReal_add_gaussianReal_of_indepFun hind h1 h2
  refine ⟨by fun_prop, ?_⟩
  have hfun : (fun ω ↦ a₁ + b₁ * ξ₁ ω + a₂ + b₂ * ξ₂ ω) =
      (fun ω ↦ a₁ + b₁ * ξ₁ ω) + (fun ω ↦ a₂ + b₂ * ξ₂ ω) := by
    ext ω; simp only [Pi.add_apply]; ring
  rw [hfun, hsum]
  rfl

/-- Special case of Cochran's theorem: if $X \sim \mathcal{N}(0, \sigma^2 I_d)$ with
$\sigma \ge 0$, then $\|X\|^2 \sim \sigma^2 \chi^2_d$. Handles both $\sigma = 0$ and $d = 0$. -/
theorem hasLaw_norm_sq_multivariateGaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)} {σ : ℝ} (hσ : 0 ≤ σ)
    (hX : HasLaw X (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ))) P) :
    HasLaw (fun ω ↦ ‖X ω‖ ^ 2) ((TauCeti.Probability.chiSquaredMeasure d).map (σ ^ 2 * ·)) P := by
  have hS : (1 : Matrix (Fin d) (Fin d) ℝ).PosSemidef := Matrix.PosSemidef.one
  have hmap : (stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun z ↦ σ • z) =
      multivariateGaussian 0 (σ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
    have hsmul := TauCeti.Probability.map_add_smul_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin d)) hS (0 : EuclideanSpace ℝ (Fin d)) σ
    simpa [multivariateGaussian_zero_one] using hsmul
  have hlaw_norm : HasLaw (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2)
      ((TauCeti.Probability.chiSquaredMeasure d).map (σ ^ 2 * ·))
      (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ))) := by
    refine ⟨by fun_prop, ?_⟩
    rw [← hmap, Measure.map_map (by fun_prop) (by fun_prop)]
    have hcomp : (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) ∘ (fun z ↦ σ • z) =
        (σ ^ 2 * ·) ∘ (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2) := by
      ext z; simp only [Function.comp_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hσ]; ring
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop)]
    simp [TauCeti.Probability.stdGaussian_map_norm_sq (EuclideanSpace ℝ (Fin d))]
  exact hlaw_norm.comp hX

/-! ### Gaussian Quadratic MGF and Erratum A.1 -/

private lemma gaussianReal_zero_sq_eq_map (σ : ℝ) :
    gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ = (gaussianReal 0 1).map (σ * ·) := by
  rw [gaussianReal_map_const_mul, mul_zero, mul_one]
  congr 1

/-- Sharp integrability condition for the quadratic exponential of a centered normal random
variable: if $X \sim \mathcal{N}(0, \sigma^2)$ and $2 t \sigma^2 < 1$, then $\exp(t X^2)$ is
integrable. -/
theorem integrable_exp_mul_sq_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {σ t : ℝ}
    (hX : HasLaw X (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) (ht : 2 * t * σ ^ 2 < 1) :
    Integrable (fun ω ↦ Real.exp (t * X ω ^ 2)) P := by
  refine hX.integrable_comp (f := fun x ↦ Real.exp (t * x ^ 2)) ?_
  rw [gaussianReal_zero_sq_eq_map, integrable_map_measure (by fun_prop) (by fun_prop)]
  have hmem : t ∈ integrableExpSet (fun x : ℝ ↦ σ ^ 2 * x ^ 2) (gaussianReal 0 1) :=
    (TauCeti.Probability.mem_integrableExpSet_mul_sq_gaussianReal_iff (σ ^ 2) t).mpr ht
  convert ProbabilityTheory.integrable_of_mem_integrableExpSet hmem using 1
  ext x; simp [Function.comp_apply, mul_pow]

/-- Sharp moment-generating function of the square of a centered normal random variable: if
$X \sim \mathcal{N}(0, \sigma^2)$ and $2 t \sigma^2 < 1$, then
$\mathbb{E}[\exp(t X^2)] = (1 - 2 t \sigma^2)^{-1/2}$. -/
theorem mgf_sq_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {σ t : ℝ}
    (hX : HasLaw X (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) (ht : 2 * t * σ ^ 2 < 1) :
    mgf (fun ω ↦ X ω ^ 2) P t = (1 - 2 * t * σ ^ 2) ^ (-1 / 2 : ℝ) := by
  rw [← mgf_id_map (hX.aemeasurable.pow_const 2)]
  have h1 : HasLaw (fun x : ℝ ↦ x ^ 2) ((gaussianReal 0 1).map (fun x ↦ σ ^ 2 * x ^ 2))
      (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) :=
    ⟨by fun_prop, by
      rw [gaussianReal_zero_sq_eq_map, Measure.map_map (by fun_prop) (by fun_prop)]
      congr 1; ext x; simp [mul_pow]⟩
  have hlaw_sq : HasLaw (fun ω ↦ X ω ^ 2) ((gaussianReal 0 1).map (fun x ↦ σ ^ 2 * x ^ 2)) P :=
    h1.comp hX
  rw [hlaw_sq.map_eq, mgf_map (by fun_prop) (by fun_prop)]
  simpa [Function.comp_def] using TauCeti.Probability.mgf_mul_sq_gaussianReal ht

/-- Disproof of the literal Gaussian quadratic MGF identity (`main.tex:832-838`):
for $\sigma = 2$ and $t = -1 < 1 / 2$, both sides are finite and integrable, yet
$\mathbb{E}[\exp(t X^2)] = 1 / 3 \neq 1 / \sqrt{1 - 2 t} = 1 / \sqrt{3}$. -/
theorem erratum_gaussian_sq_mgf_counterexample :
    ∃ (σ t : ℝ) (P : Measure ℝ) (_ : IsProbabilityMeasure P) (X : ℝ → ℝ),
      0 < σ ∧ t < 1 / 2 ∧
        HasLaw X (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P ∧
        Integrable (fun ω ↦ Real.exp (t * X ω ^ 2)) P ∧
        mgf (fun ω ↦ X ω ^ 2) P t ≠ 1 / Real.sqrt (1 - 2 * t) := by
  have hP : IsProbabilityMeasure (gaussianReal 0 ⟨(2 : ℝ) ^ 2, by positivity⟩) :=
    ProbabilityTheory.instIsProbabilityMeasureGaussianReal _ _
  refine ⟨2, -1, gaussianReal 0 ⟨(2 : ℝ) ^ 2, by positivity⟩, hP, id,
    by norm_num, by norm_num, HasLaw.id,
    integrable_exp_mul_sq_gaussianReal HasLaw.id (by norm_num), ?_⟩
  rw [mgf_sq_gaussianReal HasLaw.id (by norm_num)]
  norm_num
  intro h
  rw [one_div, inv_inj] at h
  have hsq := congrArg (· ^ 2) h
  rw [Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

/-! ### Scaled $\chi^2_d$ Mean, Variance, MGF, and Erratum A.2 -/

/-- Expectation of a scaled $\chi^2_d$ random variable: if $X \sim a \chi^2_d$, then
$\mathbb{E}[X] = d a$. -/
theorem integral_scaled_chiSquared {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {d : ℕ} {a : ℝ}
    (hX : HasLaw X ((TauCeti.Probability.chiSquaredMeasure d).map (a * ·)) P) :
    ∫ ω, X ω ∂P = (d : ℝ) * a := by
  rw [hX.integral_eq, integral_map (by fun_prop) (by fun_prop),
    MeasureTheory.integral_const_mul a (fun x : ℝ ↦ x),
    TauCeti.Probability.integral_id_chiSquaredMeasure (Nat.cast_nonneg d)]
  ring

/-- Variance of a scaled $\chi^2_d$ random variable: if $X \sim a \chi^2_d$, then
$\mathrm{Var}(X) = 2 d a^2$. -/
theorem variance_scaled_chiSquared {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {d : ℕ} {a : ℝ}
    (hX : HasLaw X ((TauCeti.Probability.chiSquaredMeasure d).map (a * ·)) P) :
    Var[X; P] = 2 * (d : ℝ) * a ^ 2 := by
  rw [hX.variance_eq, variance_map aestronglyMeasurable_id.aemeasurable (by fun_prop)]
  change Var[a • (id : ℝ → ℝ); TauCeti.Probability.chiSquaredMeasure d] = _
  rw [variance_smul, TauCeti.Probability.variance_id_chiSquaredMeasure (Nat.cast_nonneg d)]
  ring

/-- Sharp integrability condition for the MGF of a scaled $\chi^2_d$ random variable: if
$X \sim a \chi^2_d$ and $2 a t < 1$, then $\exp(t X)$ is integrable. -/
theorem integrable_exp_mul_scaled_chiSquared {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {d : ℕ} {a t : ℝ}
    (hX : HasLaw X ((TauCeti.Probability.chiSquaredMeasure d).map (a * ·)) P)
    (ht : 2 * a * t < 1) :
    Integrable (fun ω ↦ Real.exp (t * X ω)) P := by
  refine hX.integrable_comp (f := fun x ↦ Real.exp (t * x)) ?_
  rw [integrable_map_measure (by fun_prop) (by fun_prop)]
  have hmem : t * a ∈ integrableExpSet id (TauCeti.Probability.chiSquaredMeasure d) := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · rw [Nat.cast_zero, TauCeti.Probability.integrableExpSet_id_chiSquaredMeasure_zero]
      exact Set.mem_univ _
    · rw [TauCeti.Probability.integrableExpSet_id_chiSquaredMeasure (Nat.cast_pos.mpr hd),
        Set.mem_Iio]
      linarith
  convert ProbabilityTheory.integrable_of_mem_integrableExpSet hmem using 1
  ext y; simp [Function.comp_apply, mul_assoc]

/-- Sharp moment-generating function of a scaled $\chi^2_d$ random variable: if
$X \sim a \chi^2_d$ and $2 a t < 1$, then $\mathbb{E}[\exp(t X)] = (1 - 2 a t)^{-d/2}$. -/
theorem mgf_scaled_chiSquared {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {d : ℕ} {a t : ℝ}
    (hX : HasLaw X ((TauCeti.Probability.chiSquaredMeasure d).map (a * ·)) P)
    (ht : 2 * a * t < 1) :
    mgf X P t = (1 - 2 * a * t) ^ (-(d : ℝ) / 2) := by
  rw [← mgf_id_map hX.aemeasurable, hX.map_eq, mgf_map (by fun_prop) (by fun_prop)]
  change mgf (fun y : ℝ ↦ a * y) (TauCeti.Probability.chiSquaredMeasure d) t = _
  rw [mgf_const_mul, show (fun y : ℝ ↦ y) = id from rfl,
    TauCeti.Probability.mgf_id_chiSquaredMeasure (Nat.cast_nonneg d) (by linarith : a * t < 2⁻¹)]
  ring_nf

/-- Disproof of the literal $\chi^2_d$ MGF identity in `\label{eq:chi2:mgf}`
(`main.tex:851-857`): for $a = 2$, $d = 1$, and $t = -1 < 1 / 2$, both sides are finite and
integrable, yet $\mathbb{E}[\exp(t X)] = 5^{-1/2} \neq 3^{-1/2} = (1 - 2 t)^{-1/2}$. -/
theorem erratum_chiSquared_mgf_counterexample :
    ∃ (a t : ℝ) (d : ℕ) (P : Measure ℝ) (_ : IsProbabilityMeasure P) (X : ℝ → ℝ),
      0 < a ∧ 0 < d ∧ t < 1 / 2 ∧
        HasLaw X ((TauCeti.Probability.chiSquaredMeasure d).map (a * ·)) P ∧
        Integrable (fun ω ↦ Real.exp (t * X ω)) P ∧
        mgf X P t ≠ (1 - 2 * t) ^ (-(d : ℝ) / 2) := by
  let P : Measure ℝ := (TauCeti.Probability.chiSquaredMeasure (1 : ℕ)).map (2 * ·)
  have hP0 : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure (1 : ℕ)) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (by norm_num)
  have hP : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr hP0
  refine ⟨2, -1, 1, P, hP, id, by norm_num, by decide, by norm_num, HasLaw.id,
    integrable_exp_mul_scaled_chiSquared HasLaw.id (by norm_num), ?_⟩
  rw [mgf_scaled_chiSquared HasLaw.id (by norm_num)]
  norm_num
  intro h
  have hpow := congrArg (· ^ (-2 : ℝ)) h
  rw [← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)] at hpow
  norm_num at hpow

/-! ### Classical Probability Inequalities -/

/-- Markov's inequality (`\label{eq:markov}`): for a nonnegative integrable random variable $X$
and $a > 0$, $\mathbb{P}(X \ge a) \le \mathbb{E}[X] / a$. -/
theorem markov_ineq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    (hX_nn : 0 ≤ᵐ[P] X) (hX_int : Integrable X P) {a : ℝ} (ha : 0 < a) :
    P.real {ω | a ≤ X ω} ≤ (∫ ω, X ω ∂P) / a :=
  (le_div_iff₀' ha).mpr (mul_meas_ge_le_integral_of_nonneg hX_nn hX_int a)

/-- Cauchy-Schwarz inequality (`\label{eq:cs}`): for square-integrable random variables $X, Y$,
$\mathbb{E}[XY]^2 \le \mathbb{E}[X^2]\,\mathbb{E}[Y^2]$. -/
theorem cauchy_schwarz_prob {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → ℝ}
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    (∫ ω, X ω * Y ω ∂P) ^ 2 ≤ (∫ ω, X ω ^ 2 ∂P) * (∫ ω, Y ω ^ 2 ∂P) :=
  TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hX hY

/-- Chebyshev's inequality (`\label{fact:chebyshev}`): if $X \in L^2(P)$ has variance
$\sigma^2$ with $\sigma > 0$, then for $a > 0$, $\mathbb{P}(|X - \mathbb{E}[X]| \ge a \sigma)
\le 1 / a^2$. -/
theorem chebyshev_ineq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} {σ a : ℝ} (hX : MemLp X 2 P) (hvar : variance X P = σ ^ 2)
    (hσ : 0 < σ) (ha : 0 < a) :
    P.real {ω | a * σ ≤ |X ω - ∫ ω', X ω' ∂P|} ≤ 1 / a ^ 2 := by
  have hreal : P.real {ω | a * σ ≤ |X ω - P[X]|} ≤ variance X P / (a * σ) ^ 2 := by
    rw [Measure.real]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (meas_ge_le_variance_div_sq hX (mul_pos ha hσ))).trans_eq
      (ENNReal.toReal_ofReal (div_nonneg (variance_nonneg X P) (sq_nonneg _)))
  refine hreal.trans_eq ?_
  rw [hvar]
  have hσ0 : σ ≠ 0 := hσ.ne'
  field_simp

/-- Hoeffding's inequality (`\label{fact:hoeffding}`, `\label{eq:hoeffding}`): for independent
random variables $X_1, \dots, X_n$ with $X_i \in [a_i, b_i]$ almost surely and $t \ge 0$,
$\mathbb{P}(|\sum_i (X_i - \mathbb{E}[X_i])| \ge t) \le 2 \exp(-2 t^2 / \sum_i (b_i - a_i)^2)$. -/
theorem hoeffding_ineq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {X : Fin n → Ω → ℝ} {a b : Fin n → ℝ} (hindep : iIndepFun X P)
    (hmeas : ∀ i, AEMeasurable (X i) P) (hmem : ∀ i, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (a i) (b i))
    (hab : ∀ i, a i ≤ b i) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |∑ i : Fin n, (X i ω - ∫ ω', X i ω' ∂P)|} ≤
      2 * Real.exp (-2 * t ^ 2 / ∑ i : Fin n, (b i - a i) ^ 2) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have h_upper : ∀ {Y : Fin n → Ω → ℝ} {α β : Fin n → ℝ},
      iIndepFun Y P → (∀ i, AEMeasurable (Y i) P) →
      (∀ i, ∀ᵐ ω ∂P, Y i ω ∈ Set.Icc (α i) (β i)) → (∀ i, α i ≤ β i) →
      P.real {ω | t ≤ ∑ i : Fin n, (Y i ω - ∫ ω', Y i ω' ∂P)} ≤
        Real.exp (-2 * t ^ 2 / ∑ i : Fin n, (β i - α i) ^ 2) := by
    intro Y α β hYi hYm hYmem hαβ
    let cY : Fin n → ℝ≥0 := fun i ↦ (‖β i - α i‖₊ / 2) ^ 2
    have hY_sub_indep : iIndepFun (fun i ω ↦ Y i ω - ∫ ω', Y i ω' ∂P) P :=
      hYi.comp (fun i x ↦ x - ∫ ω', Y i ω' ∂P) (fun _ ↦ measurable_id.sub measurable_const)
    have h_bound := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hY_sub_indep
      (s := Finset.univ) (c := cY) (fun i _ ↦ hasSubgaussianMGF_of_mem_Icc (hYm i) (hYmem i)) ht
    refine h_bound.trans_eq ?_
    have h_den : (2 : ℝ) * ∑ i : Fin n, (cY i : ℝ) = (∑ i : Fin n, (β i - α i) ^ 2) / 2 := by
      simp only [cY, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, coe_nnNorm,
        Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.norm_of_nonneg (sub_nonneg.mpr (hαβ i))]; ring
    push_cast; rw [h_den, div_div_eq_mul_div]; ring_nf
  have h_up := h_upper hindep hmeas hmem hab
  have h_neg_indep : iIndepFun (fun i ω ↦ -X i ω) P :=
    hindep.comp (fun _ x ↦ -x) (fun _ ↦ measurable_neg)
  have h_lo := h_upper h_neg_indep (fun i ↦ (hmeas i).neg)
    (fun i ↦ (hmem i).mono fun ω hω ↦ ⟨neg_le_neg hω.2, neg_le_neg hω.1⟩)
    (fun i ↦ neg_le_neg (hab i))
  have h_set : {ω | ∑ i : Fin n, (X i ω - ∫ ω', X i ω' ∂P) ≤ -t} =
      {ω | t ≤ ∑ i : Fin n, (-X i ω - ∫ ω', -X i ω' ∂P)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, integral_neg, sub_neg_eq_add]
    rw [show ∑ i : Fin n, (-X i ω + ∫ ω', X i ω' ∂P) =
        -∑ i : Fin n, (X i ω - ∫ ω', X i ω' ∂P) by
          rw [← Finset.sum_neg_distrib (f := fun i ↦ X i ω - ∫ ω', X i ω' ∂P)]
          exact Finset.sum_congr rfl fun i _ ↦ by ring, le_neg]
  rw [← h_set, show ∑ i : Fin n, (-a i - -b i) ^ 2 = ∑ i : Fin n, (b i - a i) ^ 2 from
    Finset.sum_congr rfl fun i _ ↦ by ring] at h_lo
  have h_sub : {ω | t ≤ |∑ i : Fin n, (X i ω - ∫ ω', X i ω' ∂P)|} ⊆
      {ω | t ≤ ∑ i : Fin n, (X i ω - ∫ ω', X i ω' ∂P)} ∪
        {ω | ∑ i : Fin n, (X i ω - ∫ ω', X i ω' ∂P) ≤ -t} := fun ω hω ↦
    (le_abs.mp (Set.mem_ofPred_eq.mp hω)).elim Or.inl (fun h ↦ Or.inr (le_neg.mp h))
  have h_union := (measureReal_mono h_sub (measure_ne_top P _)).trans (measureReal_union_le _ _)
  linarith

/-- Finite union bound (`\label{fact:union}`, `\label{eq:union}`): for any finite collection of
events, $\mathbb{P}(\bigcup_i A_i) \le \sum_i \mathbb{P}(A_i)$. -/
theorem union_bound_prob {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype ι] (A : ι → Set Ω) :
    P.real (⋃ i, A i) ≤ ∑ i, P.real (A i) :=
  measureReal_iUnion_fintype_le A

/-! ### Partition Counting and Binomial Hoeffding -/

/-- The uniform probability measure on labeled bipartitions `Fin n → Fin 2`. -/
def uniformPartitionMeasure (n : ℕ) : Measure (Fin n → Fin 2) :=
  Measure.uniformOfFinset Finset.univ

/-- Unfolding lemma for `uniformPartitionMeasure`. -/
lemma uniformPartitionMeasure_def (n : ℕ) :
    uniformPartitionMeasure n = Measure.uniformOfFinset Finset.univ := by rfl

/-- Probability measure instance for `uniformPartitionMeasure n`. -/
instance instIsProbabilityMeasureUniformPartitionMeasure (n : ℕ) :
    IsProbabilityMeasure (uniformPartitionMeasure n) := by
  refine ⟨?_⟩
  rw [uniformPartitionMeasure_def, Measure.uniformOfFinset_apply]
  simp only [Set.mem_univ, Finset.filter_true, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  exact ENNReal.div_self (by positivity) (ENNReal.pow_ne_top (by norm_num))

/-- Singleton mass under `uniformPartitionMeasure n` is `(2 ^ n)⁻¹`. -/
@[simp]
theorem uniformPartitionMeasure_singleton (n : ℕ) (z : Fin n → Fin 2) :
    uniformPartitionMeasure n {z} = (2 ^ n : ℝ≥0∞)⁻¹ := by
  rw [uniformPartitionMeasure_def,
    Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ _)]
  simp

/-- Real-valued measure of a finset under `uniformPartitionMeasure n`. -/
theorem uniformPartitionMeasure_real_finset (n : ℕ) (s : Finset (Fin n → Fin 2)) :
    (uniformPartitionMeasure n).real (s : Set (Fin n → Fin 2)) =
      (s.card : ℝ) / (2 ^ n : ℝ) := by
  rw [Measure.real, uniformPartitionMeasure_def, Measure.uniformOfFinset_apply,
    ENNReal.toReal_div]
  simp

/-- Total number of labeled bipartitions of `n` elements is `2 ^ n` (`\label{fact:binomial}`). -/
theorem card_bipartitions (n : ℕ) : Fintype.card (Fin n → Fin 2) = 2 ^ n := by
  simp

/-- Number of bipartitions of `n` elements whose first cluster `cluster z 0` has size `S`
equals `n.choose S` (`\label{fact:binomial}`). -/
theorem card_bipartitions_with_size (n S : ℕ) :
    (Finset.univ.filter fun z : Fin n → Fin 2 ↦ (cluster z 0).card = S).card = n.choose S := by
  have hcard : (Finset.univ.filter fun z : Fin n → Fin 2 ↦ (cluster z 0).card = S).card =
      ((Finset.univ : Finset (Fin n)).powersetCard S).card := by
    refine Finset.card_bij (fun z _ ↦ cluster z 0)
      (fun _ hz ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hz).2⟩)
      (fun z₁ _ z₂ _ heq ↦ by
        ext i
        have hiff : z₁ i = 0 ↔ z₂ i = 0 := by
          simpa [mem_cluster_iff] using Finset.ext_iff.mp heq i
        generalize z₁ i = a at hiff
        generalize z₂ i = b at hiff
        fin_cases a <;> fin_cases b <;> simp_all)
      (fun A hA ↦ by
        have hcl : cluster (fun i ↦ if i ∈ A then (0 : Fin 2) else 1) 0 = A := by
          ext i; simp [mem_cluster_iff]
        exact ⟨fun i ↦ if i ∈ A then 0 else 1,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [hcl, (Finset.mem_powersetCard.mp hA).2]⟩, hcl⟩)
  rw [hcard, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Under `uniformPartitionMeasure n`, the fraction of bipartitions whose first cluster has size
`S` equals `n.choose S / 2 ^ n` (`\label{fact:binomial}`). -/
theorem prob_cluster_card_eq (n S : ℕ) :
    (uniformPartitionMeasure n).real {z : Fin n → Fin 2 | (cluster z 0).card = S} =
      (n.choose S : ℝ) / (2 ^ n : ℝ) := by
  let s := Finset.univ.filter fun z : Fin n → Fin 2 ↦ (cluster z 0).card = S
  have hs : (s : Set (Fin n → Fin 2)) = {z : Fin n → Fin 2 | (cluster z 0).card = S} := by
    ext z; simp [s]
  rw [← hs, uniformPartitionMeasure_real_finset, card_bipartitions_with_size]

private lemma isProbabilityMeasure_uniformFin2 :
    IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset (Fin 2))) := by
  refine ⟨?_⟩
  rw [Measure.uniformOfFinset_apply]
  simp only [Set.mem_univ, Finset.filter_true, Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat]
  exact ENNReal.div_self (by norm_num) (by norm_num)

/-- Equivalence between `uniformPartitionMeasure n` and the `n`-fold product of uniform
`Fin 2` measures (`\label{fact:binomial}`). -/
theorem uniformPartitionMeasure_eq_pi (n : ℕ) :
    uniformPartitionMeasure n =
      Measure.pi (fun _ : Fin n ↦ Measure.uniformOfFinset (Finset.univ : Finset (Fin 2))) := by
  have : IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset (Fin 2))) :=
    isProbabilityMeasure_uniformFin2
  refine Measure.ext_of_singleton fun z ↦ ?_
  rw [uniformPartitionMeasure_singleton, Measure.pi_singleton]
  simp [Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ _), ENNReal.inv_pow]

private lemma hasLaw_eval_uniform (n : ℕ) (i : Fin n) :
    HasLaw (fun z : Fin n → Fin 2 ↦ z i)
      (Measure.uniformOfFinset (Finset.univ : Finset (Fin 2))) (uniformPartitionMeasure n) := by
  have : IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset (Fin 2))) :=
    isProbabilityMeasure_uniformFin2
  refine ⟨(measurable_pi_apply i).aemeasurable, ?_⟩
  rw [uniformPartitionMeasure_eq_pi]
  exact (measurePreserving_eval
    (fun _ : Fin n ↦ Measure.uniformOfFinset (Finset.univ : Finset (Fin 2))) i).map_eq

private lemma hasLaw_fin2_indicator_uniform :
    HasLaw (fun b : Fin 2 ↦ if b = 0 then (1 : ℕ) else 0)
      (bernoulliMeasure (1 : ℕ) 0 ⟨1 / 2, by norm_num⟩)
      (Measure.uniformOfFinset (Finset.univ : Finset (Fin 2))) := by
  refine ⟨(measurable_of_finite _).aemeasurable, Measure.ext_of_singleton fun k ↦ ?_⟩
  rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton k)]
  have hcard : (Fintype.card (Fin 2) : ℝ≥0∞) = 2 := by simp
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [show (fun b : Fin 2 ↦ if b = 0 then (1 : ℕ) else 0) ⁻¹' {0} = {1} by
        ext b; fin_cases b <;> simp,
      Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ _), Finset.card_univ, hcard,
      bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton 0) (by simp) rfl,
      ← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp)]
    simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, ENNReal.coe_toReal]
    norm_num [unitInterval.symm]
  · rcases eq_or_ne k 1 with rfl | hk1
    · rw [show (fun b : Fin 2 ↦ if b = 0 then (1 : ℕ) else 0) ⁻¹' {1} = {0} by
          ext b; fin_cases b <;> simp,
        Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ _), Finset.card_univ,
        hcard,
        bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton 1) rfl (by simp),
        ← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp)]
      simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, ENNReal.coe_toReal]
      norm_num
    · rw [show (fun b : Fin 2 ↦ if b = 0 then (1 : ℕ) else 0) ⁻¹' {k} = ∅ by
          ext b; fin_cases b <;> simp [hk0.symm, hk1.symm],
        measure_empty, bernoulliMeasure_apply_of_notMem_of_notMem _ (measurableSet_singleton k)
          (by simp [hk1.symm]) (by simp [hk0.symm])]

/-- Under `uniformPartitionMeasure n`, the membership indicators `1_{z i = 0}` are independent
Bernoulli$(1/2)$ random variables (`\label{fact:binomial}`). -/
theorem iIndepFun_cluster_indicator_uniform (n : ℕ) :
    iIndepFun (fun (i : Fin n) (z : Fin n → Fin 2) ↦ if z i = 0 then (1 : ℕ) else 0)
      (uniformPartitionMeasure n) := by
  have : IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset (Fin 2))) :=
    isProbabilityMeasure_uniformFin2
  rw [uniformPartitionMeasure_eq_pi]
  exact iIndepFun_pi (X := fun _ (b : Fin 2) ↦ if b = 0 then (1 : ℕ) else 0)
    fun _ ↦ (measurable_of_finite _).aemeasurable

/-- Under `uniformPartitionMeasure n`, the cluster size `|(cluster z 0)|` is distributed as
$\mathrm{Binomial}(n, 1/2)$ (`\label{fact:binomial}`). -/
theorem hasLaw_cluster_card_uniform (n : ℕ) :
    HasLaw (fun z : Fin n → Fin 2 ↦ (cluster z 0).card)
      (ProbabilityTheory.binomial n ⟨1 / 2, by norm_num⟩) (uniformPartitionMeasure n) := by
  let X : Fin n → (Fin n → Fin 2) → ℕ := fun i z ↦ if z i = 0 then 1 else 0
  have hsum := TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli
    (iIndepFun_cluster_indicator_uniform n)
    fun i ↦ hasLaw_fin2_indicator_uniform.comp (hasLaw_eval_uniform n i)
  have hcard : (fun z : Fin n → Fin 2 ↦ ∑ i : Fin n, X i z) =
      fun z : Fin n → Fin 2 ↦ (cluster z 0).card := by
    ext z; simp only [X, Finset.sum_boole, Nat.cast_id]; congr 1; ext i; simp [mem_cluster_iff]
  rw [hcard, Fintype.card_fin] at hsum
  exact hsum

/-- Mean cluster size under `uniformPartitionMeasure n` is `n / 2` (`\label{fact:binomial}`). -/
theorem integral_cluster_card_uniform (n : ℕ) :
    ∫ z : Fin n → Fin 2, ((cluster z 0).card : ℝ) ∂uniformPartitionMeasure n = (n : ℝ) / 2 := by
  rw [← Function.comp_def (Nat.cast : ℕ → ℝ) (fun z : Fin n → Fin 2 ↦ (cluster z 0).card),
    (hasLaw_cluster_card_uniform n).integral_comp
      measurable_from_top.stronglyMeasurable.aestronglyMeasurable,
    ProbabilityTheory.integral_id_binomial]
  norm_num [div_eq_mul_inv]

/-- Variance of cluster size under `uniformPartitionMeasure n` is `n / 4`
(`\label{fact:binomial}`). -/
theorem variance_cluster_card_uniform (n : ℕ) :
    Var[fun z : Fin n → Fin 2 ↦ ((cluster z 0).card : ℝ); uniformPartitionMeasure n] =
      (n : ℝ) / 4 := by
  have hcomp : HasLaw (fun z : Fin n → Fin 2 ↦ ((cluster z 0).card : ℝ))
      ((ProbabilityTheory.binomial n ⟨1 / 2, by norm_num⟩).map (Nat.cast : ℕ → ℝ))
      (uniformPartitionMeasure n) :=
    ⟨(measurable_of_finite _).aemeasurable, by
      rw [← Function.comp_def (Nat.cast : ℕ → ℝ) (fun z : Fin n → Fin 2 ↦ (cluster z 0).card),
        ← Measure.map_map measurable_from_top (measurable_of_finite _),
        (hasLaw_cluster_card_uniform n).map_eq]⟩
  rw [hcomp.variance_eq,
    variance_map aestronglyMeasurable_id.aemeasurable measurable_from_top.aemeasurable]
  change Var[fun k : ℕ ↦ (k : ℝ); ProbabilityTheory.binomial n ⟨1 / 2, by norm_num⟩] = _
  rw [ProbabilityTheory.variance_natCast_binomial]
  ring

/-- Binomial Hoeffding bound on typical bipartitions (`\label{fact:hoeffding:binomial}`,
`\label{eq:hoeffding:binomial}`): for $n > 0$ and $q \ge 0$,
$\mathbb{P}(||C_0| - n/2| \ge q \sqrt{n} / 2) \le 2 \exp(-q^2 / 2)$. -/
theorem prob_cluster_card_abs_sub_ge {n : ℕ} (hn : 0 < n) {q : ℝ} (hq : 0 ≤ q) :
    (uniformPartitionMeasure n).real
        {z : Fin n → Fin 2 | q * Real.sqrt n / 2 ≤ |((cluster z 0).card : ℝ) - (n : ℝ) / 2|} ≤
      2 * Real.exp (-q ^ 2 / 2) := by
  have : IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset (Fin 2))) :=
    isProbabilityMeasure_uniformFin2
  let Z : Fin n → (Fin n → Fin 2) → ℝ := fun i z ↦ if z i = 0 then 1 else 0
  have hindep : iIndepFun Z (uniformPartitionMeasure n) := by
    rw [uniformPartitionMeasure_eq_pi]
    exact iIndepFun_pi (X := fun _ (b : Fin 2) ↦ if b = 0 then (1 : ℝ) else 0)
      fun _ ↦ (measurable_of_finite _).aemeasurable
  have hbound := hoeffding_ineq hindep (fun _ ↦ (measurable_of_finite _).aemeasurable)
    (fun i ↦ ae_of_all _ fun z ↦ by dsimp [Z]; split_ifs <;> norm_num)
    (fun _ ↦ zero_le_one) (by positivity : 0 ≤ q * Real.sqrt n / 2)
  have hint : ∀ i : Fin n, ∫ z, Z i z ∂uniformPartitionMeasure n = 1 / 2 := fun i ↦ by
    have hZ_eq : Z i = (Nat.cast : ℕ → ℝ) ∘
        fun z : Fin n → Fin 2 ↦ if z i = 0 then 1 else 0 := by
      ext z; dsimp [Z]; split_ifs <;> simp
    have hlaw_real : HasLaw (Z i) (bernoulliMeasure (1 : ℝ) 0 ⟨1 / 2, by norm_num⟩)
        (uniformPartitionMeasure n) := by
      rw [hZ_eq]
      exact (TauCeti.Probability.hasLaw_natCast_bernoulliMeasure ⟨1 / 2, by norm_num⟩).comp
        (hasLaw_fin2_indicator_uniform.comp (hasLaw_eval_uniform n i))
    simpa using TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure hlaw_real
  have hsum : ∀ z : Fin n → Fin 2,
      ∑ i : Fin n, (Z i z - ∫ z', Z i z' ∂uniformPartitionMeasure n) =
        ((cluster z 0).card : ℝ) - (n : ℝ) / 2 := fun z ↦ by
    simp_rw [hint]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul,
      show ∑ i : Fin n, Z i z = ((cluster z 0).card : ℝ) by
        simp only [Z, Finset.sum_boole]; congr 2; ext i; simp [mem_cluster_iff]]
    ring
  simp_rw [hsum] at hbound
  refine hbound.trans_eq ?_
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sub_zero,
    one_pow, mul_one]
  congr 2
  rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  field_simp

/-- Counting bound on unbalanced bipartitions (`\label{fact:hoeffding:binomial}`): for $n > 0$
and $q \ge 0$, at most $2^n \cdot 2 \exp(-q^2 / 2)$ bipartitions satisfy
$||C_0| - n/2| \ge q \sqrt{n} / 2$. -/
theorem card_approx_unbalanced_le {n : ℕ} (hn : 0 < n) {q : ℝ} (hq : 0 ≤ q) :
    ((Finset.univ.filter fun z : Fin n → Fin 2 ↦
        q * Real.sqrt n / 2 ≤ |((cluster z 0).card : ℝ) - (n : ℝ) / 2|).card : ℝ) ≤
      (2 ^ n : ℝ) * (2 * Real.exp (-q ^ 2 / 2)) := by
  let S : Finset (Fin n → Fin 2) := Finset.univ.filter fun z : Fin n → Fin 2 ↦
    q * Real.sqrt n / 2 ≤ |((cluster z 0).card : ℝ) - (n : ℝ) / 2|
  have hprob := prob_cluster_card_abs_sub_ge hn hq
  rw [← show ((S : Finset (Fin n → Fin 2)) : Set (Fin n → Fin 2)) =
      {z : Fin n → Fin 2 | q * Real.sqrt n / 2 ≤ |((cluster z 0).card : ℝ) - (n : ℝ) / 2|} by
        ext z; simp [S],
    uniformPartitionMeasure_real_finset] at hprob
  exact (div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ n)).mp hprob |>.trans_eq (mul_comm _ _)

/-! ### Wilson Score Confidence Interval and Normalized Mutual Information -/

/-- Center of Wilson's confidence interval (`\label{def:Wilson_interval}`,
`\label{results:eq:wilson_interval}`): $(n_s + z_\alpha^2 / 2) / (n + z_\alpha^2)$. -/
def wilsonCenter (n n_s : ℕ) (z_α : ℝ) : ℝ :=
  ((n_s : ℝ) + (1 / 2 : ℝ) * z_α ^ 2) / ((n : ℝ) + z_α ^ 2)

/-- Unfolding lemma for `wilsonCenter`. -/
lemma wilsonCenter_def (n n_s : ℕ) (z_α : ℝ) :
    wilsonCenter n n_s z_α = ((n_s : ℝ) + (1 / 2 : ℝ) * z_α ^ 2) / ((n : ℝ) + z_α ^ 2) := by rfl

/-- Half-width of Wilson's confidence interval (`\label{def:Wilson_interval}`):
$\frac{z_\alpha}{n + z_\alpha^2} \sqrt{\frac{n_s n_f}{n} + \frac{z_\alpha^2}{4}}$. -/
def wilsonWidth (n n_s n_f : ℕ) (z_α : ℝ) : ℝ :=
  z_α / ((n : ℝ) + z_α ^ 2) * Real.sqrt ((n_s : ℝ) * (n_f : ℝ) / (n : ℝ) + z_α ^ 2 / 4)

/-- Unfolding lemma for `wilsonWidth`. -/
lemma wilsonWidth_def (n n_s n_f : ℕ) (z_α : ℝ) :
    wilsonWidth n n_s n_f z_α =
      z_α / ((n : ℝ) + z_α ^ 2) * Real.sqrt ((n_s : ℝ) * (n_f : ℝ) / (n : ℝ) + z_α ^ 2 / 4) := by
  rfl

/-- Discriminant of Wilson's confidence interval (`\label{def:Wilson_interval}`). -/
def wilsonDisc (n z_α p : ℝ) : ℝ :=
  4 * n * p * (1 - p) + z_α ^ 2

/-- Unfolding lemma for `wilsonDisc`. -/
lemma wilsonDisc_def (n z_α p : ℝ) :
    wilsonDisc n z_α p = 4 * n * p * (1 - p) + z_α ^ 2 := by rfl

/-- Lower endpoint of Wilson's confidence interval (`\label{def:Wilson_interval}`). -/
def wilsonLower (n z_α p : ℝ) : ℝ :=
  (n * p + 1 / 2 * z_α ^ 2 - z_α / 2 * Real.sqrt (wilsonDisc n z_α p)) / (n + z_α ^ 2)

/-- Unfolding lemma for `wilsonLower`. -/
lemma wilsonLower_def (n z_α p : ℝ) :
    wilsonLower n z_α p =
      (n * p + 1 / 2 * z_α ^ 2 - z_α / 2 * Real.sqrt (wilsonDisc n z_α p)) / (n + z_α ^ 2) := by
  rfl

/-- Upper endpoint of Wilson's confidence interval (`\label{def:Wilson_interval}`). -/
def wilsonUpper (n z_α p : ℝ) : ℝ :=
  (n * p + 1 / 2 * z_α ^ 2 + z_α / 2 * Real.sqrt (wilsonDisc n z_α p)) / (n + z_α ^ 2)

/-- Unfolding lemma for `wilsonUpper`. -/
lemma wilsonUpper_def (n z_α p : ℝ) :
    wilsonUpper n z_α p =
      (n * p + 1 / 2 * z_α ^ 2 + z_α / 2 * Real.sqrt (wilsonDisc n z_α p)) / (n + z_α ^ 2) := by
  rfl

/-- Wilson's confidence interval (`\label{def:Wilson_interval}`). -/
def wilsonInterval (n n_s : ℕ) (z_α : ℝ) : Set ℝ :=
  Set.Ioo (wilsonLower (n : ℝ) z_α ((n_s : ℝ) / (n : ℝ)))
    (wilsonUpper (n : ℝ) z_α ((n_s : ℝ) / (n : ℝ)))

/-- Unfolding lemma for `wilsonInterval`. -/
lemma wilsonInterval_def (n n_s : ℕ) (z_α : ℝ) :
    wilsonInterval n n_s z_α =
      Set.Ioo (wilsonLower (n : ℝ) z_α ((n_s : ℝ) / (n : ℝ)))
        (wilsonUpper (n : ℝ) z_α ((n_s : ℝ) / (n : ℝ))) := by rfl

private lemma sqrt_wilsonDisc_eq {n n_s n_f : ℕ} (hn : 0 < n) (hnf : n_s + n_f = n) (z_α : ℝ) :
    Real.sqrt (wilsonDisc (n : ℝ) z_α ((n_s : ℝ) / (n : ℝ))) =
      2 * Real.sqrt ((n_s : ℝ) * (n_f : ℝ) / (n : ℝ) + z_α ^ 2 / 4) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hnfR : (n_s : ℝ) + (n_f : ℝ) = (n : ℝ) := by exact_mod_cast hnf
  have hdisc : wilsonDisc (n : ℝ) z_α ((n_s : ℝ) / (n : ℝ)) =
      4 * ((n_s : ℝ) * (n_f : ℝ) / (n : ℝ) + z_α ^ 2 / 4) := by
    rw [wilsonDisc_def,
      show 1 - (n_s : ℝ) / (n : ℝ) = (n_f : ℝ) / (n : ℝ) by field_simp; linarith]
    field_simp
  rw [hdisc, Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
    Real.sqrt_sq zero_le_two]

/-- Equality between `wilsonLower` and `wilsonCenter - wilsonWidth`. -/
theorem wilsonLower_eq_center_sub_width {n n_s n_f : ℕ} (hn : 0 < n) (hnf : n_s + n_f = n)
    (z_α : ℝ) :
    wilsonLower (n : ℝ) z_α ((n_s : ℝ) / (n : ℝ)) =
      wilsonCenter n n_s z_α - wilsonWidth n n_s n_f z_α := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hden : (n : ℝ) + z_α ^ 2 ≠ 0 := by positivity
  rw [wilsonLower_def, wilsonCenter_def, wilsonWidth_def, sqrt_wilsonDisc_eq hn hnf]
  field_simp

/-- Equality between `wilsonUpper` and `wilsonCenter + wilsonWidth`. -/
theorem wilsonUpper_eq_center_add_width {n n_s n_f : ℕ} (hn : 0 < n) (hnf : n_s + n_f = n)
    (z_α : ℝ) :
    wilsonUpper (n : ℝ) z_α ((n_s : ℝ) / (n : ℝ)) =
      wilsonCenter n n_s z_α + wilsonWidth n n_s n_f z_α := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hden : (n : ℝ) + z_α ^ 2 ≠ 0 := by positivity
  rw [wilsonUpper_def, wilsonCenter_def, wilsonWidth_def, sqrt_wilsonDisc_eq hn hnf]
  field_simp

/-- `wilsonInterval` coincides with `(wilsonCenter - wilsonWidth, wilsonCenter + wilsonWidth)`
when `0 < n`, `n_s + n_f = n`, and `0 ≤ z_α` (`\label{def:Wilson_interval}`). -/
theorem wilsonInterval_eq_center_sub_add {n n_s n_f : ℕ} (hn : 0 < n) (hnf : n_s + n_f = n)
    {z_α : ℝ} (hz : 0 ≤ z_α) :
    wilsonInterval n n_s z_α =
      Set.Ioo (wilsonCenter n n_s z_α - wilsonWidth n n_s n_f z_α)
        (wilsonCenter n n_s z_α + wilsonWidth n n_s n_f z_α) ∧
      wilsonCenter n n_s z_α - wilsonWidth n n_s n_f z_α ≤
        wilsonCenter n n_s z_α + wilsonWidth n n_s n_f z_α :=
  ⟨by rw [wilsonInterval_def, wilsonLower_eq_center_sub_width hn hnf,
        wilsonUpper_eq_center_add_width hn hnf],
   by have hw : 0 ≤ wilsonWidth n n_s n_f z_α := by rw [wilsonWidth_def]; positivity
      linarith⟩

/-- Real-valued discrete mutual information $I(X; Y)$ of two random variables into finite spaces,
built on `InformationTheory.mutualInfoRV` (`\label{eq:nmi_definition}`). -/
def discreteMutualInfo {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] (U : Ω → X) (V : Ω → Y) (P : Measure Ω) : ℝ :=
  (InformationTheory.mutualInfoRV U V P).toReal

/-- Unfolding lemma for `discreteMutualInfo`. -/
lemma discreteMutualInfo_def {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] (U : Ω → X) (V : Ω → Y) (P : Measure Ω) :
    discreteMutualInfo U V P = (InformationTheory.mutualInfoRV U V P).toReal := by rfl

/-- Explicit discrete sum formula for `discreteMutualInfo` (`\label{eq:nmi_definition}`). -/
theorem discreteMutualInfo_eq_sum {Ω X Y : Type*} [MeasurableSpace Ω] [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → X} {V : Ω → Y}
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    discreteMutualInfo U V P =
      ∑ y : Y, ∑ x : X,
        (P.map (fun ω ↦ (U ω, V ω))).real {(x, y)} *
          Real.log ((P.map (fun ω ↦ (U ω, V ω))).real {(x, y)} /
            ((P.map U).real {x} * (P.map V).real {y})) := by
  let ρ : Measure (X × Y) := P.map (fun ω ↦ (U ω, V ω))
  have hρ_prob : IsProbabilityMeasure ρ := by
    rw [Measure.isProbabilityMeasure_map_iff (hU.prodMk hV)]; infer_instance
  have hfst : ρ.fst = P.map U := Measure.fst_map_prodMk₀ hU hV
  have hsnd : ρ.snd = P.map V := Measure.snd_map_prodMk₀ hU hV
  have hfst_sum : ∀ x : X, ρ.fst.real {x} = ∑ y : Y, ρ.real {(x, y)} := fun x ↦ by
    rw [Measure.real, Measure.fst_apply (measurableSet_singleton x),
      show Prod.fst ⁻¹' ({x} : Set X) =
        ((({x} : Finset X) ×ˢ Finset.univ : Finset (X × Y)) : Set (X × Y)) by
        ext ⟨a, b⟩; simp [eq_comm],
      ← sum_measure_singleton, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top ρ _,
      Finset.sum_product, Finset.sum_singleton]; rfl
  have hsnd_sum : ∀ y : Y, ρ.snd.real {y} = ∑ x : X, ρ.real {(x, y)} := fun y ↦ by
    rw [Measure.real, Measure.snd_apply (measurableSet_singleton y),
      show Prod.snd ⁻¹' ({y} : Set Y) =
        ((Finset.univ ×ˢ ({y} : Finset Y) : Finset (X × Y)) : Set (X × Y)) by
        ext ⟨a, b⟩; simp [eq_comm],
      ← sum_measure_singleton, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top ρ _,
      Finset.sum_product_right, Finset.sum_singleton]; rfl
  rw [discreteMutualInfo_def, InformationTheory.toReal_mutualInfoRV_eq_add_sub_joint hU hV]
  simp only [InformationTheory.shannonEntropyRVReal_def, InformationTheory.shannonEntropyReal_def,
    ← hfst, ← hsnd]
  have hterm : ∀ (y : Y) (x : X),
      ρ.real {(x, y)} * Real.log (ρ.real {(x, y)} / (ρ.fst.real {x} * ρ.snd.real {y})) =
        ρ.real {(x, y)} * (-Real.log (ρ.fst.real {x})) +
          ρ.real {(x, y)} * (-Real.log (ρ.snd.real {y})) -
          Real.negMulLog (ρ.real {(x, y)}) := fun y x ↦ by
    by_cases hxy : ρ.real {(x, y)} = 0
    · simp [hxy]
    · have hxy_pos : 0 < ρ.real {(x, y)} := lt_of_le_of_ne measureReal_nonneg (Ne.symm hxy)
      have hfx_pos : 0 < ρ.fst.real {x} := (hfst_sum x).symm ▸ lt_of_lt_of_le hxy_pos
        (Finset.single_le_sum (f := fun y' ↦ ρ.real {(x, y')})
          (fun _ _ ↦ measureReal_nonneg) (Finset.mem_univ y))
      have hsy_pos : 0 < ρ.snd.real {y} := (hsnd_sum y).symm ▸ lt_of_lt_of_le hxy_pos
        (Finset.single_le_sum (f := fun x' ↦ ρ.real {(x', y)})
          (fun _ _ ↦ measureReal_nonneg) (Finset.mem_univ x))
      rw [Real.log_div hxy (mul_pos hfx_pos hsy_pos).ne', Real.log_mul hfx_pos.ne' hsy_pos.ne',
        Real.negMulLog]
      ring
  symm
  change ∑ y : Y, ∑ x : X,
      ρ.real {(x, y)} * Real.log (ρ.real {(x, y)} / (ρ.fst.real {x} * ρ.snd.real {y})) =
    ∑ x : X, Real.negMulLog (ρ.fst.real {x}) + ∑ y : Y, Real.negMulLog (ρ.snd.real {y}) -
      ∑ z : X × Y, Real.negMulLog (ρ.real {z})
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [show (∑ y : Y, ∑ x : X, ρ.real {(x, y)} * (-Real.log (ρ.fst.real {x}))) =
      ∑ x : X, Real.negMulLog (ρ.fst.real {x}) by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ ↦ by
          rw [← Finset.sum_mul, ← hfst_sum x, Real.negMulLog]; ring,
    show (∑ y : Y, ∑ x : X, ρ.real {(x, y)} * (-Real.log (ρ.snd.real {y}))) =
      ∑ y : Y, Real.negMulLog (ρ.snd.real {y}) by
        exact Finset.sum_congr rfl fun y _ ↦ by
          rw [← Finset.sum_mul, ← hsnd_sum y, Real.negMulLog]; ring,
    show (∑ y : Y, ∑ x : X, Real.negMulLog (ρ.real {(x, y)})) =
      ∑ z : X × Y, Real.negMulLog (ρ.real {z}) by rw [Fintype.sum_prod_type, Finset.sum_comm]]

/-- Arithmetic-average Normalized Mutual Information (matching scikit-learn's
`normalized_mutual_info_score` away from the degenerate $H(U) = H(V) = 0$ case where real
division returns $0$, `\label{def:preliminaries:nmi}`): $2 I(U; V) / (H(U) + H(V))$. -/
def normalizedMutualInfo {Ω X Y : Type*} [MeasurableSpace Ω] [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSpace Y] (U : Ω → X) (V : Ω → Y) (P : Measure Ω) : ℝ :=
  2 * discreteMutualInfo U V P /
    (InformationTheory.shannonEntropyRVReal U P + InformationTheory.shannonEntropyRVReal V P)

/-- Unfolding lemma for `normalizedMutualInfo`. -/
lemma normalizedMutualInfo_def {Ω X Y : Type*} [MeasurableSpace Ω] [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSpace Y] (U : Ω → X) (V : Ω → Y) (P : Measure Ω) :
    normalizedMutualInfo U V P =
      2 * discreteMutualInfo U V P /
        (InformationTheory.shannonEntropyRVReal U P +
          InformationTheory.shannonEntropyRVReal V P) := by rfl

/-- Normalized mutual information is nonnegative (`\label{def:preliminaries:nmi}`). -/
theorem normalizedMutualInfo_nonneg {Ω X Y : Type*} [MeasurableSpace Ω] [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSpace Y] {P : Measure Ω} [IsProbabilityMeasure P]
    (U : Ω → X) (V : Ω → Y) :
    0 ≤ normalizedMutualInfo U V P := by
  rw [normalizedMutualInfo_def, discreteMutualInfo_def]
  have h1 : 0 ≤ InformationTheory.shannonEntropyRVReal U P :=
    InformationTheory.shannonEntropyReal_nonneg _
  have h2 : 0 ≤ InformationTheory.shannonEntropyRVReal V P :=
    InformationTheory.shannonEntropyReal_nonneg _
  positivity

/-- Normalized mutual information is at most `1` (`\label{def:preliminaries:nmi}`). -/
theorem normalizedMutualInfo_le_one {Ω X Y : Type*} [MeasurableSpace Ω] [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → X} {V : Ω → Y}
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    normalizedMutualInfo U V P ≤ 1 := by
  rw [normalizedMutualInfo_def]
  refine div_le_one_of_le₀ ?_ (add_nonneg (InformationTheory.shannonEntropyReal_nonneg _)
    (InformationTheory.shannonEntropyReal_nonneg _))
  have hI_le_U : discreteMutualInfo U V P ≤ InformationTheory.shannonEntropyRVReal U P := by
    rw [discreteMutualInfo_def,
      InformationTheory.toReal_mutualInfoRV_eq_sub_condEntropyRVReal hU hV]
    linarith [InformationTheory.condEntropyRVReal_nonneg U V P]
  have hI_le_V : discreteMutualInfo U V P ≤ InformationTheory.shannonEntropyRVReal V P := by
    rw [discreteMutualInfo_def, InformationTheory.mutualInfoRV_comm hU hV,
      InformationTheory.toReal_mutualInfoRV_eq_sub_condEntropyRVReal hV hU]
    linarith [InformationTheory.condEntropyRVReal_nonneg V U P]
  linarith

/-- Normalized mutual information is symmetric in `U` and `V`
(`\label{def:preliminaries:nmi}`). -/
theorem normalizedMutualInfo_comm {Ω X Y : Type*} [MeasurableSpace Ω] [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → X} {V : Ω → Y}
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    normalizedMutualInfo U V P = normalizedMutualInfo V U P := by
  rw [normalizedMutualInfo_def, normalizedMutualInfo_def, discreteMutualInfo_def,
    discreteMutualInfo_def, InformationTheory.mutualInfoRV_comm hU hV, add_comm]

/-- When $H(U) + H(V) > 0$, $\mathrm{NMI}(U; V) = 0$ if and only if $U$ and $V$ are
independent (`\label{def:preliminaries:nmi}`). -/
theorem normalizedMutualInfo_eq_zero_iff_indepFun {Ω X Y : Type*} [MeasurableSpace Ω]
    [Fintype X] [Fintype Y] [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → X} {V : Ω → Y}
    (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hH : 0 < InformationTheory.shannonEntropyRVReal U P +
      InformationTheory.shannonEntropyRVReal V P) :
    normalizedMutualInfo U V P = 0 ↔ U ⟂ᵢ[P] V := by
  rw [normalizedMutualInfo_def, div_eq_zero_iff, or_iff_left hH.ne', mul_eq_zero,
    or_iff_right two_ne_zero, discreteMutualInfo_def, ENNReal.toReal_eq_zero_iff,
    or_iff_left (InformationTheory.mutualInfoRV_ne_top_of_fintype U V P),
    InformationTheory.mutualInfoRV_eq_zero_iff_indepFun hU hV]

/-- When $H(U) > 0$, $\mathrm{NMI}(U; U) = 1$ (`\label{def:preliminaries:nmi}`). -/
theorem normalizedMutualInfo_self {Ω X : Type*} [MeasurableSpace Ω] [Fintype X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → X}
    (hU : AEMeasurable U P) (hH : 0 < InformationTheory.shannonEntropyRVReal U P) :
    normalizedMutualInfo U U P = 1 := by
  rw [normalizedMutualInfo_def, discreteMutualInfo_def,
    InformationTheory.toReal_mutualInfoRV_eq_sub_condEntropyRVReal hU hU]
  have hcond : InformationTheory.condEntropyRVReal U U P = 0 := by
    change InformationTheory.condEntropyRVReal (id ∘ U) U P = 0
    exact InformationTheory.condEntropyRVReal_comp_self measurable_id hU
  rw [hcond, sub_zero]
  have hH0 : InformationTheory.shannonEntropyRVReal U P ≠ 0 := hH.ne'
  field_simp; ring

end Papers.arxiv_2602_09936

end
