module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Qing He, Wei Cai, "Weak Adversarial
   Neural Pushforward Method for the McKean-Vlasov / Mean-Field Fokker-Planck Equation",
   arXiv:2603.16186, https://arxiv.org/abs/2603.16186. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2603_16186.Basic
public import Papers.arxiv_2603_16186.MultivariateIBP
public import Papers.arxiv_2603_16186.Stationary
public import Papers.arxiv_2603_16186.TimeDependent

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Frequency Initialization, Transient Gaussian Solutions, and Benchmarks

This module formalizes the adversarial frequency initialization analysis, exact linear
McKean-Vlasov moment ODEs and transient Gaussian solutions (in classical strong PDE, nonlinear
`fokkerPlanckRhs`, and space-time plane-wave weak forms), benchmark experiment configurations in
dimensions 2, 5, 20, and 100, and explicit counterexamples documenting three formula discrepancies
in He and Cai (`arXiv:2603.16186`), under standard Lean axioms.

## Main declarations

* `twoPointStatResidual`, `twoPointStatResidual_eq`, `twoPointStatResidual_eq_statWeakResidual`,
  `twoPointStatResidual_eq_of_matching_variance`, `abs_sin_sub_mul_cos_le`,
  `twoPointStatResidual_small_freq_bound`, `twoPointStatResidual_large_freq_witness`: exact
  stationary weak residual of the symmetric two-point distribution, `O(|w|⁴)` small-frequency decay
  under variance matching, and `O(1)` large-frequency lower bound.
* `freqScaleRule`, `gaussianInnerProd_secondMoment`, `freqScaleRule_unit_std`: dimension-dependent
  frequency initialization scale `√(2λ) / (σ √n)` ensuring `O(1)` plane-wave phase variance.
* `exactMean`, `exactVar`, `hasDerivAt_exactMean`, `hasDerivAt_exactVar`, `exactVar_pos`,
  `tendsto_exactMean_atTop`, `tendsto_exactVar_atTop`: exact moment ODEs and long-time relaxation
  for the linear McKean-Vlasov benchmark.
* `transientGaussianPDF`, `transientGaussianPDF_hasDerivAt_time`,
  `transientGaussianPDF_solves_strong_pde`, `transientGaussianPDF_solves_fokkerPlanckRhs`:
  classical time-dependent Gaussian density solving both the linearized strong PDE and the full
  nonlinear McKean-Vlasov `fokkerPlanckRhs` equation pointwise on `ℝⁿ`.
* `transientGaussianMeasure`, `transientGaussianMeasure_eq_densityMeasure`,
  `meanPosition_transientGaussianMeasure`, `transientGaussianMeasure_solves_weak_planeWave`,
  `transientGaussianMeasure_solves_timeWeakResidual`:
  time-evolving Gaussian measure family, identification with `densityMeasure transientGaussianPDF`,
  mean position recovery, and space-time plane-wave weak solution for all `T ≥ 0` and `(w, κ, b)`.
* `BenchmarkConfig.stationaryVar_pos`, `benchmark_parameters`, `benchmark_table1_freqScales`,
  `benchmark_stationary_2d_20d`, `benchmark_transient_5d_100d`: dimension-specific verifications for
  Experiments 1-4 and Table 1 (`n ∈ {2, 5, 20, 100}`).
* `erratum_twoPoint_residual_mismatch`, `erratum_quad_drift_sign_mismatch`,
  `erratum_chemical_potential_diffusion_mismatch`, `erratum_chemical_potential_divergence_eq`:
  explicit counterexamples on genuine carriers for three formula discrepancies in the preprint.

## Source correspondence

* Section 3.2 (`eq:weakstat`, `eq:residual_stat`): `erratum_chemical_potential_diffusion_mismatch`,
  `erratum_chemical_potential_divergence_eq`, `erratum_quad_drift_sign_mismatch`.
* Section 4.1 (`eq:weaktime`): `transientGaussianMeasure`,
  `transientGaussianMeasure_solves_weak_planeWave`,
  `transientGaussianMeasure_solves_timeWeakResidual`.
* Section 4.5 (`eq:res_twopoint`, `eq:freqscaling`, Table 1): `twoPointStatResidual`,
  `twoPointStatResidual_eq`, `twoPointStatResidual_small_freq_bound`,
  `twoPointStatResidual_large_freq_witness`, `freqScaleRule`, `gaussianInnerProd_secondMoment`,
  `freqScaleRule_unit_std`, `erratum_twoPoint_residual_mismatch`.
* Section 5 (`eq:ODEs`, `eq:exact`, Experiments 1-4): `exactMean`, `exactVar`,
  `transientGaussianPDF`, `transientGaussianPDF_solves_strong_pde`,
  `transientGaussianMeasure_eq_densityMeasure`, `meanPosition_transientGaussianMeasure`,
  `transientGaussianMeasure_solves_timeWeakResidual`,
  `transientGaussianPDF_solves_fokkerPlanckRhs`, `benchmark_parameters`.

## Formalization Notes

* In `eq:res_twopoint` (`arXiv:2603.16186`), the displayed factors `sin(w a)` and `sin(b)`
  (and `cos(w a)` and `cos(b)`) are interchanged relative to the two-point expectation
  (`erratum_twoPoint_residual_mismatch`); `twoPointStatResidual_eq` proves the exact evaluation.
* In `eq:residual_stat` (`arXiv:2603.16186`), the combined quadratic drift contribution
  `(E_V + E_W)|_quad` is displayed with the negated drift `-λ x + m*` rather than `λ x - m*`
  (`erratum_quad_drift_sign_mismatch`).
* In Section 3.2 (`arXiv:2603.16186`), the linear diffusion term `(σ² / 2) Δρ` is displayed
  inside the divergence as `∇ · (ρ ∇((σ² / 2) ρ))` without a logarithm
  (`erratum_chemical_potential_diffusion_mismatch`, `erratum_chemical_potential_divergence_eq`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace NNReal Real Laplacian

namespace Papers.arxiv_2603_16186

/-! ### Two-Point Spurious Minimizer Analysis (`sec:freqinit`, `eq:res_twopoint`) -/

/-- Stationary weak residual of a 1D plane-wave test function `x ↦ sin (w * x + b)` under the
symmetric two-point measure `(1 / 2) δ_a + (1 / 2) δ_{-a}` for confinement parameter `θ` and
diffusion coefficient `σ`. -/
def twoPointStatResidual (σ θ a w b : ℝ) : ℝ :=
  -(∫ x, effectiveRate θ * x * (w * Real.cos (w * x + b)) ∂(twoPointMeasure a)) +
    (σ ^ 2 / 2) * ∫ x, (-w ^ 2 * Real.sin (w * x + b)) ∂(twoPointMeasure a)

/-- Unfolding lemma for `twoPointStatResidual`. -/
theorem twoPointStatResidual_def (σ θ a w b : ℝ) :
    twoPointStatResidual σ θ a w b =
      -(∫ x, effectiveRate θ * x * (w * Real.cos (w * x + b)) ∂(twoPointMeasure a)) +
        (σ ^ 2 / 2) * ∫ x, (-w ^ 2 * Real.sin (w * x + b)) ∂(twoPointMeasure a) := rfl

/-- Closed-form trigonometric evaluation of `twoPointStatResidual`. -/
theorem twoPointStatResidual_eq (σ θ a w b : ℝ) :
    twoPointStatResidual σ θ a w b =
      Real.sin b *
        (effectiveRate θ * a * w * Real.sin (w * a) - (σ ^ 2 * w ^ 2 / 2) * Real.cos (w * a)) := by
  rw [twoPointStatResidual_def,
    integral_twoPointMeasure a (fun x => effectiveRate θ * x * (w * Real.cos (w * x + b))),
    integral_twoPointMeasure a (fun x => -w ^ 2 * Real.sin (w * x + b))]
  simp only [smul_eq_mul, mul_neg, Real.cos_add, Real.cos_neg, Real.sin_add, Real.sin_neg]
  ring

/-- Equivalence between the 1D residual `twoPointStatResidual` and the general stationary weak
residual `statWeakResidual` on `EuclideanSpace ℝ (Fin 1)` for the embedded two-point measure. -/
theorem twoPointStatResidual_eq_statWeakResidual (σ θ a w b : ℝ) :
    twoPointStatResidual σ θ a w b =
      statWeakResidual σ (quadPotential θ) quadKernel
        (planeWave (EuclideanSpace.single (0 : Fin 1) w) b)
        ((twoPointMeasure a).map (fun x : ℝ => EuclideanSpace.single (0 : Fin 1) x)) := by
  let ι : ℝ → EuclideanSpace ℝ (Fin 1) := fun x => EuclideanSpace.single (0 : Fin 1) x
  let μ : Measure (EuclideanSpace ℝ (Fin 1)) := (twoPointMeasure a).map ι
  have hι_eq : ι = fun x : ℝ => x • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) :=
    funext fun x => by
      ext i
      simp [ι, Fin.eq_zero i]
  have hι_cont : Continuous ι := by
    rw [hι_eq]
    exact continuous_id.smul continuous_const
  have hι_meas : Measurable ι := hι_cont.measurable
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hι_meas.aemeasurable).mpr inferInstance
  have hμ_id : Integrable id μ := by
    refine (integrable_map_measure aestronglyMeasurable_id hι_meas.aemeasurable).mpr ?_
    have hhalf : (1 / 2 : ENNReal) ≠ ⊤ := by simp
    rw [twoPointMeasure_def]
    exact (((integrable_const (ι a)).congr (ae_eq_dirac ι).symm).smul_measure hhalf).add_measure
      (((integrable_const (ι (-a))).congr (ae_eq_dirac ι).symm).smul_measure hhalf)
  have hmean : meanPosition μ = 0 := by
    rw [meanPosition_def]
    dsimp only [μ]
    rw [integral_map (f := fun y => y) hι_meas.aemeasurable aestronglyMeasurable_id,
      hι_eq, integral_twoPointMeasure]
    simp only [smul_smul]
    module
  let wv : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 w
  have hwv_eq : wv = w • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
    ext i
    simp [wv, Fin.eq_zero i]
  have hinner : ∀ x : ℝ, ⟪wv, ι x⟫_ℝ = w * x := fun x => by
    rw [hwv_eq, hι_eq, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    simp [PiLp.norm_single]
  have hwv_norm : ‖wv‖ ^ 2 = w ^ 2 := by
    rw [hwv_eq, norm_smul, PiLp.norm_single, Real.norm_eq_abs, norm_one, mul_one, sq_abs]
  rw [quad_planeWave_statWeakResidual σ θ wv b μ hμ_id, hmean, inner_zero_right]
  simp_rw [add_zero]
  dsimp only [μ]
  rw [integral_map hι_meas.aemeasurable (by fun_prop),
    integral_map hι_meas.aemeasurable (by fun_prop)]
  simp_rw [hinner, hwv_norm, twoPointStatResidual_def, integral_twoPointMeasure]
  simp only [smul_eq_mul]
  ring

/-- Simplified two-point residual when the support radius `a` matches the stationary Gaussian
variance `σ² / (2 λ)` with `λ = effectiveRate θ ≠ 0`. -/
theorem twoPointStatResidual_eq_of_matching_variance {σ θ a w b : ℝ}
    (hlam : effectiveRate θ ≠ 0) (ha : a ^ 2 = σ ^ 2 / (2 * effectiveRate θ)) :
    twoPointStatResidual σ θ a w b =
      effectiveRate θ * a * w * Real.sin b * (Real.sin (w * a) - (w * a) * Real.cos (w * a)) := by
  have hσ : σ ^ 2 = 2 * effectiveRate θ * a ^ 2 := by
    rw [ha, mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hlam)]
  rw [twoPointStatResidual_eq, hσ]; ring

private lemma hasDerivAt_sin_sub_mul_cos (t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.sin s - s * Real.cos s) (t * Real.sin t) t := by
  have h := (Real.hasDerivAt_sin t).sub ((hasDerivAt_id t).mul (Real.hasDerivAt_cos t))
  refine h.congr_deriv ?_
  simp only [id_eq]; ring

private lemma cubic_sin_sub_mul_cos_nonneg {u : ℝ} (hu : 0 < u) (s : ℝ) (hs : |s| ≤ 1) :
    0 ≤ u ^ 3 / 3 + s * (Real.sin u - u * Real.cos u) := by
  let f : ℝ → ℝ := fun t => t ^ 3 / 3 + s * (Real.sin t - t * Real.cos t)
  let f' : ℝ → ℝ := fun t => t * (t + s * Real.sin t)
  have hf_deriv : ∀ t ∈ Set.Icc 0 u, HasDerivAt f (f' t) t := fun t _ => by
    refine (((hasDerivAt_pow 3 t).div_const 3).add
      ((hasDerivAt_sin_sub_mul_cos t).const_mul s)).congr_deriv ?_
    simp only [f']; ring
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hu
    (fun t ht => (hf_deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht => hf_deriv t (Set.Ioo_subset_Icc_self ht))
  have hsc : |s * Real.sin c| ≤ c := by
    rw [abs_mul]
    calc |s| * |Real.sin c| ≤ 1 * c :=
          mul_le_mul hs
            (by simpa [abs_of_pos hc.1] using (Real.abs_sin_le_abs : |Real.sin c| ≤ |c|))
            (abs_nonneg _) zero_le_one
      _ = c := one_mul c
  have hf0 : f 0 = 0 := by simp [f]
  rw [hf0, sub_zero, sub_zero] at hslope
  change 0 ≤ f u
  rw [← (eq_div_iff hu.ne').mp hslope]
  exact mul_nonneg (mul_nonneg hc.1.le (by linarith [(abs_le.mp hsc).1])) hu.le

private lemma abs_sin_sub_mul_cos_le_of_pos {u : ℝ} (hu : 0 < u) :
    |Real.sin u - u * Real.cos u| ≤ u ^ 3 / 3 := by
  have h1 := cubic_sin_sub_mul_cos_nonneg hu (-1) (by norm_num)
  have h2 := cubic_sin_sub_mul_cos_nonneg hu 1 (by norm_num)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Cubic remainder bound `|sin u - u cos u| ≤ |u|³ / 3` for all `u : ℝ`. -/
theorem abs_sin_sub_mul_cos_le (u : ℝ) :
    |Real.sin u - u * Real.cos u| ≤ |u| ^ 3 / 3 := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · have hsymm : Real.sin u - u * Real.cos u = -(Real.sin (-u) - (-u) * Real.cos (-u)) := by
      simp only [Real.sin_neg, Real.cos_neg]; ring
    rw [hsymm, abs_neg, abs_of_neg hu]
    exact abs_sin_sub_mul_cos_le_of_pos (neg_pos.mpr hu)
  · simp
  · rw [abs_of_pos hu]
    exact abs_sin_sub_mul_cos_le_of_pos hu

/-- Quartic small-frequency decay bound `|R_two| ≤ (λ a⁴ |w|⁴ / 3) |sin b|` under variance
matching `a² = σ² / (2 λ)` when `0 < λ`. -/
theorem twoPointStatResidual_small_freq_bound {σ θ a w b : ℝ}
    (hlam : 0 < effectiveRate θ) (ha : a ^ 2 = σ ^ 2 / (2 * effectiveRate θ)) :
    |twoPointStatResidual σ θ a w b| ≤
      (effectiveRate θ * a ^ 4 * |w| ^ 4 / 3) * |Real.sin b| := by
  rw [twoPointStatResidual_eq_of_matching_variance hlam.ne' ha]
  simp only [abs_mul, abs_of_pos hlam]
  have hrem := abs_sin_sub_mul_cos_le (w * a)
  rw [abs_mul] at hrem
  have ha4 : |a| ^ 4 = a ^ 4 := by rw [show |a| ^ 4 = (|a| ^ 2) ^ 2 by ring, sq_abs]; ring
  have hpre : 0 ≤ effectiveRate θ * |a| * |w| * |Real.sin b| := by positivity
  calc effectiveRate θ * |a| * |w| * |Real.sin b| * |Real.sin (w * a) - w * a * Real.cos (w * a)|
      ≤ effectiveRate θ * |a| * |w| * |Real.sin b| * ((|w| * |a|) ^ 3 / 3) :=
        mul_le_mul_of_nonneg_left hrem hpre
    _ = (effectiveRate θ * |a| ^ 4 * |w| ^ 4 / 3) * |Real.sin b| := by ring
    _ = (effectiveRate θ * a ^ 4 * |w| ^ 4 / 3) * |Real.sin b| := by rw [ha4]

/-- Large-frequency witness: at `w = π / (2 a)` (`a ≠ 0`) and `b = π / 2`, the two-point residual
has magnitude `(π / 2) |λ|`, independent of `a` and `σ`. -/
theorem twoPointStatResidual_large_freq_witness (σ θ : ℝ) {a : ℝ} (ha : a ≠ 0) :
    |twoPointStatResidual σ θ a (Real.pi / (2 * a)) (Real.pi / 2)| =
      (Real.pi / 2) * |effectiveRate θ| := by
  have hwa : (Real.pi / (2 * a)) * a = Real.pi / 2 := by field_simp
  have ha_cancel : a * (Real.pi / (2 * a)) = Real.pi / 2 := by field_simp
  rw [twoPointStatResidual_eq, hwa, Real.sin_pi_div_two, Real.cos_pi_div_two]
  have hprod : effectiveRate θ * a * (Real.pi / (2 * a)) * 1 -
      (σ ^ 2 * (Real.pi / (2 * a)) ^ 2 / 2) * 0 = (Real.pi / 2) * effectiveRate θ := by
    rw [mul_zero, sub_zero, mul_one, mul_assoc, ha_cancel, mul_comm]
  rw [one_mul, hprod, abs_mul, abs_of_pos Real.pi_div_two_pos]

/-! ### Dimension-Dependent Frequency Scaling Rule (`sec:freqinit`, `eq:freqscaling`) -/

/-- Dimension-dependent frequency initialization scale `σ_w = √(2 λ) / (σ √n)`. -/
def freqScaleRule (σ θ : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (2 * effectiveRate θ) / (σ * Real.sqrt n)

/-- Unfolding lemma for `freqScaleRule`. -/
theorem freqScaleRule_def (σ θ : ℝ) (n : ℕ) :
    freqScaleRule σ θ n = Real.sqrt (2 * effectiveRate θ) / (σ * Real.sqrt n) := rfl

private lemma posSemidef_coe_smul_one_local (n : ℕ) (v : ℝ≥0) :
    ((v : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef :=
  Matrix.PosSemidef.one.smul v.coe_nonneg

private lemma integral_inner_sq_centered_multivariateGaussian {n : ℕ}
    (w : EuclideanSpace ℝ (Fin n)) (v : ℝ≥0) :
    ∫ x : EuclideanSpace ℝ (Fin n), ⟪w, x⟫_ℝ ^ 2
        ∂(multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) ((v : ℝ) • 1)) =
      (v : ℝ) * ‖w‖ ^ 2 := by
  let μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
    ((v : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))
  have hcov := TauCeti.covarianceBilin_eq_covMatrix μ IsGaussian.memLp_two_id w w
  have hmat : TauCeti.covMatrix μ = (v : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) :=
    TauCeti.Probability.covMatrix_multivariateGaussian 0 (posSemidef_coe_smul_one_local n v)
  have happly := covarianceBilin_apply (μ := μ) IsGaussian.memLp_two_id w w
  simp only [μ, id_eq] at happly
  rw [integral_id_multivariateGaussian] at happly
  simp only [sub_zero, ← sq] at happly
  rw [← happly, hcov, hmat]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- Second moment of the random inner product `⟪w, x⟫` for independent isotropic Gaussians
`w ~ N(0, σ_w² Iₙ)` and `x ~ N(0, v Iₙ)`: `𝔼[⟪w, x⟫²] = n σ_w² v`. -/
theorem gaussianInnerProd_secondMoment (n : ℕ) (σ_w : ℝ) (v : ℝ≥0) :
    ∫ w : EuclideanSpace ℝ (Fin n),
      ∫ x : EuclideanSpace ℝ (Fin n), ⟪w, x⟫_ℝ ^ 2
        ∂(multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) ((v : ℝ) • 1))
        ∂(multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) ((σ_w ^ 2) • 1)) =
      (n : ℝ) * σ_w ^ 2 * (v : ℝ) := by
  let vw : ℝ≥0 := ⟨σ_w ^ 2, sq_nonneg σ_w⟩
  simp_rw [integral_inner_sq_centered_multivariateGaussian _ v, integral_const_mul,
    show σ_w ^ 2 = (vw : ℝ) from rfl, integral_norm_sq_centered_multivariateGaussian n vw]; ring

/-- Unit standard deviation characterization: `√(n σ_w² (σ² / (2 λ))) = 1` if and only if
`σ_w = freqScaleRule σ θ n` for positive `n, σ, λ, σ_w`. -/
theorem freqScaleRule_unit_std {n : ℕ} {σ θ σ_w : ℝ}
    (hn : 0 < n) (hσ : 0 < σ) (hlam : 0 < effectiveRate θ) (hσw : 0 < σ_w) :
    Real.sqrt ((n : ℝ) * σ_w ^ 2 * (σ ^ 2 / (2 * effectiveRate θ))) = 1 ↔
      σ_w = freqScaleRule σ θ n := by
  rw [Real.sqrt_eq_iff_eq_sq (by positivity) zero_le_one, one_pow,
    (sq_eq_sq₀ hσw.le (by rw [freqScaleRule_def]; positivity)).symm, freqScaleRule_def, div_pow,
    mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (Nat.cast_pos.mpr hn).le]
  constructor <;> intro h <;> field_simp at h ⊢ <;> linarith

/-! ### Linear McKean-Vlasov Moment ODEs & Exact Transient Solution (`sec:experiments`, `eq:ODEs`,
`eq:exact`, `eq:weaktime`) -/

/-- Exact mean trajectory `m(t) = exp(-θ t) m₀` of the linear McKean-Vlasov system. -/
def exactMean {n : ℕ} (m₀ : EuclideanSpace ℝ (Fin n)) (θ t : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  Real.exp (-θ * t) • m₀

/-- Unfolding lemma for `exactMean`. -/
theorem exactMean_def {n : ℕ} (m₀ : EuclideanSpace ℝ (Fin n)) (θ t : ℝ) :
    exactMean m₀ θ t = Real.exp (-θ * t) • m₀ := rfl

/-- Initial value `m(0) = m₀` of the exact mean trajectory. -/
@[simp]
theorem exactMean_zero {n : ℕ} (m₀ : EuclideanSpace ℝ (Fin n)) (θ : ℝ) :
    exactMean m₀ θ 0 = m₀ := by
  simp [exactMean_def]

/-- Exact per-coordinate variance trajectory
`Σ(t) = (S0 - σ² / (2 λ)) exp(-2 λ t) + σ² / (2 λ)` with `λ = effectiveRate θ`. -/
def exactVar (S0 θ σ t : ℝ) : ℝ :=
  (S0 - σ ^ 2 / (2 * effectiveRate θ)) * Real.exp (-2 * effectiveRate θ * t) +
    σ ^ 2 / (2 * effectiveRate θ)

/-- Unfolding lemma for `exactVar`. -/
theorem exactVar_def (S0 θ σ t : ℝ) :
    exactVar S0 θ σ t =
      (S0 - σ ^ 2 / (2 * effectiveRate θ)) * Real.exp (-2 * effectiveRate θ * t) +
        σ ^ 2 / (2 * effectiveRate θ) := rfl

/-- Initial value `Σ(0) = S0` of the exact variance trajectory. -/
@[simp]
theorem exactVar_zero (S0 θ σ : ℝ) : exactVar S0 θ σ 0 = S0 := by
  simp [exactVar_def]

/-- Moment ODE for the mean: `d/dt m(t) = -θ m(t)`. -/
theorem hasDerivAt_exactMean {n : ℕ} (m₀ : EuclideanSpace ℝ (Fin n)) (θ t : ℝ) :
    HasDerivAt (exactMean m₀ θ) (-θ • exactMean m₀ θ t) t := by
  have hexp : HasDerivAt (fun s => Real.exp (-θ * s)) (Real.exp (-θ * t) * (-θ)) t :=
    (Real.hasDerivAt_exp (-θ * t)).comp t
      (((hasDerivAt_id t).const_mul (-θ)).congr_deriv (mul_one _))
  have hsmul := hexp.smul_const m₀
  rw [show (fun s => Real.exp (-θ * s) • m₀) = exactMean m₀ θ from
    (funext (exactMean_def m₀ θ)).symm] at hsmul
  refine hsmul.congr_deriv ?_
  rw [exactMean_def, smul_smul, mul_comm]

/-- Moment ODE for the variance: `d/dt Σ(t) = -2 λ Σ(t) + σ²` whenever `λ = effectiveRate θ ≠ 0`. -/
theorem hasDerivAt_exactVar (S0 θ σ t : ℝ) (hlam : effectiveRate θ ≠ 0) :
    HasDerivAt (exactVar S0 θ σ) (-2 * effectiveRate θ * exactVar S0 θ σ t + σ ^ 2) t := by
  have hexp : HasDerivAt (fun s => Real.exp (-2 * effectiveRate θ * s))
      (Real.exp (-2 * effectiveRate θ * t) * (-2 * effectiveRate θ)) t :=
    (Real.hasDerivAt_exp (-2 * effectiveRate θ * t)).comp t
      (((hasDerivAt_id t).const_mul (-2 * effectiveRate θ)).congr_deriv (mul_one _))
  have hmul := (hexp.const_mul (S0 - σ ^ 2 / (2 * effectiveRate θ))).add_const
    (σ ^ 2 / (2 * effectiveRate θ))
  rw [show (fun s => (S0 - σ ^ 2 / (2 * effectiveRate θ)) *
      Real.exp (-2 * effectiveRate θ * s) + σ ^ 2 / (2 * effectiveRate θ)) =
      exactVar S0 θ σ from (funext (exactVar_def S0 θ σ)).symm] at hmul
  refine hmul.congr_deriv ?_
  rw [exactVar_def]; field_simp; ring

private lemma min_le_exactVar (S0 : ℝ) {θ σ t : ℝ} (hlam : 0 < effectiveRate θ) (ht : 0 ≤ t) :
    min S0 (σ ^ 2 / (2 * effectiveRate θ)) ≤ exactVar S0 θ σ t := by
  rw [exactVar_def]
  set eqVar : ℝ := σ ^ 2 / (2 * effectiveRate θ)
  have hexp_pos : 0 < Real.exp (-2 * effectiveRate θ * t) := Real.exp_pos _
  have hexp_le : Real.exp (-2 * effectiveRate θ * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  rcases le_total S0 eqVar with hle | hle
  · have hmul := mul_le_mul_of_nonpos_left hexp_le (sub_nonpos.mpr hle)
    exact (min_le_left S0 eqVar).trans (by linarith)
  · have hmul := mul_nonneg (sub_nonneg.mpr hle) hexp_pos.le
    exact (min_le_right S0 eqVar).trans (by linarith)

/-- Nonnegativity of `exactVar S0 θ σ t` for `0 ≤ S0`, `0 < effectiveRate θ`, and `0 ≤ t`. -/
theorem exactVar_nonneg {S0 θ σ t : ℝ} (hS : 0 ≤ S0) (hlam : 0 < effectiveRate θ) (ht : 0 ≤ t) :
    0 ≤ exactVar S0 θ σ t :=
  (le_min hS (by positivity)).trans (min_le_exactVar S0 hlam ht)

/-- Strict positivity of `exactVar S0 θ σ t` when `0 < S0`, `0 < effectiveRate θ`, and `0 ≤ t`. -/
theorem exactVar_pos {S0 θ σ t : ℝ} (hS : 0 < S0) (hlam : 0 < effectiveRate θ) (ht : 0 ≤ t) :
    0 < exactVar S0 θ σ t := by
  rcases eq_or_ne σ 0 with rfl | hσ
  · rw [exactVar_def]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero,
      add_zero]
    positivity
  · exact (lt_min hS (by positivity)).trans_le (min_le_exactVar S0 hlam ht)

/-- Strict positivity of `exactVar S0 θ σ t` when `0 ≤ S0`, `0 < effectiveRate θ`, `σ ≠ 0`, and
`0 < t`. -/
theorem exactVar_pos_of_nonneg {S0 θ σ t : ℝ} (hS : 0 ≤ S0) (hlam : 0 < effectiveRate θ)
    (hσ : σ ≠ 0) (ht : 0 < t) :
    0 < exactVar S0 θ σ t := by
  rcases eq_or_lt_of_le hS with rfl | hS_pos
  · rw [exactVar_def]
    have h1 : Real.exp (-2 * effectiveRate θ * t) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    have heq : 0 < σ ^ 2 / (2 * effectiveRate θ) := by positivity
    nlinarith
  · exact exactVar_pos hS_pos hlam ht.le

/-- Long-time convergence `m(t) → 0` as `t → +∞` when `0 < θ`. -/
theorem tendsto_exactMean_atTop {n : ℕ} (m₀ : EuclideanSpace ℝ (Fin n)) {θ : ℝ} (hθ : 0 < θ) :
    Filter.Tendsto (exactMean m₀ θ) Filter.atTop (nhds 0) := by
  have hexp := Real.tendsto_exp_atBot.comp
    (Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hθ) Filter.tendsto_id)
  rw [show exactMean m₀ θ = fun t => Real.exp (-θ * t) • m₀ from funext (exactMean_def m₀ θ)]
  simpa using hexp.smul_const m₀

/-- Long-time convergence `Σ(t) → σ² / (2 λ)` as `t → +∞` when `0 < λ = effectiveRate θ`. -/
theorem tendsto_exactVar_atTop (S0 : ℝ) {θ : ℝ} (σ : ℝ) (hlam : 0 < effectiveRate θ) :
    Filter.Tendsto (exactVar S0 θ σ) Filter.atTop (nhds (σ ^ 2 / (2 * effectiveRate θ))) := by
  have hexp := Real.tendsto_exp_atBot.comp (Filter.Tendsto.const_mul_atTop_of_neg
    (show -2 * effectiveRate θ < (0 : ℝ) by linarith) Filter.tendsto_id)
  rw [show exactVar S0 θ σ = fun t =>
      (S0 - σ ^ 2 / (2 * effectiveRate θ)) * Real.exp (-2 * effectiveRate θ * t) +
        σ ^ 2 / (2 * effectiveRate θ) from funext (exactVar_def S0 θ σ)]
  simpa using (tendsto_const_nhds.mul hexp).add_const (σ ^ 2 / (2 * effectiveRate θ))

/-! ### Classical Time-Dependent PDE Solution (`transientGaussianPDF`) -/

/-- Exact time-dependent Gaussian probability density function
`ρ(t, x) = (2π Σ(t))^(-n/2) exp(-‖x - m(t)‖² / (2 Σ(t)))` on `ℝⁿ`. -/
def transientGaussianPDF {n : ℕ} (m₀ : EuclideanSpace ℝ (Fin n)) (S0 θ σ t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (2 * Real.pi * exactVar S0 θ σ t) ^ (-(n : ℝ) / 2) *
    Real.exp (-‖x - exactMean m₀ θ t‖ ^ 2 / (2 * exactVar S0 θ σ t))

/-- Unfolding lemma for `transientGaussianPDF`. -/
theorem transientGaussianPDF_def {n : ℕ} (m₀ : EuclideanSpace ℝ (Fin n)) (S0 θ σ t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    transientGaussianPDF m₀ S0 θ σ t x =
      (2 * Real.pi * exactVar S0 θ σ t) ^ (-(n : ℝ) / 2) *
        Real.exp (-‖x - exactMean m₀ θ t‖ ^ 2 / (2 * exactVar S0 θ σ t)) := rfl

/-- Exact time derivative of `transientGaussianPDF` for `0 < S0`, `0 < effectiveRate θ`, and
`0 ≤ t`. -/
theorem transientGaussianPDF_hasDerivAt_time {n : ℕ} (m₀ : EuclideanSpace ℝ (Fin n))
    (S0 θ σ t : ℝ) (hS : 0 < S0) (hlam : 0 < effectiveRate θ) (ht : 0 ≤ t)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun s => transientGaussianPDF m₀ S0 θ σ s x)
      (transientGaussianPDF m₀ S0 θ σ t x *
        (-(n : ℝ) * (-2 * effectiveRate θ * exactVar S0 θ σ t + σ ^ 2) /
          (2 * exactVar S0 θ σ t) -
          ⟪x - exactMean m₀ θ t, θ • exactMean m₀ θ t⟫_ℝ / exactVar S0 θ σ t +
          ‖x - exactMean m₀ θ t‖ ^ 2 * (-2 * effectiveRate θ * exactVar S0 θ σ t + σ ^ 2) /
            (2 * exactVar S0 θ σ t ^ 2))) t := by
  set v : ℝ := exactVar S0 θ σ t
  set v' : ℝ := -2 * effectiveRate θ * v + σ ^ 2
  set m : EuclideanSpace ℝ (Fin n) := exactMean m₀ θ t
  have hv_pos : 0 < v := exactVar_pos hS hlam ht
  have hv_deriv : HasDerivAt (exactVar S0 θ σ) v' t := hasDerivAt_exactVar S0 θ σ t hlam.ne'
  have hg₁_pos : 0 < 2 * Real.pi * v := mul_pos (mul_pos two_pos Real.pi_pos) hv_pos
  have hf₁_deriv : HasDerivAt (fun s => (2 * Real.pi * exactVar S0 θ σ s) ^ (-(n : ℝ) / 2))
      ((2 * Real.pi * v) ^ (-(n : ℝ) / 2) * (-(n : ℝ) * v' / (2 * v))) t := by
    refine ((hv_deriv.const_mul (2 * Real.pi)).rpow_const (p := -(n : ℝ) / 2)
      (Or.inl hg₁_pos.ne')).congr_deriv ?_
    rw [Real.rpow_sub_one hg₁_pos.ne']; field_simp
  have hdiff_m : HasDerivAt (fun s => x - exactMean m₀ θ s) (θ • m) t := by
    simpa using (hasDerivAt_exactMean m₀ θ t).const_sub x
  have hnorm_deriv : HasDerivAt (fun s => ‖x - exactMean m₀ θ s‖ ^ 2)
      (2 * ⟪x - m, θ • m⟫_ℝ) t := by
    have hinner := hdiff_m.inner ℝ hdiff_m
    simp_rw [real_inner_self_eq_norm_sq] at hinner
    refine hinner.congr_deriv ?_
    rw [real_inner_comm (θ • m) (x - m)]; ring
  have hexp_arg : HasDerivAt
      (fun s => -‖x - exactMean m₀ θ s‖ ^ 2 / (2 * exactVar S0 θ σ s))
      (-⟪x - m, θ • m⟫_ℝ / v + ‖x - m‖ ^ 2 * v' / (2 * v ^ 2)) t := by
    refine (hnorm_deriv.neg.div (hv_deriv.const_mul 2)
      (mul_ne_zero two_ne_zero hv_pos.ne')).congr_deriv ?_
    dsimp only [v, v', m, Pi.neg_apply]; field_simp; ring
  refine (hf₁_deriv.mul ((Real.hasDerivAt_exp _).comp t hexp_arg)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s => (transientGaussianPDF_def m₀ S0 θ σ s x).symm)
    |>.congr_deriv ?_
  rw [transientGaussianPDF_def]; dsimp only [v, v', m, Function.comp_apply]; ring

private lemma hasGradientAt_transientGaussianPDF {n : ℕ} (m₀ : EuclideanSpace ℝ (Fin n))
    (S0 θ σ t : ℝ) (hS : 0 < S0) (hlam : 0 < effectiveRate θ) (ht : 0 ≤ t)
    (y : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (transientGaussianPDF m₀ S0 θ σ t)
      ((-(transientGaussianPDF m₀ S0 θ σ t y / exactVar S0 θ σ t)) •
        (y - exactMean m₀ θ t)) y := by
  set v : ℝ := exactVar S0 θ σ t
  set m : EuclideanSpace ℝ (Fin n) := exactMean m₀ θ t
  have hv_pos : 0 < v := exactVar_pos hS hlam ht
  have harg : HasGradientAt (fun z : EuclideanSpace ℝ (Fin n) => -‖z - m‖ ^ 2 / (2 * v))
      ((-(1 / v)) • (y - m)) y := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have h1 := (TauCeti.hasGradientAt_norm_sq_sub m y).hasFDerivAt.const_mul (-(1 / (2 * v)))
    rw [show (fun z : EuclideanSpace ℝ (Fin n) => -(1 / (2 * v)) * ‖z - m‖ ^ 2) =
      fun z => -‖z - m‖ ^ 2 / (2 * v) from by ext z; ring] at h1
    refine h1.congr_fderiv ?_
    ext z
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      InnerProductSpace.toDual_apply_apply, real_inner_smul_left]
    field_simp
  have hexp : HasGradientAt
      (fun z : EuclideanSpace ℝ (Fin n) => Real.exp (-‖z - m‖ ^ 2 / (2 * v)))
      ((Real.exp (-‖y - m‖ ^ 2 / (2 * v)) * (-(1 / v))) • (y - m)) y := by
    rw [show (fun z : EuclideanSpace ℝ (Fin n) => Real.exp (-‖z - m‖ ^ 2 / (2 * v))) =
      Real.exp ∘ fun z => -‖z - m‖ ^ 2 / (2 * v) from rfl]
    simpa [smul_smul] using
      HasDerivAt.comp_hasGradientAt (f := Real.exp) (Real.hasDerivAt_exp _) harg
  rw [hasGradientAt_iff_hasFDerivAt]
  have hfull := hexp.hasFDerivAt.const_mul ((2 * Real.pi * v) ^ (-(n : ℝ) / 2))
  rw [show (fun z : EuclideanSpace ℝ (Fin n) =>
      (2 * Real.pi * v) ^ (-(n : ℝ) / 2) * Real.exp (-‖z - m‖ ^ 2 / (2 * v))) =
      transientGaussianPDF m₀ S0 θ σ t from by ext z; rw [transientGaussianPDF_def]] at hfull
  refine hfull.congr_fderiv ?_
  ext z
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    InnerProductSpace.toDual_apply_apply, real_inner_smul_left, transientGaussianPDF_def]
  dsimp only [v, m]; ring

private lemma laplacian_transientGaussianPDF {n : ℕ} (m₀ : EuclideanSpace ℝ (Fin n))
    (S0 θ σ t : ℝ) (hS : 0 < S0) (hlam : 0 < effectiveRate θ) (ht : 0 ≤ t)
    (x : EuclideanSpace ℝ (Fin n)) :
    Δ (transientGaussianPDF m₀ S0 θ σ t) x =
      transientGaussianPDF m₀ S0 θ σ t x *
        (‖x - exactMean m₀ θ t‖ ^ 2 / exactVar S0 θ σ t ^ 2 -
          (n : ℝ) / exactVar S0 θ σ t) := by
  set v : ℝ := exactVar S0 θ σ t
  set m : EuclideanSpace ℝ (Fin n) := exactMean m₀ θ t
  set ρ : EuclideanSpace ℝ (Fin n) → ℝ := transientGaussianPDF m₀ S0 θ σ t
  have hρ_diff : Differentiable ℝ ρ := fun y =>
    (hasGradientAt_transientGaussianPDF m₀ S0 θ σ t hS hlam ht y).differentiableAt
  have hfderiv : fderiv ℝ ρ =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).toContinuousLinearMap ∘
        fun y => (-(ρ y / v)) • (y - m) := by
    ext y z
    exact congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ => L z)
      (hasGradientAt_transientGaussianPDF m₀ S0 θ σ t hS hlam ht y).hasFDerivAt.fderiv
  have hdiff : DifferentiableAt ℝ (fderiv ℝ ρ) x := by
    have hneg : DifferentiableAt ℝ (fun y => -(ρ y / v)) x := by
      have h : (fun y => -(ρ y / v)) = fun y => -(ρ y * v⁻¹) := by ext y; rw [div_eq_mul_inv]
      rw [h]
      exact ((hρ_diff x).mul (differentiableAt_const v⁻¹)).neg
    have hsub : DifferentiableAt ℝ (fun y => y - m) x := differentiableAt_id.sub_const m
    rw [hfderiv]
    exact ((InnerProductSpace.toDual ℝ
      (EuclideanSpace ℝ (Fin n))).toContinuousLinearMap.differentiableAt).comp x (hneg.smul hsub)
  have hpd1 : ∀ i : Fin n, EuclideanSpace.coordPartialDeriv i ρ =
      fun y => -(1 / v) * (ρ y * (y i - m i)) := fun i => by
    ext y
    rw [EuclideanSpace.coordPartialDeriv_eq_inner_gradient,
      (hasGradientAt_transientGaussianPDF m₀ S0 θ σ t hS hlam ht y).gradient,
      real_inner_smul_left, inner_sub_left]
    simp only [EuclideanSpace.inner_single_right, one_mul, conj_trivial]
    ring
  have hproj : ∀ i : Fin n, (fun y : EuclideanSpace ℝ (Fin n) => y i - m i) =
      fun y => (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))) y - m i := fun i => by
    ext y
    simp [innerSL_apply_apply, EuclideanSpace.inner_single_left]
  rw [laplacian_eq_sum_secondPartialDeriv hdiff]
  have hpd2 : ∀ i : Fin n,
      EuclideanSpace.coordPartialDeriv i (EuclideanSpace.coordPartialDeriv i ρ) x =
        ρ x * ((x i - m i) ^ 2 / v ^ 2 - 1 / v) := fun i => by
    have hlin_diff : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin n) => y i - m i) x := by
      rw [hproj i]
      exact (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).differentiableAt.sub_const (m i)
    rw [hpd1 i]
    change EuclideanSpace.coordPartialDeriv i (fun y => -(1 / v) • (ρ y * (y i - m i))) x = _
    rw [EuclideanSpace.coordPartialDeriv_const_smul,
      EuclideanSpace.coordPartialDeriv_mul (hρ_diff x) hlin_diff, hpd1 i,
      show EuclideanSpace.coordPartialDeriv i
          (fun y : EuclideanSpace ℝ (Fin n) => y i - m i) x = 1 from by
        rw [EuclideanSpace.coordPartialDeriv_def, hproj i, fderiv_sub_const,
          ContinuousLinearMap.fderiv, innerSL_apply_apply, real_inner_self_eq_norm_sq,
          (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin n)).1 i, one_pow]]
    dsimp only; ring
  simp_rw [hpd2, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [show ∑ i : Fin n, (x i - m i) ^ 2 / v ^ 2 = ‖x - m‖ ^ 2 / v ^ 2 from by
    rw [← Finset.sum_div, EuclideanSpace.norm_sq_eq]; simp]; ring

private lemma transientGaussianPDF_solves_strong_pde_aux {n : ℕ} (m₀ : EuclideanSpace ℝ (Fin n))
    {S0 θ σ t : ℝ} (hS : 0 < S0) (hlam : 0 < effectiveRate θ) (ht : 0 ≤ t)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun s => transientGaussianPDF m₀ S0 θ σ s x)
      (-EuclideanSpace.divergence (fun y => transientGaussianPDF m₀ S0 θ σ t y •
        (-(effectiveRate θ) • y + exactMean m₀ θ t)) x +
        (σ ^ 2 / 2) * Δ (transientGaussianPDF m₀ S0 θ σ t) x) t := by
  set v : ℝ := exactVar S0 θ σ t
  set m : EuclideanSpace ℝ (Fin n) := exactMean m₀ θ t
  have hv_ne : exactVar S0 θ σ t ≠ 0 := (exactVar_pos hS hlam ht).ne'
  have htime := transientGaussianPDF_hasDerivAt_time m₀ S0 θ σ t hS hlam ht x
  have hlap := laplacian_transientGaussianPDF m₀ S0 θ σ t hS hlam ht x
  let F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun y => -(effectiveRate θ) • y + m
  have hF_fderiv : HasFDerivAt F
      (-(effectiveRate θ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) x :=
    ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul (-(effectiveRate θ))).add_const m
  have hF_div : EuclideanSpace.divergence F x = -(n : ℝ) * effectiveRate θ := by
    rw [EuclideanSpace.divergence_eq_sum_inner_fderiv, hF_fderiv.fderiv]
    simp [EuclideanSpace.inner_single_right]
  have hρ_grad := hasGradientAt_transientGaussianPDF m₀ S0 θ σ t hS hlam ht x
  have hdiv_smul := EuclideanSpace.divergence_smul
    hρ_grad.differentiableAt hF_fderiv.differentiableAt
  rw [hρ_grad.gradient, hF_div] at hdiv_smul
  have hinner_drift : ⟪x - m, -(effectiveRate θ) • x + m⟫_ℝ =
      -(effectiveRate θ * ‖x - m‖ ^ 2 + ⟪x - m, θ • m⟫_ℝ) := by
    rw [show -(effectiveRate θ) • x + m = -(effectiveRate θ • (x - m) + θ • m) from by
      rw [effectiveRate_def]; module, inner_neg_right, inner_add_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
  rw [real_inner_smul_left, hinner_drift] at hdiv_smul
  refine htime.congr_deriv ?_
  rw [hdiv_smul, hlap]
  dsimp only [v, m]; field_simp [hv_ne]; ring

/-- Strong PDE verification: `transientGaussianPDF` satisfies the linear McKean-Vlasov
Fokker-Planck equation `∂_t ρ = -∇ · (ρ (-λ x + m(t))) + (σ² / 2) Δρ` pointwise for all
`n : ℕ`, `0 < S0`, `0 < effectiveRate θ`, `0 ≤ t`, and `x : EuclideanSpace ℝ (Fin n)`. -/
theorem transientGaussianPDF_solves_strong_pde {n : ℕ} (m₀ : EuclideanSpace ℝ (Fin n))
    {S0 θ σ t : ℝ} (hS : 0 < S0) (hlam : 0 < effectiveRate θ) (ht : 0 ≤ t)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun s => transientGaussianPDF m₀ S0 θ σ s x)
      (-EuclideanSpace.divergence (fun y => transientGaussianPDF m₀ S0 θ σ t y •
        (-(effectiveRate θ) • y + exactMean m₀ θ t)) x +
        (σ ^ 2 / 2) * Δ (transientGaussianPDF m₀ S0 θ σ t) x) t :=
  transientGaussianPDF_solves_strong_pde_aux m₀ hS hlam ht x

/-! ### Exact Transient Gaussian Measure & Space-Time Weak Solution (`eq:weaktime`) -/

/-- Time-evolving Gaussian probability measure `μ(t) = N(m(t), Σ(t) Iₙ)` for `0 ≤ S0`,
`0 < effectiveRate θ`, and `0 ≤ t`. -/
def transientGaussianMeasure {n : ℕ} (m₀ : EuclideanSpace ℝ (Fin n)) {S0 θ : ℝ} (σ : ℝ)
    (hS : 0 ≤ S0) (hlam : 0 < effectiveRate θ) (t : ℝ) (ht : 0 ≤ t) :
    Measure (EuclideanSpace ℝ (Fin n)) :=
  let v : ℝ≥0 := ⟨exactVar S0 θ σ t, exactVar_nonneg hS hlam ht⟩
  multivariateGaussian (exactMean m₀ θ t) ((v : ℝ) • 1)

/-- Unfolding lemma for `transientGaussianMeasure`. -/
theorem transientGaussianMeasure_def {n : ℕ} (m₀ : EuclideanSpace ℝ (Fin n)) {S0 θ : ℝ} (σ : ℝ)
    (hS : 0 ≤ S0) (hlam : 0 < effectiveRate θ) (t : ℝ) (ht : 0 ≤ t) :
    transientGaussianMeasure m₀ σ hS hlam t ht =
      multivariateGaussian (exactMean m₀ θ t)
        ((⟨exactVar S0 θ σ t, exactVar_nonneg hS hlam ht⟩ : ℝ≥0) • 1) := rfl

/-- `transientGaussianMeasure` is a probability measure for every `t ≥ 0`. -/
instance isProbabilityMeasure_transientGaussianMeasure {n : ℕ}
    (m₀ : EuclideanSpace ℝ (Fin n)) {S0 θ : ℝ} (σ : ℝ) (hS : 0 ≤ S0)
    (hlam : 0 < effectiveRate θ) (t : ℝ) (ht : 0 ≤ t) :
    IsProbabilityMeasure (transientGaussianMeasure m₀ σ hS hlam t ht) := by
  rw [transientGaussianMeasure_def]; infer_instance

/-- At `t = 0`, `transientGaussianMeasure` recovers `N(m₀, S0 Iₙ)`. -/
@[simp]
theorem transientGaussianMeasure_zero {n : ℕ} (m₀ : EuclideanSpace ℝ (Fin n)) {S0 θ : ℝ} (σ : ℝ)
    (hS : 0 ≤ S0) (hlam : 0 < effectiveRate θ) :
    transientGaussianMeasure m₀ σ hS hlam 0 le_rfl =
      multivariateGaussian m₀ ((⟨S0, hS⟩ : ℝ≥0) • 1) := by
  simp [transientGaussianMeasure_def]

/-- For `0 < S0`, `0 < effectiveRate θ`, and `0 ≤ t`, `transientGaussianMeasure` equals the
Lebesgue measure with density `transientGaussianPDF m₀ S0 θ σ t`. -/
theorem transientGaussianMeasure_eq_densityMeasure {n : ℕ}
    (m₀ : EuclideanSpace ℝ (Fin n)) {S0 θ : ℝ} (σ : ℝ)
    (hS : 0 < S0) (hlam : 0 < effectiveRate θ) (t : ℝ) (ht : 0 ≤ t) :
    transientGaussianMeasure m₀ σ hS.le hlam t ht =
      densityMeasure (transientGaussianPDF m₀ S0 θ σ t) := by
  set v : ℝ := exactVar S0 θ σ t
  set m : EuclideanSpace ℝ (Fin n) := exactMean m₀ θ t
  have hv_pos : 0 < v := exactVar_pos hS hlam ht
  let S : Matrix (Fin n) (Fin n) ℝ := v • (1 : Matrix (Fin n) (Fin n) ℝ)
  have hS_pd : S.PosDef := Matrix.PosDef.one.smul hv_pos
  rw [transientGaussianMeasure_def, densityMeasure_def]
  change multivariateGaussian m S =
    volume.withDensity (fun x => ENNReal.ofReal (transientGaussianPDF m₀ S0 θ σ t x))
  rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS_pd m]
  refine withDensity_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  rw [TauCeti.Probability.multivariateGaussianPDF_def,
    TauCeti.Probability.multivariateGaussianPDFReal_def]
  dsimp only; congr 1
  have hdet_rpow : S.det ^ (-(1 : ℝ) / 2) = v ^ (-(n : ℝ) / 2) := by
    rw [show S.det = v ^ n by simp [S], ← Real.rpow_natCast v n, ← Real.rpow_mul hv_pos.le]
    congr 1; ring
  have hpref : (2 * Real.pi) ^ (-(Fintype.card (Fin n) : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) =
      (2 * Real.pi * v) ^ (-(n : ℝ) / 2) := by
    rw [Fintype.card_fin, hdet_rpow, ← Real.mul_rpow (by positivity) hv_pos.le]
  have hinv : S⁻¹ = v⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) := Matrix.inv_eq_right_inv (by
    dsimp only [S]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hv_pos.ne', one_smul, mul_one])
  have hquad : ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫_ℝ = ‖x - m‖ ^ 2 / v := by
    rw [hinv, map_smul, LinearMap.smul_apply, Matrix.toLpLin_one, LinearMap.id_apply,
      real_inner_smul_right, real_inner_self_eq_norm_sq, div_eq_inv_mul]
  rw [hpref, hquad, transientGaussianPDF_def]; dsimp only [v, m]; congr 2; ring

/-- The mean position of `transientGaussianMeasure` is `exactMean m₀ θ t`. -/
theorem meanPosition_transientGaussianMeasure {n : ℕ}
    (m₀ : EuclideanSpace ℝ (Fin n)) {S0 θ : ℝ} (σ : ℝ)
    (hS : 0 ≤ S0) (hlam : 0 < effectiveRate θ) (t : ℝ) (ht : 0 ≤ t) :
    meanPosition (transientGaussianMeasure m₀ σ hS hlam t ht) = exactMean m₀ θ t := by
  rw [meanPosition_def, transientGaussianMeasure_def, integral_id_multivariateGaussian]

/-- Nonlinear PDE verification: `transientGaussianPDF` solves the McKean-Vlasov Fokker-Planck
equation `∂_t ρ = fokkerPlanckRhs (quadPotential θ) quadKernel σ ρ` pointwise for all `n : ℕ`,
`0 < S0`, `0 < effectiveRate θ`, `0 ≤ t`, and `x : EuclideanSpace ℝ (Fin n)`. -/
theorem transientGaussianPDF_solves_fokkerPlanckRhs {n : ℕ}
    (m₀ : EuclideanSpace ℝ (Fin n)) {S0 θ σ t : ℝ} (hS : 0 < S0)
    (hlam : 0 < effectiveRate θ) (ht : 0 ≤ t) (x : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun s => transientGaussianPDF m₀ S0 θ σ s x)
      (fokkerPlanckRhs (quadPotential θ) quadKernel σ
        (transientGaussianPDF m₀ S0 θ σ t) x) t := by
  set ρ : EuclideanSpace ℝ (Fin n) → ℝ := transientGaussianPDF m₀ S0 θ σ t
  have hmeas : transientGaussianMeasure m₀ σ hS.le hlam t ht = densityMeasure ρ :=
    transientGaussianMeasure_eq_densityMeasure m₀ σ hS hlam t ht
  have hprob : IsProbabilityMeasure (densityMeasure ρ) := by rw [← hmeas]; infer_instance
  have hid : Integrable id (densityMeasure ρ) := by
    rw [← hmeas, transientGaussianMeasure_def]; exact IsGaussian.integrable_id
  have hmean : meanPosition (densityMeasure ρ) = exactMean m₀ θ t := by
    rw [← hmeas, meanPosition_transientGaussianMeasure]
  have hdrift : ∀ y : EuclideanSpace ℝ (Fin n),
      mckeanVlasovDrift (quadPotential θ) quadKernel (densityMeasure ρ) y =
        -(effectiveRate θ) • y + exactMean m₀ θ t := fun y => by
    rw [linear_mckeanVlasov_drift θ (densityMeasure ρ) hid y, hmean]
  have hrhs : fokkerPlanckRhs (quadPotential θ) quadKernel σ ρ x =
      -EuclideanSpace.divergence (fun y => ρ y • (-(effectiveRate θ) • y + exactMean m₀ θ t)) x +
        (σ ^ 2 / 2) * Δ ρ x := by rw [fokkerPlanckRhs_def]; simp_rw [hdrift]
  rw [hrhs]
  exact transientGaussianPDF_solves_strong_pde_aux m₀ hS hlam ht x

private lemma integral_spaceTimePlaneWave_transientGaussianMeasure {n : ℕ}
    (m₀ : EuclideanSpace ℝ (Fin n)) {S0 θ : ℝ} (σ : ℝ) (hS : 0 ≤ S0)
    (hlam : 0 < effectiveRate θ) (t : ℝ) (ht : 0 ≤ t)
    (w : EuclideanSpace ℝ (Fin n)) (κ b : ℝ) :
    ∫ x, spaceTimePlaneWave w κ b t x
        ∂(transientGaussianMeasure m₀ σ hS hlam t ht) =
      Real.sin (⟪w, exactMean m₀ θ t⟫_ℝ + κ * t + b) *
        Real.exp (-(1 / 2 : ℝ) * exactVar S0 θ σ t * ‖w‖ ^ 2) := by
  rw [transientGaussianMeasure_def]
  let vt : ℝ≥0 := ⟨exactVar S0 θ σ t, exactVar_nonneg hS hlam ht⟩
  have hfun : (fun x => spaceTimePlaneWave w κ b t x) =
      fun x => Real.sin (⟪w, x⟫_ℝ + (κ * t + b)) := by
    ext x; rw [spaceTimePlaneWave_def, add_assoc]
  change (∫ x, spaceTimePlaneWave w κ b t x ∂(multivariateGaussian (exactMean m₀ θ t)
    ((vt : ℝ) • 1))) = _
  rw [hfun, integral_sin_inner_add_multivariateGaussian, ← add_assoc]
  rfl

private lemma integral_drift_spaceTimePlaneWave_transientGaussianMeasure {n : ℕ}
    (m₀ : EuclideanSpace ℝ (Fin n)) {S0 θ : ℝ} (σ : ℝ) (hS : 0 ≤ S0)
    (hlam : 0 < effectiveRate θ) (t : ℝ) (ht : 0 ≤ t)
    (w : EuclideanSpace ℝ (Fin n)) (κ b : ℝ) :
    ∫ x, ⟪gradient (spaceTimePlaneWave w κ b t) x,
        effectiveRate θ • x - exactMean m₀ θ t⟫_ℝ
        ∂(transientGaussianMeasure m₀ σ hS hlam t ht) =
      (θ * ⟪w, exactMean m₀ θ t⟫_ℝ * Real.cos (⟪w, exactMean m₀ θ t⟫_ℝ + κ * t + b) -
        effectiveRate θ * exactVar S0 θ σ t * ‖w‖ ^ 2 *
          Real.sin (⟪w, exactMean m₀ θ t⟫_ℝ + κ * t + b)) *
        Real.exp (-(1 / 2 : ℝ) * exactVar S0 θ σ t * ‖w‖ ^ 2) := by
  rw [transientGaussianMeasure_def]
  let m := exactMean m₀ θ t
  let vt : ℝ≥0 := ⟨exactVar S0 θ σ t, exactVar_nonneg hS hlam ht⟩
  let ν := multivariateGaussian m ((vt : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))
  have hint1 : Integrable (fun x : EuclideanSpace ℝ (Fin n) =>
      effectiveRate θ * (⟪w, x⟫_ℝ * Real.cos (⟪w, x⟫_ℝ + (κ * t + b)))) ν := by
    have hi : Integrable (fun x : EuclideanSpace ℝ (Fin n) => |⟪w, x⟫_ℝ|) ν :=
      ((innerSL ℝ w).integrable_comp IsGaussian.integrable_id).abs
    refine (hi.const_mul |effectiveRate θ|).mono' (by fun_prop)
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)) (abs_nonneg _)
  have hint2 : Integrable (fun x : EuclideanSpace ℝ (Fin n) =>
      ⟪w, m⟫_ℝ * Real.cos (⟪w, x⟫_ℝ + (κ * t + b))) ν := by
    refine (integrable_const |⟪w, m⟫_ℝ|).mono' (by fun_prop)
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have hfun : (fun x : EuclideanSpace ℝ (Fin n) =>
      ⟪gradient (spaceTimePlaneWave w κ b t) x, effectiveRate θ • x - m⟫_ℝ) =
      fun x => effectiveRate θ * (⟪w, x⟫_ℝ * Real.cos (⟪w, x⟫_ℝ + (κ * t + b))) -
        ⟪w, m⟫_ℝ * Real.cos (⟪w, x⟫_ℝ + (κ * t + b)) := by
    ext x
    rw [gradient_spaceTimePlaneWave, real_inner_smul_left, inner_sub_right,
      real_inner_smul_right, add_assoc]; ring
  rw [hfun]
  change (∫ x, effectiveRate θ * (⟪w, x⟫_ℝ * Real.cos (⟪w, x⟫_ℝ + (κ * t + b))) -
      ⟪w, m⟫_ℝ * Real.cos (⟪w, x⟫_ℝ + (κ * t + b)) ∂ν) = _
  rw [integral_sub hint1 hint2, integral_const_mul, integral_const_mul,
    integral_inner_mul_cos_inner_add_multivariateGaussian,
    integral_cos_inner_add_multivariateGaussian, real_inner_self_eq_norm_sq]
  have hvt : (vt : ℝ) = exactVar S0 θ σ t := rfl
  rw [hvt, effectiveRate_def, ← add_assoc]; ring

/-- Space-time weak plane-wave verification: for any `T ≥ 0` and any `(w, κ, b)`, the
time-evolving Gaussian measure family `μ(t) = N(m(t), Σ(t) Iₙ)` satisfies the space-time weak
McKean-Vlasov equation `E_T - E_0 - E_t + E_V + E_W - E_D = 0`. -/
theorem transientGaussianMeasure_solves_weak_planeWave {n : ℕ}
    (m₀ : EuclideanSpace ℝ (Fin n)) {S0 θ : ℝ} (σ : ℝ) (hS : 0 ≤ S0)
    (hlam : 0 < effectiveRate θ) {T : ℝ} (hT : 0 ≤ T)
    (w : EuclideanSpace ℝ (Fin n)) (κ b : ℝ) :
    let μ : ℝ → Measure (EuclideanSpace ℝ (Fin n)) :=
      fun t => transientGaussianMeasure m₀ σ hS hlam (max t 0) (le_max_right t 0)
    ∫ x, spaceTimePlaneWave w κ b T x ∂(μ T) -
      ∫ x, spaceTimePlaneWave w κ b 0 x ∂(μ 0) -
      (∫ t in (0 : ℝ)..T, ∫ x, κ * Real.cos (⟪w, x⟫_ℝ + κ * t + b) ∂(μ t)) +
      (∫ t in (0 : ℝ)..T, ∫ x,
        ⟪gradient (spaceTimePlaneWave w κ b t) x,
          effectiveRate θ • x - exactMean m₀ θ t⟫_ℝ ∂(μ t)) -
      (σ ^ 2 / 2) *
        (∫ t in (0 : ℝ)..T, ∫ x, Δ (spaceTimePlaneWave w κ b t) x ∂(μ t)) = 0 := by
  intro μ
  let m : ℝ → EuclideanSpace ℝ (Fin n) := exactMean m₀ θ
  let v : ℝ → ℝ := exactVar S0 θ σ
  let α : ℝ → ℝ := fun t => ⟪w, m t⟫_ℝ + κ * t + b
  let E : ℝ → ℝ := fun t => Real.exp (-(1 / 2 : ℝ) * v t * ‖w‖ ^ 2)
  let Φ : ℝ → ℝ := fun t => Real.sin (α t) * E t
  have hμ_max : ∀ t : ℝ, (ht : 0 ≤ t) →
      μ t = transientGaussianMeasure m₀ σ hS hlam t ht := fun t ht => by
    simp only [μ, max_eq_left ht]
  have hET_eval : ∀ t : ℝ, 0 ≤ t → ∫ x, spaceTimePlaneWave w κ b t x ∂(μ t) = Φ t := fun t ht => by
    rw [hμ_max t ht, integral_spaceTimePlaneWave_transientGaussianMeasure]
  have hEt_eval : ∀ t : ℝ, 0 ≤ t →
      (∫ x, κ * Real.cos (⟪w, x⟫_ℝ + κ * t + b) ∂(μ t)) = κ * Real.cos (α t) * E t := fun t ht => by
    rw [hμ_max t ht, transientGaussianMeasure_def]
    let vt : ℝ≥0 := ⟨v t, exactVar_nonneg hS hlam ht⟩
    change (∫ x, κ * Real.cos (⟪w, x⟫_ℝ + κ * t + b)
      ∂(multivariateGaussian (m t) ((vt : ℝ) • 1))) = _
    rw [show (fun x => κ * Real.cos (⟪w, x⟫_ℝ + κ * t + b)) =
        fun x => κ * Real.cos (⟪w, x⟫_ℝ + (κ * t + b)) from by ext x; rw [add_assoc],
      integral_const_mul, integral_cos_inner_add_multivariateGaussian, ← add_assoc,
      show (vt : ℝ) = v t from rfl]
    dsimp only [α, E]; ring
  have hED_eval : ∀ t : ℝ, 0 ≤ t →
      (∫ x, Δ (spaceTimePlaneWave w κ b t) x ∂(μ t)) =
        -‖w‖ ^ 2 * Real.sin (α t) * E t := fun t ht => by
    rw [hμ_max t ht, transientGaussianMeasure_def]
    let vt : ℝ≥0 := ⟨v t, exactVar_nonneg hS hlam ht⟩
    change (∫ x, Δ (spaceTimePlaneWave w κ b t) x
      ∂(multivariateGaussian (m t) ((vt : ℝ) • 1))) = _
    rw [show (fun x => Δ (spaceTimePlaneWave w κ b t) x) =
        fun x => -‖w‖ ^ 2 * Real.sin (⟪w, x⟫_ℝ + (κ * t + b)) from by
        ext x; rw [laplacian_spaceTimePlaneWave, add_assoc],
      integral_const_mul, integral_sin_inner_add_multivariateGaussian, ← add_assoc,
      show (vt : ℝ) = v t from rfl]
    dsimp only [α, E]; ring
  let gEt : ℝ → ℝ := fun t => κ * Real.cos (α t) * E t
  let gEVW : ℝ → ℝ := fun t =>
    (θ * ⟪w, m t⟫_ℝ * Real.cos (α t) - effectiveRate θ * v t * ‖w‖ ^ 2 * Real.sin (α t)) * E t
  let gED : ℝ → ℝ := fun t => -‖w‖ ^ 2 * Real.sin (α t) * E t
  have hm_cont : Continuous m := by
    rw [show m = fun t => Real.exp (-θ * t) • m₀ from funext (exactMean_def m₀ θ)]; fun_prop
  have hv_cont : Continuous v := by
    rw [show v = fun t => (S0 - σ ^ 2 / (2 * effectiveRate θ)) *
      Real.exp (-2 * effectiveRate θ * t) + σ ^ 2 / (2 * effectiveRate θ)
      from funext (exactVar_def S0 θ σ)]; fun_prop
  have hα_cont : Continuous α :=
    ((continuous_const.inner hm_cont).add (continuous_const.mul continuous_id)).add continuous_const
  have hE_cont : Continuous E := by simp only [E]; fun_prop
  have huIcc : Set.uIcc (0 : ℝ) T = Set.Icc 0 T := Set.uIcc_of_le hT
  have hint_Et : IntervalIntegrable gEt volume 0 T :=
    ((continuous_const.mul (Real.continuous_cos.comp hα_cont)).mul hE_cont).intervalIntegrable 0 T
  have hint_EVW : IntervalIntegrable gEVW volume 0 T :=
    ((((continuous_const.mul (continuous_const.inner hm_cont)).mul
        (Real.continuous_cos.comp hα_cont)).sub
      (((continuous_const.mul hv_cont).mul continuous_const).mul
        (Real.continuous_sin.comp hα_cont))).mul hE_cont).intervalIntegrable 0 T
  have hint_ED : IntervalIntegrable (fun t => (σ ^ 2 / 2) * gED t) volume 0 T :=
    (((continuous_const.mul (Real.continuous_sin.comp hα_cont)).mul hE_cont).const_mul
      (σ ^ 2 / 2)).intervalIntegrable 0 T
  have hcongr_Et : (∫ t in (0 : ℝ)..T, ∫ x, κ * Real.cos (⟪w, x⟫_ℝ + κ * t + b) ∂(μ t)) =
      ∫ t in (0 : ℝ)..T, gEt t :=
    intervalIntegral.integral_congr fun t ht => hEt_eval t (huIcc ▸ ht).1
  have hcongr_EVW : (∫ t in (0 : ℝ)..T, ∫ x, ⟪gradient (spaceTimePlaneWave w κ b t) x,
        effectiveRate θ • x - exactMean m₀ θ t⟫_ℝ ∂(μ t)) = ∫ t in (0 : ℝ)..T, gEVW t :=
    intervalIntegral.integral_congr fun t ht => by
      rw [hμ_max t (huIcc ▸ ht).1, integral_drift_spaceTimePlaneWave_transientGaussianMeasure]
  have hcongr_ED : (∫ t in (0 : ℝ)..T, ∫ x, Δ (spaceTimePlaneWave w κ b t) x ∂(μ t)) =
      ∫ t in (0 : ℝ)..T, gED t :=
    intervalIntegral.integral_congr fun t ht => hED_eval t (huIcc ▸ ht).1
  have hΦ_deriv : ∀ t : ℝ, HasDerivAt Φ (gEt t - gEVW t + (σ ^ 2 / 2) * gED t) t := fun t => by
    have hinner_d : HasDerivAt (fun s => ⟪w, m s⟫_ℝ) (-θ * ⟪w, m t⟫_ℝ) t := by
      refine ((hasDerivAt_const t w).inner ℝ (hasDerivAt_exactMean m₀ θ t)).congr_deriv ?_
      simp only [inner_zero_left, real_inner_smul_right]; ring
    have hα_d : HasDerivAt α (κ - θ * ⟪w, m t⟫_ℝ) t := by
      refine ((hinner_d.add ((hasDerivAt_id t).const_mul κ)).add_const b).congr_deriv ?_; ring
    have hE_d : HasDerivAt E
        (E t * (-(1 / 2 : ℝ) * (-2 * effectiveRate θ * v t + σ ^ 2) * ‖w‖ ^ 2)) t :=
      (Real.hasDerivAt_exp _).comp t
        (((hasDerivAt_exactVar S0 θ σ t hlam.ne').const_mul (-(1 / 2 : ℝ))).mul_const (‖w‖ ^ 2))
    refine (((Real.hasDerivAt_sin (α t)).comp t hα_d).mul hE_d).congr_deriv ?_
    simp only [gEt, gEVW, gED, α, E, v, m, Function.comp_apply]; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hΦ_deriv t)
    ((hint_Et.sub hint_EVW).add hint_ED)
  rw [intervalIntegral.integral_add (hint_Et.sub hint_EVW) hint_ED,
    intervalIntegral.integral_sub hint_Et hint_EVW, intervalIntegral.integral_const_mul] at hftc
  rw [hET_eval T hT, hET_eval 0 le_rfl, hcongr_Et, hcongr_EVW, hcongr_ED]
  linarith

/-- Space-time weak residual verification for the transient Gaussian measure family:
`timeWeakResidual T σ (quadPotential θ) quadKernel (spaceTimePlaneWave w κ b)`
`(fun t x => κ * Real.cos (⟪w, x⟫_ℝ + κ * t + b)) μ = 0`. -/
theorem transientGaussianMeasure_solves_timeWeakResidual {n : ℕ}
    (m₀ : EuclideanSpace ℝ (Fin n)) {S0 θ : ℝ} (σ : ℝ) (hS : 0 ≤ S0)
    (hlam : 0 < effectiveRate θ) {T : ℝ} (hT : 0 ≤ T)
    (w : EuclideanSpace ℝ (Fin n)) (κ b : ℝ) :
    let μ : ℝ → Measure (EuclideanSpace ℝ (Fin n)) :=
      fun t => transientGaussianMeasure m₀ σ hS hlam (max t 0) (le_max_right t 0)
    timeWeakResidual T σ (quadPotential θ) quadKernel (spaceTimePlaneWave w κ b)
      (fun t x => κ * Real.cos (⟪w, x⟫_ℝ + κ * t + b)) μ = 0 := by
  intro μ
  rw [spaceTimePlaneWave_timeWeakResidual]
  let m : ℝ → EuclideanSpace ℝ (Fin n) := exactMean m₀ θ
  let v : ℝ → ℝ := exactVar S0 θ σ
  let α : ℝ → ℝ := fun t => ⟪w, m t⟫_ℝ + κ * t + b
  let E : ℝ → ℝ := fun t => Real.exp (-(1 / 2 : ℝ) * v t * ‖w‖ ^ 2)
  have hμ_max : ∀ t : ℝ, (ht : 0 ≤ t) →
      μ t = transientGaussianMeasure m₀ σ hS hlam t ht := fun t ht => by
    simp only [μ, max_eq_left ht]
  have hid : ∀ t : ℝ, (ht : 0 ≤ t) → Integrable id (μ t) := fun t ht => by
    rw [hμ_max t ht, transientGaussianMeasure_def]
    exact IsGaussian.integrable_id
  have hcos_x_int : ∀ t : ℝ, (ht : 0 ≤ t) →
      Integrable (fun x : EuclideanSpace ℝ (Fin n) =>
        ⟪w, x⟫_ℝ * Real.cos (⟪w, x⟫_ℝ + (κ * t + b))) (μ t) := fun t ht => by
    have hi : Integrable (fun x : EuclideanSpace ℝ (Fin n) => |⟪w, x⟫_ℝ|) (μ t) :=
      ((innerSL ℝ w).integrable_comp (hid t ht)).abs
    refine hi.mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have hcos_int : ∀ t : ℝ, (ht : 0 ≤ t) →
      Integrable (fun x : EuclideanSpace ℝ (Fin n) =>
        Real.cos (⟪w, x⟫_ℝ + (κ * t + b))) (μ t) := fun t ht => by
    have : IsProbabilityMeasure (μ t) := by
      rw [hμ_max t ht]; infer_instance
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]
    exact Real.abs_cos_le_one _
  have hEV_pt : ∀ t : ℝ, (ht : 0 ≤ t) →
      (∫ x, Real.cos (⟪w, x⟫_ℝ + κ * t + b) *
          ⟪w, gradient (quadPotential θ) x⟫_ℝ ∂(μ t)) =
        θ * (⟪w, m t⟫_ℝ * Real.cos (α t) - v t * ‖w‖ ^ 2 * Real.sin (α t)) * E t := by
    intro t ht
    rw [hμ_max t ht, transientGaussianMeasure_def]
    let vt : ℝ≥0 := ⟨v t, exactVar_nonneg hS hlam ht⟩
    have hfun : (fun x : EuclideanSpace ℝ (Fin n) =>
        Real.cos (⟪w, x⟫_ℝ + κ * t + b) * ⟪w, gradient (quadPotential θ) x⟫_ℝ) =
        fun x => θ * (⟪w, x⟫_ℝ * Real.cos (⟪w, x⟫_ℝ + (κ * t + b))) := by
      ext x
      rw [gradient_quadPotential, real_inner_smul_right, add_assoc]
      ring
    rw [hfun]
    change (∫ x, θ * (⟪w, x⟫_ℝ * Real.cos (⟪w, x⟫_ℝ + (κ * t + b)))
      ∂(multivariateGaussian (m t) ((vt : ℝ) • 1))) = _
    rw [integral_const_mul, integral_inner_mul_cos_inner_add_multivariateGaussian,
      real_inner_self_eq_norm_sq, show (vt : ℝ) = v t from rfl, ← add_assoc]
    dsimp only [α, E]
    ring
  have hEW_inner : ∀ t : ℝ, (ht : 0 ≤ t) → ∀ x : EuclideanSpace ℝ (Fin n),
      (∫ y, Real.cos (⟪w, x⟫_ℝ + κ * t + b) *
          ⟪w, gradient quadKernel (x - y)⟫_ℝ ∂(μ t)) =
        Real.cos (⟪w, x⟫_ℝ + κ * t + b) * ⟪w, x - m t⟫_ℝ := by
    intro t ht x
    have : IsProbabilityMeasure (μ t) := by
      rw [hμ_max t ht]; infer_instance
    have hw_int : Integrable (fun y => ⟪w, y⟫_ℝ) (μ t) :=
      (innerSL ℝ w).integrable_comp (hid t ht)
    have hw_mean : ∫ y, ⟪w, y⟫_ℝ ∂(μ t) = ⟪w, m t⟫_ℝ := by
      calc
        ∫ y, ⟪w, y⟫_ℝ ∂(μ t) = (innerSL ℝ w) (∫ y, y ∂(μ t)) :=
          (innerSL ℝ w).integral_comp_comm (hid t ht)
        _ = ⟪w, meanPosition (μ t)⟫_ℝ := by simp [meanPosition_def]
        _ = ⟪w, m t⟫_ℝ := by
          rw [hμ_max t ht, meanPosition_transientGaussianMeasure]
    simp_rw [gradient_quadKernel, inner_sub_right]
    rw [integral_const_mul, integral_sub (integrable_const _) hw_int,
      integral_const, probReal_univ, one_smul, hw_mean]
  have hEW_pt : ∀ t : ℝ, (ht : 0 ≤ t) →
      (∫ x, ∫ y, Real.cos (⟪w, x⟫_ℝ + κ * t + b) *
          ⟪w, gradient quadKernel (x - y)⟫_ℝ ∂(μ t) ∂(μ t)) =
        -v t * ‖w‖ ^ 2 * Real.sin (α t) * E t := by
    intro t ht
    simp_rw [hEW_inner t ht]
    let vt : ℝ≥0 := ⟨v t, exactVar_nonneg hS hlam ht⟩
    have hν : μ t = multivariateGaussian (m t) ((vt : ℝ) • 1) := by
      rw [hμ_max t ht, transientGaussianMeasure_def]; rfl
    have hint1 : Integrable (fun x : EuclideanSpace ℝ (Fin n) =>
        ⟪w, x⟫_ℝ * Real.cos (⟪w, x⟫_ℝ + (κ * t + b)))
        (multivariateGaussian (m t) ((vt : ℝ) • 1)) := by
      rw [← hν]; exact hcos_x_int t ht
    have hint2 : Integrable (fun x : EuclideanSpace ℝ (Fin n) =>
        ⟪w, m t⟫_ℝ * Real.cos (⟪w, x⟫_ℝ + (κ * t + b)))
        (multivariateGaussian (m t) ((vt : ℝ) • 1)) := by
      rw [← hν]; exact (hcos_int t ht).const_mul ⟪w, m t⟫_ℝ
    have hfun : (fun x : EuclideanSpace ℝ (Fin n) =>
        Real.cos (⟪w, x⟫_ℝ + κ * t + b) * ⟪w, x - m t⟫_ℝ) =
        fun x => ⟪w, x⟫_ℝ * Real.cos (⟪w, x⟫_ℝ + (κ * t + b)) -
          ⟪w, m t⟫_ℝ * Real.cos (⟪w, x⟫_ℝ + (κ * t + b)) := by
      ext x
      rw [inner_sub_right, add_assoc]
      ring
    rw [hν, hfun, integral_sub hint1 hint2, integral_const_mul,
      integral_inner_mul_cos_inner_add_multivariateGaussian,
      integral_cos_inner_add_multivariateGaussian, real_inner_self_eq_norm_sq,
      show (vt : ℝ) = v t from rfl, ← add_assoc]
    dsimp only [α, E]
    ring
  have hm_cont : Continuous m := by
    rw [show m = fun t => Real.exp (-θ * t) • m₀ from funext (exactMean_def m₀ θ)]; fun_prop
  have hv_cont : Continuous v := by
    rw [show v = fun t => (S0 - σ ^ 2 / (2 * effectiveRate θ)) *
      Real.exp (-2 * effectiveRate θ * t) + σ ^ 2 / (2 * effectiveRate θ)
      from funext (exactVar_def S0 θ σ)]; fun_prop
  have hα_cont : Continuous α :=
    ((continuous_const.inner hm_cont).add (continuous_const.mul continuous_id)).add continuous_const
  have hE_cont : Continuous E := by simp only [E]; fun_prop
  have huIcc : Set.uIcc (0 : ℝ) T = Set.Icc 0 T := Set.uIcc_of_le hT
  have huIoc : Set.uIoc (0 : ℝ) T = Set.Ioc 0 T := Set.uIoc_of_le hT
  have hint_EV : IntervalIntegrable
      (fun t => ∫ x, Real.cos (⟪w, x⟫_ℝ + κ * t + b) *
        ⟪w, gradient (quadPotential θ) x⟫_ℝ ∂(μ t)) volume 0 T :=
    ((((continuous_const.mul (((continuous_const.inner hm_cont).mul
        (Real.continuous_cos.comp hα_cont)).sub
      ((hv_cont.mul continuous_const).mul (Real.continuous_sin.comp hα_cont)))).mul
      hE_cont).intervalIntegrable 0 T).congr fun t ht =>
        (hEV_pt t (huIoc ▸ ht).1.le).symm)
  have hint_EW : IntervalIntegrable
      (fun t => ∫ x, ∫ y, Real.cos (⟪w, x⟫_ℝ + κ * t + b) *
        ⟪w, gradient quadKernel (x - y)⟫_ℝ ∂(μ t) ∂(μ t)) volume 0 T :=
    (((((hv_cont.neg.mul continuous_const).mul (Real.continuous_sin.comp hα_cont)).mul
      hE_cont).intervalIntegrable 0 T).congr fun t ht =>
        (hEW_pt t (huIoc ▸ ht).1.le).symm)
  have hEVW_eq :
      (∫ t in (0 : ℝ)..T, ∫ x, Real.cos (⟪w, x⟫_ℝ + κ * t + b) *
          ⟪w, gradient (quadPotential θ) x⟫_ℝ ∂(μ t)) +
        (∫ t in (0 : ℝ)..T, ∫ x, ∫ y, Real.cos (⟪w, x⟫_ℝ + κ * t + b) *
          ⟪w, gradient quadKernel (x - y)⟫_ℝ ∂(μ t) ∂(μ t)) =
      ∫ t in (0 : ℝ)..T, ∫ x,
        ⟪gradient (spaceTimePlaneWave w κ b t) x,
          effectiveRate θ • x - exactMean m₀ θ t⟫_ℝ ∂(μ t) := by
    rw [← intervalIntegral.integral_add hint_EV hint_EW]
    refine intervalIntegral.integral_congr fun t ht => ?_
    have ht0 : 0 ≤ t := (huIcc ▸ ht).1
    simp_rw [hEW_inner t ht0]
    have h1 : Integrable (fun x : EuclideanSpace ℝ (Fin n) =>
        Real.cos (⟪w, x⟫_ℝ + κ * t + b) * ⟪w, gradient (quadPotential θ) x⟫_ℝ) (μ t) := by
      have heq : (fun x : EuclideanSpace ℝ (Fin n) =>
          Real.cos (⟪w, x⟫_ℝ + κ * t + b) * ⟪w, gradient (quadPotential θ) x⟫_ℝ) =
          fun x => θ * (⟪w, x⟫_ℝ * Real.cos (⟪w, x⟫_ℝ + (κ * t + b))) := by
        ext x; rw [gradient_quadPotential, real_inner_smul_right, add_assoc]; ring
      rw [heq]; exact (hcos_x_int t ht0).const_mul θ
    have h2 : Integrable (fun x : EuclideanSpace ℝ (Fin n) =>
        Real.cos (⟪w, x⟫_ℝ + κ * t + b) * ⟪w, x - m t⟫_ℝ) (μ t) := by
      have heq : (fun x : EuclideanSpace ℝ (Fin n) =>
          Real.cos (⟪w, x⟫_ℝ + κ * t + b) * ⟪w, x - m t⟫_ℝ) =
          fun x => ⟪w, x⟫_ℝ * Real.cos (⟪w, x⟫_ℝ + (κ * t + b)) -
            ⟪w, m t⟫_ℝ * Real.cos (⟪w, x⟫_ℝ + (κ * t + b)) := by
        ext x; rw [inner_sub_right, add_assoc]; ring
      rw [heq]; exact (hcos_x_int t ht0).sub ((hcos_int t ht0).const_mul ⟪w, m t⟫_ℝ)
    rw [← integral_add h1 h2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    simp only [gradient_quadPotential, gradient_spaceTimePlaneWave, real_inner_smul_left,
      effectiveRate_def, add_smul, one_smul, inner_sub_right, inner_add_right,
      real_inner_smul_right]
    dsimp only [m]
    ring
  have hweak := transientGaussianMeasure_solves_weak_planeWave m₀ σ hS hlam hT w κ b
  dsimp only at hweak
  have hET_eq : (∫ x, Real.sin (⟪w, x⟫_ℝ + κ * T + b) ∂(μ T)) =
      ∫ x, spaceTimePlaneWave w κ b T x ∂(μ T) := by simp_rw [spaceTimePlaneWave_def]
  have hE0_eq : (∫ x, Real.sin (⟪w, x⟫_ℝ + b) ∂(μ 0)) =
      ∫ x, spaceTimePlaneWave w κ b 0 x ∂(μ 0) := by
    simp_rw [spaceTimePlaneWave_def, mul_zero, add_zero]
  have hEt_eq : κ * (∫ t in (0 : ℝ)..T, ∫ x, Real.cos (⟪w, x⟫_ℝ + κ * t + b) ∂(μ t)) =
      ∫ t in (0 : ℝ)..T, ∫ x, κ * Real.cos (⟪w, x⟫_ℝ + κ * t + b) ∂(μ t) := by
    simp_rw [integral_const_mul, intervalIntegral.integral_const_mul]
  have hED_eq : (σ ^ 2 * ‖w‖ ^ 2 / 2) *
        (∫ t in (0 : ℝ)..T, ∫ x, Real.sin (⟪w, x⟫_ℝ + κ * t + b) ∂(μ t)) =
      -((σ ^ 2 / 2) * ∫ t in (0 : ℝ)..T, ∫ x, Δ (spaceTimePlaneWave w κ b t) x ∂(μ t)) := by
    simp_rw [laplacian_spaceTimePlaneWave, integral_const_mul, intervalIntegral.integral_const_mul]
    ring
  linarith [hweak, hET_eq, hE0_eq, hEt_eq, hEVW_eq, hED_eq]

/-! ### Benchmark Experiments (`sec:experiments`, Table 1, Experiments 1-4) -/

/-- Positivity of the stationary variance `Σ* = σ² / (2 λ)`. -/
theorem BenchmarkConfig.stationaryVar_pos (cfg : BenchmarkConfig) :
    0 < cfg.stationaryVar := by
  rw [BenchmarkConfig.stationaryVar_def]
  exact div_pos (sq_pos_of_ne_zero cfg.hσ) (mul_pos two_pos cfg.hlam)

/-- Benchmark parameter values: `effectiveRate 1 = 2`, stationary variance `1 / 4`, and
per-coordinate standard deviation `1 / 2`. -/
theorem benchmark_parameters :
    effectiveRate paperBenchmark.θ = 2 ∧
      paperBenchmark.stationaryVar = 1 / 4 ∧
      Real.sqrt paperBenchmark.stationaryVar = 1 / 2 := by
  have hrate : effectiveRate paperBenchmark.θ = 2 := by
    rw [paperBenchmark_theta]; norm_num [effectiveRate_def]
  have hvar : paperBenchmark.stationaryVar = 1 / 4 := by
    rw [BenchmarkConfig.stationaryVar_def, hrate, paperBenchmark_sigma]; norm_num
  exact ⟨hrate, hvar, by
    rw [hvar, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]⟩

/-- Table 1 frequency scaling values for `θ = 1, σ = 1` (`λ = 2`) across `n ∈ {2, 5, 20, 100}`. -/
theorem benchmark_table1_freqScales :
    (1.41 < freqScaleRule 1 1 2 ∧ freqScaleRule 1 1 2 < 1.42) ∧
      (0.89 < freqScaleRule 1 1 5 ∧ freqScaleRule 1 1 5 < 0.90) ∧
      (0.447 < freqScaleRule 1 1 20 ∧ freqScaleRule 1 1 20 < 0.448) ∧
      freqScaleRule 1 1 100 = 1 / 5 := by
  have hrate : effectiveRate 1 = 2 := by norm_num [effectiveRate_def]
  have h2 : freqScaleRule 1 1 2 = Real.sqrt 2 := by
    rw [freqScaleRule_def, show 2 * effectiveRate 1 = (2 : ℝ) ^ 2 by rw [hrate]; norm_num,
      Real.sqrt_sq zero_le_two, one_mul]
    simp only [Nat.cast_ofNat]
    rw [div_eq_iff (Real.sqrt_ne_zero'.mpr zero_lt_two), Real.mul_self_sqrt zero_le_two]
  have h5_sq : (freqScaleRule 1 1 5) ^ 2 = 4 / 5 := by
    rw [freqScaleRule_def, hrate, div_pow, one_mul, Real.sq_sqrt (by norm_num),
      Real.sq_sqrt (by norm_num)]; norm_num
  have h5_pos : 0 ≤ freqScaleRule 1 1 5 := by rw [freqScaleRule_def]; positivity
  have h20_sq : (freqScaleRule 1 1 20) ^ 2 = 1 / 5 := by
    rw [freqScaleRule_def, hrate, div_pow, one_mul, Real.sq_sqrt (by norm_num),
      Real.sq_sqrt (by norm_num)]; norm_num
  have h20_pos : 0 ≤ freqScaleRule 1 1 20 := by rw [freqScaleRule_def]; positivity
  refine ⟨⟨?_, ?_⟩, ⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩, by
    rw [freqScaleRule_def, hrate, show 2 * (2 : ℝ) = 2 ^ 2 by norm_num,
      show ((100 : ℕ) : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq zero_le_two,
      Real.sqrt_sq (by norm_num)]; norm_num⟩
  · rw [h2, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.41)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [h2, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.42)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- Non-vacuity of Experiments 1 & 2 (2D and 20D stationary McKean-Vlasov benchmarks): starting at
`m₀ = 0`, `S0 = 1 / 4`, the exact moments stay constant `(0, 1 / 4)` for all `t ≥ 0` and the
plane-wave expectations match the stationary Gaussian `N(0, (1 / 4) Iₙ)` in `n = 2` and `n = 20`. -/
theorem benchmark_stationary_2d_20d (t : ℝ) (ht : 0 ≤ t)
    (w₂ : EuclideanSpace ℝ (Fin 2)) (w₂₀ : EuclideanSpace ℝ (Fin 20)) (κ b : ℝ) :
    exactMean (0 : EuclideanSpace ℝ (Fin 2)) 1 t = 0 ∧
      exactVar (1 / 4) 1 1 t = 1 / 4 ∧
      (∫ x, spaceTimePlaneWave w₂ κ b t x
        ∂(transientGaussianMeasure (0 : EuclideanSpace ℝ (Fin 2)) 1
          (by norm_num : (0 : ℝ) ≤ 1 / 4) paperBenchmark.hlam t ht)) =
        Real.sin (κ * t + b) * Real.exp (-(1 / 8 : ℝ) * ‖w₂‖ ^ 2) ∧
      (∫ x, spaceTimePlaneWave w₂₀ κ b t x
        ∂(transientGaussianMeasure (0 : EuclideanSpace ℝ (Fin 20)) 1
          (by norm_num : (0 : ℝ) ≤ 1 / 4) paperBenchmark.hlam t ht)) =
        Real.sin (κ * t + b) * Real.exp (-(1 / 8 : ℝ) * ‖w₂₀‖ ^ 2) := by
  have hm2 : exactMean (0 : EuclideanSpace ℝ (Fin 2)) 1 t = 0 := by simp [exactMean_def]
  have hm20 : exactMean (0 : EuclideanSpace ℝ (Fin 20)) 1 t = 0 := by simp [exactMean_def]
  have hv : exactVar (1 / 4) 1 1 t = 1 / 4 := by
    rw [exactVar_def, show effectiveRate 1 = 2 by norm_num [effectiveRate_def]]; norm_num
  refine ⟨hm2, hv, ?_, ?_⟩ <;>
    rw [integral_spaceTimePlaneWave_transientGaussianMeasure, paperBenchmark_theta]
  · rw [hm2, inner_zero_right, zero_add, hv]; ring_nf
  · rw [hm20, inner_zero_right, zero_add, hv]; ring_nf

/-- Non-vacuity of Experiments 3 & 4 (5D and 100D transient McKean-Vlasov benchmarks on `[0, 1]`):
for any initial mean `m₀` and `S0 = 1 / 4`, the transient Gaussian PDF solves the strong PDE and
the transient Gaussian measure solves the space-time plane-wave weak form on `[0, 1]` in both
`n = 5` and `n = 100`. -/
theorem benchmark_transient_5d_100d
    (m₅ : EuclideanSpace ℝ (Fin 5)) (m₁₀₀ : EuclideanSpace ℝ (Fin 100))
    {t : ℝ} (ht : 0 ≤ t) (x₅ w₅ : EuclideanSpace ℝ (Fin 5))
    (x₁₀₀ w₁₀₀ : EuclideanSpace ℝ (Fin 100)) (κ b : ℝ) :
    HasDerivAt (fun s => transientGaussianPDF m₅ (1 / 4) 1 1 s x₅)
      (-EuclideanSpace.divergence (fun y => transientGaussianPDF m₅ (1 / 4) 1 1 t y •
        (-(effectiveRate 1) • y + exactMean m₅ 1 t)) x₅ +
        ((1 : ℝ) ^ 2 / 2) * Δ (transientGaussianPDF m₅ (1 / 4) 1 1 t) x₅) t ∧
      HasDerivAt (fun s => transientGaussianPDF m₁₀₀ (1 / 4) 1 1 s x₁₀₀)
        (-EuclideanSpace.divergence (fun y => transientGaussianPDF m₁₀₀ (1 / 4) 1 1 t y •
          (-(effectiveRate 1) • y + exactMean m₁₀₀ 1 t)) x₁₀₀ +
          ((1 : ℝ) ^ 2 / 2) * Δ (transientGaussianPDF m₁₀₀ (1 / 4) 1 1 t) x₁₀₀) t ∧
      (let μ₅ : ℝ → Measure (EuclideanSpace ℝ (Fin 5)) :=
        fun s => transientGaussianMeasure m₅ 1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
          paperBenchmark.hlam (max s 0) (le_max_right s 0)
      ∫ x, spaceTimePlaneWave w₅ κ b 1 x ∂(μ₅ 1) -
        ∫ x, spaceTimePlaneWave w₅ κ b 0 x ∂(μ₅ 0) -
        (∫ s in (0 : ℝ)..1, ∫ x, κ * Real.cos (⟪w₅, x⟫_ℝ + κ * s + b) ∂(μ₅ s)) +
        (∫ s in (0 : ℝ)..1, ∫ x,
          ⟪gradient (spaceTimePlaneWave w₅ κ b s) x,
            effectiveRate 1 • x - exactMean m₅ 1 s⟫_ℝ ∂(μ₅ s)) -
        ((1 : ℝ) ^ 2 / 2) *
          (∫ s in (0 : ℝ)..1, ∫ x, Δ (spaceTimePlaneWave w₅ κ b s) x ∂(μ₅ s)) = 0) ∧
      (let μ₁₀₀ : ℝ → Measure (EuclideanSpace ℝ (Fin 100)) :=
        fun s => transientGaussianMeasure m₁₀₀ 1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
          paperBenchmark.hlam (max s 0) (le_max_right s 0)
      ∫ x, spaceTimePlaneWave w₁₀₀ κ b 1 x ∂(μ₁₀₀ 1) -
        ∫ x, spaceTimePlaneWave w₁₀₀ κ b 0 x ∂(μ₁₀₀ 0) -
        (∫ s in (0 : ℝ)..1, ∫ x, κ * Real.cos (⟪w₁₀₀, x⟫_ℝ + κ * s + b) ∂(μ₁₀₀ s)) +
        (∫ s in (0 : ℝ)..1, ∫ x,
          ⟪gradient (spaceTimePlaneWave w₁₀₀ κ b s) x,
            effectiveRate 1 • x - exactMean m₁₀₀ 1 s⟫_ℝ ∂(μ₁₀₀ s)) -
        ((1 : ℝ) ^ 2 / 2) *
          (∫ s in (0 : ℝ)..1,
            ∫ x, Δ (spaceTimePlaneWave w₁₀₀ κ b s) x ∂(μ₁₀₀ s)) = 0) := by
  have hlam : 0 < effectiveRate 1 := paperBenchmark_theta ▸ paperBenchmark.hlam
  refine ⟨transientGaussianPDF_solves_strong_pde m₅ (by norm_num : (0 : ℝ) < 1 / 4) hlam ht x₅,
    transientGaussianPDF_solves_strong_pde m₁₀₀ (by norm_num : (0 : ℝ) < 1 / 4) hlam ht x₁₀₀,
    ?_, ?_⟩
  · simpa only [paperBenchmark_theta] using
      transientGaussianMeasure_solves_weak_planeWave m₅ 1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
        paperBenchmark.hlam zero_le_one w₅ κ b
  · simpa only [paperBenchmark_theta] using
      transientGaussianMeasure_solves_weak_planeWave m₁₀₀ 1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
        paperBenchmark.hlam zero_le_one w₁₀₀ κ b

/-! ### Source Formula Discrepancy Witnesses (`sec:freqinit`, `sec:weakstat`) -/

/-- Counterexample to the factor ordering in `eq:res_twopoint`: at `σ = 1`, `θ = 1`, `a = 1 / 2`,
`w = π / 2`, `b = 0`, the variance-matching condition `a² = σ² / (2 λ)` holds and
`twoPointStatResidual 1 1 (1 / 2) (π / 2) 0 = 0`, whereas the displayed expression
`sin(w a) (λ a w sin b - (σ² w² / 2) cos b)` evaluates to `-(√2 π² / 16) ≠ 0`. -/
theorem erratum_twoPoint_residual_mismatch :
    let σ : ℝ := 1
    let θ : ℝ := 1
    let a : ℝ := 1 / 2
    let w : ℝ := Real.pi / 2
    let b : ℝ := 0
    a ^ 2 = σ ^ 2 / (2 * effectiveRate θ) ∧
      twoPointStatResidual σ θ a w b = 0 ∧
      Real.sin (w * a) *
          (effectiveRate θ * a * w * Real.sin b - (σ ^ 2 * w ^ 2 / 2) * Real.cos b) =
        -(Real.sqrt 2 * Real.pi ^ 2 / 16) ∧
      Real.sin (w * a) *
          (effectiveRate θ * a * w * Real.sin b - (σ ^ 2 * w ^ 2 / 2) * Real.cos b) ≠ 0 := by
  have hdisp : Real.sin ((Real.pi / 2 : ℝ) * (1 / 2)) *
      (effectiveRate 1 * (1 / 2) * (Real.pi / 2) * Real.sin 0 -
        ((1 : ℝ) ^ 2 * (Real.pi / 2) ^ 2 / 2) * Real.cos 0) =
      -(Real.sqrt 2 * Real.pi ^ 2 / 16) := by
    rw [show (Real.pi / 2 : ℝ) * (1 / 2) = Real.pi / 4 by ring, Real.sin_pi_div_four,
      Real.sin_zero, Real.cos_zero]; ring
  exact ⟨by rw [show effectiveRate 1 = 2 by norm_num [effectiveRate_def]]; norm_num,
    by rw [twoPointStatResidual_eq, Real.sin_zero, zero_mul],
    hdisp, by rw [hdisp]; exact neg_ne_zero.mpr (by positivity)⟩

/-- Counterexample to the drift sign in `eq:residual_stat`: in `n = 1` with `θ = 1`, `σ = 1`,
`w = EuclideanSpace.single 0 (1 : ℝ)`, `b = π / 2`, and `μ = N(0, (1 / 4) I₁)`, the true drift
pairing `∫ x, ⟪∇ f(x), λ x⟫ dμ` equals `-(1 / 2) exp(-1 / 8) < 0`, whereas the negated-drift
integrand `∫ x, ⟪∇ f(x), -λ x⟫ dμ` equals `(1 / 2) exp(-1 / 8) > 0`. -/
theorem erratum_quad_drift_sign_mismatch :
    let w : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    let b : ℝ := Real.pi / 2
    let μ : Measure (EuclideanSpace ℝ (Fin 1)) :=
      multivariateGaussian 0 ((1 / 4 : ℝ) • 1)
    (∫ x, ⟪gradient (planeWave w b) x, effectiveRate 1 • x⟫_ℝ ∂μ =
        -((1 / 2 : ℝ) * Real.exp (-(1 / 8 : ℝ)))) ∧
      (∫ x, ⟪gradient (planeWave w b) x, -(effectiveRate 1) • x⟫_ℝ ∂μ =
        (1 / 2 : ℝ) * Real.exp (-(1 / 8 : ℝ))) ∧
      (∫ x, ⟪gradient (planeWave w b) x, effectiveRate 1 • x⟫_ℝ ∂μ ≠
        ∫ x, ⟪gradient (planeWave w b) x, -(effectiveRate 1) • x⟫_ℝ ∂μ) := by
  intro w b μ
  let v : ℝ≥0 := ⟨1 / 4, by norm_num⟩
  have hw_norm : ‖w‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 1)).1 0
  have hpos_val : ∫ x, ⟪gradient (planeWave w b) x, effectiveRate 1 • x⟫_ℝ ∂μ =
      -((1 / 2 : ℝ) * Real.exp (-(1 / 8 : ℝ))) := by
    rw [show (fun x : EuclideanSpace ℝ (Fin 1) =>
        ⟪gradient (planeWave w b) x, effectiveRate 1 • x⟫_ℝ) =
        fun x => effectiveRate 1 * (⟪w, x⟫_ℝ * Real.cos (⟪w, x⟫_ℝ + b)) from by
      ext x; rw [gradient_planeWave, real_inner_smul_left, real_inner_smul_right]; ring,
      integral_const_mul]
    change effectiveRate 1 *
        ∫ x, ⟪w, x⟫_ℝ * Real.cos (⟪w, x⟫_ℝ + b) ∂(multivariateGaussian 0 ((v : ℝ) • 1)) = _
    rw [integral_inner_mul_cos_inner_add_multivariateGaussian, inner_zero_right, zero_add,
      Real.sin_pi_div_two, real_inner_self_eq_norm_sq, hw_norm, one_pow,
      show (v : ℝ) = 1 / 4 from rfl,
      show effectiveRate 1 = 2 by norm_num [effectiveRate_def]]; ring_nf
  have hneg_val : ∫ x, ⟪gradient (planeWave w b) x, -(effectiveRate 1) • x⟫_ℝ ∂μ =
      (1 / 2 : ℝ) * Real.exp (-(1 / 8 : ℝ)) := by
    rw [show (fun x : EuclideanSpace ℝ (Fin 1) =>
        ⟪gradient (planeWave w b) x, -(effectiveRate 1) • x⟫_ℝ) =
        fun x => -⟪gradient (planeWave w b) x, effectiveRate 1 • x⟫_ℝ from by
      ext x; rw [neg_smul, inner_neg_right], integral_neg, hpos_val]; ring
  have hexp : 0 < Real.exp (-(1 / 8 : ℝ)) := Real.exp_pos _
  exact ⟨hpos_val, hneg_val, by rw [hpos_val, hneg_val]; linarith⟩

private lemma integral_exp_neg_mul_sq_mul_cos {a : ℝ} (ha : 0 < a) :
    ∫ x : ℝ, Real.exp (-a * x ^ 2) * Real.cos x =
      Real.sqrt (Real.pi / a) * Real.exp (-(1 / (4 * a))) := by
  have hb : 0 < ((a : ℂ)).re := by simpa using ha
  have hint : Integrable (fun x : ℝ =>
      Complex.exp (Complex.I * 1 * x) * Complex.exp (-(a : ℂ) * (x : ℂ) ^ 2)) := by
    refine (integrable_cexp_quadratic hb (Complex.I * 1) 0).congr
      (Filter.Eventually.of_forall fun x => ?_)
    dsimp only; rw [← Complex.exp_add]; ring_nf
  have hre := congrArg RCLike.re (fourierIntegral_gaussian hb 1)
  rw [← integral_re hint] at hre
  have hintegrand : (fun x : ℝ => RCLike.re
      (Complex.exp (Complex.I * 1 * x) * Complex.exp (-(a : ℂ) * (x : ℂ) ^ 2))) =
      fun x => Real.exp (-a * x ^ 2) * Real.cos x := by
    ext x
    rw [show Complex.I * 1 * (x : ℂ) = ((x : ℝ) : ℂ) * Complex.I by ring,
      show -(a : ℂ) * (x : ℂ) ^ 2 = ↑(-a * x ^ 2) by push_cast; ring, ← Complex.ofReal_exp]
    simp only [RCLike.re_eq_complex_re, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]; ring
  rw [hintegrand,
    show ((Real.pi : ℂ) / (a : ℂ)) ^ (1 / 2 : ℂ) = ↑(Real.sqrt (Real.pi / a)) from by
      rw [show ((Real.pi : ℂ) / (a : ℂ)) = ↑(Real.pi / a) by push_cast; rfl,
        show (1 / 2 : ℂ) = ↑(1 / 2 : ℝ) by push_cast; rfl,
        ← Complex.ofReal_cpow (by positivity), Real.sqrt_eq_rpow],
    show Complex.exp (-1 ^ 2 / (4 * (a : ℂ))) = ↑(Real.exp (-(1 / (4 * a)))) from by
      rw [show (-1 ^ 2 / (4 * (a : ℂ))) = ↑(-(1 / (4 * a))) by push_cast; ring,
        Complex.ofReal_exp],
    ← Complex.ofReal_mul] at hre
  exact (Complex.ofReal_re _).symm.trans hre

/-- Counterexample to the chemical-potential diffusion expression in Section 3.2: for `n = 1` with
standard Gaussian density `ρ(x) = (2π)^(-1/2) exp(-x² / 2)` and test function `f(x) = cos x`
(`Δf = -cos x`), the linear diffusion weak integral `∫ ρ(x) (-cos x) dx` equals `-exp(-1/2)`,
whereas integrating `∇ · (ρ ∇((σ² / 2) ρ))` by parts twice yields
`(1 / 2) ∫ ρ(x)² (-cos x) dx = -(1 / (4 √π)) exp(-1/4)`, which are unequal. -/
theorem erratum_chemical_potential_diffusion_mismatch :
    let ρ : ℝ → ℝ := fun x => (2 * Real.pi) ^ (-(1 / 2 : ℝ)) * Real.exp (-x ^ 2 / 2)
    (∫ x, ρ x * (-Real.cos x) = -Real.exp (-(1 / 2 : ℝ))) ∧
      ((1 / 2 : ℝ) * ∫ x, (ρ x) ^ 2 * (-Real.cos x) =
        -(1 / (4 * Real.sqrt Real.pi)) * Real.exp (-(1 / 4 : ℝ))) ∧
      (∫ x, ρ x * (-Real.cos x) ≠ (1 / 2 : ℝ) * ∫ x, (ρ x) ^ 2 * (-Real.cos x)) := by
  intro ρ
  have h2pi_pos : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  have h1 : ∫ x, ρ x * (-Real.cos x) = -Real.exp (-(1 / 2 : ℝ)) := by
    rw [show (fun x : ℝ => ρ x * (-Real.cos x)) = fun x => -(2 * Real.pi) ^ (-(1 / 2 : ℝ)) *
          (Real.exp (-(1 / 2 : ℝ) * x ^ 2) * Real.cos x) from by
        ext x; dsimp only [ρ]; rw [show -x ^ 2 / 2 = -(1 / 2 : ℝ) * x ^ 2 by ring]; ring,
      integral_const_mul, integral_exp_neg_mul_sq_mul_cos (by norm_num : (0 : ℝ) < 1 / 2),
      show Real.pi / (1 / 2 : ℝ) = 2 * Real.pi by ring,
      show -(1 / (4 * (1 / 2 : ℝ))) = -(1 / 2 : ℝ) by norm_num,
      show (2 * Real.pi) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (2 * Real.pi))⁻¹ from by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg h2pi_pos.le]]
    field_simp [(Real.sqrt_pos.mpr h2pi_pos).ne']
  have h2 : (1 / 2 : ℝ) * ∫ x, (ρ x) ^ 2 * (-Real.cos x) =
      -(1 / (4 * Real.sqrt Real.pi)) * Real.exp (-(1 / 4 : ℝ)) := by
    have hsq_c : ((2 * Real.pi) ^ (-(1 / 2 : ℝ))) ^ 2 = (2 * Real.pi)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h2pi_pos.le]; norm_num [Real.rpow_neg_one]
    rw [show (fun x : ℝ => (ρ x) ^ 2 * (-Real.cos x)) =
          fun x => -(2 * Real.pi)⁻¹ * (Real.exp (-(1 : ℝ) * x ^ 2) * Real.cos x) from by
        ext x; dsimp only [ρ]
        rw [mul_pow, hsq_c, ← Real.exp_nat_mul, show (2 : ℕ) * (-x ^ 2 / 2) = -(1 : ℝ) * x ^ 2
          by push_cast; ring]; ring,
      integral_const_mul, integral_exp_neg_mul_sq_mul_cos one_pos, div_one,
      show -(1 / (4 * (1 : ℝ))) = -(1 / 4 : ℝ) by norm_num]
    have hinv : (2 * Real.pi)⁻¹ * Real.sqrt Real.pi = 1 / (2 * Real.sqrt Real.pi) := by
      conv_lhs => rw [← Real.mul_self_sqrt Real.pi_pos.le]
      field_simp; exact Real.sqrt_sq (Real.sqrt_nonneg Real.pi)
    linear_combination -(1 / 2 : ℝ) * Real.exp (-(1 / 4 : ℝ)) * hinv
  have hne : -Real.exp (-(1 / 2 : ℝ)) ≠
      -(1 / (4 * Real.sqrt Real.pi)) * Real.exp (-(1 / 4 : ℝ)) := by
    intro heq
    have hpi_gt : 1 < Real.sqrt Real.pi :=
      Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one (by linarith [Real.pi_gt_d2])
    have hexp_lt : Real.exp (1 / 4 : ℝ) < 2.7182818286 :=
      lt_of_le_of_lt (Real.exp_le_exp.mpr (by norm_num)) Real.exp_one_lt_d9
    have he1 : Real.exp (-(1 / 2 : ℝ)) = Real.exp (-(1 / 4 : ℝ)) * Real.exp (-(1 / 4 : ℝ)) := by
      rw [← Real.exp_add]; norm_num
    rw [he1] at heq
    have hpos_neg : 0 < Real.exp (-(1 / 4 : ℝ)) := Real.exp_pos _
    have hcancel : Real.exp (-(1 / 4 : ℝ)) = 1 / (4 * Real.sqrt Real.pi) := by nlinarith
    have hcomb : Real.exp (1 / 4 : ℝ) = 4 * Real.sqrt Real.pi := by
      rw [← inv_inv (Real.exp (1 / 4 : ℝ)), ← Real.exp_neg, hcancel, one_div, inv_inv]
    linarith
  exact ⟨h1, h2, by rw [h1, h2]; exact hne⟩

/-- Direct 1D integration-by-parts verification for Section 3.2 (`σ = √2`, `σ² / 2 = 1`): for
`ρ(x) = (2π)^(-1/2) exp(-x² / 2)`, pairing `cos x` with `(ρ ρ')'` yields
`(1 / 2) ∫ ρ(x)² (-cos x) dx ≠ ∫ ρ(x) (-cos x) dx`, confirming the missing logarithm. -/
theorem erratum_chemical_potential_divergence_eq :
    let ρ : ℝ → ℝ := fun x => (2 * Real.pi) ^ (-(1 / 2 : ℝ)) * Real.exp (-x ^ 2 / 2)
    (∫ x, Real.cos x * deriv (fun y => ρ y * deriv ρ y) x =
        (1 / 2 : ℝ) * ∫ x, (ρ x) ^ 2 * (-Real.cos x)) ∧
      (∫ x, Real.cos x * deriv (fun y => ρ y * deriv ρ y) x ≠
        ∫ x, ρ x * (-Real.cos x)) := by
  intro ρ
  let c : ℝ := (2 * Real.pi) ^ (-(1 / 2 : ℝ))
  let g : ℝ → ℝ := fun y => ρ y * deriv ρ y
  let h : ℝ → ℝ := fun y => (1 / 2 : ℝ) * (ρ y) ^ 2
  have hρ_d : ∀ x : ℝ, HasDerivAt ρ (-x * ρ x) x := fun x =>
    ((((Real.hasDerivAt_exp _).comp x
      (((hasDerivAt_pow 2 x).neg).div_const 2)).const_mul c).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv
      (by dsimp only [ρ, c, Pi.neg_apply]; ring)
  have hg_eq : ∀ x : ℝ, g x = -x * (ρ x) ^ 2 := fun x => by simp only [g, (hρ_d x).deriv]; ring
  have hh_d : ∀ x : ℝ, HasDerivAt h (g x) x := fun x =>
    (((hρ_d x).pow 2).const_mul (1 / 2 : ℝ)).congr_deriv (by rw [hg_eq]; ring)
  have hg_d : ∀ x : ℝ, HasDerivAt g ((2 * x ^ 2 - 1) * (ρ x) ^ 2) x := fun x =>
    (((hasDerivAt_id x).neg.mul ((hρ_d x).pow 2)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => hg_eq y)).congr_deriv
      (by dsimp only [Pi.pow_apply, Pi.neg_apply, id_eq]; ring)
  have hρ2 : ∀ x : ℝ, (ρ x) ^ 2 = c ^ 2 * Real.exp (-1 * x ^ 2) := fun x => by
    dsimp only [ρ, c]; rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
  have hBdd : ∀ {φ q : ℝ → ℝ}, Continuous φ → (∀ x, |φ x| ≤ 1) → Integrable q →
      Integrable (φ * q) := fun hφ hb hq =>
    hq.norm.mono' (hφ.aestronglyMeasurable.mul hq.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => by
        simpa only [Pi.mul_apply, Real.norm_eq_abs, abs_mul] using
          mul_le_of_le_one_left (abs_nonneg _) (hb x))
  have hh_int : Integrable h :=
    ((integrable_exp_neg_mul_sq one_pos).const_mul ((1 / 2 : ℝ) * c ^ 2)).congr
      (Filter.Eventually.of_forall fun x => by dsimp only [h]; rw [hρ2]; ring)
  have hg_int : Integrable g :=
    ((integrable_mul_exp_neg_mul_sq one_pos).const_mul (-c ^ 2)).congr
      (Filter.Eventually.of_forall fun x => by rw [hg_eq, hρ2]; ring)
  have hg'_int : Integrable (deriv g) :=
    (((integrable_rpow_mul_exp_neg_mul_sq one_pos (s := 2) (by norm_num)).const_mul (2 * c ^ 2)
      ).sub ((integrable_exp_neg_mul_sq one_pos).const_mul (c ^ 2))).congr
      (Filter.Eventually.of_forall fun x => by
        simp only [Pi.sub_apply, Real.rpow_two, (hg_d x).deriv, hρ2]; ring)
  have hibp1 := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := Real.cos) (u' := fun x => -Real.sin x) (v := g) (v' := deriv g)
    (fun x _ => Real.hasDerivAt_cos x) (fun x _ => (hg_d x).congr_deriv (hg_d x).deriv.symm)
    (hBdd Real.continuous_cos Real.abs_cos_le_one hg'_int)
    (hBdd Real.continuous_sin.neg (fun x => by rw [abs_neg]; exact Real.abs_sin_le_one x) hg_int)
    (hBdd Real.continuous_cos Real.abs_cos_le_one hg_int)
  have hibp2 := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := Real.sin) (u' := Real.cos) (v := h) (v' := g)
    (fun x _ => Real.hasDerivAt_sin x) (fun x _ => hh_d x)
    (hBdd Real.continuous_sin Real.abs_sin_le_one hg_int)
    (hBdd Real.continuous_cos Real.abs_cos_le_one hh_int)
    (hBdd Real.continuous_sin Real.abs_sin_le_one hh_int)
  have heq : ∫ x, Real.cos x * deriv g x = (1 / 2 : ℝ) * ∫ x, (ρ x) ^ 2 * (-Real.cos x) := by
    rw [hibp1, show ∫ x, (-Real.sin x) * g x = -∫ x, Real.sin x * g x by
      simp_rw [neg_mul, integral_neg], neg_neg, hibp2, ← integral_neg, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => by dsimp only [h]; ring)
  exact ⟨heq, by rw [heq]; exact erratum_chemical_potential_diffusion_mismatch.2.2.symm⟩

end Papers.arxiv_2603_16186
