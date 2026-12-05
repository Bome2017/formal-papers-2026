module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haruto Nakashima, Siddhartha Ganguly, Kenji
   Kashima, "Unbalanced Optimal Transport and Density Control for Discrete-Time Linear Systems",
   arXiv:2605.06391, https://arxiv.org/abs/2605.06391. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Haruto Nakashima, Siddhartha Ganguly, and
Kenji Kashima, "Unbalanced Optimal Transport and Density Control for Discrete-Time Linear
Systems", arXiv:2605.06391, https://arxiv.org/abs/2605.06391. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See Papers/arxiv_2605_06391/README.md.
-/
public import Papers.arxiv_2605_06391.ScaledGaussianKL
public import PaperLib.Optimization.Control.CovarianceSteering.FeedbackLMI
public import PaperLib.Probability.Moments.SecondMomentMatrix
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Unbalanced Density Control and Gaussian–Affine Policy Optimality

This module formalizes the discrete-time linear unbalanced density control (UDC) problem, the
first- and second-order joint state-control moment dynamics, the Gaussian–affine feedback kernel,
and the optimality of Gaussian–affine policies of Haruto Nakashima, Siddhartha Ganguly, and Kenji
Kashima, *Unbalanced Optimal Transport and Density Control for Discrete-Time Linear Systems*
(`arXiv:2605.06391`, Sections 3.2 and 5.1).

## Main declarations

* `Papers.arxiv_2605_06391.linearSystemStep`,
  `Papers.arxiv_2605_06391.udcStateTrajectory`,
  `Papers.arxiv_2605_06391.measureMass_compProd`,
  `Papers.arxiv_2605_06391.measureMass_udcStateTrajectory`,
  `Papers.arxiv_2605_06391.memFiniteMomentPlus_two_map_linearSystemStep`,
  `Papers.arxiv_2605_06391.memFiniteMomentPlus_two_udcStateTrajectory`,
  `Papers.arxiv_2605_06391.udcObjective`,
  `Papers.arxiv_2605_06391.lintegral_snd_norm_sq_compProd`.
* `Papers.arxiv_2605_06391.udcStateMean`,
  `Papers.arxiv_2605_06391.udcControlMean`,
  `Papers.arxiv_2605_06391.udcStateCov`,
  `Papers.arxiv_2605_06391.udcControlCov`,
  `Papers.arxiv_2605_06391.udcCrossCov`,
  `Papers.arxiv_2605_06391.posSemidef_fromBlocks_udcCov`,
  `Papers.arxiv_2605_06391.udcStateMean_map_linearSystemStep`,
  `Papers.arxiv_2605_06391.covMatrix_map_linearSystemStep`,
  `Papers.arxiv_2605_06391.integral_snd_norm_sq_eq_mul_covSteeringSdpStageCost`,
  `Papers.arxiv_2605_06391.integral_snd_norm_sq_compProd_eq`,
  `Papers.arxiv_2605_06391.lintegral_snd_norm_sq_compProd_eq`.
* `Papers.arxiv_2605_06391.gaussianAffineKernel`,
  `Papers.arxiv_2605_06391.gaussianMomentInitial`,
  `Papers.arxiv_2605_06391.gaussianMomentKernel`,
  `Papers.arxiv_2605_06391.gaussianAffineKernel_apply_eq_multivariateGaussian`,
  `Papers.arxiv_2605_06391.compProd_gaussianAffineKernel_eq_map_prod`,
  `Papers.arxiv_2605_06391.
    map_linearSystemStep_compProd_multivariateGaussian_gaussianAffineKernel`,
  `Papers.arxiv_2605_06391.map_linearSystemStep_compProd_scaledGaussian_gaussianAffineKernel`,
  `Papers.arxiv_2605_06391.map_snd_compProd_multivariateGaussian_gaussianAffineKernel`,
  `Papers.arxiv_2605_06391.
    integral_snd_norm_sq_compProd_multivariateGaussian_gaussianAffineKernel`,
  `Papers.arxiv_2605_06391.integral_snd_norm_sq_compProd_scaledGaussian_gaussianAffineKernel`.
* `Papers.arxiv_2605_06391.udcStateTrajectory_gaussianAffine_eq`,
  `Papers.arxiv_2605_06391.udcStageCost_gaussianAffine_eq`,
  `Papers.arxiv_2605_06391.udcObjective_gaussianAffine_le`.

## Source correspondence

* Section 3.2 in `arXiv:2605.06391`:
  `linearSystemStep`, `udcStateTrajectory`, `udcObjective`, `lintegral_snd_norm_sq_compProd`.
* Section 5.1 in `arXiv:2605.06391`: `udcStateMean`, `udcControlMean`,
  `udcStateCov`, `udcControlCov`, `udcCrossCov`, `posSemidef_fromBlocks_udcCov`,
  `udcStateMean_map_linearSystemStep`, `covMatrix_map_linearSystemStep`,
  `integral_snd_norm_sq_compProd_eq`, `gaussianAffineKernel`, `gaussianMomentInitial`,
  `gaussianMomentKernel`,
  `map_linearSystemStep_compProd_scaledGaussian_gaussianAffineKernel`,
  `integral_snd_norm_sq_compProd_scaledGaussian_gaussianAffineKernel`.
* Section 5.1, Theorem 5 in `arXiv:2605.06391`:
  `udcStateTrajectory_gaussianAffine_eq`, `udcStageCost_gaussianAffine_eq`,
  `udcObjective_gaussianAffine_le`.

## Formalization Notes

* **Control-space dimension notation in Section 3.2**: The unnumbered
  expectation display following `\label{eq:udc}` writes $\int_{\mathbb{R}^d}$ for the inner
  control integral even when $B \in \mathbb{R}^{d \times m}$; we state all definitions and
  theorems for arbitrary dimensions `d m : ℕ` on `EuclideanSpace ℝ (Fin d)` and
  `EuclideanSpace ℝ (Fin m)`.
* **Singular state covariances in `\label{eq:gaussian_affine_policy}`**: The display
  $U_k^{\mathrm{G}}(\cdot \mid x) = \mathcal{N}(\bar{u}_k + \Lambda_k \Sigma_k^{-1}(x - m_k),
  \Sigma_k^u - \Lambda_k \Sigma_k^{-1} \Lambda_k^\top)$ writes $\Sigma_k^{-1}$, which requires
  $\Sigma_k \succ O$. Using `Matrix.covSteeringGainOfLMI` and `Matrix.covSteeringNoiseOfLMI`
  (via the Moore–Penrose covariance pseudoinverse) handles arbitrary positive-semidefinite
  $\Sigma_k \succeq O$ unconditionally while agreeing identically with $\Sigma_k^{-1}$ when
  $\Sigma_k \succ O$.
-/

public section

namespace Papers.arxiv_2605_06391

open MeasureTheory ProbabilityTheory InformationTheory Matrix Ring Set PaperLib
open scoped ENNReal NNReal MatrixOrder RealInnerProductSpace

/-! ### 1. Discrete-time linear system propagation and UDC objective -/

section UdcDynamics

/-- One-step discrete-time linear system transition `(x, u) ↦ A x + B u` on Euclidean state and
control spaces. -/
noncomputable def linearSystemStep {d m : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (B : Matrix (Fin d) (Fin m) ℝ)
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin d) :=
  A.toEuclideanLin z.1 + B.toEuclideanLin z.2

theorem linearSystemStep_def {d m : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (B : Matrix (Fin d) (Fin m) ℝ) :
    linearSystemStep A B = fun z ↦ A.toEuclideanLin z.1 + B.toEuclideanLin z.2 := (rfl)

@[simp, grind =] theorem linearSystemStep_apply {d m : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (B : Matrix (Fin d) (Fin m) ℝ)
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) :
    linearSystemStep A B z = A.toEuclideanLin z.1 + B.toEuclideanLin z.2 := (rfl)

@[simp] theorem measurable_linearSystemStep {d m : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (B : Matrix (Fin d) (Fin m) ℝ) : Measurable (linearSystemStep A B) := by
  unfold linearSystemStep
  fun_prop

/-- Discrete-time state measure trajectory `π_k` generated from initial state measure `π₀` by
feedback kernels `U : ℕ → Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin m))` along
`x_{k+1} = A x_k + B u_k`. -/
noncomputable def udcStateTrajectory {d m : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (B : Matrix (Fin d) (Fin m) ℝ) (π₀ : Measure (EuclideanSpace ℝ (Fin d)))
    (U : ℕ → Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin m))) :
    ℕ → Measure (EuclideanSpace ℝ (Fin d))
  | 0 => π₀
  | k + 1 => (udcStateTrajectory A B π₀ U k ⊗ₘ U k).map (linearSystemStep A B)

@[simp, grind =] theorem udcStateTrajectory_zero {d m : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (B : Matrix (Fin d) (Fin m) ℝ) (π₀ : Measure (EuclideanSpace ℝ (Fin d)))
    (U : ℕ → Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin m))) :
    udcStateTrajectory A B π₀ U 0 = π₀ := (rfl)

@[simp, grind =] theorem udcStateTrajectory_succ {d m : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (B : Matrix (Fin d) (Fin m) ℝ) (π₀ : Measure (EuclideanSpace ℝ (Fin d)))
    (U : ℕ → Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin m))) (k : ℕ) :
    udcStateTrajectory A B π₀ U (k + 1) =
      (udcStateTrajectory A B π₀ U k ⊗ₘ U k).map (linearSystemStep A B) := (rfl)

/-- Composition-product with a Markov kernel preserves total measure mass. -/
@[simp, grind =] theorem measureMass_compProd {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (π : Measure α) [SFinite π] (κ : Kernel α β) [IsMarkovKernel κ] :
    measureMass (π ⊗ₘ κ) = measureMass π := by
  simp [measureMass_def, measureReal_def, Measure.compProd_apply_univ]

/-- Every state measure along a Markov-kernel UDC trajectory from a finite initial measure is
finite. -/
instance instIsFiniteMeasure_udcStateTrajectory {d m : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (B : Matrix (Fin d) (Fin m) ℝ) (π₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure π₀]
    (U : ℕ → Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin m)))
    [∀ k, IsMarkovKernel (U k)] (k : ℕ) :
    IsFiniteMeasure (udcStateTrajectory A B π₀ U k) := by
  induction k with
  | zero => simpa only [udcStateTrajectory_zero]
  | succ k ih =>
    rw [udcStateTrajectory_succ]
    infer_instance

/-- Total measure mass is conserved at every step along a Markov-kernel UDC trajectory. -/
@[simp, grind =] theorem measureMass_udcStateTrajectory {d m : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (B : Matrix (Fin d) (Fin m) ℝ) (π₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure π₀]
    (U : ℕ → Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin m)))
    [∀ k, IsMarkovKernel (U k)] (k : ℕ) :
    measureMass (udcStateTrajectory A B π₀ U k) = measureMass π₀ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [udcStateTrajectory_succ, measureMass_map (measurable_linearSystemStep A B),
      measureMass_compProd, ih]

/-- Pushing forward a `MemFiniteMomentPlus 2` joint state-control measure along
`linearSystemStep A B` yields a `MemFiniteMomentPlus 2` state measure. -/
theorem memFiniteMomentPlus_two_map_linearSystemStep {d m : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin m) ℝ)
    {ρ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m))}
    (hρ : MemFiniteMomentPlus 2 ρ) :
    MemFiniteMomentPlus 2 (ρ.map (linearSystemStep A B)) := by
  have := hρ.isFiniteMeasure
  rw [memFiniteMomentPlus_iff]
  refine ⟨Measure.isFiniteMeasure_map ρ (linearSystemStep A B), ?_⟩
  rw [integrable_map_measure (by fun_prop) (measurable_linearSystemStep A B).aemeasurable]
  set LA := A.toEuclideanLin.toContinuousLinearMap
  set LB := B.toEuclideanLin.toContinuousLinearMap
  have hdom : Integrable (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) ↦
      (‖LA‖ + ‖LB‖) ^ 2 * ‖z‖ ^ (2 : ℝ)) ρ :=
    hρ.integrable_norm_rpow.const_mul _
  have haesm : AEStronglyMeasurable
      ((fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ (2 : ℝ)) ∘ linearSystemStep A B) ρ :=
    ((by fun_prop : Measurable fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ (2 : ℝ)).comp
      (measurable_linearSystemStep A B)).aestronglyMeasurable
  refine hdom.mono' haesm (.of_forall fun z ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), Real.rpow_two, Real.rpow_two]
  have hlin : ‖linearSystemStep A B z‖ ≤ (‖LA‖ + ‖LB‖) * ‖z‖ := by
    calc ‖linearSystemStep A B z‖
        = ‖LA z.1 + LB z.2‖ := rfl
      _ ≤ ‖LA z.1‖ + ‖LB z.2‖ := norm_add_le _ _
      _ ≤ ‖LA‖ * ‖z.1‖ + ‖LB‖ * ‖z.2‖ :=
          add_le_add (LA.le_opNorm z.1) (LB.le_opNorm z.2)
      _ ≤ ‖LA‖ * ‖z‖ + ‖LB‖ * ‖z‖ :=
          add_le_add (mul_le_mul_of_nonneg_left (norm_fst_le z) (norm_nonneg _))
            (mul_le_mul_of_nonneg_left (norm_snd_le z) (norm_nonneg _))
      _ = (‖LA‖ + ‖LB‖) * ‖z‖ := by ring
  nlinarith [norm_nonneg (linearSystemStep A B z), norm_nonneg z, norm_nonneg LA, norm_nonneg LB]

/-- If the initial state measure and every stage joint measure (`k < N`) belong to
`MemFiniteMomentPlus 2`, then every state measure along the trajectory up to `N` belongs to
`MemFiniteMomentPlus 2`. -/
theorem memFiniteMomentPlus_two_udcStateTrajectory {d m : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin m) ℝ)
    {π₀ : Measure (EuclideanSpace ℝ (Fin d))}
    {U : ℕ → Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin m))}
    {N : ℕ} (hπ₀ : MemFiniteMomentPlus 2 π₀)
    (hstage : ∀ k < N, MemFiniteMomentPlus 2 (udcStateTrajectory A B π₀ U k ⊗ₘ U k))
    {k : ℕ} (hk : k ≤ N) :
    MemFiniteMomentPlus 2 (udcStateTrajectory A B π₀ U k) := by
  cases k with
  | zero => exact hπ₀
  | succ k =>
    rw [udcStateTrajectory_succ]
    exact memFiniteMomentPlus_two_map_linearSystemStep A B (hstage k (Nat.lt_of_succ_le hk))

/-- Unbalanced density control objective
`∑_{k < N} ∫⁻ z, ENNReal.ofReal (‖z.2‖ ^ 2) ∂(π_k ⊗ₘ U k) + γ D_KL(π₀ ‖ α) + γ D_KL(π_N ‖ β)`. -/
noncomputable def udcObjective {d m : ℕ} (γ : ℝ)
    (α β : Measure (EuclideanSpace ℝ (Fin d)))
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin m) ℝ)
    (N : ℕ) (π₀ : Measure (EuclideanSpace ℝ (Fin d)))
    (U : ℕ → Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin m))) : ℝ≥0∞ :=
  (∑ k : Fin N, ∫⁻ z, ENNReal.ofReal (‖z.2‖ ^ 2) ∂(udcStateTrajectory A B π₀ U k ⊗ₘ U k)) +
    ENNReal.ofReal γ * klDiv π₀ α +
    ENNReal.ofReal γ * klDiv (udcStateTrajectory A B π₀ U N) β

theorem udcObjective_def {d m : ℕ} (γ : ℝ)
    (α β : Measure (EuclideanSpace ℝ (Fin d)))
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin m) ℝ)
    (N : ℕ) (π₀ : Measure (EuclideanSpace ℝ (Fin d)))
    (U : ℕ → Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin m))) :
    udcObjective γ α β A B N π₀ U =
      (∑ k : Fin N, ∫⁻ z, ENNReal.ofReal (‖z.2‖ ^ 2) ∂(udcStateTrajectory A B π₀ U k ⊗ₘ U k)) +
        ENNReal.ofReal γ * klDiv π₀ α +
        ENNReal.ofReal γ * klDiv (udcStateTrajectory A B π₀ U N) β := (rfl)

/-- Disintegration of the stage quadratic control cost against `π ⊗ₘ κ` into the iterated
integral `∫⁻ x, ∫⁻ u, ENNReal.ofReal (‖u‖ ^ 2) ∂(κ x) ∂π` appearing in `\eqref{eq:udc}`. -/
theorem lintegral_snd_norm_sq_compProd {d m : ℕ}
    (π : Measure (EuclideanSpace ℝ (Fin d))) [SFinite π]
    (κ : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin m))) [IsSFiniteKernel κ] :
    ∫⁻ z, ENNReal.ofReal (‖z.2‖ ^ 2) ∂(π ⊗ₘ κ) =
      ∫⁻ x, ∫⁻ u, ENNReal.ofReal (‖u‖ ^ 2) ∂(κ x) ∂π :=
  Measure.lintegral_compProd (by fun_prop)

end UdcDynamics

/-! ### 2. Moments of joint state-control measures and one-step moment evolution -/

section UdcMoments

private lemma integral_sub_mul_sub_eq_cov {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ ω, (f ω - ∫ z, f z ∂μ) * (g ω - ∫ z, g z ∂μ) ∂μ = cov[f, g; μ] := by
  have hf1 : Integrable f μ := hf.integrable one_le_two
  have hg1 : Integrable g μ := hg.integrable one_le_two
  have hfg : Integrable (fun ω ↦ f ω * g ω) μ := hf.integrable_mul hg
  have h1 : Integrable (fun ω ↦ f ω * g ω - f ω * ∫ z, g z ∂μ) μ :=
    hfg.sub (hf1.mul_const _)
  have h2 : Integrable (fun ω ↦ (∫ z, f z ∂μ) * g ω - (∫ z, f z ∂μ) * ∫ z, g z ∂μ) μ :=
    (hg1.const_mul _).sub (integrable_const _)
  have hpt : (fun ω ↦ (f ω - ∫ z, f z ∂μ) * (g ω - ∫ z, g z ∂μ)) =
      (fun ω ↦ (f ω * g ω - f ω * ∫ z, g z ∂μ) -
        ((∫ z, f z ∂μ) * g ω - (∫ z, f z ∂μ) * ∫ z, g z ∂μ)) := by
    funext ω; ring
  rw [hpt, integral_sub h1 h2, integral_sub hfg (hf1.mul_const _),
    integral_sub (hg1.const_mul _) (integrable_const _),
    integral_mul_const, integral_const_mul, integral_const, probReal_univ, one_smul,
    covariance_eq_sub hf hg]
  simp only [Pi.mul_apply]
  ring

private lemma memLp_univ_sum {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω}
    {f : ι → Ω → ℝ} (hf : ∀ i, MemLp (f i) 2 μ) :
    MemLp (fun z ↦ ∑ i, f i z) 2 μ := by
  classical
  have hsum (s : Finset ι) : MemLp (fun z ↦ ∑ i ∈ s, f i z) 2 μ := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a).add ih
  exact hsum Finset.univ

/-- Mean state `m_k = 𝔼_{(x, u) ~ p}[x]` of a joint state-control measure `p`. -/
noncomputable def udcStateMean {d m : ℕ}
    (p : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m))) :
    EuclideanSpace ℝ (Fin d) :=
  ∫ z, z.1 ∂p

theorem udcStateMean_def {d m : ℕ}
    (p : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m))) :
    udcStateMean p = ∫ z, z.1 ∂p := (rfl)

/-- Mean control `ū_k = 𝔼_{(x, u) ~ p}[u]` of a joint state-control measure `p`. -/
noncomputable def udcControlMean {d m : ℕ}
    (p : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m))) :
    EuclideanSpace ℝ (Fin m) :=
  ∫ z, z.2 ∂p

theorem udcControlMean_def {d m : ℕ}
    (p : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m))) :
    udcControlMean p = ∫ z, z.2 ∂p := (rfl)

/-- State covariance matrix `Σ_k = Cov(x_k)` of a joint state-control measure `p`. -/
noncomputable def udcStateCov {d m : ℕ}
    (p : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m))) :
    Matrix (Fin d) (Fin d) ℝ :=
  TauCeti.covMatrix (p.map Prod.fst)

theorem udcStateCov_def {d m : ℕ}
    (p : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m))) :
    udcStateCov p = TauCeti.covMatrix (p.map Prod.fst) := (rfl)

/-- Control covariance matrix `Σ_k^u = Cov(u_k)` of a joint state-control measure `p`. -/
noncomputable def udcControlCov {d m : ℕ}
    (p : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m))) :
    Matrix (Fin m) (Fin m) ℝ :=
  TauCeti.covMatrix (p.map Prod.snd)

theorem udcControlCov_def {d m : ℕ}
    (p : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m))) :
    udcControlCov p = TauCeti.covMatrix (p.map Prod.snd) := (rfl)

/-- Control-state cross-covariance matrix `Λ_k = Cov(u_k, x_k)` of a joint measure `p`. -/
noncomputable def udcCrossCov {d m : ℕ}
    (p : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m))) :
    Matrix (Fin m) (Fin d) ℝ :=
  ProbabilityTheory.crossCovMatrix p Prod.snd Prod.fst

theorem udcCrossCov_def {d m : ℕ}
    (p : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m))) :
    udcCrossCov p = ProbabilityTheory.crossCovMatrix p Prod.snd Prod.fst := (rfl)

/-- **Joint block covariance positive semidefiniteness**: for any square-integrable joint
state-control probability measure `p`, the partitioned covariance matrix
`Matrix.fromBlocks (udcControlCov p) (udcCrossCov p) (udcCrossCov p)ᵀ (udcStateCov p)` is
positive semidefinite. -/
theorem posSemidef_fromBlocks_udcCov {d m : ℕ}
    {p : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m))}
    [IsProbabilityMeasure p] (hp : MemLp id 2 p) :
    (Matrix.fromBlocks (udcControlCov p) (udcCrossCov p)
      (udcCrossCov p)ᵀ (udcStateCov p)).PosSemidef := by
  have hp1 : MemLp (Prod.fst : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) → _) 2 p :=
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin m))).comp_memLp' hp
  have hp2 : MemLp (Prod.snd : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) → _) 2 p :=
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin m))).comp_memLp' hp
  set X := fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) ↦
    z.2 - udcControlMean p
  set Y := fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) ↦
    z.1 - udcStateMean p
  have hX : MemLp X 2 p := hp2.sub (memLp_const _)
  have hY : MemLp Y 2 p := hp1.sub (memLp_const _)
  have hcoord1 (j : Fin d) : MemLp (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) ↦
      z.1 j) 2 p := by
    simpa only [Function.comp_def, EuclideanSpace.coe_proj] using
      (EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp' hp1
  have hcoord2 (i : Fin m) : MemLp (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) ↦
      z.2 i) 2 p := by
    simpa only [Function.comp_def, EuclideanSpace.coe_proj] using
      (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hp2
  have hm1 (j : Fin d) : (udcStateMean p) j = ∫ z, z.1 j ∂p := by
    simpa only [udcStateMean_def, EuclideanSpace.coe_proj] using
      ((EuclideanSpace.proj (𝕜 := ℝ) j).integral_comp_comm (hp1.integrable one_le_two)).symm
  have hm2 (i : Fin m) : (udcControlMean p) i = ∫ z, z.2 i ∂p := by
    simpa only [udcControlMean_def, EuclideanSpace.coe_proj] using
      ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm (hp2.integrable one_le_two)).symm
  have hXY : crossSecondMomentMatrix p X Y = udcCrossCov p := by
    ext i j
    simp only [crossSecondMomentMatrix_apply, udcCrossCov_def, crossCovMatrix_apply, X, Y,
      PiLp.sub_apply, hm1 j, hm2 i]
    exact integral_sub_mul_sub_eq_cov (hcoord2 i) (hcoord1 j)
  have hXX : secondMomentMatrix p X = udcControlCov p := by
    rw [secondMomentMatrix_eq_crossSecondMomentMatrix_self, udcControlCov_def,
      ← crossCovMatrix_self_eq_covMatrix_map measurable_snd.aemeasurable]
    ext i j
    simp only [crossSecondMomentMatrix_apply, crossCovMatrix_apply, X, PiLp.sub_apply, hm2]
    exact integral_sub_mul_sub_eq_cov (hcoord2 i) (hcoord2 j)
  have hYY : secondMomentMatrix p Y = udcStateCov p := by
    rw [secondMomentMatrix_eq_crossSecondMomentMatrix_self, udcStateCov_def,
      ← crossCovMatrix_self_eq_covMatrix_map measurable_fst.aemeasurable]
    ext i j
    simp only [crossSecondMomentMatrix_apply, crossCovMatrix_apply, Y, PiLp.sub_apply, hm1]
    exact integral_sub_mul_sub_eq_cov (hcoord1 i) (hcoord1 j)
  have hYX : crossSecondMomentMatrix p Y X = (udcCrossCov p)ᵀ := by
    rw [← hXY, crossSecondMomentMatrix_transpose]
  have hblk :
      Matrix.fromBlocks (secondMomentMatrix p X) (crossSecondMomentMatrix p X Y)
        (crossSecondMomentMatrix p Y X) (secondMomentMatrix p Y) =
      Matrix.fromBlocks (udcControlCov p) (udcCrossCov p)
        (udcCrossCov p)ᵀ (udcStateCov p) := by
    rw [hXX, hXY, hYX, hYY]
  exact hblk ▸ posSemidef_fromBlocks_secondMoment hX hY

/-- One-step state mean evolution along `x_{k+1} = A x_k + B u_k`. -/
theorem udcStateMean_map_linearSystemStep {d m : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin m) ℝ)
    {p : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m))}
    [IsProbabilityMeasure p] (hp : MemLp id 2 p) :
    ∫ x, x ∂(p.map (linearSystemStep A B)) =
      A.toEuclideanLin (udcStateMean p) + B.toEuclideanLin (udcControlMean p) := by
  have hp1 : Integrable (Prod.fst : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) → _) p :=
    ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin m))).comp_memLp' hp).integrable one_le_two
  have hp2 : Integrable (Prod.snd : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) → _) p :=
    ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin m))).comp_memLp' hp).integrable one_le_two
  set LA := A.toEuclideanLin.toContinuousLinearMap
  set LB := B.toEuclideanLin.toContinuousLinearMap
  change ∫ x, id x ∂(p.map (linearSystemStep A B)) =
    A.toEuclideanLin (udcStateMean p) + B.toEuclideanLin (udcControlMean p)
  rw [integral_map (measurable_linearSystemStep A B).aemeasurable aestronglyMeasurable_id]
  simp only [id_eq, linearSystemStep_apply]
  change ∫ z, (LA z.1 + LB z.2) ∂p = LA (udcStateMean p) + LB (udcControlMean p)
  rw [integral_add (LA.integrable_comp hp1) (LB.integrable_comp hp2),
    LA.integral_comp_comm hp1, LB.integral_comp_comm hp2, udcStateMean_def, udcControlMean_def]

private lemma covariance_sum_mul {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype κ]
    {μ : Measure Ω} [IsFiniteMeasure μ] {c : ι → ℝ} {d : κ → ℝ} {X : ι → Ω → ℝ} {Y : κ → Ω → ℝ}
    (hX : ∀ i, MemLp (X i) 2 μ) (hY : ∀ j, MemLp (Y j) 2 μ) :
    cov[fun z ↦ ∑ i, c i * X i z, fun z ↦ ∑ j, d j * Y j z; μ] =
      ∑ i, ∑ j, c i * d j * cov[X i, Y j; μ] := by
  have hsumX : (fun z ↦ ∑ i, c i * X i z) = ∑ i, fun z ↦ c i * X i z := by ext z; simp
  have hsumY : (fun z ↦ ∑ j, d j * Y j z) = ∑ j, fun z ↦ d j * Y j z := by ext z; simp
  rw [hsumX, covariance_sum_left (fun i ↦ (hX i).const_mul (c i))
    (memLp_univ_sum fun j ↦ (hY j).const_mul (d j))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hsumY, covariance_sum_right (fun j ↦ (hY j).const_mul (d j)) ((hX i).const_mul (c i))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [covariance_const_mul_left, covariance_const_mul_right, mul_assoc]

private lemma covSteeringAffineStep_apply_eq {d m : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin m) ℝ)
    (S : Matrix (Fin d) (Fin d) ℝ) (C : Matrix (Fin m) (Fin d) ℝ)
    (U : Matrix (Fin m) (Fin m) ℝ) (i j : Fin d) :
    (∑ r, ∑ r', A i r * A j r' * S r r') + (∑ r, ∑ s', A i r * B j s' * C s' r) +
      ((∑ s, ∑ r', B i s * A j r' * C s r') + (∑ s, ∑ s', B i s * B j s' * U s s')) =
      Matrix.covSteeringAffineStep A B S C U i j := by
  rw [Matrix.covSteeringAffineStep_def]
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm (f := fun r r' ↦ A i r * A j r' * S r r'),
    Finset.sum_comm (f := fun r s' ↦ A i r * B j s' * C s' r),
    Finset.sum_comm (f := fun s r' ↦ B i s * A j r' * C s r'),
    Finset.sum_comm (f := fun s s' ↦ B i s * B j s' * U s s')]
  simp only [mul_left_comm, mul_comm]
  ring

/-- One-step state covariance evolution along `x_{k+1} = A x_k + B u_k`. -/
theorem covMatrix_map_linearSystemStep {d m : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin m) ℝ)
    {p : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m))}
    [IsProbabilityMeasure p] (hp : MemLp id 2 p) :
    TauCeti.covMatrix (p.map (linearSystemStep A B)) =
      Matrix.covSteeringAffineStep A B (udcStateCov p) (udcCrossCov p) (udcControlCov p) := by
  have hp1 : MemLp (Prod.fst : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) → _) 2 p :=
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin m))).comp_memLp' hp
  have hp2 : MemLp (Prod.snd : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) → _) 2 p :=
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin m))).comp_memLp' hp
  have hc1 (r : Fin d) : MemLp (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) ↦
      z.1 r) 2 p := by
    simpa only [Function.comp_def, EuclideanSpace.coe_proj] using
      (EuclideanSpace.proj (𝕜 := ℝ) r).comp_memLp' hp1
  have hc2 (s : Fin m) : MemLp (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) ↦
      z.2 s) 2 p := by
    simpa only [Function.comp_def, EuclideanSpace.coe_proj] using
      (EuclideanSpace.proj (𝕜 := ℝ) s).comp_memLp' hp2
  ext i j
  rw [TauCeti.covMatrix_apply]
  change cov[(EuclideanSpace.proj (𝕜 := ℝ) i), (EuclideanSpace.proj (𝕜 := ℝ) j);
      p.map (linearSystemStep A B)] =
    Matrix.covSteeringAffineStep A B (udcStateCov p) (udcCrossCov p) (udcControlCov p) i j
  rw [covariance_map (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.aestronglyMeasurable
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.aestronglyMeasurable
      (measurable_linearSystemStep A B).aemeasurable]
  have hcomp (k : Fin d) :
      ((EuclideanSpace.proj (𝕜 := ℝ) k) ∘ linearSystemStep A B) =
        (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) ↦
          ∑ r : Fin d, A k r * z.1 r) +
        (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) ↦
          ∑ s : Fin m, B k s * z.2 s) := by
    ext z
    simp [linearSystemStep_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  have hsum1 (k : Fin d) : MemLp (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) ↦
      ∑ r : Fin d, A k r * z.1 r) 2 p :=
    memLp_univ_sum fun r ↦ (hc1 r).const_mul _
  have hsum2 (k : Fin d) : MemLp (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) ↦
      ∑ s : Fin m, B k s * z.2 s) 2 p :=
    memLp_univ_sum fun s ↦ (hc2 s).const_mul _
  rw [hcomp i, hcomp j,
    covariance_add_left (hsum1 i) (hsum2 i) ((hsum1 j).add (hsum2 j)),
    covariance_add_right (hsum1 i) (hsum1 j) (hsum2 j),
    covariance_add_right (hsum2 i) (hsum1 j) (hsum2 j),
    covariance_sum_mul hc1 hc1, covariance_sum_mul hc1 hc2,
    covariance_sum_mul hc2 hc1, covariance_sum_mul hc2 hc2]
  have h11 (r r' : Fin d) : cov[fun z ↦ z.1 r, fun z ↦ z.1 r'; p] = udcStateCov p r r' := by
    rw [udcStateCov_def, TauCeti.covMatrix_apply]
    change cov[fun z ↦ z.1 r, fun z ↦ z.1 r'; p] =
      cov[(EuclideanSpace.proj (𝕜 := ℝ) r), (EuclideanSpace.proj (𝕜 := ℝ) r'); p.map Prod.fst]
    rw [covariance_map (EuclideanSpace.proj (𝕜 := ℝ) r).continuous.aestronglyMeasurable
      (EuclideanSpace.proj (𝕜 := ℝ) r').continuous.aestronglyMeasurable
      measurable_fst.aemeasurable]
    rfl
  have h21 (s : Fin m) (r' : Fin d) :
      cov[fun z ↦ z.2 s, fun z ↦ z.1 r'; p] = udcCrossCov p s r' := rfl
  have h12 (r : Fin d) (s' : Fin m) :
      cov[fun z ↦ z.1 r, fun z ↦ z.2 s'; p] = (udcCrossCov p)ᵀ r s' := by
    rw [covariance_comm, transpose_apply]; rfl
  have h22 (s s' : Fin m) : cov[fun z ↦ z.2 s, fun z ↦ z.2 s'; p] = udcControlCov p s s' := by
    rw [udcControlCov_def, TauCeti.covMatrix_apply]
    change cov[fun z ↦ z.2 s, fun z ↦ z.2 s'; p] =
      cov[(EuclideanSpace.proj (𝕜 := ℝ) s), (EuclideanSpace.proj (𝕜 := ℝ) s'); p.map Prod.snd]
    rw [covariance_map (EuclideanSpace.proj (𝕜 := ℝ) s).continuous.aestronglyMeasurable
      (EuclideanSpace.proj (𝕜 := ℝ) s').continuous.aestronglyMeasurable
      measurable_snd.aemeasurable]
    rfl
  simp_rw [h11, h21, h12, h22]
  exact covSteeringAffineStep_apply_eq A B (udcStateCov p) (udcCrossCov p) (udcControlCov p) i j

/-- Stage quadratic control energy identity for any `MemFiniteMomentPlus 2` joint state-control
measure `ρ` of positive mass `c = measureMass ρ`:
`∫ z, ‖z.2‖ ^ 2 ∂ρ = c * Matrix.covSteeringSdpStageCost (udcControlMean p) (udcControlCov p)`,
where `p = normalizeMeasure ρ`. -/
theorem integral_snd_norm_sq_eq_mul_covSteeringSdpStageCost {d m : ℕ}
    {ρ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m))}
    (hρ : MemFiniteMomentPlus 2 ρ) {c : ℝ} (hc : 0 < c) (hmass : measureMass ρ = c) :
    ∫ z, ‖z.2‖ ^ 2 ∂ρ =
      c * Matrix.covSteeringSdpStageCost
        (udcControlMean (normalizeMeasure ρ)) (udcControlCov (normalizeMeasure ρ)) := by
  have := hρ.isFiniteMeasure
  set p := normalizeMeasure ρ
  have : IsProbabilityMeasure p := isProbabilityMeasure_normalizeMeasure (hmass ▸ hc)
  have hp : MemLp id 2 p := memLp_two_normalizeMeasure hρ
  have hp2 : MemLp (Prod.snd : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) → _) 2 p :=
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin m))).comp_memLp' hp
  have hρ_eq : ρ = ENNReal.ofReal c • p := hmass ▸ (smul_normalizeMeasure ρ).symm
  have hsmul : ∫ z, ‖z.2‖ ^ 2 ∂ρ = c * ∫ z, ‖z.2‖ ^ 2 ∂p := by
    rw [hρ_eq, integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal hc.le]
  have hid_eq : ∫ z, ‖z.2‖ ^ 2 ∂p =
      (secondMomentMatrix p Prod.snd).trace := by
    have h1 := ProbabilityTheory.integral_norm_mulVec_sq hp2 (1 : Matrix (Fin m) (Fin m) ℝ)
    simpa only [Matrix.toLpLin_apply, Matrix.one_mulVec, WithLp.toLp_ofLp, Matrix.transpose_one,
      Matrix.one_mul] using h1
  have htr_outer :
      (Matrix.vecMulVec (udcControlMean p).ofLp (udcControlMean p).ofLp).trace =
        ‖udcControlMean p‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, sq]
  rw [hsmul, hid_eq, secondMomentMatrix_eq_covMatrix_add_outer hp2, Matrix.trace_add,
    ← udcControlCov_def, ← udcControlMean_def, htr_outer,
    Matrix.covSteeringSdpStageCost_def, add_comm]

/-- Stage quadratic control energy identity for a state-kernel composition-product `π ⊗ₘ U`. -/
theorem integral_snd_norm_sq_compProd_eq {d m : ℕ}
    {π : Measure (EuclideanSpace ℝ (Fin d))}
    {U : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin m))}
    [IsMarkovKernel U] (hρ : MemFiniteMomentPlus 2 (π ⊗ₘ U))
    {c : ℝ} (hc : 0 < c) (hmass : measureMass π = c) :
    ∫ z, ‖z.2‖ ^ 2 ∂(π ⊗ₘ U) =
      c * Matrix.covSteeringSdpStageCost
        (udcControlMean (normalizeMeasure (π ⊗ₘ U)))
        (udcControlCov (normalizeMeasure (π ⊗ₘ U))) := by
  have hπ_fin : IsFiniteMeasure π := by
    refine ⟨lt_top_iff_ne_top.mpr fun htop ↦ ?_⟩
    have hmass' : measureMass π = 0 := by
      simp only [measureMass_def, measureReal_def, htop, ENNReal.toReal_top]
    exact hc.ne (hmass'.symm.trans hmass)
  exact integral_snd_norm_sq_eq_mul_covSteeringSdpStageCost hρ hc
    ((measureMass_compProd π U).trans hmass)

/-- Lower-integral stage quadratic control energy identity for `π ⊗ₘ U`. -/
theorem lintegral_snd_norm_sq_compProd_eq {d m : ℕ}
    {π : Measure (EuclideanSpace ℝ (Fin d))}
    {U : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin m))}
    [IsMarkovKernel U] (hρ : MemFiniteMomentPlus 2 (π ⊗ₘ U))
    {c : ℝ} (hc : 0 < c) (hmass : measureMass π = c) :
    ∫⁻ z, ENNReal.ofReal (‖z.2‖ ^ 2) ∂(π ⊗ₘ U) =
      ENNReal.ofReal (c * Matrix.covSteeringSdpStageCost
        (udcControlMean (normalizeMeasure (π ⊗ₘ U)))
        (udcControlCov (normalizeMeasure (π ⊗ₘ U)))) := by
  have hint : Integrable (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) ↦
      ‖z.2‖ ^ 2) (π ⊗ₘ U) := by
    have h2 : Integrable (fun x : EuclideanSpace ℝ (Fin m) ↦ ‖x‖ ^ (2 : ℝ)) (π ⊗ₘ U).snd :=
      (hρ.snd zero_le_two).integrable_norm_rpow
    rw [Measure.snd, integrable_map_measure (by fun_prop) measurable_snd.aemeasurable] at h2
    simpa only [Function.comp_def, Real.rpow_two] using h2
  rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _),
    integral_snd_norm_sq_compProd_eq hρ hc hmass]

end UdcMoments

/-! ### 3. Gaussian–affine feedback kernel -/

section GaussianAffineKernel

private lemma sumEquivProd_fst_apply {d m : ℕ}
    (z : EuclideanSpace ℝ (Fin d ⊕ Fin m)) (i : Fin d) :
    (EuclideanSpace.sumEquivProd z).1 i = z (Sum.inl i) := rfl

private lemma sumEquivProd_snd_apply {d m : ℕ}
    (z : EuclideanSpace ℝ (Fin d ⊕ Fin m)) (j : Fin m) :
    (EuclideanSpace.sumEquivProd z).2 j = z (Sum.inr j) := rfl

private lemma sumEquivProd_symm_inl {d m : ℕ}
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin m)) (i : Fin d) :
    (EuclideanSpace.sumEquivProd.symm (x, y)) (Sum.inl i) = x i := rfl

private lemma sumEquivProd_symm_inr {d m : ℕ}
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin m)) (j : Fin m) :
    (EuclideanSpace.sumEquivProd.symm (x, y)) (Sum.inr j) = y j := rfl

private lemma posSemidef_fromBlocks_diag {d m : ℕ}
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef)
    {Cu : Matrix (Fin m) (Fin m) ℝ} (hCu : Cu.PosSemidef) :
    (Matrix.fromBlocks S 0 0 Cu).PosSemidef := by
  have h0 := Matrix.posSemidef_fromBlocks_covSteering (0 : Matrix (Fin d) (Fin m) ℝ) hCu hS
  simpa only [Matrix.zero_mul, zero_add, Matrix.transpose_zero] using h0

/-- Gaussian–affine feedback kernel
`U^G(· | x) = (multivariateGaussian 0 Cu).map (w ↦ v + K (x - m) + w)`, representing the
stochastic affine feedback law `u = v + K (x - m) + w` with `w ~ N(0, Cu)`. -/
noncomputable def gaussianAffineKernel {d m : ℕ}
    (μx : EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin m))
    (K : Matrix (Fin m) (Fin d) ℝ) (Cu : Matrix (Fin m) (Fin m) ℝ) :
    Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin m)) where
  toFun x := (multivariateGaussian 0 Cu).map (fun w ↦ v + K.toEuclideanLin (x - μx) + w)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) ↦
        v + K.toEuclideanLin (p.1 - μx) + p.2) := by
      unfold Matrix.toEuclideanLin Matrix.toLpLin
      fun_prop
    have hpre : MeasurableSet
        {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) |
          v + K.toEuclideanLin (p.1 - μx) + p.2 ∈ s} :=
      hs.preimage hcont.measurable
    have heq : (fun x ↦ ((multivariateGaussian 0 Cu).map
        (fun w ↦ v + K.toEuclideanLin (x - μx) + w)) s) =
        (fun x ↦ multivariateGaussian 0 Cu (Prod.mk x ⁻¹'
          {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) |
            v + K.toEuclideanLin (p.1 - μx) + p.2 ∈ s})) := by
      funext x
      rw [Measure.map_apply (by fun_prop) hs]
      rfl
    rw [heq]
    exact measurable_measure_prodMk_left hpre

@[simp, grind =] theorem gaussianAffineKernel_apply {d m : ℕ}
    (μx : EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin m))
    (K : Matrix (Fin m) (Fin d) ℝ) (Cu : Matrix (Fin m) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    gaussianAffineKernel μx v K Cu x =
      (multivariateGaussian 0 Cu).map (fun w ↦ v + K.toEuclideanLin (x - μx) + w) := (rfl)

/-- For positive-semidefinite noise covariance `Cu`, `gaussianAffineKernel μx v K Cu x` equals
`multivariateGaussian (v + K (x - μx)) Cu`. -/
theorem gaussianAffineKernel_apply_eq_multivariateGaussian {d m : ℕ}
    (μx : EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin m))
    (K : Matrix (Fin m) (Fin d) ℝ) {Cu : Matrix (Fin m) (Fin m) ℝ} (hCu : Cu.PosSemidef)
    (x : EuclideanSpace ℝ (Fin d)) :
    gaussianAffineKernel μx v K Cu x =
      multivariateGaussian (v + K.toEuclideanLin (x - μx)) Cu := by
  rw [gaussianAffineKernel_apply]
  have h := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin m)) hCu (1 : Matrix (Fin m) (Fin m) ℝ)
    (v + K.toEuclideanLin (x - μx))
  simpa only [Matrix.toLpLin_apply, Matrix.one_mulVec, WithLp.toLp_ofLp, map_zero, zero_add,
    add_zero, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one, add_comm] using h

instance instIsMarkovKernelGaussianAffineKernel {d m : ℕ}
    (μx : EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin m))
    (K : Matrix (Fin m) (Fin d) ℝ) (Cu : Matrix (Fin m) (Fin m) ℝ) :
    IsMarkovKernel (gaussianAffineKernel μx v K Cu) where
  isProbabilityMeasure x := by
    rw [gaussianAffineKernel_apply]
    refine ⟨?_⟩
    rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ, measure_univ]

/-- The composition-product `μ ⊗ₘ gaussianAffineKernel μx v K Cu` is the pushforward of the
independent product `μ.prod (multivariateGaussian 0 Cu)` along `(x, w) ↦ (x, v + K(x - μx) + w)`. -/
theorem compProd_gaussianAffineKernel_eq_map_prod {d m : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [SFinite μ]
    (μx : EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin m))
    (K : Matrix (Fin m) (Fin d) ℝ) (Cu : Matrix (Fin m) (Fin m) ℝ) :
    μ ⊗ₘ gaussianAffineKernel μx v K Cu =
      (μ.prod (multivariateGaussian 0 Cu)).map
        fun p ↦ (p.1, v + K.toEuclideanLin (p.1 - μx) + p.2) := by
  have hf : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) ↦
      (p.1, v + K.toEuclideanLin (p.1 - μx) + p.2)) := by
    unfold Matrix.toEuclideanLin Matrix.toLpLin
    fun_prop
  ext s hs
  rw [Measure.compProd_apply hs, Measure.map_apply hf hs, Measure.prod_apply (hf hs)]
  refine lintegral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [gaussianAffineKernel_apply, Measure.map_apply (by fun_prop) (measurable_prodMk_left hs)]
  rfl

private lemma prod_multivariateGaussian_eq_map_sumEquivProd {d m : ℕ}
    (μx : EuclideanSpace ℝ (Fin d)) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef)
    {Cu : Matrix (Fin m) (Fin m) ℝ} (hCu : Cu.PosSemidef) :
    (multivariateGaussian μx S).prod (multivariateGaussian 0 Cu) =
      (multivariateGaussian (EuclideanSpace.sumEquivProd.symm (μx, 0))
        (Matrix.fromBlocks S 0 0 Cu)).map EuclideanSpace.sumEquivProd := by
  set m₀ := EuclideanSpace.sumEquivProd.symm (μx, (0 : EuclideanSpace ℝ (Fin m)))
  set S₀ := Matrix.fromBlocks S 0 0 Cu
  have hS₀ : S₀.PosSemidef := posSemidef_fromBlocks_diag hS hCu
  have hind : IndepFun (fun z ↦ (EuclideanSpace.sumEquivProd z).1)
      (fun z ↦ (EuclideanSpace.sumEquivProd z).2) (multivariateGaussian m₀ S₀) :=
    (TauCeti.Probability.indepFun_sumEquivProd_multivariateGaussian_iff m₀ hS₀).mpr (by
      ext i j; simp [S₀])
  have hprod := (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
    (EuclideanSpace.sumEquivProd.continuous.fst.measurable.aemeasurable)
    (EuclideanSpace.sumEquivProd.continuous.snd.measurable.aemeasurable)).mp hind
  have hfst : (multivariateGaussian m₀ S₀).map (fun z ↦ (EuclideanSpace.sumEquivProd z).1) =
      multivariateGaussian μx S := by
    have h1 := TauCeti.Probability.map_comp_multivariateGaussian m₀ hS₀
      (Sum.inl : Fin d → Fin d ⊕ Fin m)
    have hsub : S₀.submatrix Sum.inl Sum.inl = S := by ext i j; simp [S₀]
    have hm1 : (WithLp.toLp 2 fun k ↦ m₀ (Sum.inl k)) = μx := by ext k; rfl
    rw [hsub, hm1] at h1
    exact h1
  have hsnd : (multivariateGaussian m₀ S₀).map (fun z ↦ (EuclideanSpace.sumEquivProd z).2) =
      multivariateGaussian 0 Cu := by
    have h2 := TauCeti.Probability.map_comp_multivariateGaussian m₀ hS₀
      (Sum.inr : Fin m → Fin d ⊕ Fin m)
    have hsub : S₀.submatrix Sum.inr Sum.inr = Cu := by ext i j; simp [S₀]
    have hm2 : (WithLp.toLp 2 fun k ↦ m₀ (Sum.inr k)) = 0 := by ext k; rfl
    rw [hsub, hm2] at h2
    exact h2
  rw [← hfst, ← hsnd, ← hprod]

/-- Exact one-step Gaussian pushforward under a Gaussian–affine feedback kernel (`c = 1`). -/
theorem map_linearSystemStep_compProd_multivariateGaussian_gaussianAffineKernel {d m : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin m) ℝ)
    (μx : EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin m))
    (K : Matrix (Fin m) (Fin d) ℝ) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef)
    {Cu : Matrix (Fin m) (Fin m) ℝ} (hCu : Cu.PosSemidef) :
    ((multivariateGaussian μx S) ⊗ₘ gaussianAffineKernel μx v K Cu).map
        (linearSystemStep A B) =
      multivariateGaussian (A.toEuclideanLin μx + B.toEuclideanLin v)
        (Matrix.covSteeringStep A B K S Cu) := by
  set m₀ := EuclideanSpace.sumEquivProd.symm (μx, (0 : EuclideanSpace ℝ (Fin m)))
  set S₀ := Matrix.fromBlocks S 0 0 Cu
  have hS₀ : S₀.PosSemidef := posSemidef_fromBlocks_diag hS hCu
  let L : Matrix (Fin d) (Fin d ⊕ Fin m) ℝ := Matrix.fromCols (A + B * K) B
  let cVec : EuclideanSpace ℝ (Fin d) := B.toEuclideanLin v - (B * K).toEuclideanLin μx
  have haff : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) ↦
      (p.1, v + K.toEuclideanLin (p.1 - μx) + p.2)) := by
    unfold Matrix.toEuclideanLin Matrix.toLpLin
    fun_prop
  rw [compProd_gaussianAffineKernel_eq_map_prod,
    prod_multivariateGaussian_eq_map_sumEquivProd μx hS hCu,
    Measure.map_map haff EuclideanSpace.sumEquivProd.continuous.measurable,
    Measure.map_map (measurable_linearSystemStep A B)
      (haff.comp EuclideanSpace.sumEquivProd.continuous.measurable)]
  have hfun : (linearSystemStep A B ∘
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) ↦
        (p.1, v + K.toEuclideanLin (p.1 - μx) + p.2)) ∘
      EuclideanSpace.sumEquivProd) =
      fun z ↦ L.toEuclideanLin z + cVec := by
    funext z; ext i
    simp only [Function.comp_apply, linearSystemStep_apply, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Fintype.sum_sum_type, L, Matrix.fromCols_apply_inl,
      Matrix.fromCols_apply_inr, cVec, PiLp.add_apply, PiLp.sub_apply, Matrix.add_apply,
      Matrix.mul_apply, sumEquivProd_fst_apply, sumEquivProd_snd_apply]
    simp only [mul_add, mul_sub, Finset.mul_sum, Finset.sum_mul, add_mul,
      Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hswap1 :
        (∑ x : Fin m, ∑ x_1 : Fin d, B i x * (K x x_1 * z.ofLp (Sum.inl x_1))) =
          ∑ x : Fin d, ∑ x_1 : Fin m, B i x_1 * (K x_1 x * z.ofLp (Sum.inl x)) :=
      Finset.sum_comm
    have hswap2 :
        (∑ x : Fin m, ∑ x_1 : Fin d, B i x * (K x x_1 * μx.ofLp x_1)) =
          ∑ x : Fin d, ∑ x_1 : Fin m, B i x_1 * (K x_1 x * μx.ofLp x) :=
      Finset.sum_comm
    rw [hswap1, hswap2]
    simp only [mul_assoc]
    ring
  rw [hfun, TauCeti.Probability.map_affine_multivariateGaussian m₀ hS₀ L cVec]
  congr 1
  · ext i
    simp only [L, cVec, m₀, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr,
      sumEquivProd_symm_inl, sumEquivProd_symm_inr, PiLp.add_apply, PiLp.sub_apply,
      Matrix.add_apply, Matrix.mul_apply, PiLp.zero_apply, mul_zero, Finset.sum_const_zero,
      add_zero]
    simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    ring
  · ext i j
    simp only [L, S₀, Matrix.covSteeringStep_def, Matrix.mul_apply, Matrix.transpose_apply,
      Fintype.sum_sum_type, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero, Finset.sum_const_zero,
      add_zero, zero_add, Matrix.add_apply]

/-- Exact one-step scaled-Gaussian pushforward under a Gaussian–affine feedback kernel. -/
theorem map_linearSystemStep_compProd_scaledGaussian_gaussianAffineKernel {d m : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin m) ℝ)
    (c : ℝ) (μx : EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin m))
    (K : Matrix (Fin m) (Fin d) ℝ) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef)
    {Cu : Matrix (Fin m) (Fin m) ℝ} (hCu : Cu.PosSemidef) :
    ((scaledGaussian c μx S) ⊗ₘ gaussianAffineKernel μx v K Cu).map
        (linearSystemStep A B) =
      scaledGaussian c (A.toEuclideanLin μx + B.toEuclideanLin v)
        (Matrix.covSteeringStep A B K S Cu) := by
  rw [scaledGaussian_def, Measure.compProd_smul_left,
    Measure.map_smul (hf := (measurable_linearSystemStep A B).aemeasurable),
    map_linearSystemStep_compProd_multivariateGaussian_gaussianAffineKernel
      A B μx v K hS hCu,
    ← scaledGaussian_def]

/-- The control marginal of `(multivariateGaussian μx S) ⊗ₘ gaussianAffineKernel μx v K Cu` is
`multivariateGaussian v (K * S * Kᵀ + Cu)`. -/
theorem map_snd_compProd_multivariateGaussian_gaussianAffineKernel {d m : ℕ}
    (μx : EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin m))
    (K : Matrix (Fin m) (Fin d) ℝ) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef)
    {Cu : Matrix (Fin m) (Fin m) ℝ} (hCu : Cu.PosSemidef) :
    ((multivariateGaussian μx S) ⊗ₘ gaussianAffineKernel μx v K Cu).map Prod.snd =
      multivariateGaussian v (K * S * Kᵀ + Cu) := by
  set m₀ := EuclideanSpace.sumEquivProd.symm (μx, (0 : EuclideanSpace ℝ (Fin m)))
  set S₀ := Matrix.fromBlocks S 0 0 Cu
  have hS₀ : S₀.PosSemidef := posSemidef_fromBlocks_diag hS hCu
  let M : Matrix (Fin m) (Fin d ⊕ Fin m) ℝ := Matrix.fromCols K (1 : Matrix (Fin m) (Fin m) ℝ)
  let cVec : EuclideanSpace ℝ (Fin m) := v - K.toEuclideanLin μx
  have haff : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) ↦
      (p.1, v + K.toEuclideanLin (p.1 - μx) + p.2)) := by
    unfold Matrix.toEuclideanLin Matrix.toLpLin
    fun_prop
  rw [compProd_gaussianAffineKernel_eq_map_prod,
    prod_multivariateGaussian_eq_map_sumEquivProd μx hS hCu,
    Measure.map_map haff EuclideanSpace.sumEquivProd.continuous.measurable,
    Measure.map_map measurable_snd (haff.comp EuclideanSpace.sumEquivProd.continuous.measurable)]
  have hfun : (Prod.snd ∘
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) ↦
        (p.1, v + K.toEuclideanLin (p.1 - μx) + p.2)) ∘
      EuclideanSpace.sumEquivProd) =
      fun z ↦ M.toEuclideanLin z + cVec := by
    funext z; ext i
    simp only [Function.comp_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, M, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr,
      Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      cVec, PiLp.add_apply, PiLp.sub_apply, sumEquivProd_fst_apply, sumEquivProd_snd_apply,
      mul_sub, Finset.sum_sub_distrib]
    ring
  rw [hfun, TauCeti.Probability.map_affine_multivariateGaussian m₀ hS₀ M cVec]
  congr 1
  · ext i
    simp only [M, cVec, m₀, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr,
      sumEquivProd_symm_inl, sumEquivProd_symm_inr, PiLp.add_apply, PiLp.sub_apply,
      PiLp.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
    exact add_sub_cancel (∑ a₁, K i a₁ * μx.ofLp a₁) (v.ofLp i)
  · ext i j
    simp only [M, S₀, Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type,
      Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.one_apply,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero, Finset.sum_const_zero,
      add_zero, zero_add, Matrix.add_apply, boole_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, mul_ite, mul_one]

/-- Expected squared control norm under
`(multivariateGaussian μx S) ⊗ₘ gaussianAffineKernel μx v K Cu` equals
`Matrix.covSteeringFeedbackCost v K S Cu`. -/
theorem integral_snd_norm_sq_compProd_multivariateGaussian_gaussianAffineKernel {d m : ℕ}
    (μx : EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin m))
    (K : Matrix (Fin m) (Fin d) ℝ) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef)
    {Cu : Matrix (Fin m) (Fin m) ℝ} (hCu : Cu.PosSemidef) :
    ∫ z, ‖z.2‖ ^ 2 ∂((multivariateGaussian μx S) ⊗ₘ gaussianAffineKernel μx v K Cu) =
      Matrix.covSteeringFeedbackCost v K S Cu := by
  have hY : (K * S * Kᵀ + Cu).PosSemidef := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial K]
    exact (hS.mul_mul_conjTranspose_same K).add hCu
  have hgauss : MemLp (id : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) 2
      (multivariateGaussian v (K * S * Kᵀ + Cu)) := by
    have h1 := (memFiniteMomentPlus_two_scaledGaussian 1 v (K * S * Kᵀ + Cu)).memLp_two
    rwa [scaledGaussian_one_left] at h1
  have hint : Integrable (fun u : EuclideanSpace ℝ (Fin m) ↦ ‖u‖ ^ 2)
      (multivariateGaussian v (K * S * Kᵀ + Cu)) :=
    hgauss.norm.integrable_sq
  have hmap : ∫ z, ‖z.2‖ ^ 2 ∂((multivariateGaussian μx S) ⊗ₘ gaussianAffineKernel μx v K Cu) =
      ∫ u, ‖u‖ ^ 2 ∂(multivariateGaussian v (K * S * Kᵀ + Cu)) := by
    have h1 := integral_map (μ := (multivariateGaussian μx S) ⊗ₘ gaussianAffineKernel μx v K Cu)
      measurable_snd.aemeasurable
      (f := fun u : EuclideanSpace ℝ (Fin m) ↦ ‖u‖ ^ 2) (by fun_prop)
    rw [map_snd_compProd_multivariateGaussian_gaussianAffineKernel μx v K hS hCu] at h1
    exact h1.symm
  have hid : ∫ u, ‖u‖ ^ 2 ∂(multivariateGaussian v (K * S * Kᵀ + Cu)) =
      (secondMomentMatrix (multivariateGaussian v (K * S * Kᵀ + Cu)) id).trace := by
    have h1 := ProbabilityTheory.integral_norm_mulVec_sq hgauss (1 : Matrix (Fin m) (Fin m) ℝ)
    simpa only [Matrix.toLpLin_apply, Matrix.one_mulVec, WithLp.toLp_ofLp, id_eq,
      Matrix.transpose_one, Matrix.one_mul] using h1
  have htr_outer : (Matrix.vecMulVec v.ofLp v.ofLp).trace = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, sq]
  rw [hmap, hid, secondMomentMatrix_eq_covMatrix_add_outer hgauss,
    Measure.map_id, TauCeti.Probability.covMatrix_multivariateGaussian v hY]
  simp only [id_eq]
  rw [integral_id_multivariateGaussian, Matrix.trace_add, Matrix.trace_add, htr_outer,
    Matrix.covSteeringFeedbackCost_def]
  ring

/-- Expected squared control norm under `(scaledGaussian c μx S) ⊗ₘ gaussianAffineKernel μx v K Cu`
equals `c * Matrix.covSteeringFeedbackCost v K S Cu`. -/
theorem integral_snd_norm_sq_compProd_scaledGaussian_gaussianAffineKernel {d m : ℕ}
    {c : ℝ} (hc : 0 ≤ c) (μx : EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin m))
    (K : Matrix (Fin m) (Fin d) ℝ) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef)
    {Cu : Matrix (Fin m) (Fin m) ℝ} (hCu : Cu.PosSemidef) :
    ∫ z, ‖z.2‖ ^ 2 ∂((scaledGaussian c μx S) ⊗ₘ gaussianAffineKernel μx v K Cu) =
      c * Matrix.covSteeringFeedbackCost v K S Cu := by
  rw [scaledGaussian_def, Measure.compProd_smul_left, integral_smul_measure, smul_eq_mul,
    ENNReal.toReal_ofReal hc,
    integral_snd_norm_sq_compProd_multivariateGaussian_gaussianAffineKernel μx v K hS hCu]

private lemma integrable_snd_norm_sq_compProd_multivariateGaussian {d m : ℕ}
    (μx : EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin m))
    (K : Matrix (Fin m) (Fin d) ℝ) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef)
    {Cu : Matrix (Fin m) (Fin m) ℝ} (hCu : Cu.PosSemidef) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) ↦
      ‖z.2‖ ^ 2) ((multivariateGaussian μx S) ⊗ₘ gaussianAffineKernel μx v K Cu) := by
  have hint : Integrable (fun u : EuclideanSpace ℝ (Fin m) ↦ ‖u‖ ^ 2)
      (((multivariateGaussian μx S) ⊗ₘ gaussianAffineKernel μx v K Cu).map Prod.snd) := by
    rw [map_snd_compProd_multivariateGaussian_gaussianAffineKernel μx v K hS hCu]
    have hgauss : MemLp (id : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) 2
        (multivariateGaussian v (K * S * Kᵀ + Cu)) := by
      have h1 := (memFiniteMomentPlus_two_scaledGaussian 1 v (K * S * Kᵀ + Cu)).memLp_two
      rwa [scaledGaussian_one_left] at h1
    exact hgauss.norm.integrable_sq
  exact (integrable_map_measure (by fun_prop) measurable_snd.aemeasurable).mp hint

/-- Lower-integral stage quadratic control cost under
`(scaledGaussian c μx S) ⊗ₘ gaussianAffineKernel μx v K Cu`. -/
theorem lintegral_snd_norm_sq_compProd_scaledGaussian_gaussianAffineKernel {d m : ℕ}
    {c : ℝ} (hc : 0 ≤ c) (μx : EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin m))
    (K : Matrix (Fin m) (Fin d) ℝ) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef)
    {Cu : Matrix (Fin m) (Fin m) ℝ} (hCu : Cu.PosSemidef) :
    ∫⁻ z, ENNReal.ofReal (‖z.2‖ ^ 2)
        ∂((scaledGaussian c μx S) ⊗ₘ gaussianAffineKernel μx v K Cu) =
      ENNReal.ofReal (c * Matrix.covSteeringFeedbackCost v K S Cu) := by
  have hint : Integrable (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) ↦
      ‖z.2‖ ^ 2) ((scaledGaussian c μx S) ⊗ₘ gaussianAffineKernel μx v K Cu) := by
    rw [scaledGaussian_def, Measure.compProd_smul_left]
    exact (integrable_snd_norm_sq_compProd_multivariateGaussian μx v K hS hCu).smul_measure
      ENNReal.ofReal_ne_top
  rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _),
    integral_snd_norm_sq_compProd_scaledGaussian_gaussianAffineKernel hc μx v K hS hCu]

end GaussianAffineKernel

/-! ### 4. Optimality of Gaussian–affine policies -/

section UdcGaussianOptimality

private lemma normalizeMeasure_udcStateTrajectory_eq_map_fst {d m : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin m) ℝ)
    (π₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure π₀]
    (U : ℕ → Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin m)))
    [∀ k, IsMarkovKernel (U k)] (k : ℕ) :
    normalizeMeasure (udcStateTrajectory A B π₀ U k) =
      (normalizeMeasure (udcStateTrajectory A B π₀ U k ⊗ₘ U k)).map Prod.fst := by
  rw [normalizeMeasure_def, normalizeMeasure_def, Measure.compProd_apply_univ]
  change ((udcStateTrajectory A B π₀ U k) univ)⁻¹ • udcStateTrajectory A B π₀ U k =
    (((udcStateTrajectory A B π₀ U k) univ)⁻¹ •
      (udcStateTrajectory A B π₀ U k ⊗ₘ U k)).fst
  rw [← Measure.compProd_smul_left, Measure.fst_compProd]

private lemma stateMean_normalizeMeasure_eq_udcStateMean {d m : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin m) ℝ)
    (π₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure π₀]
    (U : ℕ → Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin m)))
    [∀ k, IsMarkovKernel (U k)] (k : ℕ) :
    ∫ x, x ∂(normalizeMeasure (udcStateTrajectory A B π₀ U k)) =
      udcStateMean (normalizeMeasure (udcStateTrajectory A B π₀ U k ⊗ₘ U k)) := by
  rw [normalizeMeasure_udcStateTrajectory_eq_map_fst A B π₀ U k]
  change ∫ x, id x ∂((normalizeMeasure (udcStateTrajectory A B π₀ U k ⊗ₘ U k)).map Prod.fst) =
    udcStateMean (normalizeMeasure (udcStateTrajectory A B π₀ U k ⊗ₘ U k))
  rw [integral_map measurable_fst.aemeasurable aestronglyMeasurable_id, udcStateMean_def]
  rfl

private lemma stateCov_normalizeMeasure_eq_udcStateCov {d m : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin m) ℝ)
    (π₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure π₀]
    (U : ℕ → Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin m)))
    [∀ k, IsMarkovKernel (U k)] (k : ℕ) :
    TauCeti.covMatrix (normalizeMeasure (udcStateTrajectory A B π₀ U k)) =
      udcStateCov (normalizeMeasure (udcStateTrajectory A B π₀ U k ⊗ₘ U k)) := by
  rw [normalizeMeasure_udcStateTrajectory_eq_map_fst A B π₀ U k, udcStateCov_def]

private lemma posSemidef_fromBlocks_udcTrajectoryStage {d m : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin m) ℝ)
    {π₀ : Measure (EuclideanSpace ℝ (Fin d))}
    {U : ℕ → Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin m))}
    [∀ k, IsMarkovKernel (U k)]
    (hc : 0 < measureMass π₀)
    (hπ₀_fin : IsFiniteMeasure π₀)
    {k : ℕ} (hρk : MemFiniteMomentPlus 2 (udcStateTrajectory A B π₀ U k ⊗ₘ U k)) :
    let p := normalizeMeasure (udcStateTrajectory A B π₀ U k ⊗ₘ U k)
    let S := TauCeti.covMatrix (normalizeMeasure (udcStateTrajectory A B π₀ U k))
    (Matrix.fromBlocks (udcControlCov p) (udcCrossCov p) (udcCrossCov p)ᵀ S).PosSemidef := by
  intro p S
  have hmass_k : measureMass (udcStateTrajectory A B π₀ U k ⊗ₘ U k) = measureMass π₀ := by
    rw [measureMass_compProd, measureMass_udcStateTrajectory]
  have : IsProbabilityMeasure p := isProbabilityMeasure_normalizeMeasure (hmass_k ▸ hc)
  have hpk : MemLp id 2 p := memLp_two_normalizeMeasure hρk
  dsimp only [S]
  rw [stateCov_normalizeMeasure_eq_udcStateCov A B π₀ U k]
  exact posSemidef_fromBlocks_udcCov hpk

/-- Moment-matched scaled-Gaussian initial state distribution
$\pi_0^{\mathrm{G}} = c\,\mathcal{N}(m_0, \Sigma_0)$ associated with `π₀`. -/
noncomputable def gaussianMomentInitial {d : ℕ}
    (π₀ : Measure (EuclideanSpace ℝ (Fin d))) : Measure (EuclideanSpace ℝ (Fin d)) :=
  scaledGaussian (measureMass π₀)
    (∫ x, x ∂normalizeMeasure π₀)
    (TauCeti.covMatrix (normalizeMeasure π₀))

theorem gaussianMomentInitial_def {d : ℕ}
    (π₀ : Measure (EuclideanSpace ℝ (Fin d))) :
    gaussianMomentInitial π₀ =
      scaledGaussian (measureMass π₀)
        (∫ x, x ∂normalizeMeasure π₀)
        (TauCeti.covMatrix (normalizeMeasure π₀)) := (rfl)

/-- Moment-matched Gaussian–affine feedback kernel $U_k^{\mathrm{G}}$ associated with stage `k` of
the UDC trajectory `(π₀, U)`. -/
noncomputable def gaussianMomentKernel {d m : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin m) ℝ)
    (π₀ : Measure (EuclideanSpace ℝ (Fin d)))
    (U : ℕ → Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin m)))
    (k : ℕ) : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin m)) :=
  let S := TauCeti.covMatrix (normalizeMeasure (udcStateTrajectory A B π₀ U k))
  let p := normalizeMeasure (udcStateTrajectory A B π₀ U k ⊗ₘ U k)
  gaussianAffineKernel
    (∫ x, x ∂normalizeMeasure (udcStateTrajectory A B π₀ U k))
    (udcControlMean p)
    (Matrix.covSteeringGainOfLMI (udcCrossCov p) S)
    (Matrix.covSteeringNoiseOfLMI (udcControlCov p) (udcCrossCov p) S)

theorem gaussianMomentKernel_def {d m : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin m) ℝ)
    (π₀ : Measure (EuclideanSpace ℝ (Fin d)))
    (U : ℕ → Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin m)))
    (k : ℕ) :
    gaussianMomentKernel A B π₀ U k =
      let S := TauCeti.covMatrix (normalizeMeasure (udcStateTrajectory A B π₀ U k))
      let p := normalizeMeasure (udcStateTrajectory A B π₀ U k ⊗ₘ U k)
      gaussianAffineKernel
        (∫ x, x ∂normalizeMeasure (udcStateTrajectory A B π₀ U k))
        (udcControlMean p)
        (Matrix.covSteeringGainOfLMI (udcCrossCov p) S)
        (Matrix.covSteeringNoiseOfLMI (udcControlCov p) (udcCrossCov p) S) := (rfl)

/-- **Gaussian state marginal reproduction**: for any finite-second-moment UDC trajectory
`(π₀, U)` with positive initial mass `c = measureMass π₀`, the Gaussian–affine replacement
`(gaussianMomentInitial π₀, gaussianMomentKernel A B π₀ U)` generates the exact scaled Gaussian
state trajectory `scaledGaussian c m_k Σ_k` for all `k ≤ N`. -/
theorem udcStateTrajectory_gaussianAffine_eq {d m : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin m) ℝ)
    {N : ℕ} {π₀ : Measure (EuclideanSpace ℝ (Fin d))}
    {U : ℕ → Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin m))}
    [∀ k, IsMarkovKernel (U k)]
    (hc : 0 < measureMass π₀)
    (hstage : ∀ k < N, MemFiniteMomentPlus 2 (udcStateTrajectory A B π₀ U k ⊗ₘ U k))
    (hπ₀_fin : IsFiniteMeasure π₀) :
    ∀ k ≤ N,
      udcStateTrajectory A B (gaussianMomentInitial π₀) (gaussianMomentKernel A B π₀ U) k =
        scaledGaussian (measureMass π₀)
          (∫ x, x ∂normalizeMeasure (udcStateTrajectory A B π₀ U k))
          (TauCeti.covMatrix (normalizeMeasure (udcStateTrajectory A B π₀ U k))) := by
  intro k hk
  induction k with
  | zero => exact gaussianMomentInitial_def π₀
  | succ k ih =>
    have hkN : k < N := Nat.lt_of_succ_le hk
    have hρk : MemFiniteMomentPlus 2 (udcStateTrajectory A B π₀ U k ⊗ₘ U k) := hstage k hkN
    have hmass_k : measureMass (udcStateTrajectory A B π₀ U k ⊗ₘ U k) = measureMass π₀ := by
      rw [measureMass_compProd, measureMass_udcStateTrajectory]
    let p := normalizeMeasure (udcStateTrajectory A B π₀ U k ⊗ₘ U k)
    let mState := ∫ x, x ∂normalizeMeasure (udcStateTrajectory A B π₀ U k)
    let SState := TauCeti.covMatrix (normalizeMeasure (udcStateTrajectory A B π₀ U k))
    have : IsProbabilityMeasure p := isProbabilityMeasure_normalizeMeasure (hmass_k ▸ hc)
    have hpk : MemLp id 2 p := memLp_two_normalizeMeasure hρk
    have hLMI := posSemidef_fromBlocks_udcTrajectoryStage A B hc hπ₀_fin hρk
    have hSk : SState.PosSemidef := Matrix.posSemidef_botRight_of_fromBlocks hLMI
    have hCuk :
        (Matrix.covSteeringNoiseOfLMI (udcControlCov p) (udcCrossCov p) SState).PosSemidef :=
      Matrix.posSemidef_covSteeringNoiseOfLMI hLMI
    have hnorm_succ : normalizeMeasure (udcStateTrajectory A B π₀ U (k + 1)) =
        p.map (linearSystemStep A B) := by
      dsimp only [p]
      rw [udcStateTrajectory_succ, normalizeMeasure_def, normalizeMeasure_def,
        Measure.map_apply (measurable_linearSystemStep A B) MeasurableSet.univ,
        Set.preimage_univ]
      exact (Measure.map_smul _ (measurable_linearSystemStep A B).aemeasurable).symm
    have hm_succ : (∫ x, x ∂normalizeMeasure (udcStateTrajectory A B π₀ U (k + 1))) =
        A.toEuclideanLin mState + B.toEuclideanLin (udcControlMean p) := by
      dsimp only [mState]
      rw [hnorm_succ, udcStateMean_map_linearSystemStep A B hpk,
        stateMean_normalizeMeasure_eq_udcStateMean A B π₀ U k]
    have hS_succ : TauCeti.covMatrix (normalizeMeasure (udcStateTrajectory A B π₀ U (k + 1))) =
        Matrix.covSteeringStep A B
          (Matrix.covSteeringGainOfLMI (udcCrossCov p) SState) SState
          (Matrix.covSteeringNoiseOfLMI (udcControlCov p) (udcCrossCov p) SState) := by
      rw [hnorm_succ, covMatrix_map_linearSystemStep A B hpk,
        ← stateCov_normalizeMeasure_eq_udcStateCov A B π₀ U k,
        Matrix.covSteeringStep_of_posSemidef_fromBlocks A B hLMI]
    rw [udcStateTrajectory_succ, ih (Nat.le_of_succ_le hk), gaussianMomentKernel_def,
      map_linearSystemStep_compProd_scaledGaussian_gaussianAffineKernel A B (measureMass π₀)
        mState (udcControlMean p) _ hSk hCuk,
      ← hm_succ, ← hS_succ]

/-- **Stage quadratic control cost invariance**: at every stage `k < N`, the Gaussian–affine
replacement incurs the exact same expected quadratic control cost as `(π₀, U)`. -/
theorem udcStageCost_gaussianAffine_eq {d m : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin m) ℝ)
    {N : ℕ} {π₀ : Measure (EuclideanSpace ℝ (Fin d))}
    {U : ℕ → Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin m))}
    [∀ k, IsMarkovKernel (U k)]
    (hc : 0 < measureMass π₀)
    (hstage : ∀ k < N, MemFiniteMomentPlus 2 (udcStateTrajectory A B π₀ U k ⊗ₘ U k))
    (hπ₀_fin : IsFiniteMeasure π₀) :
    ∀ k < N,
      ∫ z, ‖z.2‖ ^ 2 ∂(udcStateTrajectory A B (gaussianMomentInitial π₀)
          (gaussianMomentKernel A B π₀ U) k ⊗ₘ gaussianMomentKernel A B π₀ U k) =
        ∫ z, ‖z.2‖ ^ 2 ∂(udcStateTrajectory A B π₀ U k ⊗ₘ U k) := by
  intro k hkN
  have htraj := udcStateTrajectory_gaussianAffine_eq A B hc hstage hπ₀_fin k hkN.le
  have hρk : MemFiniteMomentPlus 2 (udcStateTrajectory A B π₀ U k ⊗ₘ U k) := hstage k hkN
  have hLMI := posSemidef_fromBlocks_udcTrajectoryStage A B hc hπ₀_fin hρk
  let p := normalizeMeasure (udcStateTrajectory A B π₀ U k ⊗ₘ U k)
  let SState := TauCeti.covMatrix (normalizeMeasure (udcStateTrajectory A B π₀ U k))
  have hSk : SState.PosSemidef := Matrix.posSemidef_botRight_of_fromBlocks hLMI
  have hCuk :
      (Matrix.covSteeringNoiseOfLMI (udcControlCov p) (udcCrossCov p) SState).PosSemidef :=
    Matrix.posSemidef_covSteeringNoiseOfLMI hLMI
  rw [htraj, gaussianMomentKernel_def,
    integral_snd_norm_sq_compProd_scaledGaussian_gaussianAffineKernel hc.le _
      (udcControlMean p) _ hSk hCuk,
    Matrix.covSteeringFeedbackCost_of_posSemidef_fromBlocks (udcControlMean p) hLMI,
    integral_snd_norm_sq_compProd_eq hρk hc (measureMass_udcStateTrajectory A B π₀ U k)]

/-- **Theorem 5: Optimality of Gaussian marginals and
Gaussian–affine feedback policies for UDC**: for any trajectory `(π₀, U)` with positive initial
mass `c = measureMass π₀ > 0` and finite second moments at the initial state and every stage
`k < N`, the moment-matched scaled-Gaussian initial distribution `gaussianMomentInitial π₀` and
Gaussian–affine feedback policy `gaussianMomentKernel A B π₀ U` achieve a UDC objective no larger
than `(π₀, U)`. -/
theorem udcObjective_gaussianAffine_le {d m : ℕ}
    {γ cα cβ : ℝ} (hγ : 0 < γ) (hcα : 0 < cα) (hcβ : 0 < cβ)
    (mα mβ : EuclideanSpace ℝ (Fin d))
    {Sα Sβ : Matrix (Fin d) (Fin d) ℝ} (hSα : Sα.PosDef) (hSβ : Sβ.PosDef)
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin m) ℝ)
    (N : ℕ) {π₀ : Measure (EuclideanSpace ℝ (Fin d))}
    {U : ℕ → Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin m))}
    [∀ k, IsMarkovKernel (U k)]
    (hc : 0 < measureMass π₀) (hπ₀ : MemFiniteMomentPlus 2 π₀)
    (hstage : ∀ k < N, MemFiniteMomentPlus 2 (udcStateTrajectory A B π₀ U k ⊗ₘ U k)) :
    udcObjective γ (scaledGaussian cα mα Sα) (scaledGaussian cβ mβ Sβ) A B N
        (gaussianMomentInitial π₀) (gaussianMomentKernel A B π₀ U) ≤
      udcObjective γ (scaledGaussian cα mα Sα) (scaledGaussian cβ mβ Sβ) A B N π₀ U := by
  have := hπ₀.isFiniteMeasure
  have htraj := udcStateTrajectory_gaussianAffine_eq A B hc hstage hπ₀.isFiniteMeasure
  have hcost := udcStageCost_gaussianAffine_eq A B hc hstage hπ₀.isFiniteMeasure
  have hstage_eq :
      (∑ k : Fin N, ∫⁻ z, ENNReal.ofReal (‖z.2‖ ^ 2)
        ∂(udcStateTrajectory A B (gaussianMomentInitial π₀)
            (gaussianMomentKernel A B π₀ U) k ⊗ₘ gaussianMomentKernel A B π₀ U k)) =
      (∑ k : Fin N, ∫⁻ z, ENNReal.ofReal (‖z.2‖ ^ 2)
        ∂(udcStateTrajectory A B π₀ U k ⊗ₘ U k)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hint_lhs : Integrable (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) ↦
        ‖z.2‖ ^ 2) (udcStateTrajectory A B (gaussianMomentInitial π₀)
          (gaussianMomentKernel A B π₀ U) k ⊗ₘ gaussianMomentKernel A B π₀ U k) := by
      have hLMI := posSemidef_fromBlocks_udcTrajectoryStage A B hc hπ₀.isFiniteMeasure
        (hstage k k.isLt)
      let p := normalizeMeasure (udcStateTrajectory A B π₀ U k ⊗ₘ U k)
      let SState := TauCeti.covMatrix (normalizeMeasure (udcStateTrajectory A B π₀ U k))
      have hSk : SState.PosSemidef := Matrix.posSemidef_botRight_of_fromBlocks hLMI
      have hCuk :
          (Matrix.covSteeringNoiseOfLMI (udcControlCov p) (udcCrossCov p) SState).PosSemidef :=
        Matrix.posSemidef_covSteeringNoiseOfLMI hLMI
      rw [htraj k k.isLt.le, gaussianMomentKernel_def, scaledGaussian_def,
        Measure.compProd_smul_left]
      exact (integrable_snd_norm_sq_compProd_multivariateGaussian _
        (udcControlMean p) _ hSk hCuk).smul_measure ENNReal.ofReal_ne_top
    have hint_rhs : Integrable (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) ↦
        ‖z.2‖ ^ 2) (udcStateTrajectory A B π₀ U k ⊗ₘ U k) := by
      have h2 : Integrable (fun x : EuclideanSpace ℝ (Fin m) ↦ ‖x‖ ^ (2 : ℝ))
          (udcStateTrajectory A B π₀ U k ⊗ₘ U k).snd :=
        ((hstage k k.isLt).snd zero_le_two).integrable_norm_rpow
      rw [Measure.snd, integrable_map_measure (by fun_prop) measurable_snd.aemeasurable] at h2
      simpa only [Function.comp_def, Real.rpow_two] using h2
    rw [← ofReal_integral_eq_lintegral_ofReal hint_lhs (.of_forall fun _ ↦ sq_nonneg _),
      ← ofReal_integral_eq_lintegral_ofReal hint_rhs (.of_forall fun _ ↦ sq_nonneg _),
      hcost k k.isLt]
  have hkl0 : klDiv (gaussianMomentInitial π₀) (scaledGaussian cα mα Sα) ≤
      klDiv π₀ (scaledGaussian cα mα Sα) :=
    klDiv_scaledGaussian_covMatrix_le_klDiv hc hcα mα hSα hπ₀ rfl
  have hπN : MemFiniteMomentPlus 2 (udcStateTrajectory A B π₀ U N) :=
    memFiniteMomentPlus_two_udcStateTrajectory A B hπ₀ hstage le_rfl
  have hklN :
      klDiv (udcStateTrajectory A B (gaussianMomentInitial π₀)
          (gaussianMomentKernel A B π₀ U) N) (scaledGaussian cβ mβ Sβ) ≤
        klDiv (udcStateTrajectory A B π₀ U N) (scaledGaussian cβ mβ Sβ) := by
    rw [htraj N le_rfl]
    exact klDiv_scaledGaussian_covMatrix_le_klDiv hc hcβ mβ hSβ hπN
      (measureMass_udcStateTrajectory A B π₀ U N)
  rw [udcObjective_def, udcObjective_def, hstage_eq]
  exact add_le_add
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hkl0 (ENNReal.ofReal_pos.mpr hγ).le))
    (mul_le_mul_of_nonneg_left hklN (ENNReal.ofReal_pos.mpr hγ).le)

end UdcGaussianOptimality

end Papers.arxiv_2605_06391

end
