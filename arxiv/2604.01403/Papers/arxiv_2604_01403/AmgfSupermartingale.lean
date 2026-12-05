module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zishun Liu, Liqian Ma, Hongzhe Yu, Yongxin
   Chen, "Concentration of Stochastic System Trajectories with Time-varying Contraction
   Conditions", arXiv:2604.01403, https://arxiv.org/abs/2604.01403. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_01403.SingleTimeCalculus
public import PaperLib.Probability.StochasticCalculus.ItoFormula.FilteredMultiItoProcess.Formula

import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Process.StochasticInterval

/-!
# Stopped Exponentially Discounted Weighted AMGF Supermartingales

This module formalizes the Itô-drift and exponential-multiplier supermartingale engine in
Section III of Zishun Liu, Liqian Ma, Hongzhe Yu, and Yongxin Chen,
*Concentration of Stochastic System Trajectories with Time-varying Contraction Conditions*
(`arXiv:2604.01403v1`):

1. **Adapted pathwise deterministic flows (`AdaptedDeterministicFlow`)**: `ℱ`-adapted pathwise
   solutions `y(ω, t)` of `dy/dt = f(t, y, u_t)` on `[0, T]` with `y(ω, 0) = X_0(ω)` almost surely,
   unifying deterministic nominal trajectories `x_t` and re-anchored subinterval trajectories
   `y_t^{(k)}`.
2. **Stopped weighted AMGF exponential-multiplier supermartingales (`amgfExpMultiplierFlow`,
   `amgfExpMultiplier`, `amgfExpMultiplierFlow_stopped_supermartingale`,
   `amgfExpMultiplier_stopped_supermartingale`)**: proves via the multi-Brownian `C²` Itô formula,
   straight-segment contraction inequality, and spherical second-order AMGF identity that
   `Z_t = exp(-(1/2) λ² Ψ_t) Φ_{M_t}(λ exp(-ψ_t), X_t - y_t)` stopped at `T` is a continuous,
   nonnegative `(ℱ, P)`-supermartingale starting at `1` with `E[Z_{min t T}] ≤ 1`.

## Main declarations

* `Papers.arxiv_2604_01403.AdaptedDeterministicFlow`.
* `Papers.arxiv_2604_01403.amgfExpMultiplierFlow`,
  `Papers.arxiv_2604_01403.amgfExpMultiplier`,
  `Papers.arxiv_2604_01403.amgfExpMultiplierFlow_stopped_supermartingale`,
  `Papers.arxiv_2604_01403.amgfExpMultiplier_stopped_supermartingale`.

## Source correspondence

* `main.tex` (`arXiv:2604.01403v1`):
  `\label{eq: l_t+dt}`,
  `\label{eq: scaling}`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Finset TauCeti TauCeti.Probability
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator MatrixOrder NNReal
  RealInnerProductSpace

namespace Papers.arxiv_2604_01403

/-! ### 1. Adapted Deterministic Flows and Exponentially Discounted Weighted AMGF Processes -/

/-- An `ℱ`-adapted pathwise deterministic flow `y : Ω → ℝ → EuclideanSpace ℝ (Fin n)` solving
`dy/dt = f(t, y, u_t)` on `[0, T]` with initial state `y ω 0 = stateAt X 0 ω` almost surely. -/
structure AdaptedDeterministicFlow {n p m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (sde : ControlledItoSDE n p m) (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (T : ℝ≥0) (X : Fin n → ℝ≥0 → Ω → ℝ)
    (y : Ω → ℝ → EuclideanSpace ℝ (Fin n)) : Prop where
  /-- Initial state matches `stateAt X 0` almost surely. -/
  init : ∀ᵐ ω ∂P, y ω 0 = stateAt X 0 ω
  /-- Pathwise ODE `dy/dt = f(t, y, u_t)` on `[0, T]`. -/
  deriv : ∀ ω : Ω, ∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ),
    HasDerivAt (y ω) (sde.f t (y ω t) (sde.u t)) t
  /-- Pathwise continuous derivative on `[0, T]`. -/
  deriv_cont : ∀ ω : Ω,
    ContinuousOn (fun t : ℝ ↦ sde.f t (y ω t) (sde.u t)) (Set.Icc 0 (T : ℝ))
  /-- Adaptedness of `y(t)` at each `t ≤ T`. -/
  adapted : ∀ t ≤ T, StronglyMeasurable[ℱ t] (fun ω ↦ y ω (t : ℝ))

/-- Exponentially discounted weighted AMGF process along an adapted deterministic flow `y`:
`Z_t(ω) = exp(-(1/2) λ² Ψ_t) Φ_{M_t}(λ exp(-ψ_t), X_t(ω) - y_t(ω))`. -/
def amgfExpMultiplierFlow {n : ℕ} {Ω : Type*} (M : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (σ : ℝ) (c : ℝ → ℝ) (X : Fin n → ℝ≥0 → Ω → ℝ)
    (y : Ω → ℝ → EuclideanSpace ℝ (Fin n)) (lam : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  Real.exp (-(1 / 2 : ℝ) * lam ^ 2 * scaledDiffusionEnergy M σ c (t : ℝ)) *
    weightedSphericalAMGF (M (t : ℝ))
      (lam * Real.exp (-cumulativeContractionRate c (t : ℝ)))
      (stateAt X t ω - y ω (t : ℝ))

/-- Definitional unfolding of `amgfExpMultiplierFlow`. -/
lemma amgfExpMultiplierFlow_def {n : ℕ} {Ω : Type*} (M : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (σ : ℝ) (c : ℝ → ℝ) (X : Fin n → ℝ≥0 → Ω → ℝ)
    (y : Ω → ℝ → EuclideanSpace ℝ (Fin n)) (lam : ℝ) (t : ℝ≥0) (ω : Ω) :
    amgfExpMultiplierFlow M σ c X y lam t ω =
      Real.exp (-(1 / 2 : ℝ) * lam ^ 2 * scaledDiffusionEnergy M σ c (t : ℝ)) *
        weightedSphericalAMGF (M (t : ℝ))
          (lam * Real.exp (-cumulativeContractionRate c (t : ℝ)))
          (stateAt X t ω - y ω (t : ℝ)) := by
  rfl

/-- Exponentially discounted weighted AMGF process along a deterministic trajectory `x`:
`Z_t(ω) = exp(-(1/2) λ² Ψ_t) Φ_{M_t}(λ exp(-ψ_t), X_t(ω) - x_t)`. -/
def amgfExpMultiplier {n : ℕ} {Ω : Type*} (M : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (σ : ℝ) (c : ℝ → ℝ) (X : Fin n → ℝ≥0 → Ω → ℝ) (x : ℝ → EuclideanSpace ℝ (Fin n))
    (lam : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  Real.exp (-(1 / 2 : ℝ) * lam ^ 2 * scaledDiffusionEnergy M σ c (t : ℝ)) *
    weightedSphericalAMGF (M (t : ℝ)) (lam * Real.exp (-cumulativeContractionRate c (t : ℝ)))
      (stateAt X t ω - x (t : ℝ))

/-- Definitional unfolding of `amgfExpMultiplier`. -/
lemma amgfExpMultiplier_def {n : ℕ} {Ω : Type*} (M : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (σ : ℝ) (c : ℝ → ℝ) (X : Fin n → ℝ≥0 → Ω → ℝ) (x : ℝ → EuclideanSpace ℝ (Fin n))
    (lam : ℝ) (t : ℝ≥0) (ω : Ω) :
    amgfExpMultiplier M σ c X x lam t ω =
      Real.exp (-(1 / 2 : ℝ) * lam ^ 2 * scaledDiffusionEnergy M σ c (t : ℝ)) *
        weightedSphericalAMGF (M (t : ℝ)) (lam * Real.exp (-cumulativeContractionRate c (t : ℝ)))
          (stateAt X t ω - x (t : ℝ)) := by
  rfl

/-! ### 2. Private Itô-Drift Helpers -/

section PrivateHelpers

private lemma isFilteredMultiItoProcess_finsetSum {ι κ Ω : Type*} [Fintype ι]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (s : Finset κ) (Y : κ → ℝ≥0 → Ω → ℝ) (Y₀ : κ → Ω → ℝ)
    (a : κ → ℝ≥0 → Ω → ℝ) (b : κ → ι → ℝ≥0 → Ω → ℝ)
    (hY : ∀ k ∈ s, IsFilteredMultiItoProcess ℱ B P (Y k) (Y₀ k) (a k) (b k)) :
    IsFilteredMultiItoProcess ℱ B P
      (fun t ω ↦ ∑ k ∈ s, Y k t ω) (fun ω ↦ ∑ k ∈ s, Y₀ k ω)
      (fun t ω ↦ ∑ k ∈ s, a k t ω) (fun i t ω ↦ ∑ k ∈ s, b k i t ω) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using
      IsFilteredMultiItoProcess.const hB hc
        (stronglyMeasurable_const : StronglyMeasurable[ℱ 0] (fun _ : Ω ↦ (0 : ℝ)))
  | insert k s' hks ih =>
    have h1 := hY k (Finset.mem_insert_self k s')
    have h2 := ih fun j hj ↦ hY j (Finset.mem_insert_of_mem hj)
    convert h1.add h2 using 1
    · ext t ω; exact Finset.sum_insert hks
    · ext ω; exact Finset.sum_insert hks
    · ext t ω; exact Finset.sum_insert hks
    · ext i t ω; exact Finset.sum_insert hks

private lemma hasDerivAt_integral_of_continuous {g : ℝ → ℝ} (hg : Continuous g) (r : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ∫ τ in (0 : ℝ)..t, g τ) (g r) r :=
  intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 r)
    (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt

private lemma deriv_amgfKernel_scale (n : ℕ) (lam : ℝ) :
    deriv (fun q : ℝ ↦ sphericalAMGFKernel n (lam ^ 2 * q)) =
      (fun q : ℝ ↦ lam ^ 2 * deriv (sphericalAMGFKernel n) (lam ^ 2 * q)) ∧
    deriv (deriv (fun q : ℝ ↦ sphericalAMGFKernel n (lam ^ 2 * q))) =
      fun q : ℝ ↦ lam ^ 4 * deriv (deriv (sphericalAMGFKernel n)) (lam ^ 2 * q) := by
  have hK : ContDiff ℝ ⊤ (sphericalAMGFKernel n) := contDiff_sphericalAMGFKernel n
  have hK1 : Differentiable ℝ (sphericalAMGFKernel n) := hK.differentiable (by simp)
  have hK2 : Differentiable ℝ (deriv (sphericalAMGFKernel n)) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp (hK.of_le (by simp))).2.2.differentiable (by simp)
  have hd1 : deriv (fun q : ℝ ↦ sphericalAMGFKernel n (lam ^ 2 * q)) =
      fun q : ℝ ↦ lam ^ 2 * deriv (sphericalAMGFKernel n) (lam ^ 2 * q) := by
    ext q
    have hmul : HasDerivAt (fun x : ℝ ↦ lam ^ 2 * x) (lam ^ 2) q := by
      simpa using (hasDerivAt_id q).const_mul (lam ^ 2)
    have hcomp : HasDerivAt (fun x : ℝ ↦ sphericalAMGFKernel n (lam ^ 2 * x))
        (deriv (sphericalAMGFKernel n) (lam ^ 2 * q) * lam ^ 2) q :=
      (hK1 (lam ^ 2 * q)).hasDerivAt.comp q hmul
    rw [hcomp.deriv, mul_comm]
  have hd2 : deriv (deriv (fun q : ℝ ↦ sphericalAMGFKernel n (lam ^ 2 * q))) =
      fun q : ℝ ↦ lam ^ 4 * deriv (deriv (sphericalAMGFKernel n)) (lam ^ 2 * q) := by
    rw [hd1]
    ext q
    have hmul : HasDerivAt (fun x : ℝ ↦ lam ^ 2 * x) (lam ^ 2) q := by
      simpa using (hasDerivAt_id q).const_mul (lam ^ 2)
    have hcomp : HasDerivAt (fun y : ℝ ↦ lam ^ 2 * deriv (sphericalAMGFKernel n) (lam ^ 2 * y))
        (lam ^ 2 * (deriv (deriv (sphericalAMGFKernel n)) (lam ^ 2 * q) * lam ^ 2)) q :=
      ((hK2 (lam ^ 2 * q)).hasDerivAt.comp q hmul).const_mul (lam ^ 2)
    rw [hcomp.deriv]
    ring
  exact ⟨hd1, hd2⟩

private lemma diffusion_sum_amgfKernel_le {n p m : ℕ} [NeZero n]
    {sde : ControlledItoSDE n p m} {T : ℝ≥0} {σ : ℝ}
    (hg : HasUniformDiffusionBound sde T σ) {M : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (T : ℝ)) (hM : (M t).PosSemidef)
    (y : EuclideanSpace ℝ (Fin n)) (lam : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    lam ^ 2 * deriv (sphericalAMGFKernel n) (lam ^ 2 * ‖v‖ ^ 2) *
        (∑ j : Fin m, ⟪diffusionCol sde t y j, (M t).toEuclideanLin (diffusionCol sde t y j)⟫_ℝ) +
      2 * lam ^ 4 * deriv (deriv (sphericalAMGFKernel n)) (lam ^ 2 * ‖v‖ ^ 2) *
        (∑ j : Fin m, ⟪v, (CFC.sqrt (M t)).toEuclideanLin (diffusionCol sde t y j)⟫_ℝ ^ 2) ≤
      (1 / 2 : ℝ) * lam ^ 2 * effectiveDiffusionBound M σ t ^ 2 *
        sphericalAMGFKernel n (lam ^ 2 * ‖v‖ ^ 2) := by
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hdim : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rwa [finrank_euclideanSpace_fin]
  let u : Fin m → EuclideanSpace ℝ (Fin n) :=
    fun j ↦ (CFC.sqrt (M t)).toEuclideanLin (diffusionCol sde t y j)
  have hu_norm (j : Fin m) :
      ‖u j‖ ^ 2 = ⟪diffusionCol sde t y j, (M t).toEuclideanLin (diffusionCol sde t y j)⟫_ℝ := by
    dsimp only [u]
    rw [← hM.weightedNorm_eq_norm_sqrt, hM.sq_weightedNorm_eq_inner]
  have hsum_eq :
      lam ^ 2 * deriv (sphericalAMGFKernel n) (lam ^ 2 * ‖v‖ ^ 2) *
          (∑ j : Fin m,
            ⟪diffusionCol sde t y j, (M t).toEuclideanLin (diffusionCol sde t y j)⟫_ℝ) +
        2 * lam ^ 4 * deriv (deriv (sphericalAMGFKernel n)) (lam ^ 2 * ‖v‖ ^ 2) *
          (∑ j : Fin m, ⟪v, u j⟫_ℝ ^ 2) =
      ∑ j : Fin m,
        (lam ^ 2 * deriv (sphericalAMGFKernel n) (lam ^ 2 * ‖v‖ ^ 2) * ‖u j‖ ^ 2 +
          2 * lam ^ 4 * deriv (deriv (sphericalAMGFKernel n)) (lam ^ 2 * ‖v‖ ^ 2) *
            ⟪v, u j⟫_ℝ ^ 2) := by
    simp_rw [hu_norm, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [hsum_eq]
  simp_rw [deriv_sphericalAMGFKernel_mul_add_two_mul_deriv2_eq hn_pos lam v]
  rw [← Finset.mul_sum]
  let μ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
  have hint_j (j : Fin m) :
      Integrable (fun l : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        Real.exp (lam * ⟪(l : EuclideanSpace ℝ (Fin n)), v⟫_ℝ) *
          ⟪(l : EuclideanSpace ℝ (Fin n)), u j⟫_ℝ ^ 2) μ := by
    have hcont : Continuous (fun l : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        Real.exp (lam * ⟪(l : EuclideanSpace ℝ (Fin n)), v⟫_ℝ) *
          ⟪(l : EuclideanSpace ℝ (Fin n)), u j⟫_ℝ ^ 2) := by
      fun_prop
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_finset (s : Finset (Fin m)) :
      Integrable (fun l : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        ∑ j ∈ s, Real.exp (lam * ⟪(l : EuclideanSpace ℝ (Fin n)), v⟫_ℝ) *
          ⟪(l : EuclideanSpace ℝ (Fin n)), u j⟫_ℝ ^ 2) μ := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s' hj ih =>
      convert (hint_j j).add ih using 1
      ext l
      exact Finset.sum_insert hj
  have hsum_int :
      (∑ j : Fin m, ∫ l : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        Real.exp (lam * ⟪(l : EuclideanSpace ℝ (Fin n)), v⟫_ℝ) *
          ⟪(l : EuclideanSpace ℝ (Fin n)), u j⟫_ℝ ^ 2 ∂μ) =
      ∫ l : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        Real.exp (lam * ⟪(l : EuclideanSpace ℝ (Fin n)), v⟫_ℝ) *
          (∑ j : Fin m, ⟪(l : EuclideanSpace ℝ (Fin n)), u j⟫_ℝ ^ 2) ∂μ := by
    have h_ind (s : Finset (Fin m)) :
        (∑ j ∈ s, ∫ l : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          Real.exp (lam * ⟪(l : EuclideanSpace ℝ (Fin n)), v⟫_ℝ) *
            ⟪(l : EuclideanSpace ℝ (Fin n)), u j⟫_ℝ ^ 2 ∂μ) =
        ∫ l : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          ∑ j ∈ s, Real.exp (lam * ⟪(l : EuclideanSpace ℝ (Fin n)), v⟫_ℝ) *
            ⟪(l : EuclideanSpace ℝ (Fin n)), u j⟫_ℝ ^ 2 ∂μ := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert j s' hj ih =>
        simp only [Finset.sum_insert hj, ih, integral_add (hint_j j) (hint_finset s')]
    rw [h_ind Finset.univ]
    refine integral_congr_ae (.of_forall fun l ↦ ?_)
    dsimp only
    rw [← Finset.mul_sum]
  dsimp only [μ] at hsum_int
  rw [hsum_int]
  have hint_lhs :
      Integrable (fun l : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        Real.exp (lam * ⟪(l : EuclideanSpace ℝ (Fin n)), v⟫_ℝ) *
          (∑ j : Fin m, ⟪(l : EuclideanSpace ℝ (Fin n)), u j⟫_ℝ ^ 2)) μ := by
    simpa only [Finset.mul_sum] using hint_finset Finset.univ
  have hint_rhs :
      Integrable (fun l : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        Real.exp (lam * ⟪(l : EuclideanSpace ℝ (Fin n)), v⟫_ℝ) *
          effectiveDiffusionBound M σ t ^ 2) μ := by
    have hcont : Continuous (fun l : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        Real.exp (lam * ⟪(l : EuclideanSpace ℝ (Fin n)), v⟫_ℝ) *
          effectiveDiffusionBound M σ t ^ 2) := by
      fun_prop
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hmono :
      (∫ l : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        Real.exp (lam * ⟪(l : EuclideanSpace ℝ (Fin n)), v⟫_ℝ) *
          (∑ j : Fin m, ⟪(l : EuclideanSpace ℝ (Fin n)), u j⟫_ℝ ^ 2) ∂μ) ≤
      ∫ l : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        Real.exp (lam * ⟪(l : EuclideanSpace ℝ (Fin n)), v⟫_ℝ) *
          effectiveDiffusionBound M σ t ^ 2 ∂μ := by
    refine integral_mono hint_lhs hint_rhs fun l ↦ ?_
    exact mul_le_mul_of_nonneg_left (diffusion_sphere_second_order_le hg ht hM y l)
      (Real.exp_pos _).le
  rw [integral_mul_const] at hmono
  have hkernel :
      (∫ l : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        Real.exp (lam * ⟪(l : EuclideanSpace ℝ (Fin n)), v⟫_ℝ) ∂μ) =
      sphericalAMGFKernel n (lam ^ 2 * ‖v‖ ^ 2) := by
    have h1 := sphericalAMGF_eq_sphericalAMGFKernel hdim lam v
    rw [finrank_euclideanSpace_fin] at h1
    simpa only [sphericalAMGF_def, μ] using h1
  rw [hkernel] at hmono
  have hcoeff : 0 ≤ (1 / 2 : ℝ) * lam ^ 2 := by positivity
  calc (1 / 2 : ℝ) * lam ^ 2 *
        (∫ l : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          Real.exp (lam * ⟪(l : EuclideanSpace ℝ (Fin n)), v⟫_ℝ) *
            (∑ j : Fin m, ⟪(l : EuclideanSpace ℝ (Fin n)), u j⟫_ℝ ^ 2) ∂μ)
      ≤ (1 / 2 : ℝ) * lam ^ 2 *
          (sphericalAMGFKernel n (lam ^ 2 * ‖v‖ ^ 2) * effectiveDiffusionBound M σ t ^ 2) :=
        mul_le_mul_of_nonneg_left hmono hcoeff
    _ = (1 / 2 : ℝ) * lam ^ 2 * effectiveDiffusionBound M σ t ^ 2 *
          sphericalAMGFKernel n (lam ^ 2 * ‖v‖ ^ 2) := by ring

end PrivateHelpers

/-! ### 3. Stopped AMGF Exponential-Multiplier Supermartingale Theorems -/

/-- Stopping `amgfExpMultiplierFlow M σ c X y lam` at `T` along an `AdaptedDeterministicFlow`
`y` yields a continuous, nonnegative `(ℱ, P)`-supermartingale starting at `1` almost surely with
expectation bounded by `1` at all times. -/
theorem amgfExpMultiplierFlow_stopped_supermartingale {n p m : ℕ} [NeZero n] {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {sde : ControlledItoSDE n p m}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {T : ℝ≥0} {X : Fin n → ℝ≥0 → Ω → ℝ} {y : Ω → ℝ → EuclideanSpace ℝ (Fin n)}
    (hX : ∀ i : Fin n,
      IsFilteredMultiItoProcess ℱ B P (X i) (fun ω ↦ X i 0 ω)
        (fun t ω ↦ sde.f (t : ℝ) (stateAt X t ω) (sde.u (t : ℝ)) i)
        (fun j t ω ↦ sde.g (t : ℝ) (stateAt X t ω) i j))
    (hflow : AdaptedDeterministicFlow sde ℱ P T X y)
    {σ : ℝ} (hg : HasUniformDiffusionBound sde T σ)
    {c : ℝ → ℝ} {M Mdot : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {Jf : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → Matrix (Fin n) (Fin n) ℝ}
    (hcon : IsTimeVaryingContracting sde T c M Mdot Jf) (lam : ℝ) :
    let ZT : ℝ≥0 → Ω → ℝ := fun t ω ↦ amgfExpMultiplierFlow M σ c X y lam (min t T) ω
    Supermartingale ZT ℱ P ∧
      (∀ t : ℝ≥0, ∀ ω : Ω, 0 ≤ ZT t ω) ∧
      (∀ᵐ ω ∂P, Continuous (fun t : ℝ≥0 ↦ ZT t ω)) ∧
      (∀ᵐ ω ∂P, ZT 0 ω = 1) ∧
      (∀ t : ℝ≥0, Integrable (ZT t) P) ∧
      (∀ t : ℝ≥0, ∫ ω, ZT t ω ∂P ≤ 1) := by
  have hB := (hX ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩).isFilteredIndepPreBrownian
  have hprob := hB.isProbabilityMeasure
  have hcB := (hX ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩).ae_continuous_B
  have hT_nonneg : (0 : ℝ) ≤ (T : ℝ) := T.coe_nonneg
  let xExt (i : Fin n) (r : ℝ) (ω : Ω) : ℝ :=
    tangentExtendReal (fun s ↦ y ω s i) (fun s ↦ sde.f s (y ω s) (sde.u s) i) (T : ℝ) r
  let xExt' (i : Fin n) (r : ℝ) (ω : Ω) : ℝ :=
    tangentExtendRealDeriv (fun s ↦ sde.f s (y ω s) (sde.u s) i) (T : ℝ) r
  have hxExt_deriv (i : Fin n) (ω : Ω) (r : ℝ) : HasDerivAt (xExt i · ω) (xExt' i r ω) r := by
    refine hasDerivAt_tangentExtendReal hT_nonneg (fun s hs ↦ ?_) r
    exact ((EuclideanSpace.proj i).hasFDerivAt).comp_hasDerivAt s (hflow.deriv ω s hs)
  have hxExt'_cont (i : Fin n) (ω : Ω) : Continuous (xExt' i · ω) := by
    refine continuous_tangentExtendRealDeriv hT_nonneg ?_
    exact (EuclideanSpace.proj i).continuous.comp_continuousOn (hflow.deriv_cont ω)
  have hxExt_eq {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) (T : ℝ)) (i : Fin n) (ω : Ω) :
      xExt i r ω = y ω r i :=
    tangentExtendReal_eq_self _ _ hr
  have hf_cont_space {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ)) (i : Fin n) :
      Continuous fun z : EuclideanSpace ℝ (Fin n) ↦ sde.f s z (sde.u s) i :=
    (EuclideanSpace.proj i).continuous.comp
      (hcon.drift_cont.comp_continuous (continuous_const.prodMk continuous_id)
        fun _ ↦ ⟨hs, trivial⟩)
  have hxExt_adp (i : Fin n) : StronglyAdapted ℱ (fun t ω ↦ xExt i (t : ℝ) ω) := by
    intro t
    dsimp only
    rcases le_or_gt t T with ht | hlt
    · have ht_mem : (t : ℝ) ∈ Set.Icc (0 : ℝ) (T : ℝ) := ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht⟩
      have heq : (fun ω ↦ xExt i (t : ℝ) ω) = fun ω ↦ y ω (t : ℝ) i :=
        funext fun ω ↦ hxExt_eq ht_mem i ω
      rw [heq]
      exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_stronglyMeasurable
        (hflow.adapted t ht)
    · have hlt_real : (T : ℝ) < (t : ℝ) := NNReal.coe_lt_coe.mpr hlt
      have heq : (fun ω ↦ xExt i (t : ℝ) ω) = fun ω ↦
          y ω (T : ℝ) i +
            ((t : ℝ) - (T : ℝ)) * sde.f (T : ℝ) (y ω (T : ℝ)) (sde.u (T : ℝ)) i :=
        funext fun ω ↦ tangentExtendReal_eq_of_gt _ _ hT_nonneg hlt_real
      rw [heq]
      have hyT : StronglyMeasurable[ℱ T] (fun ω ↦ y ω (T : ℝ) i) :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_stronglyMeasurable
          (hflow.adapted T le_rfl)
      have hfT : StronglyMeasurable[ℱ T]
          (fun ω ↦ sde.f (T : ℝ) (y ω (T : ℝ)) (sde.u (T : ℝ)) i) :=
        (hf_cont_space ⟨T.coe_nonneg, le_rfl⟩ i).comp_stronglyMeasurable
          (hflow.adapted T le_rfl)
      exact (hyT.add (stronglyMeasurable_const.mul hfT)).mono (ℱ.mono hlt.le)
  have hxExt'_adp (i : Fin n) : StronglyAdapted ℱ (fun t ω ↦ xExt' i (t : ℝ) ω) := by
    intro t
    dsimp only
    rcases le_or_gt t T with ht | hlt
    · have ht_mem : (t : ℝ) ∈ Set.Icc (0 : ℝ) (T : ℝ) := ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht⟩
      have heq : (fun ω ↦ xExt' i (t : ℝ) ω) =
          fun ω ↦ sde.f (t : ℝ) (y ω (t : ℝ)) (sde.u (t : ℝ)) i :=
        funext fun ω ↦ tangentExtendRealDeriv_eq_self _ ht_mem
      rw [heq]
      exact (hf_cont_space ht_mem i).comp_stronglyMeasurable (hflow.adapted t ht)
    · have hlt_real : (T : ℝ) < (t : ℝ) := NNReal.coe_lt_coe.mpr hlt
      have heq : (fun ω ↦ xExt' i (t : ℝ) ω) =
          fun ω ↦ sde.f (T : ℝ) (y ω (T : ℝ)) (sde.u (T : ℝ)) i :=
        funext fun ω ↦ tangentExtendRealDeriv_eq_of_gt _ hT_nonneg hlt_real
      rw [heq]
      exact ((hf_cont_space ⟨T.coe_nonneg, le_rfl⟩ i).comp_stronglyMeasurable
        (hflow.adapted T le_rfl)).mono (ℱ.mono hlt.le)
  have hx_ito (i : Fin n) :
      IsFilteredMultiItoProcess ℱ B P (fun t ω ↦ xExt i (t : ℝ) ω) (fun ω ↦ X i 0 ω)
        (fun t ω ↦ xExt' i (t : ℝ) ω) (fun _ _ _ ↦ 0) := by
    have hx_cont (ω : Ω) : Continuous (fun t : ℝ≥0 ↦ xExt i (t : ℝ) ω) :=
      (continuous_iff_continuousAt.mpr fun r ↦ (hxExt_deriv i ω r).continuousAt).comp
        NNReal.continuous_coe
    refine ⟨hB, hcB,
      (hxExt_adp i).isStronglyPredictable_of_continuous hx_cont,
      .of_forall hx_cont,
      (hxExt'_adp i).isStronglyPredictable_of_continuous
        (fun ω ↦ (hxExt'_cont i ω).comp NNReal.continuous_coe),
      .of_forall fun ω S ↦ ?_,
      fun _ ↦ (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const, ?_⟩
    · have hint : IntervalIntegrable (xExt' i · ω) MeasureTheory.volume 0 (S : ℝ) :=
        (hxExt'_cont i ω).intervalIntegrable 0 (S : ℝ)
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le S.coe_nonneg] at hint
      have hsub : (fun s : ℝ≥0 ↦ xExt' i (s : ℝ) ω) = (xExt' i · ω) ∘ ((↑) : ℝ≥0 → ℝ) := rfl
      rw [IntegrableOn, hsub]
      have hsub_rng : Set.Ioc (0 : ℝ) S ⊆ Set.range ((↑) : ℝ≥0 → ℝ) :=
        fun r hr ↦ ⟨⟨r, hr.1.le⟩, rfl⟩
      have hmap : Measure.map ((↑) : ℝ≥0 → ℝ) (nnvolume.restrict (Set.Ioc 0 S)) =
          MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) S) := by
        rw [nnvolume_def, ← NNReal.comap_volume_restrict_Ioc,
          NNReal.isClosedEmbedding_coe.measurableEmbedding.map_comap,
          Measure.restrict_restrict NNReal.isClosedEmbedding_coe.isClosed_range.measurableSet,
          Set.inter_eq_right.mpr hsub_rng]
      exact NNReal.isClosedEmbedding_coe.measurableEmbedding.integrable_map_iff.mp (by rwa [hmap])
    · filter_upwards [hflow.init, hB.multiLocalItoIntegral_zero_indist hcB] with ω hinit h0 t
      have h0t : multiLocalItoIntegral hB (fun (_ : Fin m) _ _ ↦ (0 : ℝ)) t ω = 0 := by
        simpa [Pi.zero_apply] using h0 t
      have hint_eq : ∫ s in Set.Ioc 0 t, xExt' i (s : ℝ) ω ∂nnvolume =
          ∫ r in (0 : ℝ)..(t : ℝ), xExt' i r ω := by
        rw [intervalIntegral.integral_of_le t.coe_nonneg]
        have hmap : nnvolume.map ((↑) : ℝ≥0 → ℝ) =
            MeasureTheory.volume.restrict (Set.Ici (0 : ℝ)) := map_coe_nnvolume
        have h1 : ∫ r in Set.Ioc (0 : ℝ) (t : ℝ), xExt' i r ω =
            ∫ r in Set.Ioc (0 : ℝ) (t : ℝ), xExt' i r ω ∂(nnvolume.map ((↑) : ℝ≥0 → ℝ)) := by
          rw [hmap, Measure.restrict_restrict measurableSet_Ioc,
            Set.inter_eq_left.mpr fun (r : ℝ) (hr : r ∈ Set.Ioc (0 : ℝ) (t : ℝ)) ↦ hr.1.le]
        rw [h1, setIntegral_map measurableSet_Ioc (hxExt'_cont i ω).aestronglyMeasurable
          NNReal.continuous_coe.aemeasurable]
        rfl
      have hinit_i : xExt i 0 ω = X i 0 ω := by
        rw [hxExt_eq ⟨le_rfl, hT_nonneg⟩ i ω, hinit, stateAt_apply]
      rw [h0t, add_zero, hint_eq,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hxExt_deriv i ω r)
          ((hxExt'_cont i ω).intervalIntegrable 0 (t : ℝ)), hinit_i]
      ring
  let E (i : Fin n) (t : ℝ≥0) (ω : Ω) : ℝ := X i t ω - xExt i (t : ℝ) ω
  let aE (i : Fin n) (t : ℝ≥0) (ω : Ω) : ℝ :=
    sde.f (t : ℝ) (stateAt X t ω) (sde.u (t : ℝ)) i - xExt' i (t : ℝ) ω
  let bE (i : Fin n) (j : Fin m) (t : ℝ≥0) (ω : Ω) : ℝ :=
    sde.g (t : ℝ) (stateAt X t ω) i j
  have hE_ito (i : Fin n) :
      IsFilteredMultiItoProcess ℱ B P (E i) (fun _ ↦ 0) (aE i) (bE i) := by
    have hsub := (hX i).sub (hx_ito i)
    refine hsub.congr_ae hsub.isStronglyPredictable_X hsub.isStronglyPredictable_drift
      (fun j ↦ ((hX i).locallyBrownianIntegrable_diff j).isStronglyPredictable)
      (.of_forall fun _ _ ↦ rfl) (.of_forall fun _ ↦ by simp)
      (fun _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ rfl)
      (fun _ _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by simp [bE])
  let entryCLM (i k : Fin n) : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun A ↦ A i k
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  let MExt (i k : Fin n) : ℝ → ℝ :=
    tangentExtendReal (fun r ↦ M r i k) (fun r ↦ Mdot r i k) (T : ℝ)
  let MdotExt (i k : Fin n) : ℝ → ℝ :=
    tangentExtendRealDeriv (fun r ↦ Mdot r i k) (T : ℝ)
  have hMExt_deriv (i k : Fin n) (r : ℝ) : HasDerivAt (MExt i k) (MdotExt i k r) r := by
    refine hasDerivAt_tangentExtendReal hT_nonneg (fun s hs ↦ ?_) r
    exact (entryCLM i k).hasFDerivAt.comp_hasDerivAt s (hcon.metric_hasDerivAt s hs)
  have hMdotExt_cont (i k : Fin n) : Continuous (MdotExt i k) := by
    refine continuous_tangentExtendRealDeriv hT_nonneg ?_
    exact (continuous_apply k).comp_continuousOn
      ((continuous_apply i).comp_continuousOn hcon.metric_deriv_cont)
  have hMExt_eq {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) (T : ℝ)) (i k : Fin n) :
      MExt i k r = M r i k :=
    tangentExtendReal_eq_self _ _ hr
  have hMdotExt_eq {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) (T : ℝ)) (i k : Fin n) :
      MdotExt i k r = Mdot r i k :=
    tangentExtendRealDeriv_eq_self _ hr
  let Term (ik : Fin n × Fin n) (t : ℝ≥0) (ω : Ω) : ℝ :=
    MExt ik.1 ik.2 (t : ℝ) * (E ik.1 t ω * E ik.2 t ω)
  let aTerm (ik : Fin n × Fin n) (t : ℝ≥0) (ω : Ω) : ℝ :=
    MdotExt ik.1 ik.2 (t : ℝ) * (E ik.1 t ω * E ik.2 t ω) +
      MExt ik.1 ik.2 (t : ℝ) *
        (E ik.1 t ω * aE ik.2 t ω + E ik.2 t ω * aE ik.1 t ω +
          ∑ j : Fin m, bE ik.1 j t ω * bE ik.2 j t ω)
  let bTerm (ik : Fin n × Fin n) (j : Fin m) (t : ℝ≥0) (ω : Ω) : ℝ :=
    MExt ik.1 ik.2 (t : ℝ) * (E ik.1 t ω * bE ik.2 j t ω + E ik.2 t ω * bE ik.1 j t ω)
  have hTerm_ito (ik : Fin n × Fin n) :
      IsFilteredMultiItoProcess ℱ B P (Term ik) (fun _ ↦ 0) (aTerm ik) (bTerm ik) := by
    have hM_ito := IsFilteredMultiItoProcess.of_hasDerivAt hB hcB (MExt ik.1 ik.2)
      (MdotExt ik.1 ik.2) (hMExt_deriv ik.1 ik.2) (hMdotExt_cont ik.1 ik.2)
    have hmul := hM_ito.mul ((hE_ito ik.1).mul (hE_ito ik.2))
    have hMdot_pred : IsStronglyPredictable ℱ
        (fun (t : ℝ≥0) (_ : Ω) ↦ MdotExt ik.1 ik.2 (t : ℝ)) :=
      hM_ito.isStronglyPredictable_drift
    have hb_sum_pred : IsStronglyPredictable ℱ
        (fun t ω ↦ ∑ j : Fin m, bE ik.1 j t ω * bE ik.2 j t ω) := by
      change StronglyMeasurable[ℱ.predictable] _
      rw [show Function.uncurry (fun t ω ↦ ∑ j : Fin m, bE ik.1 j t ω * bE ik.2 j t ω) =
          ∑ j : Fin m, Function.uncurry (fun t ω ↦ bE ik.1 j t ω * bE ik.2 j t ω) by
        ext ⟨t, ω⟩; simp]
      exact Finset.stronglyMeasurable_sum Finset.univ fun j _ ↦
        ((hE_ito ik.1).locallyBrownianIntegrable_diff j).isStronglyPredictable.mul
          ((hE_ito ik.2).locallyBrownianIntegrable_diff j).isStronglyPredictable
    have haTerm_pred : IsStronglyPredictable ℱ (aTerm ik) :=
      (hMdot_pred.mul ((hE_ito ik.1).isStronglyPredictable_X.mul
          (hE_ito ik.2).isStronglyPredictable_X)).add
        (hM_ito.isStronglyPredictable_X.mul
          ((((hE_ito ik.1).isStronglyPredictable_X.mul
              (hE_ito ik.2).isStronglyPredictable_drift).add
            ((hE_ito ik.2).isStronglyPredictable_X.mul
              (hE_ito ik.1).isStronglyPredictable_drift)).add
            hb_sum_pred))
    have hbTerm_pred (j : Fin m) : IsStronglyPredictable ℱ (bTerm ik j) :=
      hM_ito.isStronglyPredictable_X.mul
        (((hE_ito ik.1).isStronglyPredictable_X.mul
            ((hE_ito ik.2).locallyBrownianIntegrable_diff j).isStronglyPredictable).add
          ((hE_ito ik.2).isStronglyPredictable_X.mul
            ((hE_ito ik.1).locallyBrownianIntegrable_diff j).isStronglyPredictable))
    refine hmul.congr_ae hmul.isStronglyPredictable_X haTerm_pred hbTerm_pred
      (.of_forall fun _ _ ↦ rfl) (.of_forall fun _ ↦ by simp)
      (fun _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by
        simp only [aTerm, zero_mul, Finset.sum_const_zero, add_zero]
        ring)
      (fun _ _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by
        simp only [bTerm, mul_zero, add_zero])
  let Q (t : ℝ≥0) (ω : Ω) : ℝ := ∑ ik : Fin n × Fin n, Term ik t ω
  let aQ (t : ℝ≥0) (ω : Ω) : ℝ := ∑ ik : Fin n × Fin n, aTerm ik t ω
  let bQ (j : Fin m) (t : ℝ≥0) (ω : Ω) : ℝ := ∑ ik : Fin n × Fin n, bTerm ik j t ω
  have hQ_ito : IsFilteredMultiItoProcess ℱ B P Q (fun _ ↦ 0) aQ bQ := by
    simpa only [Q, aQ, bQ, Finset.sum_const_zero] using
      isFilteredMultiItoProcess_finsetSum hB hcB Finset.univ Term (fun _ _ ↦ 0) aTerm bTerm
        fun ik _ ↦ hTerm_ito ik
  let cExt (r : ℝ) : ℝ := c (clampToIcc (T : ℝ) r)
  have hcExt_cont : Continuous cExt :=
    hcon.rate_cont.comp_continuous (continuous_clampToIcc (T : ℝ)) (clampToIcc_mem_Icc hT_nonneg)
  let ψExt (r : ℝ) : ℝ := ∫ τ in (0 : ℝ)..r, cExt τ
  have hψExt_deriv (r : ℝ) : HasDerivAt ψExt (cExt r) r :=
    hasDerivAt_integral_of_continuous hcExt_cont r
  have hψExt_cont : Continuous ψExt :=
    continuous_iff_continuousAt.mpr fun r ↦ (hψExt_deriv r).continuousAt
  have hψExt_eq {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) (T : ℝ)) :
      ψExt r = cumulativeContractionRate c r := by
    rw [cumulativeContractionRate_def]
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [Set.uIcc_of_le hr.1] at hτ
    simp only [cExt, clampToIcc_eq_self ⟨hτ.1, hτ.2.trans hr.2⟩]
  let gScale (r : ℝ) : ℝ := Real.exp (-2 * ψExt r)
  let gScale' (r : ℝ) : ℝ := -2 * cExt r * gScale r
  have hgScale_deriv (r : ℝ) : HasDerivAt gScale (gScale' r) r := by
    have hmul : HasDerivAt (fun s : ℝ ↦ -2 * ψExt s) (-2 * cExt r) r :=
      (hψExt_deriv r).const_mul (-2)
    simpa [gScale, gScale', mul_comm] using hmul.exp
  have hgScale'_cont : Continuous gScale' :=
    (continuous_const.mul hcExt_cont).mul
      (Real.continuous_exp.comp (continuous_const.mul hψExt_cont))
  let Qtilde (t : ℝ≥0) (ω : Ω) : ℝ := gScale (t : ℝ) * Q t ω
  let aQtilde (t : ℝ≥0) (ω : Ω) : ℝ := gScale' (t : ℝ) * Q t ω + gScale (t : ℝ) * aQ t ω
  let bQtilde (j : Fin m) (t : ℝ≥0) (ω : Ω) : ℝ := gScale (t : ℝ) * bQ j t ω
  have hQtilde_ito : IsFilteredMultiItoProcess ℱ B P Qtilde (fun _ ↦ 0) aQtilde bQtilde := by
    have hg_ito := IsFilteredMultiItoProcess.of_hasDerivAt hB hcB gScale gScale'
      hgScale_deriv hgScale'_cont
    have hmul := hg_ito.mul hQ_ito
    have hg'_pred : IsStronglyPredictable ℱ (fun (t : ℝ≥0) (_ : Ω) ↦ gScale' (t : ℝ)) :=
      hg_ito.isStronglyPredictable_drift
    refine hmul.congr_ae hmul.isStronglyPredictable_X
      ((hg'_pred.mul hQ_ito.isStronglyPredictable_X).add
        (hg_ito.isStronglyPredictable_X.mul hQ_ito.isStronglyPredictable_drift))
      (fun j ↦ hg_ito.isStronglyPredictable_X.mul
        (hQ_ito.locallyBrownianIntegrable_diff j).isStronglyPredictable)
      (.of_forall fun _ _ ↦ rfl) (.of_forall fun _ ↦ by simp)
      (fun _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by
        simp only [aQtilde, zero_mul, Finset.sum_const_zero, add_zero]
        ring)
      (fun _ _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by
        simp only [bQtilde, mul_zero, add_zero])
  let F (q : ℝ) : ℝ := sphericalAMGFKernel n (lam ^ 2 * q)
  have hF_diff : ContDiff ℝ 2 F :=
    ((contDiff_sphericalAMGFKernel n).of_le (by simp)).comp
      (contDiff_const.mul contDiff_id)
  obtain ⟨hdF1, hdF2⟩ := deriv_amgfKernel_scale n lam
  let Φtilde (t : ℝ≥0) (ω : Ω) : ℝ := F (Qtilde t ω)
  let aΦtilde (t : ℝ≥0) (ω : Ω) : ℝ :=
    deriv F (Qtilde t ω) * aQtilde t ω +
      (1 / 2 : ℝ) * deriv (deriv F) (Qtilde t ω) * ∑ j : Fin m, (bQtilde j t ω) ^ 2
  let bΦtilde (j : Fin m) (t : ℝ≥0) (ω : Ω) : ℝ := deriv F (Qtilde t ω) * bQtilde j t ω
  have hΦtilde_ito :
      IsFilteredMultiItoProcess ℱ B P Φtilde (fun _ ↦ 1) aΦtilde bΦtilde := by
    have hcomp := hQtilde_ito.comp_contDiff hF_diff
    have hn_pos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    refine hcomp.congr_ae hcomp.isStronglyPredictable_X hcomp.isStronglyPredictable_drift
      (fun j ↦ (hcomp.locallyBrownianIntegrable_diff j).isStronglyPredictable)
      (.of_forall fun _ _ ↦ rfl)
      (.of_forall fun _ ↦ by simp [F, sphericalAMGFKernel_zero hn_pos])
      (fun _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ rfl)
      (fun _ _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ rfl)
  let MExtMat (r : ℝ) : Matrix (Fin n) (Fin n) ℝ := fun i k ↦ MExt i k r
  have hMExtMat_cont : Continuous MExtMat :=
    continuous_pi fun i ↦ continuous_pi fun k ↦
      continuous_iff_continuousAt.mpr fun r ↦ (hMExt_deriv i k r).continuousAt
  let rateΨ (r : ℝ) : ℝ := ‖MExtMat r‖ * σ ^ 2 * Real.exp (-2 * ψExt r)
  have hrateΨ_cont : Continuous rateΨ :=
    ((continuous_norm.comp hMExtMat_cont).mul continuous_const).mul
      (Real.continuous_exp.comp (continuous_const.mul hψExt_cont))
  let ΨExt (r : ℝ) : ℝ := ∫ τ in (0 : ℝ)..r, rateΨ τ
  have hΨExt_deriv (r : ℝ) : HasDerivAt ΨExt (rateΨ r) r :=
    hasDerivAt_integral_of_continuous hrateΨ_cont r
  have hΨExt_cont : Continuous ΨExt :=
    continuous_iff_continuousAt.mpr fun r ↦ (hΨExt_deriv r).continuousAt
  have hΨExt_eq {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) (T : ℝ)) :
      ΨExt r = scaledDiffusionEnergy M σ c r := by
    rw [scaledDiffusionEnergy_def]
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [Set.uIcc_of_le hr.1] at hτ
    have hτ_mem : τ ∈ Set.Icc (0 : ℝ) (T : ℝ) := ⟨hτ.1, hτ.2.trans hr.2⟩
    have hM_eq : MExtMat τ = M τ := by
      ext i k
      exact hMExt_eq hτ_mem i k
    have hpsd : (M τ).PosSemidef := (hcon.metric_posDef τ hτ_mem).posSemidef
    have hσbar : effectiveDiffusionBound M σ τ ^ 2 = ‖M τ‖ * σ ^ 2 := by
      rw [effectiveDiffusionBound_def, mul_pow, Real.sq_sqrt hpsd.lambdaMax_nonneg,
        hpsd.lambdaMax_eq_norm]
    simp only [rateΨ, hM_eq, hσbar, hψExt_eq hτ_mem]
  let mult (r : ℝ) : ℝ := Real.exp (-(1 / 2 : ℝ) * lam ^ 2 * ΨExt r)
  let mult' (r : ℝ) : ℝ := -(1 / 2 : ℝ) * lam ^ 2 * rateΨ r * mult r
  have hmult_deriv (r : ℝ) : HasDerivAt mult (mult' r) r := by
    have h1 : HasDerivAt (fun s : ℝ ↦ -(1 / 2 : ℝ) * lam ^ 2 * ΨExt s)
        (-(1 / 2 : ℝ) * lam ^ 2 * rateΨ r) r :=
      (hΨExt_deriv r).const_mul (-(1 / 2 : ℝ) * lam ^ 2)
    simpa [mult, mult', mul_comm] using h1.exp
  have hmult'_cont : Continuous mult' :=
    (continuous_const.mul hrateΨ_cont).mul
      (Real.continuous_exp.comp (continuous_const.mul hΨExt_cont))
  let Z (t : ℝ≥0) (ω : Ω) : ℝ := mult (t : ℝ) * Φtilde t ω
  let aZ (t : ℝ≥0) (ω : Ω) : ℝ := mult' (t : ℝ) * Φtilde t ω + mult (t : ℝ) * aΦtilde t ω
  let bZ (j : Fin m) (t : ℝ≥0) (ω : Ω) : ℝ := mult (t : ℝ) * bΦtilde j t ω
  have hZ_ito : IsFilteredMultiItoProcess ℱ B P Z (fun _ ↦ 1) aZ bZ := by
    have hm_ito := IsFilteredMultiItoProcess.of_hasDerivAt hB hcB mult mult'
      hmult_deriv hmult'_cont
    have hmul := hm_ito.mul hΦtilde_ito
    have hm'_pred : IsStronglyPredictable ℱ (fun (t : ℝ≥0) (_ : Ω) ↦ mult' (t : ℝ)) :=
      hm_ito.isStronglyPredictable_drift
    refine hmul.congr_ae hmul.isStronglyPredictable_X
      ((hm'_pred.mul hΦtilde_ito.isStronglyPredictable_X).add
        (hm_ito.isStronglyPredictable_X.mul hΦtilde_ito.isStronglyPredictable_drift))
      (fun j ↦ hm_ito.isStronglyPredictable_X.mul
        (hΦtilde_ito.locallyBrownianIntegrable_diff j).isStronglyPredictable)
      (.of_forall fun _ _ ↦ rfl) (.of_forall fun _ ↦ by simp [mult, ΨExt])
      (fun _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by
        simp only [aZ, zero_mul, Finset.sum_const_zero, add_zero]
        ring)
      (fun _ _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by
        simp only [bZ, mul_zero, add_zero])
  have hZ_on_Iic (t : ℝ≥0) (ht : t ≤ T) (ω : Ω) :
      Z t ω = amgfExpMultiplierFlow M σ c X y lam t ω := by
    have ht_mem : (t : ℝ) ∈ Set.Icc (0 : ℝ) (T : ℝ) := ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht⟩
    have hpsd : (M (t : ℝ)).PosSemidef := (hcon.metric_posDef (t : ℝ) ht_mem).posSemidef
    let e : EuclideanSpace ℝ (Fin n) := stateAt X t ω - y ω (t : ℝ)
    have hQ_eq : Q t ω = (M (t : ℝ)).weightedNorm e ^ 2 := by
      rw [hpsd.sq_weightedNorm_eq_inner e, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        Matrix.toEuclideanLin, Matrix.toLpLin_apply]
      simp only [Q, Term, dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      have he_i : E i t ω = e.ofLp i := by simp [E, e, hxExt_eq ht_mem i ω]
      have he_k : E k t ω = e.ofLp k := by simp [E, e, hxExt_eq ht_mem k ω]
      rw [hMExt_eq ht_mem i k, he_i, he_k]
      ring
    have hΦ_eq : Φtilde t ω =
        weightedSphericalAMGF (M (t : ℝ))
          (lam * Real.exp (-cumulativeContractionRate c (t : ℝ))) e := by
      rw [weightedSphericalAMGF_eq_sphericalAMGFKernel_weightedNorm hpsd]
      dsimp only [Φtilde, F, Qtilde, gScale]
      rw [hQ_eq, hψExt_eq ht_mem]
      congr 1
      · simp
      · rw [mul_pow, ← Real.exp_nat_mul]
        push_cast
        rw [show (2 : ℝ) * -cumulativeContractionRate c (t : ℝ) =
          -2 * cumulativeContractionRate c (t : ℝ) by ring]
        ring
    simp only [Z, mult, hΨExt_eq ht_mem, hΦ_eq, amgfExpMultiplierFlow_def, e]
  have haZ_nonpos (t : ℝ≥0) (ht : t ≤ T) (ω : Ω) : aZ t ω ≤ 0 := by
    have ht_mem : (t : ℝ) ∈ Set.Icc (0 : ℝ) (T : ℝ) := ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht⟩
    have hposDef := hcon.metric_posDef (t : ℝ) ht_mem
    have hpsd : (M (t : ℝ)).PosSemidef := hposDef.posSemidef
    have hsymm : (M (t : ℝ)).IsSymm := hposDef.isHermitian.isSymm
    let e : EuclideanSpace ℝ (Fin n) := stateAt X t ω - y ω (t : ℝ)
    let v : EuclideanSpace ℝ (Fin n) := (CFC.sqrt (M (t : ℝ))).toEuclideanLin e
    have hv_sq : ‖v‖ ^ 2 = Q t ω := by
      rw [← hpsd.weightedNorm_eq_norm_sqrt, hpsd.sq_weightedNorm_eq_inner e,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toEuclideanLin,
        Matrix.toLpLin_apply]
      simp only [Q, Term, dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      have he_i : E i t ω = e.ofLp i := by simp [E, e, hxExt_eq ht_mem i ω]
      have he_k : E k t ω = e.ofLp k := by simp [E, e, hxExt_eq ht_mem k ω]
      rw [hMExt_eq ht_mem i k, he_i, he_k]
      ring
    have hxExt'_eq (i : Fin n) :
        xExt' i (t : ℝ) ω = sde.f (t : ℝ) (y ω (t : ℝ)) (sde.u (t : ℝ)) i :=
      tangentExtendRealDeriv_eq_self _ ht_mem
    have haQ_eq : aQ t ω =
        ⟪e, (Mdot (t : ℝ)).toEuclideanLin e⟫_ℝ +
          2 * ⟪e, (M (t : ℝ)).toEuclideanLin
            (sde.f (t : ℝ) (stateAt X t ω) (sde.u (t : ℝ)) -
              sde.f (t : ℝ) (y ω (t : ℝ)) (sde.u (t : ℝ)))⟫_ℝ +
          ∑ j : Fin m, ⟪diffusionCol sde (t : ℝ) (stateAt X t ω) j,
            (M (t : ℝ)).toEuclideanLin (diffusionCol sde (t : ℝ) (stateAt X t ω) j)⟫_ℝ := by
      let Δf := sde.f (t : ℝ) (stateAt X t ω) (sde.u (t : ℝ)) -
        sde.f (t : ℝ) (y ω (t : ℝ)) (sde.u (t : ℝ))
      have hterm1 : (∑ ik : Fin n × Fin n, MdotExt ik.1 ik.2 (t : ℝ) * (E ik.1 t ω * E ik.2 t ω)) =
          ⟪e, (Mdot (t : ℝ)).toEuclideanLin e⟫_ℝ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toEuclideanLin,
          Matrix.toLpLin_apply]
        simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        have he_i : E i t ω = e.ofLp i := by simp [E, e, hxExt_eq ht_mem i ω]
        have he_k : E k t ω = e.ofLp k := by simp [E, e, hxExt_eq ht_mem k ω]
        rw [hMdotExt_eq ht_mem i k, he_i, he_k]
        ring
      have hterm2 : (∑ ik : Fin n × Fin n, MExt ik.1 ik.2 (t : ℝ) *
            (E ik.1 t ω * aE ik.2 t ω + E ik.2 t ω * aE ik.1 t ω)) =
          2 * ⟪e, (M (t : ℝ)).toEuclideanLin Δf⟫_ℝ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toEuclideanLin,
          Matrix.toLpLin_apply]
        simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Finset.mul_sum]
        have hsplit : (∑ i : Fin n, ∑ k : Fin n, MExt i k (t : ℝ) *
              (E i t ω * aE k t ω + E k t ω * aE i t ω)) =
            (∑ i : Fin n, ∑ k : Fin n, MExt i k (t : ℝ) * (E i t ω * aE k t ω)) +
              (∑ i : Fin n, ∑ k : Fin n, MExt i k (t : ℝ) * (E k t ω * aE i t ω)) := by
          simp_rw [mul_add, Finset.sum_add_distrib]
        rw [hsplit]
        have hp1 : (∑ i : Fin n, ∑ k : Fin n, MExt i k (t : ℝ) * (E i t ω * aE k t ω)) =
            ∑ i : Fin n, ∑ k : Fin n, e.ofLp i * (M (t : ℝ) i k * Δf.ofLp k) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          have he_i : E i t ω = e.ofLp i := by simp [E, e, hxExt_eq ht_mem i ω]
          have ha_k : aE k t ω = Δf.ofLp k := by simp [aE, Δf, hxExt'_eq k]
          rw [hMExt_eq ht_mem i k, he_i, ha_k]
          ring
        have hp2 : (∑ i : Fin n, ∑ k : Fin n, MExt i k (t : ℝ) * (E k t ω * aE i t ω)) =
            ∑ i : Fin n, ∑ k : Fin n, e.ofLp i * (M (t : ℝ) i k * Δf.ofLp k) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          have he_i : E i t ω = e.ofLp i := by simp [E, e, hxExt_eq ht_mem i ω]
          have ha_k : aE k t ω = Δf.ofLp k := by simp [aE, Δf, hxExt'_eq k]
          rw [hMExt_eq ht_mem k i, ← Matrix.transpose_apply (M (t : ℝ)) i k,
            congrFun (congrFun hsymm.eq i) k, he_i, ha_k]
          ring
        rw [hp1, hp2]
        simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        ring
      have hterm3 : (∑ ik : Fin n × Fin n, MExt ik.1 ik.2 (t : ℝ) *
            ∑ j : Fin m, bE ik.1 j t ω * bE ik.2 j t ω) =
          ∑ j : Fin m, ⟪diffusionCol sde (t : ℝ) (stateAt X t ω) j,
            (M (t : ℝ)).toEuclideanLin (diffusionCol sde (t : ℝ) (stateAt X t ω) j)⟫_ℝ := by
        simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toEuclideanLin,
          Matrix.toLpLin_apply, dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Finset.mul_sum,
          Finset.sum_mul]
        have h1 : (∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin m,
              MExt i k (t : ℝ) * (bE i j t ω * bE k j t ω)) =
            ∑ i : Fin n, ∑ j : Fin m, ∑ k : Fin n,
              MExt i k (t : ℝ) * (bE i j t ω * bE k j t ω) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
        rw [h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦
          Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hMExt_eq ht_mem i k]
        simp only [diffusionCol_apply, bE]
        ring
      simp only [aQ, aTerm, Finset.sum_add_distrib]
      have hrest : (∑ ik : Fin n × Fin n, MExt ik.1 ik.2 (t : ℝ) *
            (E ik.1 t ω * aE ik.2 t ω + E ik.2 t ω * aE ik.1 t ω +
              ∑ j : Fin m, bE ik.1 j t ω * bE ik.2 j t ω)) =
          (∑ ik : Fin n × Fin n, MExt ik.1 ik.2 (t : ℝ) *
            (E ik.1 t ω * aE ik.2 t ω + E ik.2 t ω * aE ik.1 t ω)) +
          (∑ ik : Fin n × Fin n, MExt ik.1 ik.2 (t : ℝ) *
            ∑ j : Fin m, bE ik.1 j t ω * bE ik.2 j t ω) := by
        simp_rw [mul_add, Finset.sum_add_distrib]
      rw [hrest, ← add_assoc, hterm1, hterm2, hterm3]
    have hbQ_sq : (∑ j : Fin m, (bQ j t ω) ^ 2) =
        4 * ∑ j : Fin m, ⟪v, (CFC.sqrt (M (t : ℝ))).toEuclideanLin
          (diffusionCol sde (t : ℝ) (stateAt X t ω) j)⟫_ℝ ^ 2 := by
      have hsqrt_symm : (CFC.sqrt (M (t : ℝ))).IsSymm :=
        Matrix.isHermitian_iff_isSymm.mp (by simpa using (CFC.sqrt_nonneg (M (t : ℝ))).isHermitian)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hb_j : bQ j t ω = 2 * ⟪v, (CFC.sqrt (M (t : ℝ))).toEuclideanLin
          (diffusionCol sde (t : ℝ) (stateAt X t ω) j)⟫_ℝ := by
        have h1 : bQ j t ω = 2 * ⟪e, (M (t : ℝ)).toEuclideanLin
            (diffusionCol sde (t : ℝ) (stateAt X t ω) j)⟫_ℝ := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toEuclideanLin,
            Matrix.toLpLin_apply]
          simp only [bQ, bTerm, dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Finset.mul_sum]
          have hsplit : (∑ i : Fin n, ∑ k : Fin n, MExt i k (t : ℝ) *
                (E i t ω * bE k j t ω + E k t ω * bE i j t ω)) =
              (∑ i : Fin n, ∑ k : Fin n, MExt i k (t : ℝ) * (E i t ω * bE k j t ω)) +
                (∑ i : Fin n, ∑ k : Fin n, MExt i k (t : ℝ) * (E k t ω * bE i j t ω)) := by
            simp_rw [mul_add, Finset.sum_add_distrib]
          rw [hsplit]
          have hp1 : (∑ i : Fin n, ∑ k : Fin n, MExt i k (t : ℝ) * (E i t ω * bE k j t ω)) =
              ∑ i : Fin n, ∑ k : Fin n,
                e.ofLp i *
                  (M (t : ℝ) i k * (diffusionCol sde (t : ℝ) (stateAt X t ω) j).ofLp k) := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
            have he_i : E i t ω = e.ofLp i := by simp [E, e, hxExt_eq ht_mem i ω]
            rw [hMExt_eq ht_mem i k, he_i]
            simp only [diffusionCol_apply, bE]
            ring
          have hp2 : (∑ i : Fin n, ∑ k : Fin n, MExt i k (t : ℝ) * (E k t ω * bE i j t ω)) =
              ∑ i : Fin n, ∑ k : Fin n,
                e.ofLp i *
                  (M (t : ℝ) i k * (diffusionCol sde (t : ℝ) (stateAt X t ω) j).ofLp k) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
            have he_i : E i t ω = e.ofLp i := by simp [E, e, hxExt_eq ht_mem i ω]
            rw [hMExt_eq ht_mem k i, ← Matrix.transpose_apply (M (t : ℝ)) i k,
              congrFun (congrFun hsymm.eq i) k, he_i]
            simp only [diffusionCol_apply, bE]
            ring
          rw [hp1, hp2]
          simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          ring
        rw [h1]
        congr 1
        let d := diffusionCol sde (t : ℝ) (stateAt X t ω) j
        have hM_sqrt : (M (t : ℝ)).toEuclideanLin d =
            (CFC.sqrt (M (t : ℝ))).toEuclideanLin ((CFC.sqrt (M (t : ℝ))).toEuclideanLin d) := by
          conv_lhs => rw [← CFC.sqrt_mul_sqrt_self (M (t : ℝ)) hpsd.nonneg]
          exact congrFun (congrArg DFunLike.coe
            (Matrix.toLpLin_mul (p := 2) (q := 2) (r := 2)
              (CFC.sqrt (M (t : ℝ))) (CFC.sqrt (M (t : ℝ))))) d
        change ⟪e, (M (t : ℝ)).toEuclideanLin d⟫_ℝ = ⟪v, (CFC.sqrt (M (t : ℝ))).toEuclideanLin d⟫_ℝ
        rw [hM_sqrt]
        dsimp only [v]
        set w := (CFC.sqrt (M (t : ℝ))).toEuclideanLin d
        simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toEuclideanLin,
          Matrix.toLpLin_apply, dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← Matrix.transpose_apply (CFC.sqrt (M (t : ℝ))) i k,
          congrFun (congrFun hsqrt_symm.eq i) k]
        ring
      rw [hb_j]
      ring
    have hc_eq : cExt (t : ℝ) = c (t : ℝ) := by simp [cExt, clampToIcc_eq_self ht_mem]
    have hcon_bound :=
      contraction_segment_quadratic_bound hcon ht_mem (y ω (t : ℝ)) (stateAt X t ω)
    have hQ_inner : ⟪stateAt X t ω - y ω (t : ℝ),
        (M (t : ℝ)).toEuclideanLin (stateAt X t ω - y ω (t : ℝ))⟫_ℝ = Q t ω := by
      rw [← hpsd.sq_weightedNorm_eq_inner, ← hv_sq, hpsd.weightedNorm_eq_norm_sqrt]
    have haQtilde_le : aQtilde t ω ≤
        gScale (t : ℝ) * ∑ j : Fin m, ⟪diffusionCol sde (t : ℝ) (stateAt X t ω) j,
          (M (t : ℝ)).toEuclideanLin (diffusionCol sde (t : ℝ) (stateAt X t ω) j)⟫_ℝ := by
      dsimp only [aQtilde, gScale']
      rw [hc_eq, haQ_eq]
      have hg_nn : 0 ≤ gScale (t : ℝ) := (Real.exp_pos _).le
      have h1 : -2 * c (t : ℝ) * gScale (t : ℝ) * Q t ω +
          gScale (t : ℝ) *
            (⟪e, (Mdot (t : ℝ)).toEuclideanLin e⟫_ℝ +
              2 * ⟪e, (M (t : ℝ)).toEuclideanLin
                (sde.f (t : ℝ) (stateAt X t ω) (sde.u (t : ℝ)) -
                  sde.f (t : ℝ) (y ω (t : ℝ)) (sde.u (t : ℝ)))⟫_ℝ) ≤ 0 := by
        have h2 : ⟪e, (Mdot (t : ℝ)).toEuclideanLin e⟫_ℝ +
            2 * ⟪e, (M (t : ℝ)).toEuclideanLin
              (sde.f (t : ℝ) (stateAt X t ω) (sde.u (t : ℝ)) -
                sde.f (t : ℝ) (y ω (t : ℝ)) (sde.u (t : ℝ)))⟫_ℝ ≤ 2 * c (t : ℝ) * Q t ω := by
          dsimp only [e]
          simpa only [hQ_inner] using hcon_bound
        calc -2 * c (t : ℝ) * gScale (t : ℝ) * Q t ω +
              gScale (t : ℝ) *
                (⟪e, (Mdot (t : ℝ)).toEuclideanLin e⟫_ℝ +
                  2 * ⟪e, (M (t : ℝ)).toEuclideanLin
                    (sde.f (t : ℝ) (stateAt X t ω) (sde.u (t : ℝ)) -
                      sde.f (t : ℝ) (y ω (t : ℝ)) (sde.u (t : ℝ)))⟫_ℝ)
            ≤ -2 * c (t : ℝ) * gScale (t : ℝ) * Q t ω +
                gScale (t : ℝ) * (2 * c (t : ℝ) * Q t ω) := by gcongr
          _ = 0 := by ring
      linarith
    let lamScaled : ℝ := lam * Real.exp (-ψExt (t : ℝ))
    have hlam_sq : lam ^ 2 * Qtilde t ω = lamScaled ^ 2 * ‖v‖ ^ 2 := by
      dsimp only [Qtilde, gScale, lamScaled]
      rw [hv_sq, mul_pow, ← Real.exp_nat_mul]
      push_cast
      rw [show (2 : ℝ) * -ψExt (t : ℝ) = -2 * ψExt (t : ℝ) by ring]
      ring
    have hn_pos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    have hdF1_nn : 0 ≤ deriv F (Qtilde t ω) := by
      rw [hdF1]
      dsimp only
      rw [hlam_sq]
      exact mul_nonneg (sq_nonneg _)
        (deriv_sphericalAMGFKernel_pos hn_pos (mul_nonneg (sq_nonneg _) (sq_nonneg _))).le
    have hdiff_bound := diffusion_sum_amgfKernel_le hg ht_mem hpsd (stateAt X t ω) lamScaled v
    have haΦ_le : aΦtilde t ω ≤
        (1 / 2 : ℝ) * lam ^ 2 *
          (effectiveDiffusionBound M σ (t : ℝ) ^ 2 * gScale (t : ℝ)) * Φtilde t ω := by
      have h1 : deriv F (Qtilde t ω) * aQtilde t ω +
          (1 / 2 : ℝ) * deriv (deriv F) (Qtilde t ω) * ∑ j : Fin m, (bQtilde j t ω) ^ 2 ≤
          lamScaled ^ 2 * deriv (sphericalAMGFKernel n) (lamScaled ^ 2 * ‖v‖ ^ 2) *
              (∑ j : Fin m, ⟪diffusionCol sde (t : ℝ) (stateAt X t ω) j,
                (M (t : ℝ)).toEuclideanLin (diffusionCol sde (t : ℝ) (stateAt X t ω) j)⟫_ℝ) +
            2 * lamScaled ^ 4 * deriv (deriv (sphericalAMGFKernel n)) (lamScaled ^ 2 * ‖v‖ ^ 2) *
              (∑ j : Fin m, ⟪v, (CFC.sqrt (M (t : ℝ))).toEuclideanLin
                (diffusionCol sde (t : ℝ) (stateAt X t ω) j)⟫_ℝ ^ 2) := by
        have hbQtilde_sum : (∑ j : Fin m, (bQtilde j t ω) ^ 2) =
            gScale (t : ℝ) ^ 2 * (4 * ∑ j : Fin m, ⟪v, (CFC.sqrt (M (t : ℝ))).toEuclideanLin
              (diffusionCol sde (t : ℝ) (stateAt X t ω) j)⟫_ℝ ^ 2) := by
          simp only [bQtilde, mul_pow, ← Finset.mul_sum, hbQ_sq]
        have hd1_eq : deriv F (Qtilde t ω) * gScale (t : ℝ) =
            lamScaled ^ 2 * deriv (sphericalAMGFKernel n) (lamScaled ^ 2 * ‖v‖ ^ 2) := by
          rw [hdF1]
          dsimp only
          rw [hlam_sq]
          dsimp only [gScale, lamScaled]
          rw [mul_pow, ← Real.exp_nat_mul]
          simp only [Nat.cast_ofNat]
          ring_nf
        have hd2_eq : (1 / 2 : ℝ) * deriv (deriv F) (Qtilde t ω) * (gScale (t : ℝ) ^ 2 * 4) =
            2 * lamScaled ^ 4 *
              deriv (deriv (sphericalAMGFKernel n)) (lamScaled ^ 2 * ‖v‖ ^ 2) := by
          rw [hdF2]
          dsimp only
          rw [hlam_sq]
          dsimp only [gScale, lamScaled]
          rw [show (lam * Real.exp (-ψExt (t : ℝ))) ^ 4 =
              lam ^ 4 * (Real.exp (-ψExt (t : ℝ))) ^ 4 by ring,
            ← Real.exp_nat_mul, ← Real.exp_nat_mul]
          simp only [Nat.cast_ofNat]
          ring_nf
        calc deriv F (Qtilde t ω) * aQtilde t ω +
              (1 / 2 : ℝ) * deriv (deriv F) (Qtilde t ω) * ∑ j : Fin m, (bQtilde j t ω) ^ 2
            ≤ deriv F (Qtilde t ω) *
                (gScale (t : ℝ) * ∑ j : Fin m, ⟪diffusionCol sde (t : ℝ) (stateAt X t ω) j,
                  (M (t : ℝ)).toEuclideanLin (diffusionCol sde (t : ℝ) (stateAt X t ω) j)⟫_ℝ) +
              (1 / 2 : ℝ) * deriv (deriv F) (Qtilde t ω) *
                (gScale (t : ℝ) ^ 2 * (4 * ∑ j : Fin m, ⟪v, (CFC.sqrt (M (t : ℝ))).toEuclideanLin
                  (diffusionCol sde (t : ℝ) (stateAt X t ω) j)⟫_ℝ ^ 2)) := by
              rw [hbQtilde_sum]
              gcongr
          _ = (deriv F (Qtilde t ω) * gScale (t : ℝ)) *
                (∑ j : Fin m, ⟪diffusionCol sde (t : ℝ) (stateAt X t ω) j,
                  (M (t : ℝ)).toEuclideanLin (diffusionCol sde (t : ℝ) (stateAt X t ω) j)⟫_ℝ) +
              ((1 / 2 : ℝ) * deriv (deriv F) (Qtilde t ω) * (gScale (t : ℝ) ^ 2 * 4)) *
                (∑ j : Fin m, ⟪v, (CFC.sqrt (M (t : ℝ))).toEuclideanLin
                  (diffusionCol sde (t : ℝ) (stateAt X t ω) j)⟫_ℝ ^ 2) := by ring
          _ = _ := by rw [hd1_eq, hd2_eq]
      calc aΦtilde t ω
          ≤ (1 / 2 : ℝ) * lamScaled ^ 2 * effectiveDiffusionBound M σ (t : ℝ) ^ 2 *
              sphericalAMGFKernel n (lamScaled ^ 2 * ‖v‖ ^ 2) :=
            h1.trans hdiff_bound
        _ = (1 / 2 : ℝ) * lam ^ 2 *
              (effectiveDiffusionBound M σ (t : ℝ) ^ 2 * gScale (t : ℝ)) * Φtilde t ω := by
            dsimp only [Φtilde, F]
            rw [hlam_sq]
            dsimp only [gScale, lamScaled]
            rw [mul_pow, ← Real.exp_nat_mul]
            simp only [Nat.cast_ofNat]
            ring_nf
    have hM_eq : MExtMat (t : ℝ) = M (t : ℝ) := by
      ext i k
      exact hMExt_eq ht_mem i k
    have hrateΨ_eq : rateΨ (t : ℝ) = effectiveDiffusionBound M σ (t : ℝ) ^ 2 * gScale (t : ℝ) := by
      dsimp only [rateΨ]
      rw [hM_eq, effectiveDiffusionBound_def, mul_pow,
        Real.sq_sqrt hpsd.lambdaMax_nonneg, hpsd.lambdaMax_eq_norm]
    have hΦ_nn : 0 ≤ Φtilde t ω := by
      dsimp only [Φtilde, F]
      rw [hlam_sq]
      exact (sphericalAMGFKernel_pos hn_pos (mul_nonneg (sq_nonneg _) (sq_nonneg _))).le
    have hmult_nn : 0 ≤ mult (t : ℝ) := (Real.exp_pos _).le
    dsimp only [aZ, mult']
    rw [hrateΨ_eq]
    calc -(1 / 2 : ℝ) * lam ^ 2 * (effectiveDiffusionBound M σ (t : ℝ) ^ 2 * gScale (t : ℝ)) *
            mult (t : ℝ) * Φtilde t ω + mult (t : ℝ) * aΦtilde t ω
        ≤ -(1 / 2 : ℝ) * lam ^ 2 * (effectiveDiffusionBound M σ (t : ℝ) ^ 2 * gScale (t : ℝ)) *
              mult (t : ℝ) * Φtilde t ω +
            mult (t : ℝ) *
              ((1 / 2 : ℝ) * lam ^ 2 * (effectiveDiffusionBound M σ (t : ℝ) ^ 2 * gScale (t : ℝ)) *
                Φtilde t ω) := by gcongr
      _ = 0 := by ring
  have hstop := hZ_ito.stoppedProcess_const T
  have hZT_eq : (fun (t : ℝ≥0) ω ↦ Z (min t T) ω) =
      fun t ω ↦ amgfExpMultiplierFlow M σ c X y lam (min t T) ω := by
    ext t ω
    exact hZ_on_Iic (min t T) (min_le_right t T) ω
  have hZT_ito : IsFilteredMultiItoProcess ℱ B P
      (fun t ω ↦ amgfExpMultiplierFlow M σ c X y lam (min t T) ω)
      (fun _ ↦ 1)
      (fun t ω ↦ if t ≤ T then aZ t ω else 0)
      (fun j t ω ↦ if t ≤ T then bZ j t ω else 0) := by
    rwa [← hZT_eq]
  have hZT_nonneg : ∀ t : ℝ≥0, ∀ ω : Ω,
      0 ≤ amgfExpMultiplierFlow M σ c X y lam (min t T) ω := by
    intro t ω
    rw [amgfExpMultiplierFlow_def]
    exact mul_nonneg (Real.exp_pos _).le (weightedSphericalAMGF_nonneg _ _ _)
  have haZT_nonpos : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (if t ≤ T then aZ t ω else 0) ≤ 0 := by
    refine .of_forall fun ω t ↦ ?_
    split_ifs with ht
    · exact haZ_nonpos t ht ω
    · exact le_rfl
  have hsup := hZT_ito.supermartingale_of_drift_nonpos (.of_forall fun ω t ↦ hZT_nonneg t ω)
    haZT_nonpos ((integrable_const (1 : ℝ)).congr hZT_ito.zero_ae_eq.symm)
  refine ⟨hsup, hZT_nonneg, hZT_ito.ae_continuous_X, hZT_ito.zero_ae_eq,
    fun t ↦ hsup.integrable t, fun t ↦ ?_⟩
  have hle := hZT_ito.integral_le_initial_of_drift_nonpos (.of_forall fun ω t ↦ hZT_nonneg t ω)
    haZT_nonpos (integrable_const (1 : ℝ)) t
  simpa using hle

/-- Stopping `amgfExpMultiplier M σ c X x lam` at `T` along associated trajectories `(X, x)`
yields a continuous, nonnegative `(ℱ, P)`-supermartingale starting at `1` almost surely with
expectation bounded by `1` at all times. -/
theorem amgfExpMultiplier_stopped_supermartingale {n p m : ℕ} [NeZero n] {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {sde : ControlledItoSDE n p m}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {T : ℝ≥0} {X₀ : EuclideanSpace ℝ (Fin n)} {X : Fin n → ℝ≥0 → Ω → ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hassoc : AssociatedTrajectories sde ℱ B P T X₀ X x)
    {σ : ℝ} (hg : HasUniformDiffusionBound sde T σ)
    {c : ℝ → ℝ} {M Mdot : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {Jf : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → Matrix (Fin n) (Fin n) ℝ}
    (hcon : IsTimeVaryingContracting sde T c M Mdot Jf) (lam : ℝ) :
    let ZT : ℝ≥0 → Ω → ℝ := fun t ω ↦ amgfExpMultiplier M σ c X x lam (min t T) ω
    Supermartingale ZT ℱ P ∧
      (∀ t : ℝ≥0, ∀ ω : Ω, 0 ≤ ZT t ω) ∧
      (∀ᵐ ω ∂P, Continuous (fun t : ℝ≥0 ↦ ZT t ω)) ∧
      (∀ᵐ ω ∂P, ZT 0 ω = 1) ∧
      (∀ t : ℝ≥0, Integrable (ZT t) P) ∧
      (∀ t : ℝ≥0, ∫ ω, ZT t ω ∂P ≤ 1) := by
  have hX0_ae (i : Fin n) : X i 0 =ᵐ[P] fun _ ↦ X₀ i := (hassoc.ito_coord i).zero_ae_eq
  have hX : ∀ i : Fin n,
      IsFilteredMultiItoProcess ℱ B P (X i) (fun ω ↦ X i 0 ω)
        (fun t ω ↦ sde.f (t : ℝ) (stateAt X t ω) (sde.u (t : ℝ)) i)
        (fun j t ω ↦ sde.g (t : ℝ) (stateAt X t ω) i j) := fun i ↦
    (hassoc.ito_coord i).congr_ae (hassoc.ito_coord i).isStronglyPredictable_X
      (hassoc.ito_coord i).isStronglyPredictable_drift
      (fun j ↦ ((hassoc.ito_coord i).locallyBrownianIntegrable_diff j).isStronglyPredictable)
      (.of_forall fun _ _ ↦ rfl) (hX0_ae i).symm
      (fun _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ rfl)
      (fun _ _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ rfl)
  have hflow : AdaptedDeterministicFlow sde ℱ P T X (fun _ t ↦ x t) := by
    refine ⟨?_, fun _ t ht ↦ hassoc.det_deriv t ht, fun _ ↦ hassoc.det_deriv_cont,
      fun _ _ ↦ stronglyMeasurable_const⟩
    filter_upwards [ae_all_iff.mpr hX0_ae] with ω hω
    ext i
    simp [stateAt_apply, hω i, hassoc.det_init]
  have heq : amgfExpMultiplierFlow M σ c X (fun _ t ↦ x t) lam =
      amgfExpMultiplier M σ c X x lam := by
    ext t ω
    rw [amgfExpMultiplierFlow_def, amgfExpMultiplier_def]
  simpa only [heq] using amgfExpMultiplierFlow_stopped_supermartingale hX hflow hg hcon lam

end Papers.arxiv_2604_01403
