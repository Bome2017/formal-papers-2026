/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qin Li, Sixu Li, Eitan Tadmor, Emmanuel
   Trélat, "Optimal drift optimizer for non-convex optimization", arXiv:2605.24485,
   https://arxiv.org/abs/2605.24485v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_24485.BarycenterOSL
public import Papers.arxiv_2605_24485.LaplaceAsymptotics
public import Mathlib.Analysis.Matrix.Normed

import Mathlib.Analysis.Convex.Hull

/-!
# Conditional Terminal Covariance Asymptotics and Gradient-Free Discretization

Formalization of `Corollary \ref{laplace_covariance}`, Equation `\eqref{Ceta_laplace}`, and
Section 4 (`\section{Gradient-free discretization}`, `\eqref{mc_barycenter}`,
`\eqref{approx_drift}`, `\eqref{em_scheme}`) of Qin Li, Sixu Li, Eitan Tadmor, and Emmanuel
Trélat, *Optimal drift optimizer for non-convex optimization* (`arXiv:2605.24485`).

## Main declarations

Inside `namespace Papers.arxiv_2605_24485`:

* `laplace_covariance_entry`, `laplace_covariance`: uniform `O(λ²)` asymptotic expansion of the
  conditional terminal covariance `Cov_{η_{λ,t,x}}(Y) = (2λβ / T) H_*⁻¹ + O(λ²)` on compact
  subsets `K ⊆ (-∞, T) × ℝ^d` (`Corollary \ref{laplace_covariance}`, `\eqref{eq:covariance}`).
* `laplace_traceCovSegment`, `laplace_integral_laplacian_phiLambda`: low-temperature asymptotic
  expansion `C_{η_λ}(t, x_1, x_2) = (2λβ / T) tr(H_*⁻¹) + O(λ²)` and its integrated Laplacian
  form `\eqref{Ceta_laplace}`.
* `mcBarycenter`, `approxDrift`, `eulerMaruyamaStep`, `eulerMaruyamaTrajectory`: gradient-free
  importance-sampling Monte Carlo barycenter `\eqref{mc_barycenter}`, approximate drift
  `\eqref{approx_drift}`, and Euler–Maruyama discretization `\eqref{em_scheme}`, together with
  convex-hull containment, single-particle reduction, energy-shift invariance, low-temperature
  sample-minimizer concentration, and zero-noise / zero-mean increment properties.

## Source correspondence

Read against `LLTT_optimal_optimizer.tex` (`arXiv:2605.24485`):
* Corollary `\ref{laplace_covariance}` and `\eqref{eq:covariance}` (`lines 1145–1165`):
  `laplace_covariance_entry`, `laplace_covariance`.
* Low-temperature OSL coefficient `\eqref{Ceta_laplace}` (`lines 1173–1185`):
  `laplace_traceCovSegment`, `laplace_integral_laplacian_phiLambda`.
* Section `\ref{numerics_sec}`, `\eqref{mc_barycenter}`, `\eqref{approx_drift}`,
  `\eqref{em_scheme}` (`lines 1189–1215`): `mcBarycenter`, `mcBarycenter_one`,
  `mcBarycenter_mem_convexHull`, `mcBarycenter_add_const`, `tendsto_mcBarycenter_small_lambda`,
  `approxDrift`, `approxDrift_eq_barycentric`, `eulerMaruyamaStep`,
  `eulerMaruyamaStep_zero_noise`, `integral_eulerMaruyamaStep`, `eulerMaruyamaTrajectory`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_24485

open Filter InnerProductSpace Laplacian MeasureTheory Metric Real Set Topology
open scoped Convolution ENNReal InnerProductSpace Matrix Matrix.Norms.Elementwise NNReal
open scoped ProbabilityTheory RealInnerProductSpace

/-! ### 1. Centered vs. Uncentered Second-Moment Decomposition (Private Helpers) -/

section CovarianceHelpers

variable {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}

/-- Centered covariance decomposes as uncentered second moment around `xStar` minus
`(a_i - xStar_i) (a_j - xStar_j)`. -/
private lemma condTermCov_apply_eq_uncentered_sub (hf : BasicAssumptions f)
    {T β lam t : ℝ} (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam) (ht : t < T)
    (x xStar : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    (condTermCov f T β lam t x) i j =
      (∫ y, (y i - xStar i) * (y j - xStar j) * condTermDensity f T β lam t x y) -
        ((barycenter f T β lam t x) i - xStar i) * ((barycenter f T β lam t x) j - xStar j) := by
  set a := barycenter f T β lam t x
  set η := condTermDensity f T β lam t x
  have hint0 : Integrable η := integrable_condTermDensity hf hT hβ hlam ht x
  have hfun : η = fun y ↦
      diffHeatKernel β (T - t) (x - y) *
        (Real.exp (-invTemp T β lam * f y) / partitionFunc f T β lam) /
        hLambda f T β lam t x :=
    funext fun y ↦ by dsimp only [η]; rw [condTermDensity_def, gibbsDensity_def]
  have hcont_η : Continuous η := by
    rw [hfun]
    exact (((contDiff_diffHeatKernel (d := d) (k := 0) β (T - t)).continuous.comp
      (continuous_const.sub continuous_id)).mul
      ((Real.continuous_exp.comp (continuous_const.mul hf.contDiff.continuous)).div_const _
        )).div_const _
  have hint1 : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ η y • y) := by
    refine (integrable_norm_pow_mul_condTermDensity hf hT hβ hlam ht x 1).mono'
      (hcont_η.smul continuous_id).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (condTermDensity_pos hf hT hβ hlam ht x y),
      pow_one, mul_comm]
  have hproj_int : ∀ k : Fin d, Integrable fun y : EuclideanSpace ℝ (Fin d) ↦ η y * y k :=
    fun k ↦ by
      simpa [EuclideanSpace.coe_proj] using
        (EuclideanSpace.proj (𝕜 := ℝ) k).integrable_comp hint1
  have hint_coord : ∀ k : Fin d, Integrable fun y : EuclideanSpace ℝ (Fin d) ↦
      (y k - xStar k) * η y := fun k ↦ by
    refine ((hproj_int k).sub (hint0.const_mul (xStar k))).congr (ae_of_all _ fun y ↦ ?_)
    simp only [Pi.sub_apply]; ring
  have hmean_coord : ∀ k : Fin d,
      (∫ y, (y k - xStar k) * η y) = a k - xStar k := fun k ↦ by
    have hproj : (∫ y, η y • y) k = ∫ y, η y * y k := by
      simpa [EuclideanSpace.coe_proj] using
        ((EuclideanSpace.proj (𝕜 := ℝ) k).integral_comp_comm hint1).symm
    have hrew : (fun y : EuclideanSpace ℝ (Fin d) ↦ (y k - xStar k) * η y) =
        fun y ↦ η y * y k - xStar k * η y := funext fun y ↦ by ring
    rw [hrew, integral_sub (hproj_int k) (hint0.const_mul (xStar k)),
      ← hproj, integral_const_mul, integral_condTermDensity hf hT hβ hlam ht x, mul_one]
    dsimp only [a]
    rw [barycenter_eq_integral hf hT hβ hlam ht x]
  have hint_prod_x : Integrable fun y : EuclideanSpace ℝ (Fin d) ↦
      (y i - xStar i) * (y j - xStar j) * η y := by
    have hcont : Continuous fun y : EuclideanSpace ℝ (Fin d) ↦
        (y i - xStar i) * (y j - xStar j) * η y :=
      (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.sub continuous_const).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.sub continuous_const)).mul hcont_η
    refine ((integrable_norm_pow_mul_condTermDensity hf hT hβ hlam ht x 2).add
      (((integrable_norm_pow_mul_condTermDensity hf hT hβ hlam ht x 1).const_mul (2 * ‖xStar‖)).add
        ((integrable_norm_pow_mul_condTermDensity hf hT hβ hlam ht x 0).const_mul (‖xStar‖ ^ 2)))
      ).mono' hcont.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    have hη_nn : 0 ≤ η y := (condTermDensity_pos hf hT hβ hlam ht x y).le
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hη_nn]
    have hi : |y i - xStar i| ≤ ‖y‖ + ‖xStar‖ :=
      (PiLp.norm_apply_le (y - xStar) i).trans (norm_sub_le y xStar)
    have hj : |y j - xStar j| ≤ ‖y‖ + ‖xStar‖ :=
      (PiLp.norm_apply_le (y - xStar) j).trans (norm_sub_le y xStar)
    have hsq : (‖y‖ + ‖xStar‖) * (‖y‖ + ‖xStar‖) * η y =
        ‖y‖ ^ 2 * η y + (2 * ‖xStar‖ * (‖y‖ ^ 1 * η y) + ‖xStar‖ ^ 2 * (‖y‖ ^ 0 * η y)) := by
      ring
    exact (mul_le_mul_of_nonneg_right (mul_le_mul hi hj (abs_nonneg _) (by positivity)) hη_nn).trans
      hsq.le
  rw [condTermCov_apply_eq_integral hf hT hβ hlam ht x i j]
  have h1 : Integrable fun y : EuclideanSpace ℝ (Fin d) ↦
      (y i - xStar i) * (y j - xStar j) * η y - (a j - xStar j) * ((y i - xStar i) * η y) :=
    hint_prod_x.sub ((hint_coord i).const_mul (a j - xStar j))
  have h2 : Integrable fun y : EuclideanSpace ℝ (Fin d) ↦
      (a i - xStar i) * ((y j - xStar j) * η y) - (a i - xStar i) * (a j - xStar j) * η y :=
    ((hint_coord j).const_mul (a i - xStar i)).sub (hint0.const_mul _)
  have hsplit_fn : (fun y : EuclideanSpace ℝ (Fin d) ↦ (y i - a i) * (y j - a j) * η y) =
      fun y ↦
        ((y i - xStar i) * (y j - xStar j) * η y -
          (a j - xStar j) * ((y i - xStar i) * η y)) -
        ((a i - xStar i) * ((y j - xStar j) * η y) -
          (a i - xStar i) * (a j - xStar j) * η y) := by
    ext y; ring
  rw [hsplit_fn, integral_sub h1 h2, integral_sub hint_prod_x ((hint_coord i).const_mul _),
    integral_sub ((hint_coord j).const_mul _) (hint0.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul,
    hmean_coord i, hmean_coord j, integral_condTermDensity hf hT hβ hlam ht x]
  ring

/-- Uncentered second moment around `xStar` against `condTermDensity`:
`∫ (y_i - xStar_i)(y_j - xStar_j) η_{λ,t,x}(y) dy = (2λβ / T) (H_*⁻¹)_{ij} + O(λ²)`. -/
private lemma laplace_uncentered_second_moment_entry {xStar : EuclideanSpace ℝ (Fin d)}
    (hf : NondegenerateAssumptions f xStar) {T β : ℝ} (hT : 0 < T) (hβ : 0 < β)
    {K : Set (ℝ × EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    (hKT : K ⊆ Iio T ×ˢ univ) (i j : Fin d) :
    ∃ C > 0, ∀ᶠ lam in 𝓝[>] 0, ∀ p ∈ K,
      |(∫ y, (y i - xStar i) * (y j - xStar j) * condTermDensity f T β lam p.1 p.2 y) -
        (2 * lam * β / T) * (hessianMatrix f xStar)⁻¹ i j| ≤ C * lam ^ 2 := by
  by_cases hKne : K.Nonempty
  · obtain ⟨_, _, G₀, hG₀, G₁, hG₁, G₂, hG₂, B₂, hB₂, _, hg_b0, hg_b1, hg_b2, hg_mom2⟩ :=
      exists_diffHeatKernel_compact_bounds hβ hK hKne hKT xStar
    set W : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ z i * z j
    have hW_cont : Continuous W :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.mul (EuclideanSpace.proj (𝕜 := ℝ) j).continuous
    have hW_even : ∀ z, W (-z) = W z := fun z ↦ by
      dsimp only [W]; simp only [PiLp.neg_apply]; ring
    have hW_le : ∀ z, |W z| ≤ ‖z‖ ^ 2 := fun z ↦ by
      dsimp only [W]; rw [abs_mul, sq]
      exact mul_le_mul (PiLp.norm_apply_le z i) (PiLp.norm_apply_le z j) (abs_nonneg _)
        (norm_nonneg z)
    obtain ⟨C_W, hCW, hev_W⟩ := uniform_laplace_weighted hf hT hβ hK
      hW_cont hW_even (m := 2) hW_le
      (g := fun p y ↦ diffHeatKernel β (T - p.1) (p.2 - y))
      (fun p _ ↦ (contDiff_diffHeatKernel (d := d) (k := 0) β (T - p.1)).continuous.comp
        (continuous_const.sub continuous_id))
      (B₀ := B₂) hB₂
      (fun p hp α hα y ↦ by
        dsimp only [W]
        simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, Nat.cast_ofNat,
          show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one]
        rw [abs_mul, abs_of_pos (diffHeatKernel_pos hβ (sub_pos.2 (hKT hp).1) _)]
        have h1 : |(α ^ (1 / 2 : ℝ) * (y i - xStar i)) * (α ^ (1 / 2 : ℝ) * (y j - xStar j))| ≤
            α * ‖y - xStar‖ ^ 2 := by
          have hsq : α ^ (1 / 2 : ℝ) * α ^ (1 / 2 : ℝ) = α := by
            rw [← Real.rpow_add hα]; norm_num
          calc |(α ^ (1 / 2 : ℝ) * (y i - xStar i)) * (α ^ (1 / 2 : ℝ) * (y j - xStar j))|
              = (α ^ (1 / 2 : ℝ) * α ^ (1 / 2 : ℝ)) * (|y i - xStar i| * |y j - xStar j|) := by
                  rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hα _)]; ring
            _ ≤ α * (‖y - xStar‖ * ‖y - xStar‖) := by
                  rw [hsq]
                  exact mul_le_mul_of_nonneg_left
                    (mul_le_mul (PiLp.norm_apply_le (y - xStar) i)
                      (PiLp.norm_apply_le (y - xStar) j) (abs_nonneg _) (norm_nonneg _)) hα.le
            _ = α * ‖y - xStar‖ ^ 2 := by ring
        calc |(α ^ (1 / 2 : ℝ) * (y i - xStar i)) * (α ^ (1 / 2 : ℝ) * (y j - xStar j))| *
                diffHeatKernel β (T - p.1) (p.2 - y)
            ≤ (α * ‖y - xStar‖ ^ 2) * diffHeatKernel β (T - p.1) (p.2 - y) :=
              mul_le_mul_of_nonneg_right h1 (diffHeatKernel_pos hβ (sub_pos.2 (hKT hp).1) _).le
          _ = (‖y - xStar‖ ^ 2 * diffHeatKernel β (T - p.1) (p.2 - y)) * α := by ring
          _ ≤ B₂ * α := mul_le_mul_of_nonneg_right (hg_mom2 p hp y) hα.le)
      zero_lt_one hG₀ hG₁ hG₂
      (fun p _ ↦ ((contDiff_diffHeatKernel (d := d) (k := 2) β (T - p.1)).comp
        (contDiff_const.sub contDiff_id)).contDiffOn)
      (fun p hp y _ ↦ by
        rw [abs_of_pos (diffHeatKernel_pos hβ (sub_pos.2 (hKT hp).1) _)]; exact hg_b0 p hp y)
      hg_b1 hg_b2
    have hgauss : (∫ z : EuclideanSpace ℝ (Fin d),
        W z * Real.exp (-(1 / 2 : ℝ) * (z.ofLp ⬝ᵥ (hessianMatrix f xStar *ᵥ z.ofLp)))) =
        laplaceConst f xStar * (hessianMatrix f xStar)⁻¹ i j := by
      dsimp only [W]
      rw [integral_coord_mul_coord_mul_exp_neg_half_quadForm hf.posDef_hessian i j,
        laplaceConst_def]
    obtain ⟨C_R, hCR, hev_R⟩ := laplace_ratio_bound hf hT hβ hK hKT
      (fun lam p ↦ ∫ y, W ((invTemp T β lam) ^ (1 / 2 : ℝ) • (y - xStar)) *
        diffHeatKernel β (T - p.1) (p.2 - y) * Real.exp (-invTemp T β lam * f y))
      (fun p ↦ (hessianMatrix f xStar)⁻¹ i j * diffHeatKernel β (T - p.1) (p.2 - xStar))
      (M_A := |(hessianMatrix f xStar)⁻¹ i j| * G₀) (by positivity) hCW
      (fun p hp ↦ by
        rw [abs_mul, abs_of_pos (diffHeatKernel_pos hβ (sub_pos.2 (hKT hp).1) _)]
        exact mul_le_mul_of_nonneg_left (hg_b0 p hp xStar) (abs_nonneg _))
      (by
        filter_upwards [hev_W] with lam hlam p hp
        have h1 := hlam p hp
        rw [hgauss] at h1
        simpa only [mul_assoc, mul_left_comm ((hessianMatrix f xStar)⁻¹ i j)] using h1)
    refine ⟨(2 * β / T) * C_R, by positivity, ?_⟩
    filter_upwards [self_mem_nhdsWithin, hev_R] with lam (hlam : 0 < lam) hR p hp
    have ht_lt : p.1 < T := (hKT hp).1
    set α : ℝ := invTemp T β lam
    have hα : 0 < α := invTemp_pos hT hβ hlam
    have hα_inv : α⁻¹ = 2 * lam * β / T := by
      dsimp only [α, invTemp_def]; field_simp [hT.ne', hβ.ne', hlam.ne']
    have hM_ne : partitionFunc f T β lam ≠ 0 :=
      (partitionFunc_pos hf.uniqueMin.basic hT hβ hlam).ne'
    have hh_eq : hLambda f T β lam p.1 p.2 =
        (∫ y, diffHeatKernel β (T - p.1) (p.2 - y) * Real.exp (-α * f y)) /
        partitionFunc f T β lam := by
      rw [hLambda_eq_integral]; simp only [gibbsDensity_def, mul_div_assoc', integral_div, α]
    have hG0_ne : diffHeatKernel β (T - p.1) (p.2 - xStar) ≠ 0 :=
      (diffHeatKernel_pos hβ (sub_pos.2 ht_lt) _).ne'
    have hmom_eq : (∫ y, (y i - xStar i) * (y j - xStar j) *
          condTermDensity f T β lam p.1 p.2 y) =
        (2 * lam * β / T) *
          ((∫ y, W (α ^ (1 / 2 : ℝ) • (y - xStar)) *
              diffHeatKernel β (T - p.1) (p.2 - y) * Real.exp (-α * f y)) /
            ∫ y, diffHeatKernel β (T - p.1) (p.2 - y) * Real.exp (-α * f y)) := by
      rw [← hα_inv, ← integral_div, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only [W]
      simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      rw [condTermDensity_def, gibbsDensity_def, hh_eq]
      have hsq : α ^ (1 / 2 : ℝ) * α ^ (1 / 2 : ℝ) = α := by
        rw [← Real.rpow_add hα]; norm_num
      have hnum_eq : α⁻¹ * (α ^ (1 / 2 : ℝ) * (y i - xStar i) *
            (α ^ (1 / 2 : ℝ) * (y j - xStar j)) *
            diffHeatKernel β (T - p.1) (p.2 - y) * Real.exp (-α * f y)) =
          (y i - xStar i) * (y j - xStar j) *
            (diffHeatKernel β (T - p.1) (p.2 - y) * Real.exp (-α * f y)) := by
        calc α⁻¹ * (α ^ (1 / 2 : ℝ) * (y i - xStar i) *
              (α ^ (1 / 2 : ℝ) * (y j - xStar j)) *
              diffHeatKernel β (T - p.1) (p.2 - y) * Real.exp (-α * f y))
            = (α⁻¹ * (α ^ (1 / 2 : ℝ) * α ^ (1 / 2 : ℝ))) *
                ((y i - xStar i) * (y j - xStar j) *
                  (diffHeatKernel β (T - p.1) (p.2 - y) * Real.exp (-α * f y))) := by ring
          _ = _ := by rw [hsq, inv_mul_cancel₀ hα.ne', one_mul]
      dsimp only [α] at hnum_eq ⊢
      symm
      calc (invTemp T β lam)⁻¹ *
            (invTemp T β lam ^ (1 / 2 : ℝ) * (y i - xStar i) *
                (invTemp T β lam ^ (1 / 2 : ℝ) * (y j - xStar j)) *
                diffHeatKernel β (T - p.1) (p.2 - y) *
                Real.exp (-invTemp T β lam * f y) /
              ∫ y, diffHeatKernel β (T - p.1) (p.2 - y) * Real.exp (-invTemp T β lam * f y))
          = ((invTemp T β lam)⁻¹ *
              (invTemp T β lam ^ (1 / 2 : ℝ) * (y i - xStar i) *
                (invTemp T β lam ^ (1 / 2 : ℝ) * (y j - xStar j)) *
                diffHeatKernel β (T - p.1) (p.2 - y) *
                Real.exp (-invTemp T β lam * f y))) /
              ∫ y, diffHeatKernel β (T - p.1) (p.2 - y) * Real.exp (-invTemp T β lam * f y) := by
            rw [mul_div_assoc']
        _ = ((y i - xStar i) * (y j - xStar j) *
              (diffHeatKernel β (T - p.1) (p.2 - y) * Real.exp (-invTemp T β lam * f y))) /
              ∫ y, diffHeatKernel β (T - p.1) (p.2 - y) * Real.exp (-invTemp T β lam * f y) := by
            rw [hnum_eq]
        _ = _ := by field_simp [hM_ne]
    have hR' := hR p hp
    rw [mul_div_cancel_right₀ _ hG0_ne] at hR'
    rw [hmom_eq, ← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 2 * lam * β / T)]
    calc (2 * lam * β / T) *
          |(∫ y, W (α ^ (1 / 2 : ℝ) • (y - xStar)) *
              diffHeatKernel β (T - p.1) (p.2 - y) * Real.exp (-α * f y)) /
            (∫ y, diffHeatKernel β (T - p.1) (p.2 - y) * Real.exp (-α * f y)) -
            (hessianMatrix f xStar)⁻¹ i j|
        ≤ (2 * lam * β / T) * (C_R * lam) :=
          mul_le_mul_of_nonneg_left hR' (by positivity)
      _ = ((2 * β / T) * C_R) * lam ^ 2 := by ring
  · rw [Set.not_nonempty_iff_eq_empty] at hKne; rw [hKne]
    exact ⟨1, zero_lt_one, Eventually.of_forall fun _ _ hp ↦ False.elim hp⟩

end CovarianceHelpers

/-! ### 2. Covariance and Trace OSL Asymptotics (`Corollary \ref{laplace_covariance}`) -/

section CovarianceAsymptotics

variable {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}

/-- **Corollary 3.13 (Entrywise, `Corollary \ref{laplace_covariance}`, `\eqref{eq:covariance}`).**
Under `NondegenerateAssumptions f xStar`, uniformly for `(t, x) ∈ K` (`K ⊆ (-∞, T) × ℝ^d`
compact),
`Cov_{η_{λ,t,x}}(Y)_{ij} = (2λβ / T) (H_*⁻¹)_{ij} + O(λ²)` as `λ ↓ 0`. -/
theorem laplace_covariance_entry {xStar : EuclideanSpace ℝ (Fin d)}
    (hf : NondegenerateAssumptions f xStar) {T β : ℝ} (hT : 0 < T) (hβ : 0 < β)
    {K : Set (ℝ × EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    (hKT : K ⊆ Iio T ×ˢ univ) (i j : Fin d) :
    ∃ C > 0, ∀ᶠ lam in 𝓝[>] 0, ∀ p ∈ K,
      |(condTermCov f T β lam p.1 p.2) i j -
        ((2 * lam * β / T) • (hessianMatrix f xStar)⁻¹) i j| ≤ C * lam ^ 2 := by
  obtain ⟨C_m, hCm, hev_m⟩ := laplace_uncentered_second_moment_entry hf hT hβ hK hKT i j
  obtain ⟨C_a, hCa, hev_a⟩ := laplace_a hf hT hβ hK hKT
  refine ⟨C_m + C_a ^ 2, by positivity, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hev_m, hev_a] with lam (hlam : 0 < lam) hm ha p hp
  have ht_lt : p.1 < T := (hKT hp).1
  rw [condTermCov_apply_eq_uncentered_sub hf.uniqueMin.basic hT hβ hlam ht_lt p.2 xStar i j,
    Matrix.smul_apply, smul_eq_mul]
  have hsub : (∫ y, (y i - xStar i) * (y j - xStar j) * condTermDensity f T β lam p.1 p.2 y) -
        ((barycenter f T β lam p.1 p.2) i - xStar i) *
          ((barycenter f T β lam p.1 p.2) j - xStar j) -
        (2 * lam * β / T) * (hessianMatrix f xStar)⁻¹ i j =
      ((∫ y, (y i - xStar i) * (y j - xStar j) * condTermDensity f T β lam p.1 p.2 y) -
        (2 * lam * β / T) * (hessianMatrix f xStar)⁻¹ i j) -
        ((barycenter f T β lam p.1 p.2 - xStar) i * (barycenter f T β lam p.1 p.2 - xStar) j) := by
    simp only [PiLp.sub_apply]; ring
  rw [hsub]
  have ha_sq : |(barycenter f T β lam p.1 p.2 - xStar) i *
      (barycenter f T β lam p.1 p.2 - xStar) j| ≤ C_a ^ 2 * lam ^ 2 := by
    rw [abs_mul]
    calc |(barycenter f T β lam p.1 p.2 - xStar) i| *
            |(barycenter f T β lam p.1 p.2 - xStar) j|
        ≤ ‖barycenter f T β lam p.1 p.2 - xStar‖ * ‖barycenter f T β lam p.1 p.2 - xStar‖ :=
          mul_le_mul (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ i)
            (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ j) (abs_nonneg _) (norm_nonneg _)
      _ ≤ (C_a * lam) * (C_a * lam) :=
          mul_le_mul (ha p hp) (ha p hp) (norm_nonneg _) (by positivity)
      _ = C_a ^ 2 * lam ^ 2 := by ring
  calc |((∫ y, (y i - xStar i) * (y j - xStar j) * condTermDensity f T β lam p.1 p.2 y) -
          (2 * lam * β / T) * (hessianMatrix f xStar)⁻¹ i j) -
        ((barycenter f T β lam p.1 p.2 - xStar) i *
          (barycenter f T β lam p.1 p.2 - xStar) j)|
      ≤ |(∫ y, (y i - xStar i) * (y j - xStar j) * condTermDensity f T β lam p.1 p.2 y) -
          (2 * lam * β / T) * (hessianMatrix f xStar)⁻¹ i j| +
        |(barycenter f T β lam p.1 p.2 - xStar) i *
          (barycenter f T β lam p.1 p.2 - xStar) j| := abs_sub _ _
    _ ≤ C_m * lam ^ 2 + C_a ^ 2 * lam ^ 2 := add_le_add (hm p hp) ha_sq
    _ = (C_m + C_a ^ 2) * lam ^ 2 := by ring

/-- **Corollary 3.13 (`Corollary \ref{laplace_covariance}`, `\eqref{eq:covariance}`).**
Under `NondegenerateAssumptions f xStar`, uniformly for `(t, x) ∈ K` (`K ⊆ (-∞, T) × ℝ^d`
compact),
`‖Cov_{η_{λ,t,x}}(Y) - (2λβ / T) H_*⁻¹‖ ≤ C λ²` as `λ ↓ 0`. -/
theorem laplace_covariance {xStar : EuclideanSpace ℝ (Fin d)}
    (hf : NondegenerateAssumptions f xStar) {T β : ℝ} (hT : 0 < T) (hβ : 0 < β)
    {K : Set (ℝ × EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    (hKT : K ⊆ Iio T ×ˢ univ) :
    ∃ C > 0, ∀ᶠ lam in 𝓝[>] 0, ∀ p ∈ K,
      ‖condTermCov f T β lam p.1 p.2 -
        (2 * lam * β / T) • (hessianMatrix f xStar)⁻¹‖ ≤ C * lam ^ 2 := by
  choose C_ent hC_pos hev_ent using fun q : Fin d × Fin d ↦
    laplace_covariance_entry hf hT hβ hK hKT q.1 q.2
  have hsum_nn : 0 ≤ ∑ q : Fin d × Fin d, C_ent q := Finset.sum_nonneg fun q _ ↦ (hC_pos q).le
  refine ⟨(∑ q : Fin d × Fin d, C_ent q) + 1, by linarith, ?_⟩
  filter_upwards [self_mem_nhdsWithin, eventually_all.2 hev_ent] with
    lam (_ : 0 < lam) hent p hp
  rw [Matrix.norm_le_iff (by positivity)]
  intro i j
  have hle : C_ent (i, j) ≤ (∑ q : Fin d × Fin d, C_ent q) + 1 :=
    (Finset.single_le_sum (fun q _ ↦ (hC_pos q).le) (Finset.mem_univ (i, j))).trans (by linarith)
  exact (hent (i, j) p hp).trans (mul_le_mul_of_nonneg_right hle (sq_nonneg lam))

/-- **Low-temperature behavior of the OSL trace coefficient (`\eqref{Ceta_laplace}`, line 1176).**
Under `NondegenerateAssumptions f xStar`, for `t ∈ K_t` (`K_t ⊆ (-∞, T)` compact) and
`x₁, x₂ ∈ K_x` (`K_x ⊆ ℝ^d` compact),
`C_{η_λ}(t, x₁, x₂) = (2λβ / T) tr(H_*⁻¹) + O(λ²)` uniformly as `λ ↓ 0`. -/
theorem laplace_traceCovSegment {xStar : EuclideanSpace ℝ (Fin d)}
    (hf : NondegenerateAssumptions f xStar) {T β : ℝ} (hT : 0 < T) (hβ : 0 < β)
    {K_t : Set ℝ} (hKt : IsCompact K_t) (hKtT : K_t ⊆ Iio T)
    {K_x : Set (EuclideanSpace ℝ (Fin d))} (hKx : IsCompact K_x) :
    ∃ C > 0, ∀ᶠ lam in 𝓝[>] 0, ∀ t ∈ K_t, ∀ x₁ ∈ K_x, ∀ x₂ ∈ K_x,
      |traceCovSegment f T β lam t x₁ x₂ -
        (2 * lam * β / T) * (hessianMatrix f xStar)⁻¹.trace| ≤ C * lam ^ 2 := by
  obtain ⟨R, hR⟩ := hKx.isBounded.subset_closedBall 0
  have hK_prod : IsCompact (K_t ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) :=
    hKt.prod (isCompact_closedBall 0 R)
  have hK_sub : K_t ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R ⊆ Iio T ×ˢ univ :=
    fun p hp ↦ ⟨hKtT hp.1, trivial⟩
  choose C_diag hC_pos hev_diag using fun i : Fin d ↦
    laplace_covariance_entry hf hT hβ hK_prod hK_sub i i
  have hsum_nn : 0 ≤ ∑ i : Fin d, C_diag i := Finset.sum_nonneg fun i _ ↦ (hC_pos i).le
  refine ⟨(∑ i : Fin d, C_diag i) + 1, by linarith, ?_⟩
  filter_upwards [self_mem_nhdsWithin, eventually_all.2 hev_diag] with
    lam (hlam : 0 < lam) hdiag t ht x₁ hx₁ x₂ hx₂
  have ht_lt : t < T := hKtT ht
  have htr_pt : ∀ θ ∈ uIcc (0 : ℝ) 1,
      |(condTermCov f T β lam t (x₁ + θ • (x₂ - x₁))).trace -
        (2 * lam * β / T) * (hessianMatrix f xStar)⁻¹.trace| ≤
        ((∑ i : Fin d, C_diag i) + 1) * lam ^ 2 := fun θ hθ ↦ by
    rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hθ
    have hseg : x₁ + θ • (x₂ - x₁) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R := by
      have hlin : x₁ + θ • (x₂ - x₁) = (1 - θ) • x₁ + θ • x₂ := by module
      rw [hlin]
      exact (convex_closedBall (0 : EuclideanSpace ℝ (Fin d)) R) (hR hx₁) (hR hx₂)
        (by linarith [hθ.2]) hθ.1 (by ring)
    simp only [Matrix.trace, Matrix.diag]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i : Fin d, |(condTermCov f T β lam t (x₁ + θ • (x₂ - x₁))) i i -
            (2 * lam * β / T) * (hessianMatrix f xStar)⁻¹ i i|
        ≤ ∑ i : Fin d, C_diag i * lam ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            simpa only [Matrix.smul_apply, smul_eq_mul] using
              hdiag i (t, x₁ + θ • (x₂ - x₁)) ⟨ht, hseg⟩
      _ = (∑ i : Fin d, C_diag i) * lam ^ 2 := (Finset.sum_mul _ _ _).symm
      _ ≤ ((∑ i : Fin d, C_diag i) + 1) * lam ^ 2 := by nlinarith [sq_nonneg lam]
  have hcont_c : Continuous fun θ : ℝ ↦
      (condTermCov f T β lam t (x₁ + θ • (x₂ - x₁))).trace := by
    have hrew : (fun θ : ℝ ↦ (condTermCov f T β lam t (x₁ + θ • (x₂ - x₁))).trace) =
        fun θ ↦ (2 * β * (T - t)) *
          ((d : ℝ) - (T - t) * Δ (phiLambda f T β lam t) (x₁ + θ • (x₂ - x₁))) :=
      funext fun θ ↦
        trace_condTermCov_eq_laplacian_phiLambda hf.uniqueMin.basic hT hβ hlam ht_lt _
    have hphi_cd2 : ContDiff ℝ 2 (phiLambda f T β lam t) :=
      (contDiff_phiLambda hf.uniqueMin.basic hT hβ hlam ht_lt).of_le
        (WithTop.coe_le_coe.2 le_top)
    rw [hrew]
    exact continuous_const.mul (continuous_const.sub (continuous_const.mul
      (hphi_cd2.continuous_laplacian.comp
        (continuous_const.add (continuous_id.smul continuous_const)))))
  have hint_sub : (∫ θ in (0 : ℝ)..1,
      ((condTermCov f T β lam t (x₁ + θ • (x₂ - x₁))).trace -
        (2 * lam * β / T) * (hessianMatrix f xStar)⁻¹.trace)) =
      traceCovSegment f T β lam t x₁ x₂ -
        (2 * lam * β / T) * (hessianMatrix f xStar)⁻¹.trace := by
    rw [intervalIntegral.integral_sub (hcont_c.intervalIntegrable 0 1) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul, traceCovSegment_def]
  rw [← hint_sub]
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
    (C := ((∑ i : Fin d, C_diag i) + 1) * lam ^ 2)
    fun θ hθ ↦ by
      rw [Real.norm_eq_abs]
      exact htr_pt θ (Set.uIoc_subset_uIcc hθ)
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos zero_lt_one, mul_one] at hnorm
  exact hnorm

/-- **Low-temperature behavior of the integrated Laplacian OSL coefficient (`\eqref{Ceta_laplace}`,
line 1181).**
Under `NondegenerateAssumptions f xStar`, uniformly for `t ∈ K_t` (`K_t ⊆ (-∞, T)` compact) and
`x₁, x₂ ∈ K_x` (`K_x ⊆ ℝ^d` compact),
`∫_0^1 (d - (T - t) Δ Φ_λ(t, x(θ))) dθ = (λ / (T (T - t))) tr(H_*⁻¹) + O(λ²)` as `λ ↓ 0`. -/
theorem laplace_integral_laplacian_phiLambda {xStar : EuclideanSpace ℝ (Fin d)}
    (hf : NondegenerateAssumptions f xStar) {T β : ℝ} (hT : 0 < T) (hβ : 0 < β)
    {K_t : Set ℝ} (hKt : IsCompact K_t) (hKtT : K_t ⊆ Iio T)
    {K_x : Set (EuclideanSpace ℝ (Fin d))} (hKx : IsCompact K_x) :
    ∃ C > 0, ∀ᶠ lam in 𝓝[>] 0, ∀ t ∈ K_t, ∀ x₁ ∈ K_x, ∀ x₂ ∈ K_x,
      |(∫ θ in (0 : ℝ)..1,
          ((d : ℝ) - (T - t) * Δ (phiLambda f T β lam t) (x₁ + θ • (x₂ - x₁)))) -
        (lam / (T * (T - t))) * (hessianMatrix f xStar)⁻¹.trace| ≤ C * lam ^ 2 := by
  by_cases hKne : K_t.Nonempty
  · obtain ⟨C_tr, hCtr, hev_tr⟩ := laplace_traceCovSegment hf hT hβ hKt hKtT hKx
    obtain ⟨t₀, ht₀_mem, ht₀_min⟩ :=
      hKt.exists_isMinOn hKne
        ((continuous_const : Continuous fun _ : ℝ ↦ T).sub continuous_id).continuousOn
    set δ_K : ℝ := T - t₀
    have hδ_K : 0 < δ_K := sub_pos.2 (hKtT ht₀_mem)
    refine ⟨C_tr / (2 * β * δ_K) + 1, by positivity, ?_⟩
    filter_upwards [self_mem_nhdsWithin, hev_tr] with lam (hlam : 0 < lam) htr t ht x₁ hx₁ x₂ hx₂
    have ht_lt : t < T := hKtT ht
    have hsub_pos : 0 < T - t := sub_pos.2 ht_lt
    have hsub_ge : δ_K ≤ T - t := ht₀_min ht
    have hfac :=
      traceCovSegment_eq_integral_laplacian_phiLambda hf.uniqueMin.basic hT hβ hlam ht_lt x₁ x₂
    have hdiff :
        (∫ θ in (0 : ℝ)..1,
          ((d : ℝ) - (T - t) * Δ (phiLambda f T β lam t) (x₁ + θ • (x₂ - x₁)))) -
        (lam / (T * (T - t))) * (hessianMatrix f xStar)⁻¹.trace =
        (2 * β * (T - t))⁻¹ *
          (traceCovSegment f T β lam t x₁ x₂ -
            (2 * lam * β / T) * (hessianMatrix f xStar)⁻¹.trace) := by
      rw [hfac]; field_simp [hβ.ne', hsub_pos.ne', hT.ne']
    rw [hdiff, abs_mul, abs_of_pos (inv_pos.2 (by positivity : 0 < 2 * β * (T - t)))]
    have hinv_le : (2 * β * (T - t))⁻¹ ≤ (2 * β * δ_K)⁻¹ :=
      inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hsub_ge (by positivity))
    calc (2 * β * (T - t))⁻¹ *
          |traceCovSegment f T β lam t x₁ x₂ -
            (2 * lam * β / T) * (hessianMatrix f xStar)⁻¹.trace|
        ≤ (2 * β * δ_K)⁻¹ * (C_tr * lam ^ 2) :=
          mul_le_mul hinv_le (htr t ht x₁ hx₁ x₂ hx₂) (abs_nonneg _) (by positivity)
      _ = (C_tr / (2 * β * δ_K)) * lam ^ 2 := by ring
      _ ≤ (C_tr / (2 * β * δ_K) + 1) * lam ^ 2 := by nlinarith [sq_nonneg lam]
  · rw [Set.not_nonempty_iff_eq_empty] at hKne; rw [hKne]
    exact ⟨1, zero_lt_one, Eventually.of_forall fun _ _ ht ↦ False.elim ht⟩

end CovarianceAsymptotics

/-! ### 3. Gradient-Free Importance-Sampling Discretization (`Section \ref{numerics_sec}`) -/

section GradientFreeDiscretization

variable {d : ℕ}

/-- **Monte Carlo importance-sampling barycenter (`\eqref{mc_barycenter}`, line 1194).**
Given `N` samples `Y^1, ..., Y^N` drawn from `𝒩(x, 2β(T - t) I_d)`,
`a_{λ,N}(t, x) = (∑_{j=1}^N Y^j exp(-α_λ f(Y^j))) / (∑_{j=1}^N exp(-α_λ f(Y^j)))`. -/
@[expose] def mcBarycenter (f : EuclideanSpace ℝ (Fin d) → ℝ) (T β lam : ℝ)
    (N : ℕ) (Y : Fin N → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (∑ j : Fin N, Real.exp (-invTemp T β lam * f (Y j)))⁻¹ •
    ∑ j : Fin N, Real.exp (-invTemp T β lam * f (Y j)) • Y j

/-- Definitional unfolding of `mcBarycenter`. -/
theorem mcBarycenter_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (T β lam : ℝ)
    (N : ℕ) (Y : Fin N → EuclideanSpace ℝ (Fin d)) :
    mcBarycenter f T β lam N Y =
      (∑ j : Fin N, Real.exp (-invTemp T β lam * f (Y j)))⁻¹ •
        ∑ j : Fin N, Real.exp (-invTemp T β lam * f (Y j)) • Y j :=
  rfl

/-- Single-particle reduction (`N = 1`): `a_{λ,1}(t, x) = Y^0`. -/
@[simp]
theorem mcBarycenter_one (f : EuclideanSpace ℝ (Fin d) → ℝ) (T β lam : ℝ)
    (Y : Fin 1 → EuclideanSpace ℝ (Fin d)) :
    mcBarycenter f T β lam 1 Y = Y 0 := by
  rw [mcBarycenter_def, Fin.sum_univ_one, Fin.sum_univ_one, smul_smul,
    inv_mul_cancel₀ (Real.exp_pos _).ne', one_smul]

/-- **Convex-hull containment**: for `N ≥ 1`, the Monte Carlo barycenter `a_{λ,N}` is a strictly
positive convex combination of the sample cloud `Y^1, ..., Y^N` and therefore lies in
`convexHull ℝ (Set.range Y)`. -/
theorem mcBarycenter_mem_convexHull (f : EuclideanSpace ℝ (Fin d) → ℝ) (T β lam : ℝ)
    {N : ℕ} (hN : 0 < N) (Y : Fin N → EuclideanSpace ℝ (Fin d)) :
    mcBarycenter f T β lam N Y ∈ convexHull ℝ (Set.range Y) := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.1 hN
  set Z : ℝ := ∑ j : Fin N, Real.exp (-invTemp T β lam * f (Y j))
  have hZ : 0 < Z := Finset.sum_pos (fun j _ ↦ Real.exp_pos _) Finset.univ_nonempty
  rw [mem_convexHull_iff_exists_fintype]
  refine ⟨Fin N, inferInstance, fun j ↦ Real.exp (-invTemp T β lam * f (Y j)) / Z, Y,
    fun j ↦ div_nonneg (Real.exp_pos _).le hZ.le, ?_, fun j ↦ Set.mem_range_self j, ?_⟩
  · rw [← Finset.sum_div, div_self hZ.ne']
  · rw [mcBarycenter_def, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [Z]
    rw [div_eq_inv_mul, smul_smul]

/-- **Energy-shift invariance**: adding a constant `c` to the objective `f` leaves `a_{λ,N}`
unchanged. -/
theorem mcBarycenter_add_const (f : EuclideanSpace ℝ (Fin d) → ℝ) (c T β lam : ℝ)
    (N : ℕ) (Y : Fin N → EuclideanSpace ℝ (Fin d)) :
    mcBarycenter (fun y ↦ f y + c) T β lam N Y = mcBarycenter f T β lam N Y := by
  set α : ℝ := invTemp T β lam
  have hexp : ∀ j : Fin N, Real.exp (-α * (f (Y j) + c)) =
      Real.exp (-α * c) * Real.exp (-α * f (Y j)) := fun j ↦ by
    rw [show -α * (f (Y j) + c) = -α * c + -α * f (Y j) by ring, Real.exp_add]
  have h1 : (∑ j : Fin N, Real.exp (-α * (f (Y j) + c))) =
      Real.exp (-α * c) * ∑ j : Fin N, Real.exp (-α * f (Y j)) := by
    simp_rw [hexp, ← Finset.mul_sum]
  have h2 : (∑ j : Fin N, Real.exp (-α * (f (Y j) + c)) • Y j) =
      Real.exp (-α * c) • ∑ j : Fin N, Real.exp (-α * f (Y j)) • Y j := by
    simp_rw [hexp, mul_smul, ← Finset.smul_sum]
  rw [mcBarycenter_def, mcBarycenter_def, h1, h2, mul_inv, smul_smul]
  have hne : Real.exp (-α * c) ≠ 0 := (Real.exp_pos _).ne'
  congr 1
  dsimp only [α]
  field_simp [hne]

/-- **Low-temperature sample-minimizer concentration**: if `j₀` is the unique minimizer of `f` on
the finite sample cloud `Y^1, ..., Y^N`, then `a_{λ,N} → Y^{j₀}` as `λ ↓ 0`. -/
theorem tendsto_mcBarycenter_small_lambda (f : EuclideanSpace ℝ (Fin d) → ℝ) {T β : ℝ}
    (hT : 0 < T) (hβ : 0 < β) {N : ℕ} (Y : Fin N → EuclideanSpace ℝ (Fin d))
    {j₀ : Fin N} (hj₀ : ∀ j : Fin N, j ≠ j₀ → f (Y j₀) < f (Y j)) :
    Tendsto (fun lam ↦ mcBarycenter f T β lam N Y) (𝓝[>] 0) (𝓝 (Y j₀)) := by
  have hratio : ∀ j : Fin N, j ≠ j₀ →
      Tendsto (fun lam ↦ Real.exp (-invTemp T β lam * (f (Y j) - f (Y j₀)))) (𝓝[>] 0) (𝓝 0) :=
    fun j hj ↦ by
    have hδ : 0 < f (Y j) - f (Y j₀) := sub_pos.2 (hj₀ j hj)
    have hconst : -(T * (f (Y j) - f (Y j₀)) / (2 * β)) < 0 := by
      have : 0 < T * (f (Y j) - f (Y j₀)) / (2 * β) := by positivity
      linarith
    have hlim : Tendsto (fun lam ↦ -invTemp T β lam * (f (Y j) - f (Y j₀))) (𝓝[>] 0) atBot := by
      have hrew : (fun lam ↦ -invTemp T β lam * (f (Y j) - f (Y j₀))) =
          fun lam ↦ (-(T * (f (Y j) - f (Y j₀)) / (2 * β))) * lam⁻¹ := funext fun lam ↦ by
        rw [invTemp_def]; ring
      rw [hrew]
      exact tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg hconst
    exact Real.tendsto_exp_atBot.comp hlim
  have hden : Tendsto (fun lam ↦ ∑ j : Fin N, Real.exp (-invTemp T β lam * (f (Y j) - f (Y j₀))))
      (𝓝[>] 0) (𝓝 1) := by
    have hterm : ∀ j : Fin N,
        Tendsto (fun lam ↦ Real.exp (-invTemp T β lam * (f (Y j) - f (Y j₀))))
          (𝓝[>] 0) (𝓝 (if j = j₀ then (1 : ℝ) else 0)) := fun j ↦ by
      split_ifs with hj
      · subst hj; simp
      · exact hratio j hj
    have hsum : Tendsto (fun lam ↦ ∑ j : Fin N,
        Real.exp (-invTemp T β lam * (f (Y j) - f (Y j₀))))
        (𝓝[>] 0) (𝓝 (∑ j : Fin N, if j = j₀ then (1 : ℝ) else 0)) := by
      refine Finset.induction_on Finset.univ (by simp) fun j s hj ih ↦ ?_
      simp only [Finset.sum_insert hj]
      exact (hterm j).add ih
    simpa using hsum
  have hnum : Tendsto (fun lam ↦ ∑ j : Fin N,
      Real.exp (-invTemp T β lam * (f (Y j) - f (Y j₀))) • Y j) (𝓝[>] 0) (𝓝 (Y j₀)) := by
    have hterm : ∀ j : Fin N,
        Tendsto (fun lam ↦ Real.exp (-invTemp T β lam * (f (Y j) - f (Y j₀))) • Y j)
          (𝓝[>] 0) (𝓝 (if j = j₀ then Y j else 0)) := fun j ↦ by
      split_ifs with hj
      · subst hj; simp
      · simpa using (hratio j hj).smul_const (Y j)
    have hsum : Tendsto (fun lam ↦ ∑ j : Fin N,
        Real.exp (-invTemp T β lam * (f (Y j) - f (Y j₀))) • Y j)
        (𝓝[>] 0) (𝓝 (∑ j : Fin N, if j = j₀ then Y j else 0)) := by
      refine Finset.induction_on Finset.univ (by simp) fun j s hj ih ↦ ?_
      simp only [Finset.sum_insert hj]
      exact (hterm j).add ih
    simpa using hsum
  have hrew : (fun lam ↦ mcBarycenter f T β lam N Y) = fun lam ↦
      (∑ j : Fin N, Real.exp (-invTemp T β lam * (f (Y j) - f (Y j₀))))⁻¹ •
        ∑ j : Fin N, Real.exp (-invTemp T β lam * (f (Y j) - f (Y j₀))) • Y j := funext fun lam ↦ by
    have hshift := mcBarycenter_add_const f (-f (Y j₀)) T β lam N Y
    rw [← hshift]
    dsimp only [mcBarycenter]
    simp only [sub_eq_add_neg]
  rw [hrew]
  simpa only [inv_one, one_smul] using (hden.inv₀ one_ne_zero).smul hnum

/-- **Approximate gradient-free drift (`\eqref{approx_drift}`, line 1198).**
`u_{λ,N}(t, x) = -(x - a_{λ,N}(t, x)) / (T - t)`. -/
@[expose] def approxDrift (f : EuclideanSpace ℝ (Fin d) → ℝ) (T β lam t : ℝ)
    (N : ℕ) (Y : Fin N → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  -((T - t)⁻¹ • (x - mcBarycenter f T β lam N Y))

/-- Definitional unfolding of `approxDrift`. -/
theorem approxDrift_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (T β lam t : ℝ)
    (N : ℕ) (Y : Fin N → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    approxDrift f T β lam t N Y x = -((T - t)⁻¹ • (x - mcBarycenter f T β lam N Y)) :=
  rfl

/-- Barycentric attraction form `u_{λ,N}(t, x) = (T - t)⁻¹ • (a_{λ,N}(t, x) - x)`. -/
theorem approxDrift_eq_barycentric (f : EuclideanSpace ℝ (Fin d) → ℝ) (T β lam t : ℝ)
    (N : ℕ) (Y : Fin N → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    approxDrift f T β lam t N Y x = (T - t)⁻¹ • (mcBarycenter f T β lam N Y - x) := by
  rw [approxDrift_def]; module

/-- **One-step Euler–Maruyama update (`\eqref{em_scheme}`, line 1202).**
`X_{k+1} = X_k + h u_{λ,N}(t_k, X_k) + √(2β h) ξ_k`. -/
@[expose] def eulerMaruyamaStep (f : EuclideanSpace ℝ (Fin d) → ℝ) (T β lam h t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (N : ℕ) (Y : Fin N → EuclideanSpace ℝ (Fin d))
    (ξ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  x + h • approxDrift f T β lam t N Y x + Real.sqrt (2 * β * h) • ξ

/-- Definitional unfolding of `eulerMaruyamaStep`. -/
theorem eulerMaruyamaStep_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (T β lam h t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (N : ℕ) (Y : Fin N → EuclideanSpace ℝ (Fin d))
    (ξ : EuclideanSpace ℝ (Fin d)) :
    eulerMaruyamaStep f T β lam h t x N Y ξ =
      x + h • approxDrift f T β lam t N Y x + Real.sqrt (2 * β * h) • ξ :=
  rfl

/-- Zero-noise deterministic step (`ξ = 0`). -/
@[simp]
theorem eulerMaruyamaStep_zero_noise (f : EuclideanSpace ℝ (Fin d) → ℝ) (T β lam h t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (N : ℕ) (Y : Fin N → EuclideanSpace ℝ (Fin d)) :
    eulerMaruyamaStep f T β lam h t x N Y 0 = x + h • approxDrift f T β lam t N Y x := by
  rw [eulerMaruyamaStep_def, smul_zero, add_zero]

/-- Conditional one-step expectation under zero-mean noise `ξ`:
`𝔼[X_{k+1} | X_k = x, Y] = x + h u_{λ,N}(t_k, x)`. -/
theorem integral_eulerMaruyamaStep {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (T β lam h t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (N : ℕ) (Y : Fin N → EuclideanSpace ℝ (Fin d))
    {ξ : Ω → EuclideanSpace ℝ (Fin d)} (hξ_int : Integrable ξ μ)
    (hξ_mean : ∫ ω, ξ ω ∂μ = 0) :
    ∫ ω, eulerMaruyamaStep f T β lam h t x N Y (ξ ω) ∂μ =
      x + h • approxDrift f T β lam t N Y x := by
  simp_rw [eulerMaruyamaStep_def]
  have h1 : Integrable (fun ω ↦ Real.sqrt (2 * β * h) • ξ ω) μ :=
    hξ_int.smul (Real.sqrt (2 * β * h))
  rw [integral_add (integrable_const _) h1, integral_const, probReal_univ, one_smul,
    integral_smul, hξ_mean, smul_zero, add_zero]

/-- Multi-step Euler–Maruyama trajectory `{X_k}_{k ≥ 0}` on the uniform grid `t_k = k h`
(`\eqref{em_scheme}`, lines 1200–1206). -/
@[expose] def eulerMaruyamaTrajectory (f : EuclideanSpace ℝ (Fin d) → ℝ) (T β lam h : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (N : ℕ)
    (Y : ℕ → Fin N → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → EuclideanSpace ℝ (Fin d)) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => x₀
  | k + 1 => eulerMaruyamaStep f T β lam h ((k : ℝ) * h)
      (eulerMaruyamaTrajectory f T β lam h x₀ N Y ξ k) N (Y k) (ξ k)

/-- Initial condition `X_0 = x_0` of `eulerMaruyamaTrajectory`. -/
@[simp]
theorem eulerMaruyamaTrajectory_zero (f : EuclideanSpace ℝ (Fin d) → ℝ) (T β lam h : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (N : ℕ)
    (Y : ℕ → Fin N → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → EuclideanSpace ℝ (Fin d)) :
    eulerMaruyamaTrajectory f T β lam h x₀ N Y ξ 0 = x₀ :=
  rfl

/-- Step recurrence `X_{k+1} = X_k + h u_{λ,N}(k h, X_k) + √(2β h) ξ_k` (`\eqref{em_scheme}`). -/
@[simp]
theorem eulerMaruyamaTrajectory_succ (f : EuclideanSpace ℝ (Fin d) → ℝ) (T β lam h : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (N : ℕ)
    (Y : ℕ → Fin N → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    eulerMaruyamaTrajectory f T β lam h x₀ N Y ξ (k + 1) =
      eulerMaruyamaStep f T β lam h ((k : ℝ) * h)
        (eulerMaruyamaTrajectory f T β lam h x₀ N Y ξ k) N (Y k) (ξ k) :=
  rfl

end GradientFreeDiscretization

end Papers.arxiv_2605_24485

end
