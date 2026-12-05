module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Owen Shen, Hung-po Chao, Haihao Lu, Patrick
   Jaillet, "End-to-End Learning of Correlated Operating Reserve Requirements in
   Security-Constrained Economic Dispatch", arXiv:2604.05167, https://arxiv.org/abs/2604.05167.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2604_05167.EnvelopeSensitivity
public import Papers.arxiv_2604_05167.Formulation
public import Papers.arxiv_2604_05167.ProfiledGradient

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Smoothed Gauge-Score CDF and Quantile Sensitivity

This module formalizes the smooth CDF approximation, exact radial and parameter derivatives of
the smoothed score CDF, implicit differentiation of the smoothed quantile radius, and the
smoothed single-stage profiled objective in Lean with standard axioms:

1. **Smoothing kernel and score differentiability assumptions**: `IsSmoothingKernel` (including
   its normalized arctangent instantiation `isSmoothingKernel_arctan`) and
   `HasScoreDifferentiability`, together with uniform domination and measurability lemmas for
   score gradients.
2. **Smoothed score CDF and partial derivatives**: `smoothedScoreCdf`, monotonicity, range bounds
   in `[0, 1]`, asymptotic limits at `±∞`, Lipschitz continuity, joint `C^1` regularity, strict
   positivity of the radial derivative, and exact integral formulas for the radial derivative and
   shape gradient (`hasDerivAt_smoothedScoreCdf`, `deriv_smoothedScoreCdf_eq`,
   `hasGradientAt_smoothedScoreCdf`, `gradient_smoothedScoreCdf_eq`).
3. **Smoothed quantile sensitivity and profiled gradient**: `smoothedQuantileRadius`,
   `smoothedProfiledObjective`, implicit differentiation via `hasGradientAt_sInf_monotone`
   (`hasGradientAt_smoothedQuantileRadius`, `gradient_smoothedQuantileRadius_eq`), and the
   chain-rule gradient of the smoothed profiled objective
   (`hasGradientAt_smoothedProfiledObjective_of_differentiable`,
   `hasGradientAt_smoothedProfiledObjective_of_unique_dual`).

## Main declarations

- `Papers.arxiv_2604_05167.IsSmoothingKernel`,
  `Papers.arxiv_2604_05167.isSmoothingKernel_arctan`,
  `Papers.arxiv_2604_05167.HasScoreDifferentiability`
- `Papers.arxiv_2604_05167.smoothedScoreCdf`,
  `Papers.arxiv_2604_05167.hasDerivAt_smoothedScoreCdf`,
  `Papers.arxiv_2604_05167.deriv_smoothedScoreCdf_eq`,
  `Papers.arxiv_2604_05167.hasGradientAt_smoothedScoreCdf`,
  `Papers.arxiv_2604_05167.gradient_smoothedScoreCdf_eq`
- `Papers.arxiv_2604_05167.smoothedQuantileRadius`,
  `Papers.arxiv_2604_05167.hasGradientAt_smoothedQuantileRadius`,
  `Papers.arxiv_2604_05167.gradient_smoothedQuantileRadius_eq`,
  `Papers.arxiv_2604_05167.smoothedProfiledObjective`,
  `Papers.arxiv_2604_05167.hasGradientAt_smoothedProfiledObjective_of_differentiable`,
  `Papers.arxiv_2604_05167.hasGradientAt_smoothedProfiledObjective_of_unique_dual`

## Source correspondence

- `Pre-print-2.tex`:
  - Section III.D: `smoothedScoreCdf`, `smoothedQuantileRadius`,
    `smoothedProfiledObjective`.
  - Appendix C: `IsSmoothingKernel`, `HasScoreDifferentiability`,
    `hasDerivAt_smoothedScoreCdf`, `hasGradientAt_smoothedScoreCdf`,
    `hasGradientAt_smoothedQuantileRadius`, `gradient_smoothedQuantileRadius_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_05167

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Pointwise

noncomputable section

/-! ### Section 1: Smoothing Kernel and Differentiable Score Assumptions -/

/-- A smoothing CDF kernel `Φ : ℝ → ℝ` is `C^1`, monotone nondecreasing, valued in `[0, 1]` with
limits `0` at `-∞` and `1` at `+∞`, and has a bounded, uniformly continuous, strictly positive
derivative `deriv Φ`. -/
def IsSmoothingKernel (Φ : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 Φ ∧ Monotone Φ ∧ (∀ z, 0 ≤ Φ z ∧ Φ z ≤ 1) ∧
    Tendsto Φ atBot (𝓝 0) ∧ Tendsto Φ atTop (𝓝 1) ∧
    (∃ M, ∀ z, |deriv Φ z| ≤ M) ∧ UniformContinuous (deriv Φ) ∧ ∀ z, 0 < deriv Φ z

/-- Simp and grind characterization of `IsSmoothingKernel`. -/
@[simp, grind =]
theorem isSmoothingKernel_iff {Φ : ℝ → ℝ} :
    IsSmoothingKernel Φ ↔
      ContDiff ℝ 1 Φ ∧ Monotone Φ ∧ (∀ z, 0 ≤ Φ z ∧ Φ z ≤ 1) ∧
        Tendsto Φ atBot (𝓝 0) ∧ Tendsto Φ atTop (𝓝 1) ∧
        (∃ M, ∀ z, |deriv Φ z| ≤ M) ∧ UniformContinuous (deriv Φ) ∧ ∀ z, 0 < deriv Φ z :=
  Iff.rfl

namespace IsSmoothingKernel

variable {Φ : ℝ → ℝ}

/-- A smoothing kernel is `C^1`. -/
theorem contDiff (hΦ : IsSmoothingKernel Φ) : ContDiff ℝ 1 Φ := hΦ.1
/-- A smoothing kernel is continuous. -/
theorem continuous (hΦ : IsSmoothingKernel Φ) : Continuous Φ := hΦ.1.continuous
/-- A smoothing kernel is differentiable everywhere. -/
theorem differentiable (hΦ : IsSmoothingKernel Φ) : Differentiable ℝ Φ :=
  hΦ.1.differentiable one_ne_zero
/-- A smoothing kernel is monotone nondecreasing. -/
theorem monotone (hΦ : IsSmoothingKernel Φ) : Monotone Φ := hΦ.2.1
/-- A smoothing kernel is everywhere nonnegative. -/
theorem nonneg (hΦ : IsSmoothingKernel Φ) (z : ℝ) : 0 ≤ Φ z := (hΦ.2.2.1 z).1
/-- A smoothing kernel is everywhere at most `1`. -/
theorem le_one (hΦ : IsSmoothingKernel Φ) (z : ℝ) : Φ z ≤ 1 := (hΦ.2.2.1 z).2
/-- A smoothing kernel converges to `0` at `-∞`. -/
theorem tendsto_atBot (hΦ : IsSmoothingKernel Φ) : Tendsto Φ atBot (𝓝 0) := hΦ.2.2.2.1
/-- A smoothing kernel converges to `1` at `+∞`. -/
theorem tendsto_atTop (hΦ : IsSmoothingKernel Φ) : Tendsto Φ atTop (𝓝 1) := hΦ.2.2.2.2.1
/-- The derivative of a smoothing kernel is uniformly continuous. -/
theorem uniformContinuous_deriv (hΦ : IsSmoothingKernel Φ) : UniformContinuous (deriv Φ) :=
  hΦ.2.2.2.2.2.2.1
/-- The derivative of a smoothing kernel is everywhere strictly positive. -/
theorem deriv_pos (hΦ : IsSmoothingKernel Φ) (z : ℝ) : 0 < deriv Φ z :=
  hΦ.2.2.2.2.2.2.2 z

/-- A smoothing kernel has a globally bounded derivative with strictly positive bound. -/
theorem exists_pos_deriv_bound (hΦ : IsSmoothingKernel Φ) :
    ∃ M : ℝ, 0 < M ∧ ∀ z, |deriv Φ z| ≤ M := by
  obtain ⟨M, hM⟩ := hΦ.2.2.2.2.2.1
  exact ⟨M, lt_of_lt_of_le (hΦ.deriv_pos 0) ((le_abs_self (deriv Φ 0)).trans (hM 0)), hM⟩

/-- A smoothing kernel is globally Lipschitz with any derivative bound `M ≥ 0`. -/
theorem lipschitzWith_of_deriv_le (hΦ : IsSmoothingKernel Φ) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ z, |deriv Φ z| ≤ M) : LipschitzWith ⟨M, hM0⟩ Φ :=
  lipschitzWith_of_nnNorm_deriv_le (C := (⟨M, hM0⟩ : ℝ≥0)) hΦ.differentiable fun z ↦
    show ‖deriv Φ z‖ ≤ M by simpa [Real.norm_eq_abs] using hM z

end IsSmoothingKernel

/-- The normalized arctangent kernel `z ↦ Real.arctan z / Real.pi + 1 / 2` satisfies
`IsSmoothingKernel`. -/
theorem isSmoothingKernel_arctan :
    IsSmoothingKernel (fun z : ℝ ↦ Real.arctan z / Real.pi + 1 / 2) := by
  let Φ : ℝ → ℝ := fun z ↦ Real.arctan z / Real.pi + 1 / 2
  have h_deriv : ∀ z : ℝ, deriv Φ z = (Real.pi * (1 + z ^ 2))⁻¹ := fun z ↦ by
    have hd : HasDerivAt Φ ((1 + z ^ 2)⁻¹ / Real.pi) z := by
      simpa [Φ] using ((Real.hasDerivAt_arctan z).div_const Real.pi).add_const (1 / 2 : ℝ)
    rw [hd.deriv, div_eq_inv_mul, mul_inv, mul_comm]
  refine ⟨(Real.contDiff_arctan.div_const Real.pi).add contDiff_const,
    fun z₁ z₂ hz ↦ by
      dsimp only [Φ]; linarith [div_le_div_of_nonneg_right (Real.arctan_mono hz) Real.pi_pos.le],
    fun z ↦ ?_, ?_, ?_, ⟨Real.pi⁻¹, fun z ↦ ?_⟩, ?_, fun z ↦ ?_⟩
  · dsimp only [Φ]
    have h3 : -(1 / 2 : ℝ) < Real.arctan z / Real.pi := by
      rw [lt_div_iff₀ Real.pi_pos]; linarith [Real.neg_pi_div_two_lt_arctan z]
    have h4 : Real.arctan z / Real.pi < 1 / 2 := by
      rw [div_lt_iff₀ Real.pi_pos]; linarith [Real.arctan_lt_pi_div_two z]
    exact ⟨by linarith, by linarith⟩
  · have h_lim : Tendsto Φ atBot (𝓝 (-(Real.pi / 2) / Real.pi + 1 / 2)) :=
      ((Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).div_const Real.pi).add
        tendsto_const_nhds
    have h_val : -(Real.pi / 2) / Real.pi + 1 / 2 = 0 := by field_simp [Real.pi_ne_zero]; ring
    rwa [h_val] at h_lim
  · have h_lim : Tendsto Φ atTop (𝓝 ((Real.pi / 2) / Real.pi + 1 / 2)) :=
      ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).div_const Real.pi).add
        tendsto_const_nhds
    have h_val : (Real.pi / 2) / Real.pi + 1 / 2 = 1 := by field_simp [Real.pi_ne_zero]; ring
    rwa [h_val] at h_lim
  · rw [h_deriv z, abs_of_pos (inv_pos.2 (mul_pos Real.pi_pos (by positivity)))]
    exact inv_anti₀ Real.pi_pos (by nlinarith [Real.pi_pos, sq_nonneg z])
  · rw [show deriv Φ = fun z : ℝ ↦ (Real.pi * (1 + z ^ 2))⁻¹ from funext h_deriv]
    have h_diff2 : Differentiable ℝ (fun z : ℝ ↦ (Real.pi * (1 + z ^ 2))⁻¹) :=
      (differentiable_const _ |>.mul ((differentiable_const _).add (differentiable_id.pow 2))).inv
        fun z ↦ (mul_pos Real.pi_pos (by positivity)).ne'
    let K_π : ℝ≥0 := ⟨Real.pi⁻¹, inv_nonneg.2 Real.pi_pos.le⟩
    refine (lipschitzWith_of_nnNorm_deriv_le (C := K_π) h_diff2 fun z ↦ ?_).uniformContinuous
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
    have hd2 : HasDerivAt (fun x : ℝ ↦ (Real.pi * (1 + x ^ 2))⁻¹)
        (-(Real.pi * (2 * z)) / (Real.pi * (1 + z ^ 2)) ^ 2) z := by
      have h_den : HasDerivAt (fun x : ℝ ↦ Real.pi * (1 + x ^ 2)) (Real.pi * (2 * z)) z := by
        simpa using ((hasDerivAt_pow 2 z).const_add 1).const_mul Real.pi
      exact h_den.inv (mul_pos Real.pi_pos (by positivity)).ne'
    rw [hd2.deriv, abs_div, abs_neg, abs_mul, abs_of_pos Real.pi_pos,
      abs_of_pos (sq_pos_of_pos (mul_pos Real.pi_pos (by positivity)))]
    have h2z : |2 * z| ≤ 1 + z ^ 2 := by
      rcases le_total 0 z with hz | hz
      · rw [abs_of_nonneg (by positivity)]; nlinarith [sq_nonneg (z - 1)]
      · rw [abs_of_nonpos (by linarith)]; nlinarith [sq_nonneg (z + 1)]
    rw [div_le_iff₀ (sq_pos_of_pos (mul_pos Real.pi_pos (by positivity)))]
    calc Real.pi * |2 * z| ≤ Real.pi * (1 + z ^ 2) :=
          mul_le_mul_of_nonneg_left h2z Real.pi_pos.le
      _ ≤ Real.pi⁻¹ * (Real.pi * (1 + z ^ 2)) ^ 2 := by
          have h_sq : Real.pi⁻¹ * (Real.pi * (1 + z ^ 2)) ^ 2 =
              Real.pi * (1 + z ^ 2) ^ 2 := by field_simp [Real.pi_ne_zero]
          rw [h_sq]; nlinarith [Real.pi_pos, sq_nonneg z, sq_nonneg (z ^ 2)]
  · rw [h_deriv z]; exact inv_pos.2 (mul_pos Real.pi_pos (by positivity))

/-- Score differentiability and integrable gradient domination under `P`: `θ ↦ s θ u` is `C^1`
for every `u`, `u ↦ s θ u` is measurable for every `θ`, and `‖∇_θ s(θ, u)‖ ≤ M u` `P`-a.e. for
some `P`-integrable function `M`. -/
def HasScoreDifferentiability {d p : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    (s : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  (∀ u, ContDiff ℝ 1 (fun θ ↦ s θ u)) ∧ (∀ θ, Measurable (s θ)) ∧
    ∃ M : EuclideanSpace ℝ (Fin d) → ℝ, Integrable M P ∧
      ∀ θ, ∀ᵐ u ∂P, ‖gradient (fun θ' ↦ s θ' u) θ‖ ≤ M u

/-- Simp and grind characterization of `HasScoreDifferentiability`. -/
@[simp, grind =]
theorem hasScoreDifferentiability_iff {d p : ℕ} {P : Measure (EuclideanSpace ℝ (Fin d))}
    {s : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ} :
    HasScoreDifferentiability P s ↔
      (∀ u, ContDiff ℝ 1 (fun θ ↦ s θ u)) ∧ (∀ θ, Measurable (s θ)) ∧
        ∃ M : EuclideanSpace ℝ (Fin d) → ℝ, Integrable M P ∧
          ∀ θ, ∀ᵐ u ∂P, ‖gradient (fun θ' ↦ s θ' u) θ‖ ≤ M u :=
  Iff.rfl

namespace HasScoreDifferentiability

variable {d p : ℕ} {P : Measure (EuclideanSpace ℝ (Fin d))}
  {s : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ}

/-- For every `u`, `θ ↦ s θ u` is `C^1`. -/
theorem contDiff (hs : HasScoreDifferentiability P s) (u : EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ 1 (fun θ ↦ s θ u) := hs.1 u

/-- For every `u`, `θ ↦ s θ u` is differentiable everywhere. -/
theorem differentiable (hs : HasScoreDifferentiability P s) (u : EuclideanSpace ℝ (Fin d)) :
    Differentiable ℝ (fun θ ↦ s θ u) := (hs.1 u).differentiable one_ne_zero

/-- For every `u`, `θ ↦ gradient (fun θ' ↦ s θ' u) θ` is continuous. -/
theorem continuous_gradient (hs : HasScoreDifferentiability P s) (u : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun θ ↦ gradient (fun θ' ↦ s θ' u) θ) := by
  have h_fd : Continuous (fderiv ℝ (fun θ' ↦ s θ' u)) :=
    (contDiff_one_iff_fderiv.1 (hs.1 u)).2
  have h_eq : (fun θ ↦ gradient (fun θ' ↦ s θ' u) θ) =
      fun θ ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p))).symm
        (fderiv ℝ (fun θ' ↦ s θ' u) θ) := by
    ext θ; rw [gradient]
  rw [h_eq]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p))).symm.continuous.comp h_fd

/-- For every `θ`, `u ↦ s θ u` is Borel measurable. -/
theorem measurable (hs : HasScoreDifferentiability P s) (θ : EuclideanSpace ℝ (Fin p)) :
    Measurable (s θ) := hs.2.1 θ

/-- For every `θ`, `u ↦ gradient (fun θ' ↦ s θ' u) θ` is Borel measurable. -/
theorem measurable_gradient (hs : HasScoreDifferentiability P s) (θ : EuclideanSpace ℝ (Fin p)) :
    Measurable (fun u ↦ gradient (fun θ' ↦ s θ' u) θ) := by
  have h_coord : ∀ j : Fin p,
      Measurable (fun u ↦ inner ℝ (gradient (fun θ' ↦ s θ' u) θ) (EuclideanSpace.single j 1)) := by
    intro j
    let v : EuclideanSpace ℝ (Fin p) := EuclideanSpace.single j 1
    let g : ℕ → EuclideanSpace ℝ (Fin d) → ℝ :=
      fun n u ↦ ((n : ℝ) + 1) * (s (θ + ((n : ℝ) + 1)⁻¹ • v) u - s θ u)
    have hg_meas : ∀ n : ℕ, Measurable (g n) := fun n ↦
      measurable_const.mul ((hs.measurable _).sub (hs.measurable θ))
    have hg_lim : ∀ u : EuclideanSpace ℝ (Fin d),
        Tendsto (fun n ↦ g n u) atTop (𝓝 (inner ℝ (gradient (fun θ' ↦ s θ' u) θ) v)) := by
      intro u
      have h_line : HasDerivAt (fun t : ℝ ↦ s (θ + t • v) u)
          (inner ℝ (gradient (fun θ' ↦ s θ' u) θ) v) 0 := by
        have h1 : HasFDerivAt (fun θ' ↦ s θ' u)
            (innerSL ℝ (gradient (fun θ' ↦ s θ' u) θ)) (θ + (0 : ℝ) • v) := by
          rw [zero_smul, add_zero]
          exact ((hs.differentiable u θ).hasGradientAt).hasFDerivAt
        have h2 : HasDerivAt (fun t : ℝ ↦ θ + t • v) v 0 := by
          simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add θ
        have h3 := h1.comp_hasDerivAt 0 h2
        simp only [innerSL_apply_apply] at h3
        exact h3
      let t : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
      have ht_pos : ∀ n : ℕ, 0 < t n := fun n ↦ inv_pos.2 (by positivity)
      have ht_lim : Tendsto t atTop (𝓝 0) := by
        simpa [t, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      exact ((hasDerivAt_iff_tendsto_slope.1 h_line).comp
        (tendsto_nhdsWithin_iff.2 ⟨ht_lim, Eventually.of_forall fun n ↦ (ht_pos n).ne'⟩)).congr
        fun n ↦ by
          simp only [g, t, Function.comp_apply, slope, vsub_eq_sub, sub_zero, zero_smul, add_zero,
            smul_eq_mul, inv_inv]
    exact measurable_of_tendsto_metrizable hg_meas (tendsto_pi_nhds.2 hg_lim)
  have h_sum : (fun u ↦ gradient (fun θ' ↦ s θ' u) θ) =
      fun u ↦ ∑ j : Fin p,
        inner ℝ (gradient (fun θ' ↦ s θ' u) θ) (EuclideanSpace.single j 1) •
          EuclideanSpace.single j 1 := by
    ext u i
    have h1 : inner ℝ (gradient (fun θ' ↦ s θ' u) θ) (EuclideanSpace.single i 1) =
        (gradient (fun θ' ↦ s θ' u) θ).ofLp i := by
      simp [-inner_gradient_left, EuclideanSpace.inner_single_right]
    rw [← h1]
    simp [-inner_gradient_left, EuclideanSpace.inner_single_right, Pi.single_apply]
  rw [h_sum]
  exact Finset.measurable_sum Finset.univ fun j _ ↦ (h_coord j).smul_const _

/-- Uniform-in-`θ` almost-everywhere gradient domination obtained by density of a countable subset
of `EuclideanSpace ℝ (Fin p)`. -/
theorem ae_forall_norm_gradient_le (hs : HasScoreDifferentiability P s) :
    ∃ M : EuclideanSpace ℝ (Fin d) → ℝ, Integrable M P ∧
      ∀ᵐ u ∂P, ∀ θ : EuclideanSpace ℝ (Fin p), ‖gradient (fun θ' ↦ s θ' u) θ‖ ≤ M u := by
  obtain ⟨M, hM_int, hM_bd⟩ := hs.2.2
  obtain ⟨D, hD_count, hD_dense⟩ :=
    TopologicalSpace.exists_countable_dense (EuclideanSpace ℝ (Fin p))
  have hD_ae : ∀ᵐ u ∂P, ∀ θ ∈ D, ‖gradient (fun θ' ↦ s θ' u) θ‖ ≤ M u :=
    (ae_ball_iff hD_count).2 fun θ _ ↦ hM_bd θ
  refine ⟨M, hM_int, hD_ae.mono fun u hu θ ↦ ?_⟩
  have h_closed :
      IsClosed {θ' : EuclideanSpace ℝ (Fin p) | ‖gradient (fun θ'' ↦ s θ'' u) θ'‖ ≤ M u} :=
    isClosed_le (hs.continuous_gradient u).norm continuous_const
  have h_sub : closure D ⊆ {θ' | ‖gradient (fun θ'' ↦ s θ'' u) θ'‖ ≤ M u} :=
    h_closed.closure_subset_iff.2 fun θ' hθ' ↦ hu θ' hθ'
  rw [hD_dense.closure_eq] at h_sub
  exact h_sub (mem_univ θ)

end HasScoreDifferentiability

/-! ### Section 2: Smoothed Score CDF and Derivatives -/

/-- The smoothed gauge-score cumulative distribution function
`F_{θ,ε}(r) = ∫ u, Φ ((r - s θ u) / ε) ∂P`. -/
def smoothedScoreCdf {d p : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    (s : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ)
    (Φ : ℝ → ℝ) (ε : ℝ) (θ : EuclideanSpace ℝ (Fin p)) (r : ℝ) : ℝ :=
  ∫ u, Φ ((r - s θ u) / ε) ∂P

/-- Definitional characterization of `smoothedScoreCdf`. -/
theorem smoothedScoreCdf_def {d p : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    (s : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ)
    (Φ : ℝ → ℝ) (ε : ℝ) (θ : EuclideanSpace ℝ (Fin p)) (r : ℝ) :
    smoothedScoreCdf P s Φ ε θ r = ∫ u, Φ ((r - s θ u) / ε) ∂P := rfl

/-- Helper lemma: the smoothed CDF integrand `u ↦ Φ ((r - s θ u) / ε)` is `P`-integrable on any
probability space whenever `Φ` is a smoothing kernel and `s θ` is measurable. -/
private theorem integrable_smoothed_integrand {d p : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P] {s : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ}
    {Φ : ℝ → ℝ} (hΦ : IsSmoothingKernel Φ) {θ : EuclideanSpace ℝ (Fin p)}
    (hs : Measurable (s θ)) (ε r : ℝ) :
    Integrable (fun u ↦ Φ ((r - s θ u) / ε)) P := by
  have h_meas : Measurable (fun u ↦ Φ ((r - s θ u) / ε)) :=
    hΦ.continuous.measurable.comp ((measurable_const.sub hs).div_const ε)
  exact Integrable.of_bound h_meas.aestronglyMeasurable 1
    (ae_of_all P fun u ↦ by
      rw [Real.norm_of_nonneg (hΦ.nonneg _)]
      exact hΦ.le_one _)

/-- Pointwise Lipschitz bound for `r ↦ Φ ((r - s_val) / ε)`. -/
theorem abs_kernel_shift_sub_le {Φ : ℝ → ℝ} (hΦ : IsSmoothingKernel Φ)
    {ε : ℝ} (hε : 0 < ε) {M_Φ : ℝ} (hM_Φ0 : 0 ≤ M_Φ) (hM_Φ : ∀ z, |deriv Φ z| ≤ M_Φ)
    (s_val r₁ r₂ : ℝ) :
    |Φ ((r₁ - s_val) / ε) - Φ ((r₂ - s_val) / ε)| ≤ (M_Φ / ε) * |r₁ - r₂| := by
  have h1 : |Φ ((r₁ - s_val) / ε) - Φ ((r₂ - s_val) / ε)| ≤
      M_Φ * |(r₁ - s_val) / ε - (r₂ - s_val) / ε| :=
    (hΦ.lipschitzWith_of_deriv_le hM_Φ0 hM_Φ).dist_le_mul _ _
  rw [show (r₁ - s_val) / ε - (r₂ - s_val) / ε = (r₁ - r₂) / ε by ring,
    abs_div, abs_of_pos hε] at h1
  linarith [show M_Φ * (|r₁ - r₂| / ε) = (M_Φ / ε) * |r₁ - r₂| by ring]

/-- Lipschitz bound in `r` for `smoothedScoreCdf`. -/
theorem abs_smoothedScoreCdf_sub_le {d p : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P]
    {s : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ}
    {Φ : ℝ → ℝ} (hΦ : IsSmoothingKernel Φ) {θ : EuclideanSpace ℝ (Fin p)}
    (hs : Measurable (s θ)) {ε : ℝ} (hε : 0 < ε) {M_Φ : ℝ} (hM_Φ0 : 0 ≤ M_Φ)
    (hM_Φ : ∀ z, |deriv Φ z| ≤ M_Φ) (r₁ r₂ : ℝ) :
    |smoothedScoreCdf P s Φ ε θ r₁ - smoothedScoreCdf P s Φ ε θ r₂| ≤
      (M_Φ / ε) * |r₁ - r₂| := by
  rw [smoothedScoreCdf, smoothedScoreCdf,
    ← integral_sub (integrable_smoothed_integrand P hΦ hs ε r₁)
      (integrable_smoothed_integrand P hΦ hs ε r₂)]
  calc |∫ u, (Φ ((r₁ - s θ u) / ε) - Φ ((r₂ - s θ u) / ε)) ∂P|
      ≤ ∫ u, |Φ ((r₁ - s θ u) / ε) - Φ ((r₂ - s θ u) / ε)| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ _ : EuclideanSpace ℝ (Fin d), (M_Φ / ε) * |r₁ - r₂| ∂P :=
        integral_mono ((integrable_smoothed_integrand P hΦ hs ε r₁).sub
          (integrable_smoothed_integrand P hΦ hs ε r₂)).abs (integrable_const _)
          fun u ↦ abs_kernel_shift_sub_le hΦ hε hM_Φ0 hM_Φ (s θ u) r₁ r₂
    _ = (M_Φ / ε) * |r₁ - r₂| := by simp

/-- The smoothed score CDF is everywhere nonnegative. -/
theorem smoothedScoreCdf_nonneg {d p : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    {s : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ}
    {Φ : ℝ → ℝ} (hΦ : IsSmoothingKernel Φ) (ε : ℝ) (θ : EuclideanSpace ℝ (Fin p)) (r : ℝ) :
    0 ≤ smoothedScoreCdf P s Φ ε θ r :=
  integral_nonneg fun u ↦ hΦ.nonneg ((r - s θ u) / ε)

/-- The smoothed score CDF is everywhere at most `1` under a probability measure. -/
theorem smoothedScoreCdf_le_one {d p : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P] {s : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ}
    {Φ : ℝ → ℝ} (hΦ : IsSmoothingKernel Φ) {θ : EuclideanSpace ℝ (Fin p)}
    (hs : Measurable (s θ)) (ε r : ℝ) :
    smoothedScoreCdf P s Φ ε θ r ≤ 1 := by
  calc smoothedScoreCdf P s Φ ε θ r
      ≤ ∫ _ : EuclideanSpace ℝ (Fin d), (1 : ℝ) ∂P :=
        integral_mono (integrable_smoothed_integrand P hΦ hs ε r) (integrable_const 1)
          fun _ ↦ hΦ.le_one _
    _ = 1 := by simp

/-- The smoothed score CDF is monotone nondecreasing in the radius `r` for `ε > 0`. -/
theorem smoothedScoreCdf_mono {d p : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P] {s : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ}
    {Φ : ℝ → ℝ} (hΦ : IsSmoothingKernel Φ) {θ : EuclideanSpace ℝ (Fin p)}
    (hs : Measurable (s θ)) {ε : ℝ} (hε : 0 < ε) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    smoothedScoreCdf P s Φ ε θ r₁ ≤ smoothedScoreCdf P s Φ ε θ r₂ :=
  integral_mono (integrable_smoothed_integrand P hΦ hs ε r₁)
    (integrable_smoothed_integrand P hΦ hs ε r₂) fun _ ↦
      hΦ.monotone (div_le_div_of_nonneg_right (sub_le_sub_right hr _) hε.le)

/-- For `ε > 0`, the smoothed score CDF converges to `0` as `r → -∞`. -/
theorem tendsto_smoothedScoreCdf_atBot {d p : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P] {s : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ}
    {Φ : ℝ → ℝ} (hΦ : IsSmoothingKernel Φ) {θ : EuclideanSpace ℝ (Fin p)}
    (hs : Measurable (s θ)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun r ↦ smoothedScoreCdf P s Φ ε θ r) atBot (𝓝 0) := by
  have h_lim : (0 : ℝ) = ∫ _ : EuclideanSpace ℝ (Fin d), (0 : ℝ) ∂P := by simp
  rw [h_lim]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (Eventually.of_forall fun r ↦
      (integrable_smoothed_integrand P hΦ hs ε r).aestronglyMeasurable)
    (Eventually.of_forall fun r ↦ ae_of_all P fun u ↦ by
      rw [Real.norm_of_nonneg (hΦ.nonneg _)]; exact hΦ.le_one _)
    (integrable_const 1)
    (ae_of_all P fun u ↦ hΦ.tendsto_atBot.comp
      ((tendsto_id.atBot_add (tendsto_const_nhds (x := -s θ u))).atBot_div_const hε))

/-- For `ε > 0`, the smoothed score CDF converges to `1` as `r → +∞`. -/
theorem tendsto_smoothedScoreCdf_atTop {d p : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P] {s : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ}
    {Φ : ℝ → ℝ} (hΦ : IsSmoothingKernel Φ) {θ : EuclideanSpace ℝ (Fin p)}
    (hs : Measurable (s θ)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun r ↦ smoothedScoreCdf P s Φ ε θ r) atTop (𝓝 1) := by
  have h_lim : (1 : ℝ) = ∫ _ : EuclideanSpace ℝ (Fin d), (1 : ℝ) ∂P := by simp
  rw [h_lim]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (Eventually.of_forall fun r ↦
      (integrable_smoothed_integrand P hΦ hs ε r).aestronglyMeasurable)
    (Eventually.of_forall fun r ↦ ae_of_all P fun u ↦ by
      rw [Real.norm_of_nonneg (hΦ.nonneg _)]; exact hΦ.le_one _)
    (integrable_const 1)
    (ae_of_all P fun u ↦ hΦ.tendsto_atTop.comp
      ((tendsto_id.atTop_add (tendsto_const_nhds (x := -s θ u))).atTop_div_const hε))

/-- Helper lemma: pointwise Fréchet derivative of `(θ, r) ↦ Φ ((r - s θ u) / ε)`. -/
private theorem hasFDerivAt_smoothed_atom {d p : ℕ}
    {s : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hs_diff : ∀ u, Differentiable ℝ (fun θ ↦ s θ u))
    {Φ : ℝ → ℝ} (hΦ : IsSmoothingKernel Φ) (ε : ℝ)
    (q : EuclideanSpace ℝ (Fin p) × ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun q' : EuclideanSpace ℝ (Fin p) × ℝ ↦ Φ ((q'.2 - s q'.1 u) / ε))
      ((ε⁻¹ * deriv Φ ((q.2 - s q.1 u) / ε)) •
        ((-innerSL ℝ (gradient (fun θ' ↦ s θ' u) q.1)).coprod
          (ContinuousLinearMap.id ℝ ℝ))) q := by
  have h_s : HasFDerivAt (fun q' : EuclideanSpace ℝ (Fin p) × ℝ ↦ s q'.1 u)
      ((innerSL ℝ (gradient (fun θ' ↦ s θ' u) q.1)).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin p)) ℝ)) q :=
    ((hs_diff u q.1).hasGradientAt.hasFDerivAt).comp q (hasFDerivAt_fst (𝕜 := ℝ))
  have h_r : HasFDerivAt (fun q' : EuclideanSpace ℝ (Fin p) × ℝ ↦ q'.2)
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin p)) ℝ) q :=
    hasFDerivAt_snd (𝕜 := ℝ)
  have h_arg : HasFDerivAt (fun q' : EuclideanSpace ℝ (Fin p) × ℝ ↦ (q'.2 - s q'.1 u) / ε)
      (ε⁻¹ • (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin p)) ℝ -
        (innerSL ℝ (gradient (fun θ' ↦ s θ' u) q.1)).comp
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin p)) ℝ))) q := by
    simpa [div_eq_inv_mul] using ((h_r.sub h_s).const_mul ε⁻¹)
  have h_phi : HasDerivAt Φ (deriv Φ ((q.2 - s q.1 u) / ε)) ((q.2 - s q.1 u) / ε) :=
    (hΦ.differentiable _).hasDerivAt
  refine (h_phi.comp_hasFDerivAt q h_arg).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun ⟨dθ, dr⟩ ↦ ?_
  simp only [smul_apply, sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coprod_apply, neg_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst', smul_eq_mul]
  ring

/-- Helper lemma: operator-norm bound on the joint integrand derivative. -/
private theorem norm_smoothed_atom_fderiv_le {p : ℕ}
    {Φ : ℝ → ℝ} {M_Φ : ℝ} (hM_Φ_nonneg : 0 ≤ M_Φ) (hM_Φ : ∀ z, |deriv Φ z| ≤ M_Φ)
    {ε : ℝ} (hε : 0 < ε) (z : ℝ) (g : EuclideanSpace ℝ (Fin p)) :
    ‖(ε⁻¹ * deriv Φ z) •
      ((-innerSL ℝ g).coprod (ContinuousLinearMap.id ℝ ℝ))‖ ≤
        ε⁻¹ * M_Φ * (‖g‖ + 1) := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (mul_nonneg (inv_nonneg.2 hε.le) hM_Φ_nonneg) (by positivity)) fun ⟨dθ, dr⟩ ↦ ?_
  simp only [smul_apply, ContinuousLinearMap.coprod_apply, neg_apply, innerSL_apply_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
    abs_of_pos (inv_pos.2 hε)]
  have h_lin : |-inner ℝ g dθ + dr| ≤ (‖g‖ + 1) * ‖(dθ, dr)‖ := by
    have h1 : |-inner ℝ g dθ + dr| ≤ |-inner ℝ g dθ| + |dr| := abs_add_le _ _
    have h2 : |-inner ℝ g dθ| = |inner ℝ g dθ| := abs_neg _
    have h3 : |inner ℝ g dθ| ≤ ‖g‖ * ‖dθ‖ := abs_real_inner_le_norm g dθ
    have h4 : ‖g‖ * ‖dθ‖ ≤ ‖g‖ * ‖(dθ, dr)‖ :=
      mul_le_mul_of_nonneg_left (norm_fst_le (dθ, dr)) (norm_nonneg g)
    have h5 : |dr| ≤ ‖(dθ, dr)‖ := by simp [Real.norm_eq_abs]
    linarith
  calc ε⁻¹ * |deriv Φ z| * |-inner ℝ g dθ + dr|
      ≤ (ε⁻¹ * M_Φ) * ((‖g‖ + 1) * ‖(dθ, dr)‖) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hM_Φ z) (inv_nonneg.2 hε.le)) h_lin
          (abs_nonneg _) (mul_nonneg (inv_nonneg.2 hε.le) hM_Φ_nonneg)
    _ = ε⁻¹ * M_Φ * (‖g‖ + 1) * ‖(dθ, dr)‖ := by ring

/-- Helper lemma: `g ↦ (-innerSL ℝ g).coprod (ContinuousLinearMap.id ℝ ℝ)` is continuous. -/
private lemma continuous_coprod_neg_innerSL {p : ℕ} :
    Continuous (fun g : EuclideanSpace ℝ (Fin p) ↦
      (-innerSL ℝ g).coprod (ContinuousLinearMap.id ℝ ℝ)) := by
  refine continuous_clm_apply.2 fun ⟨dθ, dr⟩ ↦ ?_
  simp only [ContinuousLinearMap.coprod_apply, neg_apply, innerSL_apply_apply,
    ContinuousLinearMap.id_apply]
  exact ((continuous_id.inner continuous_const).neg).add continuous_const

/-- Helper lemma: `P`-strong measurability of the joint integrand Fréchet derivative at `(θ, r)`. -/
private theorem aestronglyMeasurable_smoothed_atom_fderiv {d p : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d)))
    {s : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ}
    {Φ : ℝ → ℝ} (hΦ : IsSmoothingKernel Φ) (hs : HasScoreDifferentiability P s)
    (ε : ℝ) (θ : EuclideanSpace ℝ (Fin p)) (r : ℝ) :
    AEStronglyMeasurable (fun u ↦ (ε⁻¹ * deriv Φ ((r - s θ u) / ε)) •
      ((-innerSL ℝ (gradient (fun θ' ↦ s θ' u) θ)).coprod
        (ContinuousLinearMap.id ℝ ℝ))) P :=
  ((measurable_const.mul ((hΦ.uniformContinuous_deriv.continuous.measurable).comp
      ((measurable_const.sub (hs.measurable θ)).div_const ε))).smul
    (continuous_coprod_neg_innerSL.measurable.comp
      (hs.measurable_gradient θ))).aestronglyMeasurable

/-- Helper lemma: `P`-integrability of the joint integrand Fréchet derivative at `(θ, r)`. -/
private theorem integrable_smoothed_atom_fderiv {d p : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P]
    {s : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ}
    {Φ : ℝ → ℝ} (hΦ : IsSmoothingKernel Φ) (hs : HasScoreDifferentiability P s)
    {ε : ℝ} (hε : 0 < ε) (θ : EuclideanSpace ℝ (Fin p)) (r : ℝ) :
    Integrable (fun u ↦ (ε⁻¹ * deriv Φ ((r - s θ u) / ε)) •
      ((-innerSL ℝ (gradient (fun θ' ↦ s θ' u) θ)).coprod
        (ContinuousLinearMap.id ℝ ℝ))) P := by
  obtain ⟨M_Φ, hM_Φ_pos, hM_Φ⟩ := hΦ.exists_pos_deriv_bound
  obtain ⟨M_s, hM_s_int, hM_s_bd⟩ := hs.ae_forall_norm_gradient_le
  exact ((hM_s_int.add (integrable_const 1)).const_mul (ε⁻¹ * M_Φ)).mono'
    (aestronglyMeasurable_smoothed_atom_fderiv P hΦ hs ε θ r)
    (hM_s_bd.mono fun u hu ↦
      (norm_smoothed_atom_fderiv_le hM_Φ_pos.le hM_Φ hε ((r - s θ u) / ε) _).trans
        (mul_le_mul_of_nonneg_left (by have := hu θ; simp only [Pi.add_apply]; linarith)
          (mul_nonneg (inv_nonneg.2 hε.le) hM_Φ_pos.le)))

/-- Joint Fréchet differentiability of `(θ, r) ↦ smoothedScoreCdf P s Φ ε θ r` everywhere on
`EuclideanSpace ℝ (Fin p) × ℝ`. -/
theorem hasFDerivAt_smoothedScoreCdf_prod {d p : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P]
    {s : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ}
    {Φ : ℝ → ℝ} (hΦ : IsSmoothingKernel Φ) (hs : HasScoreDifferentiability P s)
    {ε : ℝ} (hε : 0 < ε) (q : EuclideanSpace ℝ (Fin p) × ℝ) :
    HasFDerivAt
      (fun q' : EuclideanSpace ℝ (Fin p) × ℝ ↦ smoothedScoreCdf P s Φ ε q'.1 q'.2)
      (∫ u, (ε⁻¹ * deriv Φ ((q.2 - s q.1 u) / ε)) •
        ((-innerSL ℝ (gradient (fun θ' ↦ s θ' u) q.1)).coprod
          (ContinuousLinearMap.id ℝ ℝ)) ∂P) q := by
  obtain ⟨M_Φ, hM_Φ_pos, hM_Φ⟩ := hΦ.exists_pos_deriv_bound
  obtain ⟨M_s, hM_s_int, hM_s_bd⟩ := hs.ae_forall_norm_gradient_le
  let F : (EuclideanSpace ℝ (Fin p) × ℝ) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun q' u ↦ Φ ((q'.2 - s q'.1 u) / ε)
  let F' : (EuclideanSpace ℝ (Fin p) × ℝ) → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin p) × ℝ) →L[ℝ] ℝ :=
    fun q' u ↦ (ε⁻¹ * deriv Φ ((q'.2 - s q'.1 u) / ε)) •
      ((-innerSL ℝ (gradient (fun θ' ↦ s θ' u) q'.1)).coprod
        (ContinuousLinearMap.id ℝ ℝ))
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (F := F) (F' := F') univ_mem
    (Eventually.of_forall fun q' ↦
      (integrable_smoothed_integrand P hΦ (hs.measurable q'.1) ε q'.2).aestronglyMeasurable)
    (integrable_smoothed_integrand P hΦ (hs.measurable q.1) ε q.2)
    (aestronglyMeasurable_smoothed_atom_fderiv P hΦ hs ε q.1 q.2)
    (hM_s_bd.mono fun u hu q' _ ↦
      (norm_smoothed_atom_fderiv_le hM_Φ_pos.le hM_Φ hε ((q'.2 - s q'.1 u) / ε) _).trans
        (mul_le_mul_of_nonneg_left (by have := hu q'.1; simp only [Pi.add_apply]; linarith)
          (mul_nonneg (inv_nonneg.2 hε.le) hM_Φ_pos.le)))
    ((hM_s_int.add (integrable_const 1)).const_mul (ε⁻¹ * M_Φ))
    (ae_of_all P fun u q' _ ↦ hasFDerivAt_smoothed_atom hs.differentiable hΦ ε q' u)

/-- Joint `C^1` smoothness of `(θ, r) ↦ smoothedScoreCdf P s Φ ε θ r` everywhere on
`EuclideanSpace ℝ (Fin p) × ℝ`. -/
theorem contDiff_smoothedScoreCdf {d p : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P]
    {s : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ}
    {Φ : ℝ → ℝ} (hΦ : IsSmoothingKernel Φ) (hs : HasScoreDifferentiability P s)
    {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ 1 (fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦ smoothedScoreCdf P s Φ ε q.1 q.2) := by
  obtain ⟨M_Φ, hM_Φ_pos, hM_Φ⟩ := hΦ.exists_pos_deriv_bound
  obtain ⟨M_s, hM_s_int, hM_s_bd⟩ := hs.ae_forall_norm_gradient_le
  have hF_fd := hasFDerivAt_smoothedScoreCdf_prod P hΦ hs hε
  rw [contDiff_one_iff_fderiv, show fderiv ℝ
      (fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦ smoothedScoreCdf P s Φ ε q.1 q.2) =
      fun q ↦ ∫ u, (ε⁻¹ * deriv Φ ((q.2 - s q.1 u) / ε)) •
        ((-innerSL ℝ (gradient (fun θ' ↦ s θ' u) q.1)).coprod
          (ContinuousLinearMap.id ℝ ℝ)) ∂P from funext fun q ↦ (hF_fd q).fderiv]
  refine ⟨fun q ↦ (hF_fd q).differentiableAt, continuous_of_dominated
    (bound := fun u ↦ ε⁻¹ * M_Φ * (M_s u + 1))
    (fun q ↦ aestronglyMeasurable_smoothed_atom_fderiv P hΦ hs ε q.1 q.2)
    (fun q ↦ hM_s_bd.mono fun u hu ↦
      (norm_smoothed_atom_fderiv_le hM_Φ_pos.le hM_Φ hε ((q.2 - s q.1 u) / ε) _).trans
        (mul_le_mul_of_nonneg_left (by linarith [hu q.1])
          (mul_nonneg (inv_nonneg.2 hε.le) hM_Φ_pos.le)))
    ((hM_s_int.add (integrable_const 1)).const_mul (ε⁻¹ * M_Φ))
    (ae_of_all P fun u ↦ (continuous_const.mul (hΦ.uniformContinuous_deriv.continuous.comp
      ((continuous_snd.sub ((hs.contDiff u).continuous.comp continuous_fst)).div_const ε))).smul
      (continuous_coprod_neg_innerSL.comp ((hs.continuous_gradient u).comp continuous_fst)))⟩

/-- Radial derivative of the smoothed score CDF (`lem:smoothed-derivatives`, part 1):
`∂_r F_{θ,ε}(r) = ε⁻¹ * ∫ u, deriv Φ ((r - s θ u) / ε) ∂P`. -/
theorem hasDerivAt_smoothedScoreCdf {d p : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P]
    {s : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ}
    {Φ : ℝ → ℝ} (hΦ : IsSmoothingKernel Φ) (hs : HasScoreDifferentiability P s)
    {ε : ℝ} (hε : 0 < ε) (θ : EuclideanSpace ℝ (Fin p)) (r : ℝ) :
    HasDerivAt (fun r' ↦ smoothedScoreCdf P s Φ ε θ r')
      (ε⁻¹ * ∫ u, deriv Φ ((r - s θ u) / ε) ∂P) r := by
  have h_fd := (hasFDerivAt_smoothedScoreCdf_prod P hΦ hs hε (θ, r)).comp r
    ((hasFDerivAt_const θ r).prodMk (hasFDerivAt_id r))
  refine h_fd.hasDerivAt.congr_deriv ?_
  have h_eval' : (∫ u, (ε⁻¹ * deriv Φ ((r - s θ u) / ε)) •
      ((-innerSL ℝ (gradient (fun θ' ↦ s θ' u) θ)).coprod
        (ContinuousLinearMap.id ℝ ℝ)) ∂P) ((0 : EuclideanSpace ℝ (Fin p)), (1 : ℝ)) =
      ∫ u, ((ε⁻¹ * deriv Φ ((r - s θ u) / ε)) •
        ((-innerSL ℝ (gradient (fun θ' ↦ s θ' u) θ)).coprod
          (ContinuousLinearMap.id ℝ ℝ))) ((0 : EuclideanSpace ℝ (Fin p)), (1 : ℝ)) ∂P :=
    (ContinuousLinearMap.integral_comp_comm
      (ContinuousLinearMap.apply ℝ ℝ ((0 : EuclideanSpace ℝ (Fin p)), (1 : ℝ)))
      (integrable_smoothed_atom_fderiv P hΦ hs hε θ r)).symm
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    zero_apply, ContinuousLinearMap.id_apply]
  rw [h_eval']
  simp only [smul_apply, ContinuousLinearMap.coprod_apply, map_zero,
    ContinuousLinearMap.id_apply, zero_add, smul_eq_mul, mul_one, integral_const_mul]

/-- Exact formula for `deriv (fun r' ↦ smoothedScoreCdf P s Φ ε θ r') r`. -/
theorem deriv_smoothedScoreCdf_eq {d p : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P]
    {s : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ}
    {Φ : ℝ → ℝ} (hΦ : IsSmoothingKernel Φ) (hs : HasScoreDifferentiability P s)
    {ε : ℝ} (hε : 0 < ε) (θ : EuclideanSpace ℝ (Fin p)) (r : ℝ) :
    deriv (fun r' ↦ smoothedScoreCdf P s Φ ε θ r') r =
      ε⁻¹ * ∫ u, deriv Φ ((r - s θ u) / ε) ∂P :=
  (hasDerivAt_smoothedScoreCdf P hΦ hs hε θ r).deriv

/-- Strict positivity of the radial derivative `∂_r F_{θ,ε}(r)` everywhere on `ℝ`. -/
theorem deriv_smoothedScoreCdf_pos {d p : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P]
    {s : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ}
    {Φ : ℝ → ℝ} (hΦ : IsSmoothingKernel Φ) (hs : HasScoreDifferentiability P s)
    {ε : ℝ} (hε : 0 < ε) (θ : EuclideanSpace ℝ (Fin p)) (r : ℝ) :
    0 < deriv (fun r' ↦ smoothedScoreCdf P s Φ ε θ r') r := by
  rw [deriv_smoothedScoreCdf_eq P hΦ hs hε θ r]
  refine mul_pos (inv_pos.2 hε) ?_
  obtain ⟨M_Φ, _, hM_Φ⟩ := hΦ.exists_pos_deriv_bound
  have h_meas : Measurable (fun u ↦ deriv Φ ((r - s θ u) / ε)) :=
    (hΦ.uniformContinuous_deriv.continuous.measurable).comp
      ((measurable_const.sub (hs.measurable θ)).div_const ε)
  have h_int : Integrable (fun u ↦ deriv Φ ((r - s θ u) / ε)) P :=
    Integrable.of_bound h_meas.aestronglyMeasurable M_Φ
      (ae_of_all P fun u ↦ by rw [Real.norm_eq_abs]; exact hM_Φ _)
  rw [integral_pos_iff_support_of_nonneg (fun u ↦ (hΦ.deriv_pos _).le) h_int]
  have h_supp : Function.support (fun u ↦ deriv Φ ((r - s θ u) / ε)) = Set.univ := by
    ext u; simp [(hΦ.deriv_pos _).ne']
  rw [h_supp, measure_univ]; exact one_pos

/-- Strict monotonicity of `r ↦ smoothedScoreCdf P s Φ ε θ r` on `ℝ`. -/
theorem strictMono_smoothedScoreCdf {d p : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P]
    {s : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ}
    {Φ : ℝ → ℝ} (hΦ : IsSmoothingKernel Φ) (hs : HasScoreDifferentiability P s)
    {ε : ℝ} (hε : 0 < ε) (θ : EuclideanSpace ℝ (Fin p)) :
    StrictMono (fun r ↦ smoothedScoreCdf P s Φ ε θ r) :=
  strictMono_of_deriv_pos fun r ↦ deriv_smoothedScoreCdf_pos P hΦ hs hε θ r

/-- Shape gradient of the smoothed score CDF (`lem:smoothed-derivatives`, part 2):
`∇_θ F_{θ,ε}(r) = -ε⁻¹ • ∫ u, deriv Φ ((r - s θ u) / ε) • gradient (fun θ' ↦ s θ' u) θ ∂P`. -/
theorem hasGradientAt_smoothedScoreCdf {d p : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P]
    {s : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ}
    {Φ : ℝ → ℝ} (hΦ : IsSmoothingKernel Φ) (hs : HasScoreDifferentiability P s)
    {ε : ℝ} (hε : 0 < ε) (θ : EuclideanSpace ℝ (Fin p)) (r : ℝ) :
    HasGradientAt (fun θ' ↦ smoothedScoreCdf P s Φ ε θ' r)
      (-ε⁻¹ • ∫ u, deriv Φ ((r - s θ u) / ε) • gradient (fun θ' ↦ s θ' u) θ ∂P) θ := by
  obtain ⟨M_Φ, hM_Φ_pos, hM_Φ⟩ := hΦ.exists_pos_deriv_bound
  obtain ⟨M_s, hM_s_int, hM_s_bd⟩ := hs.ae_forall_norm_gradient_le
  have h_inner : HasFDerivAt (fun θ' : EuclideanSpace ℝ (Fin p) ↦ (θ', r))
      ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin p))).prod 0) θ :=
    (hasFDerivAt_id θ).prodMk (hasFDerivAt_const r θ)
  have h_fd := HasFDerivAt.comp (g := fun q' : EuclideanSpace ℝ (Fin p) × ℝ ↦
      smoothedScoreCdf P s Φ ε q'.1 q'.2) θ
    (hasFDerivAt_smoothedScoreCdf_prod P hΦ hs hε (θ, r)) h_inner
  have h_int_vec : Integrable
      (fun u ↦ deriv Φ ((r - s θ u) / ε) • gradient (fun θ' ↦ s θ' u) θ) P := by
    have h_meas : AEStronglyMeasurable
        (fun u ↦ deriv Φ ((r - s θ u) / ε) • gradient (fun θ' ↦ s θ' u) θ) P :=
      (((hΦ.uniformContinuous_deriv.continuous.measurable).comp
        ((measurable_const.sub (hs.measurable θ)).div_const ε)).smul
        (hs.measurable_gradient θ)).aestronglyMeasurable
    exact (hM_s_int.const_mul M_Φ).mono' h_meas (hM_s_bd.mono fun u hu ↦ by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hM_Φ _) (hu θ) (norm_nonneg _) hM_Φ_pos.le)
  rw [hasGradientAt_iff_hasFDerivAt]
  refine h_fd.congr_fderiv (ContinuousLinearMap.ext fun dθ ↦ ?_)
  have h_eval' : (∫ u, (ε⁻¹ * deriv Φ ((r - s θ u) / ε)) •
      ((-innerSL ℝ (gradient (fun θ' ↦ s θ' u) θ)).coprod
        (ContinuousLinearMap.id ℝ ℝ)) ∂P) (dθ, (0 : ℝ)) =
      ∫ u, ((ε⁻¹ * deriv Φ ((r - s θ u) / ε)) •
        ((-innerSL ℝ (gradient (fun θ' ↦ s θ' u) θ)).coprod
          (ContinuousLinearMap.id ℝ ℝ))) (dθ, (0 : ℝ)) ∂P :=
    (ContinuousLinearMap.integral_comp_comm
      (ContinuousLinearMap.apply ℝ ℝ (dθ, (0 : ℝ)))
      (integrable_smoothed_atom_fderiv P hΦ hs hε θ r)).symm
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, zero_apply, InnerProductSpace.toDual_apply_apply]
  have h_inner_int : inner ℝ dθ
      (∫ u, deriv Φ ((r - s θ u) / ε) • gradient (fun θ' ↦ s θ' u) θ ∂P) =
      ∫ u, inner ℝ dθ (deriv Φ ((r - s θ u) / ε) • gradient (fun θ' ↦ s θ' u) θ) ∂P := by
    simpa only [innerSL_apply_apply] using
      (ContinuousLinearMap.integral_comp_comm (innerSL ℝ dθ) h_int_vec).symm
  rw [h_eval', real_inner_smul_left]; conv_rhs => rw [real_inner_comm]
  rw [h_inner_int]
  simp only [smul_apply, ContinuousLinearMap.coprod_apply, neg_apply, innerSL_apply_apply,
    ContinuousLinearMap.id_apply, add_zero, smul_eq_mul, real_inner_smul_right,
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all P fun u ↦ ?_)
  dsimp only; rw [real_inner_comm dθ]; ring

/-- Exact formula for `gradient (fun θ' ↦ smoothedScoreCdf P s Φ ε θ' r) θ`. -/
theorem gradient_smoothedScoreCdf_eq {d p : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P]
    {s : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ}
    {Φ : ℝ → ℝ} (hΦ : IsSmoothingKernel Φ) (hs : HasScoreDifferentiability P s)
    {ε : ℝ} (hε : 0 < ε) (θ : EuclideanSpace ℝ (Fin p)) (r : ℝ) :
    gradient (fun θ' ↦ smoothedScoreCdf P s Φ ε θ' r) θ =
      -ε⁻¹ • ∫ u, deriv Φ ((r - s θ u) / ε) • gradient (fun θ' ↦ s θ' u) θ ∂P :=
  (hasGradientAt_smoothedScoreCdf P hΦ hs hε θ r).gradient

/-! ### Section 3: Smoothed Quantile Sensitivity and Profiled Gradient -/

/-- The smoothed `τ`-quantile radius
`ρ_{P,ε}(θ) = inf {r : ℝ | τ ≤ smoothedScoreCdf P s Φ ε θ r}`. -/
def smoothedQuantileRadius {d p : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    (s : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ)
    (Φ : ℝ → ℝ) (ε τ : ℝ) (θ : EuclideanSpace ℝ (Fin p)) : ℝ :=
  sInf {r : ℝ | τ ≤ smoothedScoreCdf P s Φ ε θ r}

/-- For any continuous function `F : ℝ → ℝ` with `{r | τ ≤ F r}` nonempty and bounded below,
`F (sInf {r | τ ≤ F r}) = τ`. -/
theorem apply_sInf_eq_of_continuous {F : ℝ → ℝ} {τ : ℝ}
    (hne : {r : ℝ | τ ≤ F r}.Nonempty) (hbdd : BddBelow {r : ℝ | τ ≤ F r})
    (hcont : ContinuousAt F (sInf {r : ℝ | τ ≤ F r})) :
    F (sInf {r : ℝ | τ ≤ F r}) = τ := by
  let ρ : ℝ := sInf {r : ℝ | τ ≤ F r}
  have h_ge : τ ≤ F ρ := by
    have h_ex : ∀ n : ℕ, ∃ r ∈ {r : ℝ | τ ≤ F r}, r < ρ + 1 / ((n : ℝ) + 1) :=
      fun n ↦ exists_lt_of_csInf_lt hne (lt_add_of_pos_right ρ (one_div_pos.2 (by positivity)))
    choose r hr_mem hr_lt using h_ex
    have hr_tendsto : Tendsto r atTop (𝓝 ρ) := by
      refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun n ↦ ?_) tendsto_one_div_add_atTop_nhds_zero_nat)
      rw [Real.norm_of_nonneg (sub_nonneg.2 (csInf_le hbdd (hr_mem n)))]; linarith [hr_lt n]
    exact ge_of_tendsto (hcont.tendsto.comp hr_tendsto) (Eventually.of_forall hr_mem)
  have h_le : F ρ ≤ τ := by
    by_contra hlt; push Not at hlt
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.eventually_nhds_iff.1
      (Metric.tendsto_nhds.1 hcont.tendsto (F ρ - τ) (sub_pos.2 hlt))
    have h_dist : dist (ρ - δ / 2) ρ < δ := by
      rw [Real.dist_eq, show ρ - δ / 2 - ρ = -(δ / 2) by ring, abs_neg,
        abs_of_pos (half_pos hδ_pos)]
      exact half_lt_self hδ_pos
    have h_abs := Real.dist_eq (F (ρ - δ / 2)) (F ρ) ▸ hδ_ball h_dist
    have h_mem : ρ - δ / 2 ∈ {r : ℝ | τ ≤ F r} := by
      change τ ≤ F (ρ - δ / 2); linarith [(abs_lt.1 h_abs).1]
    linarith [csInf_le hbdd h_mem]
  exact le_antisymm h_le h_ge

/-- Helper lemma: for `τ < 1`, `{r : ℝ | τ ≤ smoothedScoreCdf P s Φ ε θ r}` is nonempty. -/
private theorem smoothedScoreCdf_set_nonempty {d p : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P]
    {s : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ}
    {Φ : ℝ → ℝ} (hΦ : IsSmoothingKernel Φ) {θ : EuclideanSpace ℝ (Fin p)}
    (hs : Measurable (s θ)) {ε τ : ℝ} (hε : 0 < ε) (hτ₁ : τ < 1) :
    {r : ℝ | τ ≤ smoothedScoreCdf P s Φ ε θ r}.Nonempty := by
  obtain ⟨R, hR⟩ := eventually_atTop.1
    (tendsto_smoothedScoreCdf_atTop P hΦ hs hε (Ioi_mem_nhds hτ₁))
  exact ⟨R, (hR R le_rfl).le⟩

/-- Helper lemma: for `0 < τ`, `{r : ℝ | τ ≤ smoothedScoreCdf P s Φ ε θ r}` is bounded below. -/
private theorem smoothedScoreCdf_set_bddBelow {d p : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P]
    {s : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ}
    {Φ : ℝ → ℝ} (hΦ : IsSmoothingKernel Φ) {θ : EuclideanSpace ℝ (Fin p)}
    (hs : Measurable (s θ)) {ε τ : ℝ} (hε : 0 < ε) (hτ₀ : 0 < τ) :
    BddBelow {r : ℝ | τ ≤ smoothedScoreCdf P s Φ ε θ r} := by
  obtain ⟨L, hL⟩ := eventually_atBot.1
    (tendsto_smoothedScoreCdf_atBot P hΦ hs hε (Iio_mem_nhds hτ₀))
  refine ⟨L, fun r hr ↦ ?_⟩
  by_contra hlt; push Not at hlt
  have h_mono := smoothedScoreCdf_mono P hΦ hs hε hlt.le
  have hL_lt : smoothedScoreCdf P s Φ ε θ L < τ := hL L le_rfl
  change τ ≤ smoothedScoreCdf P s Φ ε θ r at hr
  linarith

/-- Continuity of `r ↦ smoothedScoreCdf P s Φ ε θ r` implies that the smoothed CDF attains
`τ` at `smoothedQuantileRadius P s Φ ε τ θ`. -/
theorem smoothedScoreCdf_smoothedQuantileRadius_eq {d p : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P]
    {s : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ}
    {Φ : ℝ → ℝ} (hΦ : IsSmoothingKernel Φ) (hs : HasScoreDifferentiability P s)
    {ε τ : ℝ} (hε : 0 < ε) (hτ₀ : 0 < τ) (hτ₁ : τ < 1)
    (θ : EuclideanSpace ℝ (Fin p)) :
    smoothedScoreCdf P s Φ ε θ (smoothedQuantileRadius P s Φ ε τ θ) = τ :=
  apply_sInf_eq_of_continuous
    (smoothedScoreCdf_set_nonempty P hΦ (hs.measurable θ) hε hτ₁)
    (smoothedScoreCdf_set_bddBelow P hΦ (hs.measurable θ) hε hτ₀)
    (hasDerivAt_smoothedScoreCdf P hΦ hs hε θ _).continuousAt

/-- **Smoothed quantile sensitivity** (`lem:smoothed-quantile-deriv`, `eq:rhoeps-deriv`):
`∇_θ ρ_{P,ε}(θ) = (∫ u, deriv Φ ((ρ - s θ u) / ε) ∂P)⁻¹ •`
`  ∫ u, deriv Φ ((ρ - s θ u) / ε) • ∇_θ s(θ, u) ∂P`. -/
theorem hasGradientAt_smoothedQuantileRadius {d p : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P]
    {s : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ}
    {Φ : ℝ → ℝ} (hΦ : IsSmoothingKernel Φ) (hs : HasScoreDifferentiability P s)
    {ε τ : ℝ} (hε : 0 < ε) (hτ₀ : 0 < τ) (hτ₁ : τ < 1)
    (θ : EuclideanSpace ℝ (Fin p)) :
    HasGradientAt (smoothedQuantileRadius P s Φ ε τ)
      ((∫ u, deriv Φ ((smoothedQuantileRadius P s Φ ε τ θ - s θ u) / ε) ∂P)⁻¹ •
        ∫ u, deriv Φ ((smoothedQuantileRadius P s Φ ε τ θ - s θ u) / ε) •
          gradient (fun θ' ↦ s θ' u) θ ∂P) θ := by
  let ρ : ℝ := smoothedQuantileRadius P s Φ ε τ θ
  have h_grad := hasGradientAt_sInf_monotone
    (F := fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦ smoothedScoreCdf P s Φ ε q.1 q.2)
    (fun θ' _ _ hr ↦ smoothedScoreCdf_mono P hΦ (hs.measurable θ') hε hr)
    (smoothedScoreCdf_set_nonempty P hΦ (hs.measurable θ) hε hτ₁)
    (smoothedScoreCdf_set_bddBelow P hΦ (hs.measurable θ) hε hτ₀)
    (contDiff_smoothedScoreCdf P hΦ hs hε).contDiffAt
    (deriv_smoothedScoreCdf_pos P hΦ hs hε θ ρ)
  convert h_grad using 1
  · rfl
  · change _ =
        -(deriv (fun r' ↦ smoothedScoreCdf P s Φ ε θ r') ρ)⁻¹ •
          gradient (fun θ' ↦ smoothedScoreCdf P s Φ ε θ' ρ) θ
    rw [deriv_smoothedScoreCdf_eq P hΦ hs hε θ ρ, gradient_smoothedScoreCdf_eq P hΦ hs hε θ ρ,
      smul_smul, mul_inv, inv_inv]
    congr 1
    refine (calc -(ε * (∫ u, deriv Φ ((ρ - s θ u) / ε) ∂P)⁻¹) * -ε⁻¹
        = (∫ u, deriv Φ ((ρ - s θ u) / ε) ∂P)⁻¹ * (ε * ε⁻¹) := by ring
      _ = (∫ u, deriv Φ ((ρ - s θ u) / ε) ∂P)⁻¹ := by
          rw [mul_inv_cancel₀ hε.ne', mul_one]).symm

/-- Exact formula for `gradient (smoothedQuantileRadius P s Φ ε τ) θ`. -/
theorem gradient_smoothedQuantileRadius_eq {d p : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P]
    {s : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ}
    {Φ : ℝ → ℝ} (hΦ : IsSmoothingKernel Φ) (hs : HasScoreDifferentiability P s)
    {ε τ : ℝ} (hε : 0 < ε) (hτ₀ : 0 < τ) (hτ₁ : τ < 1)
    (θ : EuclideanSpace ℝ (Fin p)) :
    gradient (smoothedQuantileRadius P s Φ ε τ) θ =
      (∫ u, deriv Φ ((smoothedQuantileRadius P s Φ ε τ θ - s θ u) / ε) ∂P)⁻¹ •
        ∫ u, deriv Φ ((smoothedQuantileRadius P s Φ ε τ θ - s θ u) / ε) •
          gradient (fun θ' ↦ s θ' u) θ ∂P :=
  (hasGradientAt_smoothedQuantileRadius P hΦ hs hε hτ₀ hτ₁ θ).gradient

/-- The smoothed single-stage profiled objective
`J_{P,ε}(θ) = (robustValue X f a w b (C θ) (smoothedQuantileRadius P s Φ ε τ θ)).toReal`. -/
def smoothedProfiledObjective {d p n_x m : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    (X : Set (EuclideanSpace ℝ (Fin n_x))) (f : EuclideanSpace ℝ (Fin n_x) → WithTop ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin n_x) → ℝ)
    (w : Fin m → EuclideanSpace ℝ (Fin d)) (b : Fin m → ℝ)
    (C : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin d)))
    (s : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ)
    (Φ : ℝ → ℝ) (ε τ : ℝ) (θ : EuclideanSpace ℝ (Fin p)) : ℝ :=
  (robustValue X f a w b (C θ) (smoothedQuantileRadius P s Φ ε τ θ)).toReal

/-- Gradient of the smoothed profiled objective `J_{P,ε}(θ)` when the robust value function `V`
is differentiable at `(θ, smoothedQuantileRadius P s Φ ε τ θ)`. -/
theorem hasGradientAt_smoothedProfiledObjective_of_differentiable {d p n_x m : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P]
    {X : Set (EuclideanSpace ℝ (Fin n_x))} {f : EuclideanSpace ℝ (Fin n_x) → WithTop ℝ}
    {a : Fin m → EuclideanSpace ℝ (Fin n_x) → ℝ}
    {w : Fin m → EuclideanSpace ℝ (Fin d)} {b : Fin m → ℝ}
    {Θ : Set (EuclideanSpace ℝ (Fin p))}
    {C : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin d))}
    {s : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ}
    {Φ : ℝ → ℝ} {ε τ : ℝ} {θ : EuclideanSpace ℝ (Fin p)} {μStar : Fin m → ℝ}
    (hθ : θ ∈ interior Θ) (hC : ∀ θ' ∈ Θ, Convex.IsOriginConvexBody (C θ'))
    (hΦ : IsSmoothingKernel Φ) (hs : HasScoreDifferentiability P s)
    (hε : 0 < ε) (hτ₀ : 0 < τ) (hτ₁ : τ < 1)
    (hρ_pos : 0 < smoothedQuantileRadius P s Φ ε τ θ)
    (hX : Convex ℝ X)
    (hf : Convex ℝ {p : EuclideanSpace ℝ (Fin n_x) × ℝ | f p.1 ≤ (p.2 : WithTop ℝ)})
    (ha : ∀ j, ConvexOn ℝ X (a j))
    (hslater : HasSlaterCondition X f a w b (C θ) (smoothedQuantileRadius P s Φ ε τ θ))
    (hsmooth : HasSupportSmoothness Θ C w)
    (hμ : μStar ∈ dualOptimizerSet X f a w b (C θ) (smoothedQuantileRadius P s Φ ε τ θ))
    (hdiff : DifferentiableAt ℝ
      (fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦
        (robustValue X f a w b (C q.1) q.2).toReal)
      (θ, smoothedQuantileRadius P s Φ ε τ θ)) :
    HasGradientAt (smoothedProfiledObjective P X f a w b C s Φ ε τ)
      (envelopeShapeGrad C w θ (smoothedQuantileRadius P s Φ ε τ θ) μStar +
        envelopeRadiusGrad C w θ μStar •
          ((∫ u, deriv Φ ((smoothedQuantileRadius P s Φ ε τ θ - s θ u) / ε) ∂P)⁻¹ •
            ∫ u, deriv Φ ((smoothedQuantileRadius P s Φ ε τ θ - s θ u) / ε) •
              gradient (fun θ' ↦ s θ' u) θ ∂P)) θ := by
  let ρ : ℝ := smoothedQuantileRadius P s Φ ε τ θ
  have hV_fderiv := hasFDerivAt_robustValue_of_differentiable hθ hC hρ_pos hX hf ha hslater
    hsmooth hμ hdiff
  let g_ρ : EuclideanSpace ℝ (Fin p) :=
    (∫ u, deriv Φ ((ρ - s θ u) / ε) ∂P)⁻¹ •
      ∫ u, deriv Φ ((ρ - s θ u) / ε) • gradient (fun θ' ↦ s θ' u) θ ∂P
  have h_gamma :
      HasFDerivAt (fun θ' : EuclideanSpace ℝ (Fin p) ↦ (θ', smoothedQuantileRadius P s Φ ε τ θ'))
        ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin p))).prod (innerSL ℝ g_ρ)) θ :=
    (hasFDerivAt_id θ).prodMk
      (hasGradientAt_smoothedQuantileRadius P hΦ hs hε hτ₀ hτ₁ θ).hasFDerivAt
  rw [hasGradientAt_iff_hasFDerivAt]
  change HasFDerivAt
    (fun θ' ↦ (robustValue X f a w b (C θ') (smoothedQuantileRadius P s Φ ε τ θ')).toReal) _ θ
  refine (hV_fderiv.comp θ h_gamma).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun dθ ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.coprod_apply, innerSL_apply_apply,
    smul_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply]
  dsimp only [g_ρ, ρ]
  simp only [inner_add_left, real_inner_smul_left]

/-- Gradient of the smoothed profiled objective `J_{P,ε}(θ)` under uniqueness of the dual
optimizer `μStar`. -/
theorem hasGradientAt_smoothedProfiledObjective_of_unique_dual {d p n_x m : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P]
    {X : Set (EuclideanSpace ℝ (Fin n_x))} {f : EuclideanSpace ℝ (Fin n_x) → WithTop ℝ}
    {a : Fin m → EuclideanSpace ℝ (Fin n_x) → ℝ}
    {w : Fin m → EuclideanSpace ℝ (Fin d)} {b : Fin m → ℝ}
    {Θ : Set (EuclideanSpace ℝ (Fin p))}
    {C : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin d))}
    {s : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ}
    {Φ : ℝ → ℝ} {ε τ : ℝ} {θ : EuclideanSpace ℝ (Fin p)} {μStar : Fin m → ℝ}
    (hθ : θ ∈ interior Θ) (hC : ∀ θ' ∈ Θ, Convex.IsOriginConvexBody (C θ'))
    (hΦ : IsSmoothingKernel Φ) (hs : HasScoreDifferentiability P s)
    (hε : 0 < ε) (hτ₀ : 0 < τ) (hτ₁ : τ < 1)
    (hρ_pos : 0 < smoothedQuantileRadius P s Φ ε τ θ)
    (hX : Convex ℝ X)
    (hf : Convex ℝ {p : EuclideanSpace ℝ (Fin n_x) × ℝ | f p.1 ≤ (p.2 : WithTop ℝ)})
    (ha : ∀ j, ConvexOn ℝ X (a j))
    (hslater : HasSlaterCondition X f a w b (C θ) (smoothedQuantileRadius P s Φ ε τ θ))
    (hsmooth : HasSupportSmoothness Θ C w)
    (hμ : μStar ∈ dualOptimizerSet X f a w b (C θ) (smoothedQuantileRadius P s Φ ε τ θ))
    (huniq : Subsingleton (dualOptimizerSet X f a w b (C θ) (smoothedQuantileRadius P s Φ ε τ θ))) :
    HasGradientAt (smoothedProfiledObjective P X f a w b C s Φ ε τ)
      (envelopeShapeGrad C w θ (smoothedQuantileRadius P s Φ ε τ θ) μStar +
        envelopeRadiusGrad C w θ μStar •
          ((∫ u, deriv Φ ((smoothedQuantileRadius P s Φ ε τ θ - s θ u) / ε) ∂P)⁻¹ •
            ∫ u, deriv Φ ((smoothedQuantileRadius P s Φ ε τ θ - s θ u) / ε) •
              gradient (fun θ' ↦ s θ' u) θ ∂P)) θ :=
  hasGradientAt_smoothedProfiledObjective_of_differentiable P hθ hC hΦ hs hε hτ₀ hτ₁ hρ_pos
    hX hf ha hslater hsmooth hμ
    (hasFDerivAt_robustValue_of_unique_dual hθ hC hρ_pos hX hf ha hslater hsmooth hμ
      huniq).differentiableAt

end

end Papers.arxiv_2604_05167
