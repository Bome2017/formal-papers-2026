module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yihan Zhang,
"Capacity of Uniform Noise Channels Under Average Input Power Constraints",
arXiv:2607.14352 (v1), https://arxiv.org/abs/2607.14352.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2607_14352.MomentFunction

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Asymptotics and Inversion of the Moment Function $Q_v$

This module develops the boundary asymptotics and unique inversion of the second-moment function
$Q_v(\lambda)$ associated with the capacity-achieving output distribution of the additive uniform
noise channel $Y = X + Z_v$ ($Z_v \sim \mathrm{Unif}([-v, v))$):

1. **High-$\lambda$ asymptotics ($\lambda \to \infty$)**:
   pointwise convergence $\Omega_{\lambda, v}(s) / \Theta_{\lambda, v}(s) \to s^2$ on $(-v, v)$,
   dominated convergence $\lim_{\lambda \to \infty} Q_v(\lambda) = v^2 / 3$, and the strict
   lower bound $v^2 / 3 < Q_v(\lambda)$ for all $\lambda > 0$.
2. **Poisson summation cosine series and low-$\lambda$ asymptotics ($\lambda \downarrow 0$)**:
   the Fourier/cosine series expansion of $\Theta_{\lambda, v}(s)$, quantitative remainder bounds
   for $q_\lambda = \exp(-\pi^2 / (4\lambda v^2)) \le 1/8$, and
   $\lim_{\lambda \downarrow 0} Q_v(\lambda) = +\infty$.
3. **Unique inversion of $Q_v(\lambda) = u + v^2 / 3$**:
   exact range $Q_v((0, \infty)) = (v^2 / 3, \infty)$, existence and uniqueness of the Lagrange
   multiplier `optimalLambda u v` for $u, v > 0$, and its characterizing API.

## Main declarations

- `Papers.«arxiv-2607.14352».sq_le_omega_div_theta`,
  `Papers.«arxiv-2607.14352».tendsto_omega_div_theta_atTop`,
  `Papers.«arxiv-2607.14352».tendsto_uniformChannelQ_atTop`,
  `Papers.«arxiv-2607.14352».lt_uniformChannelQ`.
- `Papers.«arxiv-2607.14352».uniformChannelTheta_eq_cosineSeries`,
  `Papers.«arxiv-2607.14352».abs_cosineSeries_tail_le_half`,
  `Papers.«arxiv-2607.14352».one_add_cosineSeries_tail_mem_Icc`,
  `Papers.«arxiv-2607.14352».hasDerivAt_cosineSeries_tail_left`,
  `Papers.«arxiv-2607.14352».abs_deriv_cosineSeries_tail_le`,
  `Papers.«arxiv-2607.14352».tendsto_uniformChannelQ_nhdsWithin_zero`.
- `Papers.«arxiv-2607.14352».image_uniformChannelQ_Ioi`,
  `Papers.«arxiv-2607.14352».existsUnique_uniformChannelQ_eq`,
  `Papers.«arxiv-2607.14352».existsUnique_uniformChannelQ_eq_add`,
  `Papers.«arxiv-2607.14352».optimalLambda`,
  `Papers.«arxiv-2607.14352».optimalLambda_def`,
  `Papers.«arxiv-2607.14352».optimalLambda_pos`,
  `Papers.«arxiv-2607.14352».uniformChannelQ_optimalLambda`,
  `Papers.«arxiv-2607.14352».eq_optimalLambda_of_uniformChannelQ_eq`,
  `Papers.«arxiv-2607.14352».uniformChannelQ_eq_add_iff`.

## Source correspondence

- `main.tex`, `\label{lem:Q}` ($\lambda \to \infty$ limit):
  `Papers.«arxiv-2607.14352».tendsto_uniformChannelQ_atTop`,
  `Papers.«arxiv-2607.14352».lt_uniformChannelQ`.
- `main.tex`, `\label{eqn:Theta_TODO}`, `\label{eqn:R}`,
  `\label{eqn:R'}`, and `\label{lem:Q}` ($\lambda \downarrow 0$ limit):
  `Papers.«arxiv-2607.14352».uniformChannelTheta_eq_cosineSeries`,
  `Papers.«arxiv-2607.14352».abs_cosineSeries_tail_le_half`,
  `Papers.«arxiv-2607.14352».one_add_cosineSeries_tail_mem_Icc`,
  `Papers.«arxiv-2607.14352».hasDerivAt_cosineSeries_tail_left`,
  `Papers.«arxiv-2607.14352».abs_deriv_cosineSeries_tail_le`,
  `Papers.«arxiv-2607.14352».tendsto_uniformChannelQ_nhdsWithin_zero`.
- `main.tex`, `\label{eqn:lambda}`:
  `Papers.«arxiv-2607.14352».image_uniformChannelQ_Ioi`,
  `Papers.«arxiv-2607.14352».existsUnique_uniformChannelQ_eq`,
  `Papers.«arxiv-2607.14352».existsUnique_uniformChannelQ_eq_add`,
  `Papers.«arxiv-2607.14352».optimalLambda`,
  `Papers.«arxiv-2607.14352».optimalLambda_pos`,
  `Papers.«arxiv-2607.14352».uniformChannelQ_optimalLambda`,
  `Papers.«arxiv-2607.14352».eq_optimalLambda_of_uniformChannelQ_eq`.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_14352

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Topology

/-! ### 1. High-$\lambda$ Asymptotics ($\lambda \to \infty$) -/

section LimitAtTop

private theorem sq_le_add_two_mul_sq {v s : ℝ} (hs : s ∈ Set.Icc (-v) v) (k : ℤ) :
    s ^ 2 ≤ (s + 2 * (k : ℝ) * v) ^ 2 := by
  rcases Int.lt_trichotomy k 0 with hk | rfl | hk
  · have hk1 : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk
    have hv_nonneg : 0 ≤ v := by linarith [hs.1, hs.2]
    have h1 : s + 2 * (k : ℝ) * v ≤ -v := by nlinarith [hs.2, hk1, hv_nonneg]
    nlinarith [hs.1, hs.2, h1]
  · simp
  · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hk
    have hv_nonneg : 0 ≤ v := by linarith [hs.1, hs.2]
    have h1 : v ≤ s + 2 * (k : ℝ) * v := by nlinarith [hs.1, hk1, hv_nonneg]
    nlinarith [hs.1, hs.2, h1]

/-- For $v > 0$, $\lambda > 0$, and $s \in [-v, v]$,
$s^2 \le \Omega_{\lambda, v}(s) / \Theta_{\lambda, v}(s)$. -/
theorem sq_le_omega_div_theta {lam v s : ℝ} (hlam : 0 < lam) (hv : 0 < v)
    (hs : s ∈ Set.Icc (-v) v) :
    s ^ 2 ≤ uniformChannelOmega lam v s / uniformChannelTheta lam v s := by
  have hθ : 0 < uniformChannelTheta lam v s := uniformChannelTheta_pos hlam hv s
  rw [le_div_iff₀ hθ, uniformChannelOmega_def, uniformChannelTheta_def, ← tsum_mul_left]
  refine (summable_uniformChannelTheta_term hlam hv s |>.mul_left (s ^ 2)).tsum_le_tsum
    (fun k ↦ mul_le_mul_of_nonneg_right (sq_le_add_two_mul_sq hs k) (Real.exp_pos _).le)
    (summable_uniformChannelOmega_term hlam hv s)

/-- Pointwise convergence $\Omega_{\lambda, v}(s) / \Theta_{\lambda, v}(s) \to s^2$ as
$\lambda \to \infty$ for every $s \in (-v, v)$. -/
theorem tendsto_omega_div_theta_atTop {v s : ℝ} (hv : 0 < v) (hs : s ∈ Set.Ioo (-v) v) :
    Filter.Tendsto (fun lam ↦ uniformChannelOmega lam v s / uniformChannelTheta lam v s)
      Filter.atTop (𝓝 (s ^ 2)) := by
  have hsIcc : s ∈ Set.Icc (-v) v := Set.Ioo_subset_Icc_self hs
  set δ : ℝ := 4 * v * (v - |s|)
  have hδ : 0 < δ := by
    have habs : |s| < v := abs_lt.mpr hs
    exact mul_pos (mul_pos four_pos hv) (sub_pos.mpr habs)
  set C : ℝ :=
    Real.exp (s ^ 2) * (uniformChannelOmega 1 v s - s ^ 2 * uniformChannelTheta 1 v s)
  have hbound : ∀ᶠ lam in Filter.atTop,
      s ^ 2 ≤ uniformChannelOmega lam v s / uniformChannelTheta lam v s ∧
        uniformChannelOmega lam v s / uniformChannelTheta lam v s ≤
          s ^ 2 + C * Real.exp (-(lam - 1) * δ) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with lam hlam
    have hlam_pos : 0 < lam := lt_of_lt_of_le one_pos hlam
    have hle := sq_le_omega_div_theta hlam_pos hv hsIcc
    refine ⟨hle, ?_⟩
    have hθ_pos : 0 < uniformChannelTheta lam v s := uniformChannelTheta_pos hlam_pos hv s
    have hnum_eq : uniformChannelOmega lam v s - s ^ 2 * uniformChannelTheta lam v s =
        ∑' k : ℤ, ((s + 2 * (k : ℝ) * v) ^ 2 - s ^ 2) *
          Real.exp (-lam * (s + 2 * (k : ℝ) * v) ^ 2) := by
      rw [uniformChannelOmega_def, uniformChannelTheta_def, ← tsum_mul_left,
        ← (summable_uniformChannelOmega_term hlam_pos hv s).tsum_sub
          ((summable_uniformChannelTheta_term hlam_pos hv s).mul_left (s ^ 2))]
      refine tsum_congr fun k ↦ ?_
      ring
    have hnum1_eq : uniformChannelOmega 1 v s - s ^ 2 * uniformChannelTheta 1 v s =
        ∑' k : ℤ, ((s + 2 * (k : ℝ) * v) ^ 2 - s ^ 2) *
          Real.exp (-1 * (s + 2 * (k : ℝ) * v) ^ 2) := by
      rw [uniformChannelOmega_def, uniformChannelTheta_def, ← tsum_mul_left,
        ← (summable_uniformChannelOmega_term one_pos hv s).tsum_sub
          ((summable_uniformChannelTheta_term one_pos hv s).mul_left (s ^ 2))]
      refine tsum_congr fun k ↦ ?_
      ring
    have hsum_lam : Summable (fun k : ℤ ↦
        ((s + 2 * (k : ℝ) * v) ^ 2 - s ^ 2) *
          Real.exp (-lam * (s + 2 * (k : ℝ) * v) ^ 2)) := by
      have h := (summable_uniformChannelOmega_term hlam_pos hv s).sub
        ((summable_uniformChannelTheta_term hlam_pos hv s).mul_left (s ^ 2))
      refine h.congr fun k ↦ ?_
      ring
    have hsum_1 : Summable (fun k : ℤ ↦
        ((s + 2 * (k : ℝ) * v) ^ 2 - s ^ 2) *
          Real.exp (-1 * (s + 2 * (k : ℝ) * v) ^ 2)) := by
      have h := (summable_uniformChannelOmega_term one_pos hv s).sub
        ((summable_uniformChannelTheta_term one_pos hv s).mul_left (s ^ 2))
      refine h.congr fun k ↦ ?_
      ring
    have hterm_le : ∀ k : ℤ,
        ((s + 2 * (k : ℝ) * v) ^ 2 - s ^ 2) *
          Real.exp (-lam * (s + 2 * (k : ℝ) * v) ^ 2) ≤
        (Real.exp (-(lam - 1) * δ) * Real.exp (-(lam - 1) * s ^ 2)) *
          (((s + 2 * (k : ℝ) * v) ^ 2 - s ^ 2) *
            Real.exp (-1 * (s + 2 * (k : ℝ) * v) ^ 2)) := by
      intro k
      rcases eq_or_ne k 0 with rfl | hk
      · simp
      · have hdiff_ge : δ ≤ (s + 2 * (k : ℝ) * v) ^ 2 - s ^ 2 := by
          have hfac : (s + 2 * (k : ℝ) * v) ^ 2 - s ^ 2 =
              4 * (k : ℝ) * v * (s + (k : ℝ) * v) := by ring
          rw [hfac]
          have habs : |s| < v := abs_lt.mpr hs
          rcases Int.lt_trichotomy k 0 with hk_neg | hk0 | hk_pos
          · have hk1 : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk_neg
            have hneg_k : 1 ≤ -(k : ℝ) := by linarith
            have hs_le : s ≤ |s| := le_abs_self s
            have h1 : v - |s| ≤ -(k : ℝ) * v - s := by nlinarith
            have h2 : 4 * v * (v - |s|) ≤ 4 * (-(k : ℝ)) * v * (-(k : ℝ) * v - s) := by
              calc 4 * v * (v - |s|)
                  ≤ 4 * (-(k : ℝ)) * v * (v - |s|) := by
                    nlinarith [hv, hneg_k, show 0 < v - |s| by linarith]
                _ ≤ 4 * (-(k : ℝ)) * v * (-(k : ℝ) * v - s) := by
                    exact mul_le_mul_of_nonneg_left h1 (by nlinarith [hv, hneg_k])
            linarith
          · exact absurd hk0 hk
          · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hk_pos
            have hs_ge : -|s| ≤ s := neg_abs_le s
            have h1 : v - |s| ≤ s + (k : ℝ) * v := by nlinarith
            have h2 : 4 * v * (v - |s|) ≤ 4 * (k : ℝ) * v * (s + (k : ℝ) * v) := by
              calc 4 * v * (v - |s|)
                  ≤ 4 * (k : ℝ) * v * (v - |s|) := by
                    nlinarith [hv, hk1, show 0 < v - |s| by linarith]
                _ ≤ 4 * (k : ℝ) * v * (s + (k : ℝ) * v) := by
                    exact mul_le_mul_of_nonneg_left h1 (by nlinarith [hv, hk1])
            linarith
        have hdiff_nonneg : 0 ≤ (s + 2 * (k : ℝ) * v) ^ 2 - s ^ 2 := hδ.le.trans hdiff_ge
        have hexp_le : -lam * (s + 2 * (k : ℝ) * v) ^ 2 ≤
            -(lam - 1) * δ + -(lam - 1) * s ^ 2 + -1 * (s + 2 * (k : ℝ) * v) ^ 2 := by
          have hlam0 : 0 ≤ lam - 1 := sub_nonneg.mpr hlam
          nlinarith
        calc ((s + 2 * (k : ℝ) * v) ^ 2 - s ^ 2) * Real.exp (-lam * (s + 2 * (k : ℝ) * v) ^ 2)
            ≤ ((s + 2 * (k : ℝ) * v) ^ 2 - s ^ 2) *
                Real.exp (-(lam - 1) * δ + -(lam - 1) * s ^ 2 +
                  -1 * (s + 2 * (k : ℝ) * v) ^ 2) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) hdiff_nonneg
          _ = (Real.exp (-(lam - 1) * δ) * Real.exp (-(lam - 1) * s ^ 2)) *
                (((s + 2 * (k : ℝ) * v) ^ 2 - s ^ 2) *
                  Real.exp (-1 * (s + 2 * (k : ℝ) * v) ^ 2)) := by
              rw [Real.exp_add, Real.exp_add]
              ring
    have hnum_le : uniformChannelOmega lam v s - s ^ 2 * uniformChannelTheta lam v s ≤
        (Real.exp (-(lam - 1) * δ) * Real.exp (-(lam - 1) * s ^ 2)) *
          (uniformChannelOmega 1 v s - s ^ 2 * uniformChannelTheta 1 v s) := by
      rw [hnum_eq, hnum1_eq, ← tsum_mul_left]
      exact hsum_lam.tsum_le_tsum hterm_le (hsum_1.mul_left _)
    have hθ_lb : Real.exp (-lam * s ^ 2) ≤ uniformChannelTheta lam v s :=
      exp_neg_mul_sq_le_uniformChannelTheta_zero hlam_pos hv s
    have hdiv_le : Real.exp (-(lam - 1) * s ^ 2) / uniformChannelTheta lam v s ≤
        Real.exp (s ^ 2) := by
      rw [div_le_iff₀ hθ_pos]
      calc Real.exp (-(lam - 1) * s ^ 2)
          = Real.exp (s ^ 2) * Real.exp (-lam * s ^ 2) := by
            rw [← Real.exp_add]
            congr 1
            ring
        _ ≤ Real.exp (s ^ 2) * uniformChannelTheta lam v s :=
            mul_le_mul_of_nonneg_left hθ_lb (Real.exp_pos _).le
    have hC1_nonneg : 0 ≤ uniformChannelOmega 1 v s - s ^ 2 * uniformChannelTheta 1 v s :=
      sub_nonneg.mpr ((le_div_iff₀ (uniformChannelTheta_pos one_pos hv s)).mp
        (sq_le_omega_div_theta one_pos hv hsIcc))
    calc uniformChannelOmega lam v s / uniformChannelTheta lam v s
        = s ^ 2 + (uniformChannelOmega lam v s - s ^ 2 * uniformChannelTheta lam v s) /
            uniformChannelTheta lam v s := by
          field_simp [hθ_pos.ne']
          ring
      _ ≤ s ^ 2 + ((Real.exp (-(lam - 1) * δ) * Real.exp (-(lam - 1) * s ^ 2)) *
            (uniformChannelOmega 1 v s - s ^ 2 * uniformChannelTheta 1 v s)) /
            uniformChannelTheta lam v s := by
          gcongr
      _ = s ^ 2 + (Real.exp (-(lam - 1) * s ^ 2) / uniformChannelTheta lam v s *
            (uniformChannelOmega 1 v s - s ^ 2 * uniformChannelTheta 1 v s)) *
            Real.exp (-(lam - 1) * δ) := by
          ring
      _ ≤ s ^ 2 + C * Real.exp (-(lam - 1) * δ) := by
          dsimp only [C]
          gcongr
  have hlim_exp : Filter.Tendsto (fun lam : ℝ ↦ Real.exp (-(lam - 1) * δ))
      Filter.atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    rw [Filter.tendsto_atBot]
    intro b
    filter_upwards [eventually_ge_atTop (1 + (-b) / δ)] with lam hlam
    have h1 : -b / δ ≤ lam - 1 := by linarith
    have h2 : -b ≤ (lam - 1) * δ := by
      calc -b = (-b / δ) * δ := by field_simp [hδ.ne']
        _ ≤ (lam - 1) * δ := mul_le_mul_of_nonneg_right h1 hδ.le
    linarith
  have hlim_hi : Filter.Tendsto (fun lam : ℝ ↦ s ^ 2 + C * Real.exp (-(lam - 1) * δ))
      Filter.atTop (𝓝 (s ^ 2)) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hlim_exp)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_hi
    (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)

/-- Limit as $\lambda \to \infty$: $\lim_{\lambda \to \infty} Q_v(\lambda) = v^2 / 3$ for
$v > 0$. -/
theorem tendsto_uniformChannelQ_atTop {v : ℝ} (hv : 0 < v) :
    Filter.Tendsto (uniformChannelQ v) Filter.atTop (𝓝 (v ^ 2 / 3)) := by
  have hcont_bound : Continuous
      (fun s ↦ uniformChannelOmega 1 v s / uniformChannelTheta 1 v s) :=
    (continuous_uniformChannelOmega_right one_pos hv).div
      (continuous_uniformChannelTheta_right one_pos hv)
      fun s ↦ (uniformChannelTheta_pos one_pos hv s).ne'
  have hint_bound : Integrable
      (fun s ↦ uniformChannelOmega 1 v s / uniformChannelTheta 1 v s)
      (volume.restrict (Set.Ioc (-v) v)) :=
    hcont_bound.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hF_meas : ∀ᶠ lam : ℝ in Filter.atTop, AEStronglyMeasurable
      (fun s ↦ uniformChannelOmega lam v s / uniformChannelTheta lam v s)
      (volume.restrict (Set.Ioc (-v) v)) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with lam hlam
    have hlam_pos : 0 < lam := lt_of_lt_of_le one_pos hlam
    exact ((continuous_uniformChannelOmega_right hlam_pos hv).div
      (continuous_uniformChannelTheta_right hlam_pos hv)
      fun s ↦ (uniformChannelTheta_pos hlam_pos hv s).ne').aestronglyMeasurable
  have h_bound : ∀ᶠ lam : ℝ in Filter.atTop, ∀ᵐ s ∂(volume.restrict (Set.Ioc (-v) v)),
      ‖uniformChannelOmega lam v s / uniformChannelTheta lam v s‖ ≤
        uniformChannelOmega 1 v s / uniformChannelTheta 1 v s := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with lam hlam
    refine ae_of_all _ fun s ↦ ?_
    have hlam_pos : 0 < lam := lt_of_lt_of_le one_pos hlam
    have hnonneg : 0 ≤ uniformChannelOmega lam v s / uniformChannelTheta lam v s :=
      div_nonneg (uniformChannelOmega_nonneg lam v s) (uniformChannelTheta_nonneg lam v s)
    rw [Real.norm_of_nonneg hnonneg]
    exact (strictAntiOn_omega_div_theta hv s).antitoneOn one_pos hlam_pos hlam
  have h_lim : ∀ᵐ s ∂(volume.restrict (Set.Ioc (-v) v)),
      Filter.Tendsto (fun lam ↦ uniformChannelOmega lam v s / uniformChannelTheta lam v s)
        Filter.atTop (𝓝 (s ^ 2)) := by
    have hne : ∀ᵐ s : ℝ ∂(volume.restrict (Set.Ioc (-v) v)), s ≠ v :=
      ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton v))
    have hmem : ∀ᵐ s : ℝ ∂(volume.restrict (Set.Ioc (-v) v)), s ∈ Set.Ioc (-v) v :=
      ae_restrict_mem measurableSet_Ioc
    filter_upwards [hmem, hne] with s hs hsv
    exact tendsto_omega_div_theta_atTop hv ⟨hs.1, lt_of_le_of_ne hs.2 hsv⟩
  have h_int_lim := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun s ↦ uniformChannelOmega 1 v s / uniformChannelTheta 1 v s)
    hF_meas h_bound hint_bound h_lim
  have h_val : (2 * v)⁻¹ * ∫ s in Set.Ioc (-v) v, s ^ 2 = v ^ 2 / 3 := by
    rw [← intervalIntegral.integral_of_le (by linarith : -v ≤ v), integral_pow]
    field_simp [hv.ne']
    ring
  rw [← h_val]
  exact (tendsto_const_nhds.mul h_int_lim).congr fun lam ↦ (uniformChannelQ_def v lam).symm

/-- Strict lower bound $v^2 / 3 < Q_v(\lambda)$ for all $v > 0$ and $\lambda > 0$. -/
theorem lt_uniformChannelQ {v lam : ℝ} (hv : 0 < v) (hlam : 0 < lam) :
    v ^ 2 / 3 < uniformChannelQ v lam := by
  have hlim : Filter.Tendsto (uniformChannelQ v) Filter.atTop (𝓝 (v ^ 2 / 3)) :=
    tendsto_uniformChannelQ_atTop hv
  have hle : v ^ 2 / 3 ≤ uniformChannelQ v (lam + 1) := by
    refine le_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop (lam + 1)] with t ht
    rcases eq_or_lt_of_le ht with rfl | hlt
    · exact le_rfl
    · exact ((strictAntiOn_uniformChannelQ hv) (by linarith : 0 < lam + 1)
        (by linarith : 0 < t) hlt).le
  have hlt : uniformChannelQ v (lam + 1) < uniformChannelQ v lam :=
    (strictAntiOn_uniformChannelQ hv) hlam (by linarith : 0 < lam + 1) (by linarith)
  exact hle.trans_lt hlt

end LimitAtTop

/-! ### 2. Poisson Summation Cosine Series and Low-$\lambda$ Asymptotics ($\lambda \downarrow 0$) -/

section PoissonAndLimitAtZero

/-- Poisson summation / cosine series expansion of $\Theta_{\lambda, v}(s)$ for $\lambda > 0$ and
$v > 0$. -/
theorem uniformChannelTheta_eq_cosineSeries {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v) (s : ℝ) :
    uniformChannelTheta lam v s =
      (2 * v)⁻¹ * Real.sqrt (Real.pi / lam) *
        (1 + 2 * ∑' n : ℕ,
          Real.exp (-(Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2 / (4 * lam * v ^ 2))) *
            Real.cos (Real.pi * ((n : ℝ) + 1) * s / v)) := by
  rw [uniformChannelTheta_eq_gaussianLatticeSum' hlam hv s, Real.gaussianLatticeSum_eq_cosineSeries]
  have hσ_pos : 0 < 1 / (2 * v * Real.sqrt (2 * lam)) := by positivity
  rw [abs_of_pos hσ_pos]
  have hpref : Real.sqrt (2 * Real.pi) * (1 / (2 * v * Real.sqrt (2 * lam))) =
      (2 * v)⁻¹ * Real.sqrt (Real.pi / lam) := by
    rw [Real.sqrt_div Real.pi_pos.le]
    have h2 : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
      Real.sqrt_mul two_pos.le Real.pi
    have h2lam : Real.sqrt (2 * lam) = Real.sqrt 2 * Real.sqrt lam :=
      Real.sqrt_mul two_pos.le lam
    rw [h2, h2lam]
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    field_simp [hs2, hv.ne', (Real.sqrt_pos.mpr hlam).ne']
  rw [hpref]
  congr 3
  refine tsum_congr fun n ↦ ?_
  have hexp : -2 * Real.pi ^ 2 * (1 / (2 * v * Real.sqrt (2 * lam))) ^ 2 * ((n : ℝ) + 1) ^ 2 =
      -(Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2 / (4 * lam * v ^ 2)) := by
    rw [div_pow, one_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * lam)]
    field_simp [hv.ne', hlam.ne']
    ring
  have hcos : 2 * Real.pi * ((n : ℝ) + 1) * (s / (2 * v)) =
      Real.pi * ((n : ℝ) + 1) * s / v := by
    field_simp [hv.ne']
  rw [hexp, hcos]

private theorem exp_neg_pi_sq_mul_add_one_sq_le {lam v : ℝ} (hlam : 0 < lam)
    (hv : 0 < v) (n : ℕ) :
    Real.exp (-(Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2 / (4 * lam * v ^ 2))) ≤
      (Real.exp (-Real.pi ^ 2 / (4 * lam * v ^ 2))) ^ (n + 1) := by
  have hpow : (Real.exp (-Real.pi ^ 2 / (4 * lam * v ^ 2))) ^ (n + 1) =
      Real.exp (((n : ℝ) + 1) * (-Real.pi ^ 2 / (4 * lam * v ^ 2))) := by
    rw [← Real.exp_nat_mul]
    push_cast
    ring_nf
  rw [hpow, Real.exp_le_exp]
  have hn1 : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
  have hcoef : 0 ≤ Real.pi ^ 2 / (4 * lam * v ^ 2) := by positivity
  calc -(Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2 / (4 * lam * v ^ 2))
      = -(((n : ℝ) + 1) ^ 2 * (Real.pi ^ 2 / (4 * lam * v ^ 2))) := by ring
    _ ≤ -(((n : ℝ) + 1) * (Real.pi ^ 2 / (4 * lam * v ^ 2))) := by nlinarith [hn1, hcoef]
    _ = ((n : ℝ) + 1) * (-Real.pi ^ 2 / (4 * lam * v ^ 2)) := by ring

/-- Tail bound for the cosine series remainder when
$q_\lambda = \exp(-\pi^2 / (4\lambda v^2)) \le 1/8$. -/
theorem abs_cosineSeries_tail_le_half {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v)
    (hq : Real.exp (-Real.pi ^ 2 / (4 * lam * v ^ 2)) ≤ 1 / 8) (s : ℝ) :
    |2 * ∑' n : ℕ,
      Real.exp (-(Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2 / (4 * lam * v ^ 2))) *
        Real.cos (Real.pi * ((n : ℝ) + 1) * s / v)| ≤ 1 / 2 := by
  set q : ℝ := Real.exp (-Real.pi ^ 2 / (4 * lam * v ^ 2))
  have hq_nonneg : 0 ≤ q := (Real.exp_pos _).le
  have hq_lt_one : q < 1 := lt_of_le_of_lt hq (by norm_num)
  have hsum_geom : Summable (fun n : ℕ ↦ q ^ (n + 1)) :=
    (summable_geometric_of_lt_one hq_nonneg hq_lt_one).comp_injective Nat.succ_injective
  have hterm_le : ∀ n : ℕ,
      ‖Real.exp (-(Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2 / (4 * lam * v ^ 2))) *
        Real.cos (Real.pi * ((n : ℝ) + 1) * s / v)‖ ≤ q ^ (n + 1) := by
    intro n
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hcos : |Real.cos (Real.pi * ((n : ℝ) + 1) * s / v)| ≤ 1 := Real.abs_cos_le_one _
    have hexp := exp_neg_pi_sq_mul_add_one_sq_le hlam hv n
    calc Real.exp (-(Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2 / (4 * lam * v ^ 2))) *
          |Real.cos (Real.pi * ((n : ℝ) + 1) * s / v)|
        ≤ q ^ (n + 1) * 1 := mul_le_mul hexp hcos (abs_nonneg _) (pow_nonneg hq_nonneg _)
      _ = q ^ (n + 1) := mul_one _
  have hsum_cos : Summable (fun n : ℕ ↦
      Real.exp (-(Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2 / (4 * lam * v ^ 2))) *
        Real.cos (Real.pi * ((n : ℝ) + 1) * s / v)) :=
    hsum_geom.of_norm_bounded hterm_le
  have htsum_abs : |∑' n : ℕ,
      Real.exp (-(Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2 / (4 * lam * v ^ 2))) *
        Real.cos (Real.pi * ((n : ℝ) + 1) * s / v)| ≤ ∑' n : ℕ, q ^ (n + 1) := by
    calc |∑' n : ℕ,
          Real.exp (-(Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2 / (4 * lam * v ^ 2))) *
            Real.cos (Real.pi * ((n : ℝ) + 1) * s / v)|
        ≤ ∑' n : ℕ, ‖Real.exp (-(Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2 / (4 * lam * v ^ 2))) *
            Real.cos (Real.pi * ((n : ℝ) + 1) * s / v)‖ :=
          norm_tsum_le_tsum_norm hsum_cos.norm
      _ ≤ ∑' n : ℕ, q ^ (n + 1) :=
          hsum_cos.norm.tsum_le_tsum hterm_le hsum_geom
  have hgeom_val : ∑' n : ℕ, q ^ (n + 1) = q / (1 - q) := by
    have : (fun n : ℕ ↦ q ^ (n + 1)) = fun n : ℕ ↦ q * q ^ n := by
      funext n
      ring
    rw [this, tsum_mul_left, tsum_geometric_of_lt_one hq_nonneg hq_lt_one]
    ring
  rw [abs_mul, abs_of_pos two_pos]
  calc 2 * |∑' n : ℕ,
        Real.exp (-(Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2 / (4 * lam * v ^ 2))) *
          Real.cos (Real.pi * ((n : ℝ) + 1) * s / v)|
      ≤ 2 * (q / (1 - q)) := by
        gcongr
        exact htsum_abs.trans_eq hgeom_val
    _ ≤ 1 / 2 := by
        have h1q : (7 / 8 : ℝ) ≤ 1 - q := by linarith
        rw [mul_div_assoc', div_le_iff₀ (by linarith)]
        linarith

/-- Interval enclosure $1 + R_\lambda(s) \in [1/2, 3/2]$ for the cosine series remainder when
$q_\lambda = \exp(-\pi^2 / (4\lambda v^2)) \le 1/8$. -/
theorem one_add_cosineSeries_tail_mem_Icc {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v)
    (hq : Real.exp (-Real.pi ^ 2 / (4 * lam * v ^ 2)) ≤ 1 / 8) (s : ℝ) :
    1 + 2 * ∑' n : ℕ,
      Real.exp (-(Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2 / (4 * lam * v ^ 2))) *
        Real.cos (Real.pi * ((n : ℝ) + 1) * s / v) ∈ Set.Icc (1 / 2) (3 / 2) := by
  have habs := abs_le.mp (abs_cosineSeries_tail_le_half hlam hv hq s)
  exact ⟨by linarith [habs.1], by linarith [habs.2]⟩

private theorem summable_add_one_sq_mul_geometric {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ 2 * r ^ (n + 1)) := by
  have hnorm : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
  have hsum2 : Summable (fun n : ℕ ↦ (n : ℝ) ^ 2 * r ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one 2 hnorm
  have hsum1 : Summable (fun n : ℕ ↦ (n : ℝ) ^ 1 * r ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one 1 hnorm
  have hsum0 : Summable (fun n : ℕ ↦ r ^ n) :=
    summable_geometric_of_lt_one hr0 hr1
  have heq : (fun n : ℕ ↦ ((n : ℝ) + 1) ^ 2 * r ^ (n + 1)) =
      fun n : ℕ ↦ r * ((n : ℝ) ^ 2 * r ^ n) + 2 * r * ((n : ℝ) ^ 1 * r ^ n) + r * r ^ n := by
    funext n
    simp only [pow_one]
    ring
  rw [heq]
  exact ((hsum2.mul_left r).add (hsum1.mul_left (2 * r))).add (hsum0.mul_left r)

/-- Termwise $\lambda$-derivative of the cosine series remainder $R_\lambda(s)$ for $\lambda > 0$
and $v > 0$. -/
theorem hasDerivAt_cosineSeries_tail_left {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v) (s : ℝ) :
    HasDerivAt
      (fun t ↦ 2 * ∑' n : ℕ,
        Real.exp (-(Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2 / (4 * t * v ^ 2))) *
          Real.cos (Real.pi * ((n : ℝ) + 1) * s / v))
      (Real.pi ^ 2 / (2 * v ^ 2 * lam ^ 2) * ∑' n : ℕ,
        ((n : ℝ) + 1) ^ 2 *
          Real.exp (-(Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2 / (4 * lam * v ^ 2))) *
            Real.cos (Real.pi * ((n : ℝ) + 1) * s / v)) lam := by
  set r : ℝ := Real.exp (-Real.pi ^ 2 / (8 * lam * v ^ 2))
  have hr_nonneg : 0 ≤ r := (Real.exp_pos _).le
  have hr_lt_one : r < 1 := by
    rw [Real.exp_lt_one_iff]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_pos Real.pi_pos)) (by positivity)
  have hu : Summable (fun n : ℕ ↦
      Real.pi ^ 2 / (v ^ 2 * lam ^ 2) * (((n : ℝ) + 1) ^ 2 * r ^ (n + 1))) :=
    (summable_add_one_sq_mul_geometric hr_nonneg hr_lt_one).mul_left _
  have hg : ∀ n : ℕ, ∀ t : ℝ, t ∈ Set.Ioo (lam / 2) (2 * lam) →
      HasDerivAt
        (fun y ↦ Real.exp (-(Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2 / (4 * y * v ^ 2))) *
          Real.cos (Real.pi * ((n : ℝ) + 1) * s / v))
        (Real.pi ^ 2 / (4 * v ^ 2 * t ^ 2) *
          (((n : ℝ) + 1) ^ 2 *
            Real.exp (-(Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2 / (4 * t * v ^ 2))) *
              Real.cos (Real.pi * ((n : ℝ) + 1) * s / v))) t := by
    intro n t ht
    have ht_pos : 0 < t := lt_trans (half_pos hlam) ht.1
    have h_div : HasDerivAt
        (fun y ↦ -(Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2) / (4 * y * v ^ 2))
        ((0 * (4 * t * v ^ 2) - -(Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2) * (4 * v ^ 2)) /
          (4 * t * v ^ 2) ^ 2) t := by
      refine (hasDerivAt_const t _).div ?_ (by positivity)
      have h1 : HasDerivAt (fun y ↦ 4 * y) 4 t := by
        simpa using (hasDerivAt_id t).const_mul (4 : ℝ)
      refine (h1.mul_const (v ^ 2)).congr_deriv ?_
      ring
    have h_arg : HasDerivAt
        (fun y ↦ -(Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2 / (4 * y * v ^ 2)))
        (Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2 / (4 * v ^ 2 * t ^ 2)) t := by
      have h_eq : (fun y ↦ -(Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2 / (4 * y * v ^ 2))) =
          fun y ↦ -(Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2) / (4 * y * v ^ 2) := by
        funext y
        rw [neg_div]
      rw [h_eq]
      refine h_div.congr_deriv ?_
      field_simp [ht_pos.ne', hv.ne']
      ring
    refine (h_arg.exp.mul_const _).congr_deriv ?_
    ring
  have hbound : ∀ n : ℕ, ∀ t ∈ Set.Ioo (lam / 2) (2 * lam),
      ‖Real.pi ^ 2 / (4 * v ^ 2 * t ^ 2) *
        (((n : ℝ) + 1) ^ 2 *
          Real.exp (-(Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2 / (4 * t * v ^ 2))) *
            Real.cos (Real.pi * ((n : ℝ) + 1) * s / v))‖ ≤
        Real.pi ^ 2 / (v ^ 2 * lam ^ 2) * (((n : ℝ) + 1) ^ 2 * r ^ (n + 1)) := by
    intro n t ht
    have ht_lo : lam / 2 < t := ht.1
    have ht_hi : t < 2 * lam := ht.2
    have ht_pos : 0 < t := lt_trans (half_pos hlam) ht_lo
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
      abs_of_pos (div_pos (sq_pos_of_pos Real.pi_pos) (by positivity)),
      abs_of_pos (by positivity : 0 < ((n : ℝ) + 1) ^ 2),
      abs_of_pos (Real.exp_pos _)]
    have h1 : Real.pi ^ 2 / (4 * v ^ 2 * t ^ 2) ≤ Real.pi ^ 2 / (v ^ 2 * lam ^ 2) := by
      refine div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) ?_
      have hlam_sq : lam ^ 2 ≤ 4 * t ^ 2 := by nlinarith [ht_lo, hlam]
      nlinarith [sq_pos_of_pos hv, hlam_sq]
    have h2 : Real.exp (-(Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2 / (4 * t * v ^ 2))) ≤ r ^ (n + 1) := by
      have hsub := exp_neg_pi_sq_mul_add_one_sq_le (mul_pos two_pos hlam) hv n
      have hlt_exp : Real.exp (-(Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2 / (4 * t * v ^ 2))) ≤
          Real.exp (-(Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2 / (4 * (2 * lam) * v ^ 2))) := by
        rw [Real.exp_le_exp]
        have hcoef : Real.pi ^ 2 / (4 * (2 * lam) * v ^ 2) ≤ Real.pi ^ 2 / (4 * t * v ^ 2) := by
          refine div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) ?_
          have ht_le : 4 * t ≤ 4 * (2 * lam) := by linarith
          nlinarith [sq_pos_of_pos hv, ht_le]
        have hmul := mul_le_mul_of_nonneg_left hcoef (sq_nonneg ((n : ℝ) + 1))
        calc -(Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2 / (4 * t * v ^ 2))
            = -(((n : ℝ) + 1) ^ 2 * (Real.pi ^ 2 / (4 * t * v ^ 2))) := by ring
          _ ≤ -(((n : ℝ) + 1) ^ 2 * (Real.pi ^ 2 / (4 * (2 * lam) * v ^ 2))) := by linarith
          _ = -(Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2 / (4 * (2 * lam) * v ^ 2)) := by ring
      refine hlt_exp.trans (hsub.trans_eq ?_)
      congr 2
      ring
    have h3 : |Real.cos (Real.pi * ((n : ℝ) + 1) * s / v)| ≤ 1 := Real.abs_cos_le_one _
    calc Real.pi ^ 2 / (4 * v ^ 2 * t ^ 2) *
          (((n : ℝ) + 1) ^ 2 * Real.exp (-(Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2 / (4 * t * v ^ 2))) *
            |Real.cos (Real.pi * ((n : ℝ) + 1) * s / v)|)
        ≤ Real.pi ^ 2 / (v ^ 2 * lam ^ 2) * (((n : ℝ) + 1) ^ 2 * r ^ (n + 1) * 1) := by
          gcongr
      _ = Real.pi ^ 2 / (v ^ 2 * lam ^ 2) * (((n : ℝ) + 1) ^ 2 * r ^ (n + 1)) := by ring
  have hlam_mem : lam ∈ Set.Ioo (lam / 2) (2 * lam) := ⟨half_lt_self hlam, by linarith⟩
  have hsum0 : Summable (fun n : ℕ ↦
      Real.exp (-(Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2 / (4 * lam * v ^ 2))) *
        Real.cos (Real.pi * ((n : ℝ) + 1) * s / v)) := by
    have hlt1 : Real.exp (-Real.pi ^ 2 / (4 * lam * v ^ 2)) < 1 := by
      rw [Real.exp_lt_one_iff]
      exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_pos Real.pi_pos)) (by positivity)
    have h0 : Summable (fun n : ℕ ↦ (Real.exp (-Real.pi ^ 2 / (4 * lam * v ^ 2))) ^ n) :=
      summable_geometric_of_lt_one (Real.exp_pos _).le hlt1
    refine (h0.comp_injective Nat.succ_injective).of_norm_bounded fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hle := exp_neg_pi_sq_mul_add_one_sq_le hlam hv n
    have hcos := Real.abs_cos_le_one (Real.pi * ((n : ℝ) + 1) * s / v)
    calc Real.exp (-(Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2 / (4 * lam * v ^ 2))) *
          |Real.cos (Real.pi * ((n : ℝ) + 1) * s / v)|
        ≤ (Real.exp (-Real.pi ^ 2 / (4 * lam * v ^ 2))) ^ (n + 1) * 1 :=
          mul_le_mul hle hcos (abs_nonneg _) (pow_nonneg (Real.exp_pos _).le _)
      _ = (Real.exp (-Real.pi ^ 2 / (4 * lam * v ^ 2))) ^ (n + 1) := mul_one _
  have hd := (hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo hg hbound
    hlam_mem hsum0 hlam_mem).const_mul 2
  refine hd.congr_deriv ?_
  rw [← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  ring

/-- Derivative bound for the cosine series remainder when
$q_\lambda = \exp(-\pi^2 / (4\lambda v^2)) \le 1/8$. -/
theorem abs_deriv_cosineSeries_tail_le {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v)
    (hq : Real.exp (-Real.pi ^ 2 / (4 * lam * v ^ 2)) ≤ 1 / 8) (s : ℝ) :
    |deriv (fun t ↦ 2 * ∑' n : ℕ,
      Real.exp (-(Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2 / (4 * t * v ^ 2))) *
        Real.cos (Real.pi * ((n : ℝ) + 1) * s / v)) lam| ≤
      6 * Real.pi ^ 2 / (v ^ 2 * lam ^ 2) * Real.exp (-Real.pi ^ 2 / (4 * lam * v ^ 2)) := by
  rw [(hasDerivAt_cosineSeries_tail_left hlam hv s).deriv]
  set q : ℝ := Real.exp (-Real.pi ^ 2 / (4 * lam * v ^ 2))
  have hq_nonneg : 0 ≤ q := (Real.exp_pos _).le
  have h4q_nonneg : 0 ≤ 4 * q := by linarith
  have h4q_lt : 4 * q < 1 := by linarith
  have hgeom : Summable (fun n : ℕ ↦ q * (4 * q) ^ n) :=
    (summable_geometric_of_lt_one h4q_nonneg h4q_lt).mul_left q
  have hterm_le : ∀ n : ℕ,
      ‖((n : ℝ) + 1) ^ 2 *
        Real.exp (-(Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2 / (4 * lam * v ^ 2))) *
          Real.cos (Real.pi * ((n : ℝ) + 1) * s / v)‖ ≤ q * (4 * q) ^ n := by
    intro n
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < ((n : ℝ) + 1) ^ 2),
      abs_of_pos (Real.exp_pos _)]
    have hn_le : ((n : ℝ) + 1) ^ 2 ≤ (4 : ℝ) ^ n := by
      induction n with
      | zero => norm_num
      | succ k ih =>
        calc ((↑(k + 1) : ℝ) + 1) ^ 2
            = ((k : ℝ) + 2) ^ 2 := by push_cast; ring
          _ ≤ 4 * ((k : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
          _ ≤ 4 * (4 : ℝ) ^ k := by gcongr
          _ = (4 : ℝ) ^ (k + 1) := by ring
    have hexp := exp_neg_pi_sq_mul_add_one_sq_le hlam hv n
    calc ((n : ℝ) + 1) ^ 2 *
          Real.exp (-(Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2 / (4 * lam * v ^ 2))) *
          |Real.cos (Real.pi * ((n : ℝ) + 1) * s / v)|
        ≤ (4 : ℝ) ^ n * q ^ (n + 1) * 1 := by
          gcongr
          exact Real.abs_cos_le_one _
      _ = q * (4 * q) ^ n := by rw [pow_succ', mul_pow]; ring
  have hsum : Summable (fun n : ℕ ↦
      ((n : ℝ) + 1) ^ 2 *
        Real.exp (-(Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2 / (4 * lam * v ^ 2))) *
          Real.cos (Real.pi * ((n : ℝ) + 1) * s / v)) :=
    hgeom.of_norm_bounded hterm_le
  have htsum_abs : |∑' n : ℕ, ((n : ℝ) + 1) ^ 2 *
        Real.exp (-(Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2 / (4 * lam * v ^ 2))) *
          Real.cos (Real.pi * ((n : ℝ) + 1) * s / v)| ≤ 2 * q := by
    have h1 := norm_tsum_le_tsum_norm hsum.norm
    have h2 := hsum.norm.tsum_le_tsum hterm_le hgeom
    have h3 : ∑' n : ℕ, q * (4 * q) ^ n = q / (1 - 4 * q) := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one h4q_nonneg h4q_lt]
      ring
    have h4 : q / (1 - 4 * q) ≤ 2 * q := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    exact (h1.trans h2).trans (h3.le.trans h4)
  rw [abs_mul, abs_of_pos (div_pos (sq_pos_of_pos Real.pi_pos) (by positivity))]
  calc Real.pi ^ 2 / (2 * v ^ 2 * lam ^ 2) * |∑' n : ℕ, ((n : ℝ) + 1) ^ 2 *
          Real.exp (-(Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2 / (4 * lam * v ^ 2))) *
            Real.cos (Real.pi * ((n : ℝ) + 1) * s / v)|
      ≤ Real.pi ^ 2 / (2 * v ^ 2 * lam ^ 2) * (2 * q) := by gcongr
    _ = Real.pi ^ 2 / (v ^ 2 * lam ^ 2) * q := by ring
    _ ≤ 6 * Real.pi ^ 2 / (v ^ 2 * lam ^ 2) * q := by
        rw [show 6 * Real.pi ^ 2 / (v ^ 2 * lam ^ 2) * q =
          6 * (Real.pi ^ 2 / (v ^ 2 * lam ^ 2) * q) by ring]
        have : 0 ≤ Real.pi ^ 2 / (v ^ 2 * lam ^ 2) * q := by positivity
        linarith

private theorem uniformChannelQ_lower_bound_of_small {v lam : ℝ} (hv : 0 < v) (hlam : 0 < lam)
    (K : ℕ) (hsmall : (2 * (2 * (K : ℝ) + 1)) ≤
      (4 * (K : ℝ) + 3) * Real.exp (-lam * (4 * (K : ℝ) + 3) ^ 2 * v ^ 2)) :
    (1 / 2 : ℝ) * (2 * (K : ℝ) + 1) ^ 2 * v ^ 2 ≤ uniformChannelQ v lam := by
  set c : ℝ := (2 * (K : ℝ) + 1) ^ 2 * v ^ 2
  set S_K : Finset ℤ := Finset.Icc (-(K : ℤ)) (K : ℤ)
  set T_K : Finset ℤ := Finset.Icc (-(2 * (K : ℤ) + 1)) (2 * (K : ℤ) + 1)
  have hS_card : (S_K.card : ℝ) = 2 * (K : ℝ) + 1 := by
    simp only [S_K, Int.card_Icc]
    rw [show (K : ℤ) + 1 - -(K : ℤ) = ((2 * K + 1 : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
    push_cast
    ring
  have hT_card : (T_K.card : ℝ) = 4 * (K : ℝ) + 3 := by
    simp only [T_K, Int.card_Icc]
    rw [show 2 * (K : ℤ) + 1 + 1 - -(2 * (K : ℤ) + 1) = ((4 * K + 3 : ℕ) : ℤ) by push_cast; ring,
      Int.toNat_natCast]
    push_cast
    ring
  have hratio : ∀ s ∈ Set.Icc (-v) v, (1 / 2 : ℝ) * c ≤
      uniformChannelOmega lam v s / uniformChannelTheta lam v s := by
    intro s hs
    have hθ_pos : 0 < uniformChannelTheta lam v s := uniformChannelTheta_pos hlam hv s
    have hθ_lb : 2 * (2 * (K : ℝ) + 1) ≤ uniformChannelTheta lam v s := by
      have hterm_lb : ∀ k ∈ T_K,
          Real.exp (-lam * (4 * (K : ℝ) + 3) ^ 2 * v ^ 2) ≤
            Real.exp (-lam * (s + 2 * (k : ℝ) * v) ^ 2) := by
        intro k hk
        rw [Finset.mem_Icc] at hk
        have hk_abs : |(k : ℝ)| ≤ 2 * (K : ℝ) + 1 := by
          rw [abs_le]
          exact ⟨by exact_mod_cast hk.1, by exact_mod_cast hk.2⟩
        have hs_abs : |s| ≤ v := abs_le.mpr hs
        have h2kv : |2 * (k : ℝ) * v| = 2 * |(k : ℝ)| * v := by
          rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos hv]
        have hlin : |s + 2 * (k : ℝ) * v| ≤ (4 * (K : ℝ) + 3) * v := by
          calc |s + 2 * (k : ℝ) * v| ≤ |s| + |2 * (k : ℝ) * v| := abs_add_le _ _
            _ = |s| + 2 * |(k : ℝ)| * v := by rw [h2kv]
            _ ≤ v + 2 * (2 * (K : ℝ) + 1) * v := by gcongr
            _ = (4 * (K : ℝ) + 3) * v := by ring
        have hsq : (s + 2 * (k : ℝ) * v) ^ 2 ≤ (4 * (K : ℝ) + 3) ^ 2 * v ^ 2 := by
          have hnn : 0 ≤ (4 * (K : ℝ) + 3) * v := by positivity
          have hsq' : (s + 2 * (k : ℝ) * v) ^ 2 ≤ ((4 * (K : ℝ) + 3) * v) ^ 2 :=
            sq_le_sq.mpr (by rw [abs_of_nonneg hnn]; exact hlin)
          linarith [hsq', show ((4 * (K : ℝ) + 3) * v) ^ 2 = (4 * (K : ℝ) + 3) ^ 2 * v ^ 2 by ring]
        rw [Real.exp_le_exp]
        nlinarith [hlam, hsq]
      have hsum_lb : ∑ k ∈ T_K, Real.exp (-lam * (4 * (K : ℝ) + 3) ^ 2 * v ^ 2) ≤
          uniformChannelTheta lam v s := by
        rw [uniformChannelTheta_def]
        exact (Finset.sum_le_sum hterm_lb).trans
          ((summable_uniformChannelTheta_term hlam hv s).sum_le_tsum T_K
            fun _ _ ↦ (Real.exp_pos _).le)
      rw [Finset.sum_const, nsmul_eq_mul, hT_card] at hsum_lb
      exact hsmall.trans hsum_lb
    have htail_θ : uniformChannelTheta lam v s - (2 * (K : ℝ) + 1) ≤
        ∑' k : ℤ, if k ∈ S_K then 0 else Real.exp (-lam * (s + 2 * (k : ℝ) * v) ^ 2) := by
      have hsum_theta := summable_uniformChannelTheta_term hlam hv s
      have hsplit : (∑ k ∈ S_K, Real.exp (-lam * (s + 2 * (k : ℝ) * v) ^ 2)) +
          (∑' k : ℤ, if k ∈ S_K then 0 else Real.exp (-lam * (s + 2 * (k : ℝ) * v) ^ 2)) =
          uniformChannelTheta lam v s := by
        rw [uniformChannelTheta_def]
        have h1 := hsum_theta.sum_add_tsum_subtype_compl S_K
        have h2 : (∑' k : {k : ℤ // k ∉ S_K},
            Real.exp (-lam * (s + 2 * ((k : ℤ) : ℝ) * v) ^ 2)) =
            ∑' k : ℤ, if k ∈ S_K then 0 else Real.exp (-lam * (s + 2 * (k : ℝ) * v) ^ 2) := by
          rw [← tsum_subtype_eq_of_support_subset (s := (S_K : Set ℤ)ᶜ)]
          · refine tsum_congr fun k ↦ ?_
            simp [k.2]
          · intro k hk
            simp only [Set.mem_compl_iff, Finset.mem_coe, Function.mem_support, ne_eq] at hk ⊢
            intro hk_mem
            exact hk (by simp [hk_mem])
        rw [← h2]
        exact h1
      have hfin_le : ∑ k ∈ S_K, Real.exp (-lam * (s + 2 * (k : ℝ) * v) ^ 2) ≤ 2 * (K : ℝ) + 1 := by
        have hle1 : ∀ k ∈ S_K, Real.exp (-lam * (s + 2 * (k : ℝ) * v) ^ 2) ≤ 1 := by
          intro k _
          rw [Real.exp_le_one_iff]
          nlinarith [sq_nonneg (s + 2 * (k : ℝ) * v), hlam]
        calc ∑ k ∈ S_K, Real.exp (-lam * (s + 2 * (k : ℝ) * v) ^ 2)
            ≤ ∑ _k ∈ S_K, (1 : ℝ) := Finset.sum_le_sum hle1
          _ = 2 * (K : ℝ) + 1 := by simp [hS_card]
      linarith
    have hω_lb : c * (uniformChannelTheta lam v s - (2 * (K : ℝ) + 1)) ≤
        uniformChannelOmega lam v s := by
      have hsum_ω := summable_uniformChannelOmega_term hlam hv s
      have hsum_tail_θ : Summable (fun k : ℤ ↦
          if k ∈ S_K then 0 else Real.exp (-lam * (s + 2 * (k : ℝ) * v) ^ 2)) := by
        refine (summable_uniformChannelTheta_term hlam hv s).of_nonneg_of_le
          (fun k ↦ by split_ifs <;> positivity) fun k ↦ ?_
        split_ifs
        · exact (Real.exp_pos _).le
        · exact le_rfl
      have hterm_le : ∀ k : ℤ,
          c * (if k ∈ S_K then 0 else Real.exp (-lam * (s + 2 * (k : ℝ) * v) ^ 2)) ≤
            (s + 2 * (k : ℝ) * v) ^ 2 * Real.exp (-lam * (s + 2 * (k : ℝ) * v) ^ 2) := by
        intro k
        by_cases hk : k ∈ S_K
        · simp only [hk, ↓reduceIte, mul_zero]
          exact mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
        · simp only [hk, ↓reduceIte]
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk
          dsimp only [c]
          have hc_eq : (2 * (K : ℝ) + 1) ^ 2 * v ^ 2 = ((2 * (K : ℝ) + 1) * v) ^ 2 := by ring
          rw [hc_eq]
          have hpos_kv : (0 : ℝ) ≤ (2 * (K : ℝ) + 1) * v := by positivity
          rcases hk with hk_lt | hk_gt
          · have hk1 : (k : ℝ) ≤ -((K : ℝ) + 1) := by
              exact_mod_cast (by omega : k ≤ -((K : ℤ) + 1))
            have hlin : s + 2 * (k : ℝ) * v ≤ -((2 * (K : ℝ) + 1) * v) := by
              nlinarith [hs.2, hk1, hv]
            nlinarith [hlin, hpos_kv]
          · have hk1 : (K : ℝ) + 1 ≤ (k : ℝ) := by
              exact_mod_cast (by omega : (K : ℤ) + 1 ≤ k)
            have hlin : (2 * (K : ℝ) + 1) * v ≤ s + 2 * (k : ℝ) * v := by
              nlinarith [hs.1, hk1, hv]
            nlinarith [hlin, hpos_kv]
      calc c * (uniformChannelTheta lam v s - (2 * (K : ℝ) + 1))
          ≤ c * ∑' k : ℤ, if k ∈ S_K then 0 else Real.exp (-lam * (s + 2 * (k : ℝ) * v) ^ 2) :=
            mul_le_mul_of_nonneg_left htail_θ (by positivity)
        _ = ∑' k : ℤ, c * (if k ∈ S_K then 0 else Real.exp (-lam * (s + 2 * (k : ℝ) * v) ^ 2)) :=
            tsum_mul_left.symm
        _ ≤ uniformChannelOmega lam v s := by
            rw [uniformChannelOmega_def]
            exact (hsum_tail_θ.mul_left c).tsum_le_tsum hterm_le hsum_ω
    have hhalf_θ : (1 / 2 : ℝ) * uniformChannelTheta lam v s ≤
        uniformChannelTheta lam v s - (2 * (K : ℝ) + 1) := by linarith
    rw [le_div_iff₀ hθ_pos]
    calc (1 / 2 : ℝ) * c * uniformChannelTheta lam v s
        = c * ((1 / 2 : ℝ) * uniformChannelTheta lam v s) := by ring
      _ ≤ c * (uniformChannelTheta lam v s - (2 * (K : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hhalf_θ (by positivity)
      _ ≤ uniformChannelOmega lam v s := hω_lb
  have hint_const : IntegrableOn (fun _ : ℝ ↦ (1 / 2 : ℝ) * c) (Set.Ioc (-v) v) :=
    integrableOn_const (by simp [Real.volume_Ioc])
  have hint_ratio : IntegrableOn
      (fun s ↦ uniformChannelOmega lam v s / uniformChannelTheta lam v s) (Set.Ioc (-v) v) :=
    ((continuous_uniformChannelOmega_right hlam hv).div
      (continuous_uniformChannelTheta_right hlam hv)
      fun s ↦ (uniformChannelTheta_pos hlam hv s).ne').continuousOn.integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self
  have h_int_lb : ∫ _s in Set.Ioc (-v) v, (1 / 2 : ℝ) * c ≤
      ∫ s in Set.Ioc (-v) v, uniformChannelOmega lam v s / uniformChannelTheta lam v s :=
    setIntegral_mono_on hint_const hint_ratio measurableSet_Ioc fun s hs ↦
      hratio s (Set.Ioc_subset_Icc_self hs)
  have hconst_val : ∫ _s in Set.Ioc (-v) v, (1 / 2 : ℝ) * c =
      (2 * v) * ((1 / 2 : ℝ) * c) := by
    rw [setIntegral_const, Measure.real, Real.volume_Ioc,
      ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
    ring
  rw [uniformChannelQ_def]
  calc (1 / 2 : ℝ) * (2 * (K : ℝ) + 1) ^ 2 * v ^ 2
      = (2 * v)⁻¹ * ((2 * v) * ((1 / 2 : ℝ) * c)) := by
        dsimp only [c]
        field_simp [hv.ne']
    _ = (2 * v)⁻¹ * ∫ _s in Set.Ioc (-v) v, (1 / 2 : ℝ) * c := by rw [hconst_val]
    _ ≤ (2 * v)⁻¹ * ∫ s in Set.Ioc (-v) v,
          uniformChannelOmega lam v s / uniformChannelTheta lam v s :=
        mul_le_mul_of_nonneg_left h_int_lb (by positivity)

/-- Limit as $\lambda \downarrow 0$: $\lim_{\lambda \downarrow 0} Q_v(\lambda) = +\infty$ for
$v > 0$. -/
theorem tendsto_uniformChannelQ_nhdsWithin_zero {v : ℝ} (hv : 0 < v) :
    Filter.Tendsto (uniformChannelQ v) (𝓝[>] 0) Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro M
  have hK_tend : Filter.Tendsto (fun K : ℕ ↦ (1 / 2 : ℝ) * (2 * (K : ℝ) + 1) ^ 2 * v ^ 2)
      Filter.atTop Filter.atTop := by
    have hlin : Filter.Tendsto (fun K : ℕ ↦ 2 * (K : ℝ) + 1) Filter.atTop Filter.atTop :=
      ((tendsto_natCast_atTop_atTop.const_mul_atTop two_pos).atTop_add tendsto_const_nhds)
    have hsq : Filter.Tendsto (fun K : ℕ ↦ (2 * (K : ℝ) + 1) ^ 2) Filter.atTop Filter.atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hlin
    exact ((hsq.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)).atTop_mul_const (sq_pos_of_pos hv))
  obtain ⟨K, hK⟩ := (Filter.tendsto_atTop.mp hK_tend M).exists
  have hcont : ContinuousAt
      (fun lam : ℝ ↦ (4 * (K : ℝ) + 3) * Real.exp (-lam * (4 * (K : ℝ) + 3) ^ 2 * v ^ 2)) 0 := by
    fun_prop
  have h0 : (2 * (2 * (K : ℝ) + 1)) <
      (4 * (K : ℝ) + 3) * Real.exp (-0 * (4 * (K : ℝ) + 3) ^ 2 * v ^ 2) := by
    simp only [neg_zero, zero_mul, Real.exp_zero, mul_one]
    linarith
  have h_ev : ∀ᶠ lam in 𝓝[>] (0 : ℝ),
      2 * (2 * (K : ℝ) + 1) ≤
        (4 * (K : ℝ) + 3) * Real.exp (-lam * (4 * (K : ℝ) + 3) ^ 2 * v ^ 2) :=
    (hcont.tendsto.mono_left nhdsWithin_le_nhds).eventually (le_mem_nhds h0)
  filter_upwards [self_mem_nhdsWithin, h_ev] with lam hlam hsmall
  exact hK.trans (uniformChannelQ_lower_bound_of_small hv hlam K hsmall)

end PoissonAndLimitAtZero

/-! ### 3. Existence and Uniqueness of the Optimal Lagrange Multiplier $\lambda(u, v)$ -/

section OptimalLambda

/-- For every $v > 0$, the image of $(0, \infty)$ under $Q_v$ is $(v^2 / 3, \infty)$. -/
theorem image_uniformChannelQ_Ioi {v : ℝ} (hv : 0 < v) :
    uniformChannelQ v '' Set.Ioi 0 = Set.Ioi (v ^ 2 / 3) := by
  ext q
  constructor
  · rintro ⟨lam, hlam, rfl⟩
    exact lt_uniformChannelQ hv hlam
  · intro hq
    have hq_gt : v ^ 2 / 3 < q := hq
    have ha_ev : ∀ᶠ lam in 𝓝[>] (0 : ℝ), q < uniformChannelQ v lam :=
      (tendsto_uniformChannelQ_nhdsWithin_zero hv).eventually_gt_atTop q
    obtain ⟨a, hqa, ha_pos⟩ := (ha_ev.and self_mem_nhdsWithin).exists
    have hb_ev : ∀ᶠ lam in Filter.atTop, uniformChannelQ v lam < q :=
      (tendsto_uniformChannelQ_atTop hv).eventually (gt_mem_nhds hq_gt)
    obtain ⟨b, hqb, hab⟩ := (hb_ev.and (eventually_ge_atTop a)).exists
    have hsub : Set.Icc a b ⊆ Set.Ioi 0 := fun x hx ↦ lt_of_lt_of_le ha_pos hx.1
    have hivt := intermediate_value_Icc' hab ((continuousOn_uniformChannelQ hv).mono hsub)
    obtain ⟨lam, hlam_mem, hlam_eq⟩ := hivt ⟨hqb.le, hqa.le⟩
    exact ⟨lam, hsub hlam_mem, hlam_eq⟩

/-- For any $v > 0$ and $q > v^2 / 3$, there exists a unique $\lambda > 0$ with
$Q_v(\lambda) = q$. -/
theorem existsUnique_uniformChannelQ_eq {v q : ℝ} (hv : 0 < v) (hq : v ^ 2 / 3 < q) :
    ∃! lam : ℝ, 0 < lam ∧ uniformChannelQ v lam = q := by
  have hmem : q ∈ uniformChannelQ v '' Set.Ioi 0 := by
    rw [image_uniformChannelQ_Ioi hv]
    exact hq
  obtain ⟨lam, hlam, hQ⟩ := hmem
  refine ⟨lam, ⟨hlam, hQ⟩, fun lam' ⟨hlam', hQ'⟩ ↦ ?_⟩
  exact (strictAntiOn_uniformChannelQ hv).injOn hlam' hlam (hQ'.trans hQ.symm)

/-- For any $u > 0$ and $v > 0$, there exists a unique $\lambda > 0$ solving
$Q_v(\lambda) = u + v^2 / 3$. -/
theorem existsUnique_uniformChannelQ_eq_add {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    ∃! lam : ℝ, 0 < lam ∧ uniformChannelQ v lam = u + v ^ 2 / 3 :=
  existsUnique_uniformChannelQ_eq hv (by linarith)

/-- The unique Lagrange multiplier $\lambda(u, v) > 0$ satisfying $Q_v(\lambda) = u + v^2 / 3$
for $u > 0$ and $v > 0$ (totalized to $0$ outside the positive quadrant). -/
noncomputable def optimalLambda (u v : ℝ) : ℝ :=
  if h : 0 < u ∧ 0 < v then (existsUnique_uniformChannelQ_eq_add h.1 h.2).exists.choose else 0

/-- Structural unfolding of `Papers.«arxiv-2607.14352».optimalLambda`. -/
theorem optimalLambda_def (u v : ℝ) :
    optimalLambda u v =
      if h : 0 < u ∧ 0 < v then (existsUnique_uniformChannelQ_eq_add h.1 h.2).exists.choose
      else 0 := by rfl

/-- Positivity of `optimalLambda u v` for $u > 0$ and $v > 0$. -/
theorem optimalLambda_pos {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    0 < optimalLambda u v := by
  simp only [optimalLambda_def, hu, hv, and_self, ↓reduceDIte]
  exact (existsUnique_uniformChannelQ_eq_add hu hv).exists.choose_spec.1

/-- Defining equation $Q_v(\lambda(u, v)) = u + v^2 / 3$ for $u > 0$ and $v > 0$. -/
theorem uniformChannelQ_optimalLambda {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    uniformChannelQ v (optimalLambda u v) = u + v ^ 2 / 3 := by
  simp only [optimalLambda_def, hu, hv, and_self, ↓reduceDIte]
  exact (existsUnique_uniformChannelQ_eq_add hu hv).exists.choose_spec.2

/-- Uniqueness characterization of `optimalLambda u v`: any $\lambda > 0$ satisfying
$Q_v(\lambda) = u + v^2 / 3$ equals `optimalLambda u v`. -/
theorem eq_optimalLambda_of_uniformChannelQ_eq {u v lam : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hlam : 0 < lam) (hQ : uniformChannelQ v lam = u + v ^ 2 / 3) :
    lam = optimalLambda u v :=
  (existsUnique_uniformChannelQ_eq_add hu hv).unique ⟨hlam, hQ⟩
    ⟨optimalLambda_pos hu hv, uniformChannelQ_optimalLambda hu hv⟩

/-- Equivalence characterization of `optimalLambda u v` for $u, v, \lambda > 0$. -/
theorem uniformChannelQ_eq_add_iff {u v lam : ℝ} (hu : 0 < u) (hv : 0 < v) (hlam : 0 < lam) :
    uniformChannelQ v lam = u + v ^ 2 / 3 ↔ lam = optimalLambda u v :=
  ⟨eq_optimalLambda_of_uniformChannelQ_eq hu hv hlam,
    fun h ↦ h ▸ uniformChannelQ_optimalLambda hu hv⟩

end OptimalLambda

end Papers.arxiv_2607_14352
end
