module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Valencia-Negrete, J. Flores, M. Perez,
   M. Romero de Terreros, M. Favela, "A Differential Algebraic Framework for Boundary Layer
   $α$-Models", arXiv:2609.16442, https://arxiv.org/abs/2609.16442v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: C. Valencia-Negrete, J. Flores, M. Perez,
M. Romero de Terreros, and M. Favela, "A Differential Algebraic Framework for Boundary Layer
alpha-Models", arXiv:2609.16442 (v1), https://arxiv.org/abs/2609.16442v1. Original paper copyright
(c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2609_16442/README.md.
-/

public import Papers.arxiv_2609_16442.HelmholtzModes

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Helmholtz Spectral-Shield Derivative Bounds, Maximum Principle, and Countdown Floor Scaling

This module formalizes the spectral-shield derivative ceilings, the general one-dimensional
elliptic Dirichlet maximum principle, and the self-similar countdown floor and contracting-pulse
scaling laws from Section 4 of C. Valencia-Negrete, J. Flores, M. Perez, M. Romero de Terreros,
and M. Favela, *A Differential Algebraic Framework for Boundary Layer $\alpha$-Models*
(`arXiv:2609.16442v1`), building on `Papers.arxiv_2609_16442.HelmholtzModes` under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2609_16442.div_one_add_sq_le_half`,
  `Papers.arxiv_2609_16442.div_one_add_sq_eq_half_iff`,
  `Papers.arxiv_2609_16442.sq_div_one_add_sq_lt_one`,
  `Papers.arxiv_2609_16442.mul_abs_partialFst_filteredChannelPulse_le`,
  `Papers.arxiv_2609_16442.mul_abs_deriv_filteredPulse1D_le`,
  `Papers.arxiv_2609_16442.mul_abs_deriv_filteredPulse1D_halfPoint`,
  `Papers.arxiv_2609_16442.tendsto_abs_deriv_oscillatoryPulse1D_atTop`,
  `Papers.arxiv_2609_16442.abs_partialFst_partialFst_filteredChannelPulse_le`,
  `Papers.arxiv_2609_16442.abs_laplacian_filteredChannelPulse_le`,
  `Papers.arxiv_2609_16442.abs_deriv_deriv_filteredPulse1D_le`,
  `Papers.arxiv_2609_16442.elliptic_dirichlet_helmholtzOneDimOp_bounds`:
  uniform spectral-shield gradient ceiling `|A_raw| / (2 α)` (attained at the half-transmission
  wavelength `λ = 2π α`) and curvature ceiling `|A_raw| / α²` across all wavelengths `λ > 0`,
  together with the general non-modal 1D elliptic Dirichlet maximum principle `|ū| ≤ M` and
  curvature cap `|ū''| ≤ 2 M / α²` on `[-R, R]`.
* `Papers.arxiv_2609_16442.floorTime`,
  `Papers.arxiv_2609_16442.floorAmplitudeScale`,
  `Papers.arxiv_2609_16442.sqrt_mul_floorTime_div`,
  `Papers.arxiv_2609_16442.floorAmplitudeScale_eq_pow_product`,
  `Papers.arxiv_2609_16442.deriv_log_floorTime_exp`,
  `Papers.arxiv_2609_16442.deriv_log_floorAmplitudeScale_exp`,
  `Papers.arxiv_2609_16442.tendsto_filtered_selfSimilar_contracting_pulse_zero`,
  `Papers.arxiv_2609_16442.tendsto_filtered_fixed_wavelength_pulse_atTop`:
  self-similar countdown floor time `C α² / ν`, amplitude scaling law `∝ α^{-(1 + 2h)}`, exact
  log-log slopes `+2` and `-(1 + 2h)` (`-102 / 100` at `h = 1 / 100`), and the contrast between
  choking of a self-similarly contracting pulse (`λ ∝ √τ`) and blow-up of a fixed-wavelength
  pulse as `τ → 0⁺`.

## Source correspondence

Corresponds to the derivative-shield, countdown-floor, and contracting-pulse analysis in Section 4
(`template.tex`, lines 503–510, 585–613, 738–791):

* Spectral derivative ceilings and Dirichlet elliptic curvature bound (lines 503–510, 738–743,
  780–791): `mul_abs_partialFst_filteredChannelPulse_le`, `mul_abs_deriv_filteredPulse1D_le`,
  `mul_abs_deriv_filteredPulse1D_halfPoint`, `tendsto_abs_deriv_oscillatoryPulse1D_atTop`,
  `abs_partialFst_partialFst_filteredChannelPulse_le`, `abs_laplacian_filteredChannelPulse_le`,
  `abs_deriv_deriv_filteredPulse1D_le`, `elliptic_dirichlet_helmholtzOneDimOp_bounds`.
* Countdown floor laws (`\label{subsec:piso}`, Eq. (5), lines 599–613):
  `floorTime`, `floorAmplitudeScale`, `sqrt_mul_floorTime_div`,
  `floorAmplitudeScale_eq_pow_product`, `deriv_log_floorTime_exp`,
  `deriv_log_floorAmplitudeScale_exp`.
* Contracting self-similar pulse choking vs. fixed-wavelength blow-up (lines 595–598, 756–768):
  `tendsto_filtered_selfSimilar_contracting_pulse_zero`,
  `tendsto_filtered_fixed_wavelength_pulse_atTop`.

## Formalization Notes

* **Boundary conditions for global derivative bounds (Theorem 2, lines 503–510 vs. lines
  780–791)**: While the prose of Theorem 2 invokes only wall data at `y = 0`, global `1 / α²`
  derivative caps require eliminating the homogeneous exponential kernel `sinh(y / α)` of
  `1 - α² ∂_{yy}`. Imposing two-sided homogeneous Dirichlet conditions `ū(±R) = 0` or restricting
  to bounded oscillatory modes (Subsection `subsec:escudo`, lines 691–791) yields the exact
  `|A_raw| / (2 α)` gradient cap and `O(1 / α²)` curvature bounds formalized here.
-/

@[expose] public section

namespace Papers.arxiv_2609_16442

open Filter Set
open scoped ContDiff Topology

/-! ### 1. Spectral-Shield Derivative Caps and 1D Elliptic Maximum Principle -/

section DerivativeShields

/-- Universal algebraic gradient-shield inequality `κ / (1 + κ²) ≤ 1 / 2` for all `κ : ℝ`. -/
theorem div_one_add_sq_le_half (κ : ℝ) :
    κ / (1 + κ ^ 2) ≤ 1 / 2 := by
  have hden : 0 < 1 + κ ^ 2 := by positivity
  rw [div_le_iff₀ hden]
  nlinarith [sq_nonneg (κ - 1)]

/-- Equality `κ / (1 + κ²) = 1 / 2` holds if and only if `κ = 1`. -/
theorem div_one_add_sq_eq_half_iff (κ : ℝ) :
    κ / (1 + κ ^ 2) = 1 / 2 ↔ κ = 1 := by
  have hden : 1 + κ ^ 2 ≠ 0 := by positivity
  constructor
  · intro h
    field_simp [hden] at h
    have hsq : (κ - 1) ^ 2 = 0 := by linarith
    linarith [sq_eq_zero_iff.mp hsq]
  · rintro rfl
    norm_num

/-- Universal algebraic curvature-shield inequality `κ² / (1 + κ²) < 1` for all `κ : ℝ`. -/
theorem sq_div_one_add_sq_lt_one (κ : ℝ) :
    κ ^ 2 / (1 + κ ^ 2) < 1 :=
  (div_lt_one (by positivity)).mpr (by linarith)

private lemma abs_cos_mul_abs_cos_le_one (a b : ℝ) : |Real.cos a| * |Real.cos b| ≤ 1 := by
  nlinarith [Real.abs_cos_le_one a, Real.abs_cos_le_one b, abs_nonneg (Real.cos a),
    abs_nonneg (Real.cos b)]

private lemma abs_sin_mul_abs_cos_le_one (a b : ℝ) : |Real.sin a| * |Real.cos b| ≤ 1 := by
  nlinarith [Real.abs_sin_le_one a, Real.abs_cos_le_one b, abs_nonneg (Real.sin a),
    abs_nonneg (Real.cos b)]

/-- Uniform streamwise gradient shield for the two-dimensional filtered channel mode: for all
`0 < α`, `0 < lam`, `R, Araw : ℝ`, and `q : ℝ × ℝ`,
`α * |partialFst (filteredChannelPulse α Araw lam R) q| ≤ |Araw| / 2`, independently of `lam`. -/
theorem mul_abs_partialFst_filteredChannelPulse_le {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (Araw R : ℝ) (q : ℝ × ℝ) :
    α * |partialFst (filteredChannelPulse α Araw lam R) q| ≤ |Araw| / 2 := by
  rw [partialFst_filteredChannelPulse, partialFst_oscillatoryChannelPulse]
  set κ := 2 * Real.pi * α / lam
  have hκ_pos : 0 < κ := by positivity [Real.pi_pos]
  have hT_pos : 0 < spectralTransfer α lam R := (spectralTransfer_le_wideBoxTransfer α lam R).1
  have hT_le : spectralTransfer α lam R ≤ 1 / (1 + κ ^ 2) :=
    (spectralTransfer_le_wideBoxTransfer α lam R).2
  have h2pi : 0 < 2 * Real.pi / lam := by positivity [Real.pi_pos]
  have hrew : α * |(spectralTransfer α lam R *
      (2 * Real.pi / lam * Araw * Real.cos (2 * Real.pi * q.1 / lam) *
        Real.cos (transverseWavenumber R * q.2)))| =
      |Araw| * (spectralTransfer α lam R * κ) *
        (|Real.cos (2 * Real.pi * q.1 / lam)| * |Real.cos (transverseWavenumber R * q.2)|) := by
    simp only [abs_mul, abs_of_pos hT_pos, abs_of_pos h2pi]
    dsimp [κ]; ring
  have hTκ : spectralTransfer α lam R * κ ≤ 1 / 2 := by
    calc
      spectralTransfer α lam R * κ ≤ (1 / (1 + κ ^ 2)) * κ :=
        mul_le_mul_of_nonneg_right hT_le hκ_pos.le
      _ = κ / (1 + κ ^ 2) := one_div_mul_eq_div _ _
      _ ≤ 1 / 2 := div_one_add_sq_le_half κ
  rw [hrew]
  calc
    |Araw| * (spectralTransfer α lam R * κ) *
        (|Real.cos (2 * Real.pi * q.1 / lam)| * |Real.cos (transverseWavenumber R * q.2)|) ≤
      |Araw| * (1 / 2) * 1 := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hTκ (abs_nonneg _))
          (abs_cos_mul_abs_cos_le_one _ _) ?_ (by positivity)
        positivity
    _ = |Araw| / 2 := by ring

/-- Uniform gradient shield for the one-dimensional wide-box filtered mode: for all `0 < α`,
`0 < lam`, and `Araw, x : ℝ`, `α * |deriv (filteredPulse1D α Araw lam) x| ≤ |Araw| / 2`. -/
theorem mul_abs_deriv_filteredPulse1D_le {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (Araw x : ℝ) :
    α * |deriv (filteredPulse1D α Araw lam) x| ≤ |Araw| / 2 := by
  rw [deriv_filteredPulse1D, deriv_oscillatoryPulse1D]
  set κ := 2 * Real.pi * α / lam
  have hW_pos : 0 < wideBoxTransfer α lam := by rw [wideBoxTransfer_def]; positivity
  have h2pi : 0 < 2 * Real.pi / lam := by positivity [Real.pi_pos]
  have hrew : α * |(wideBoxTransfer α lam *
      (Araw * (2 * Real.pi / lam) * Real.cos (2 * Real.pi * x / lam)))| =
      |Araw| * (κ / (1 + κ ^ 2)) * |Real.cos (2 * Real.pi * x / lam)| := by
    simp only [abs_mul, abs_of_pos hW_pos, abs_of_pos h2pi]
    rw [wideBoxTransfer_def]
    dsimp [κ]; ring
  rw [hrew]
  calc
    |Araw| * (κ / (1 + κ ^ 2)) * |Real.cos (2 * Real.pi * x / lam)| ≤
      |Araw| * (1 / 2) * 1 := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left (div_one_add_sq_le_half κ) (abs_nonneg _))
          (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
    _ = |Araw| / 2 := by ring

/-- Exact attainment of the gradient ceiling `|Araw| / 2` at the half-transmission wavelength
`lam = 2π α` (`0 < α`) and `x = 0`. -/
theorem mul_abs_deriv_filteredPulse1D_halfPoint {α : ℝ} (hα : 0 < α) (Araw : ℝ) :
    α * |deriv (filteredPulse1D α Araw (2 * Real.pi * α)) 0| = |Araw| / 2 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hhalf : wideBoxTransfer α (2 * Real.pi * α) = 1 / 2 :=
    ((wideBoxTransfer_eq_half_iff hα (by positivity)).1).mpr rfl
  have hdiv : 2 * Real.pi / (2 * Real.pi * α) = 1 / α := by field_simp [hα.ne', hpi.ne']
  rw [deriv_filteredPulse1D, hhalf, deriv_oscillatoryPulse1D, mul_zero, zero_div, Real.cos_zero,
    mul_one, hdiv]
  have hprod : 1 / 2 * (Araw * (1 / α)) = Araw * (1 / (2 * α)) := by ring
  rw [hprod, abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * α))]
  field_simp [hα.ne']

/-- Unfiltered short-wave gradient blow-up: for `Araw ≠ 0`, the unfiltered gradient at `x = 0`
diverges to `+∞` as `lam → 0⁺`. -/
theorem tendsto_abs_deriv_oscillatoryPulse1D_atTop {Araw : ℝ} (hA : Araw ≠ 0) :
    Tendsto (fun lam ↦ |deriv (oscillatoryPulse1D Araw lam) 0|) (𝓝[>] 0) atTop := by
  have hev : (fun lam : ℝ ↦ (2 * Real.pi * |Araw|) * lam⁻¹) =ᶠ[𝓝[>] (0 : ℝ)]
      fun lam ↦ |deriv (oscillatoryPulse1D Araw lam) 0| := by
    filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
    rw [deriv_oscillatoryPulse1D, mul_zero, zero_div, Real.cos_zero, mul_one,
      abs_mul, abs_of_pos (by positivity [Real.pi_pos] : 0 < 2 * Real.pi / lam)]
    ring
  have hc : 0 < 2 * Real.pi * |Araw| := mul_pos (by positivity [Real.pi_pos]) (abs_pos.mpr hA)
  exact (tendsto_inv_nhdsGT_zero.const_mul_atTop hc).congr' hev

/-- Uniform `1 / α²` streamwise curvature shield for the two-dimensional filtered channel mode:
for all `0 < α`, `0 < lam`, `Araw, R : ℝ`, and `q : ℝ × ℝ`,
`|partialFst (partialFst (filteredChannelPulse α Araw lam R)) q| ≤ |Araw| / α²`. -/
theorem abs_partialFst_partialFst_filteredChannelPulse_le {α lam : ℝ} (hα : 0 < α)
    (hlam : 0 < lam) (Araw R : ℝ) (q : ℝ × ℝ) :
    |partialFst (partialFst (filteredChannelPulse α Araw lam R)) q| ≤ |Araw| / α ^ 2 := by
  rw [partialFst_partialFst_filteredChannelPulse, partialFst_partialFst_oscillatoryChannelPulse,
    oscillatoryChannelPulse_def]
  set κ := 2 * Real.pi * α / lam
  have hT_pos : 0 < spectralTransfer α lam R := (spectralTransfer_le_wideBoxTransfer α lam R).1
  have hT_le : spectralTransfer α lam R ≤ 1 / (1 + κ ^ 2) :=
    (spectralTransfer_le_wideBoxTransfer α lam R).2
  have hrew : |(spectralTransfer α lam R *
      (-(2 * Real.pi / lam) ^ 2 *
        (Araw * Real.sin (2 * Real.pi * q.1 / lam) * Real.cos (transverseWavenumber R * q.2))))| =
      (|Araw| / α ^ 2) * (spectralTransfer α lam R * κ ^ 2) *
        (|Real.sin (2 * Real.pi * q.1 / lam)| * |Real.cos (transverseWavenumber R * q.2)|) := by
    have h2pi_nn : 0 ≤ (2 * Real.pi / lam) ^ 2 := sq_nonneg _
    simp only [abs_mul, abs_neg, abs_of_pos hT_pos, abs_of_nonneg h2pi_nn]
    dsimp [κ]; field_simp [hα.ne', hlam.ne']
  have hTκ : spectralTransfer α lam R * κ ^ 2 ≤ 1 := by
    calc
      spectralTransfer α lam R * κ ^ 2 ≤ (1 / (1 + κ ^ 2)) * κ ^ 2 :=
        mul_le_mul_of_nonneg_right hT_le (sq_nonneg κ)
      _ = κ ^ 2 / (1 + κ ^ 2) := one_div_mul_eq_div _ _
      _ ≤ 1 := (sq_div_one_add_sq_lt_one κ).le
  rw [hrew]
  calc
    (|Araw| / α ^ 2) * (spectralTransfer α lam R * κ ^ 2) *
        (|Real.sin (2 * Real.pi * q.1 / lam)| * |Real.cos (transverseWavenumber R * q.2)|) ≤
      (|Araw| / α ^ 2) * 1 * 1 := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hTκ (by positivity))
          (abs_sin_mul_abs_cos_le_one _ _) (by positivity) (by positivity)
    _ = |Araw| / α ^ 2 := by ring

/-- Uniform `1 / α²` full planar Laplacian shield for `filteredChannelPulse`: for all `0 < α`,
`Araw, lam, R : ℝ`, and `q : ℝ × ℝ`, `|Δ ū(q)| ≤ |Araw| / α²`. -/
theorem abs_laplacian_filteredChannelPulse_le {α : ℝ} (hα : 0 < α)
    (Araw lam R : ℝ) (q : ℝ × ℝ) :
    |partialFst (partialFst (filteredChannelPulse α Araw lam R)) q +
        partialSnd (partialSnd (filteredChannelPulse α Araw lam R)) q| ≤
      |Araw| / α ^ 2 := by
  have hsum : partialFst (partialFst (filteredChannelPulse α Araw lam R)) q +
      partialSnd (partialSnd (filteredChannelPulse α Araw lam R)) q =
      -((spectralTransfer α lam R *
        ((2 * Real.pi * α / lam) ^ 2 + α ^ 2 * transverseWavenumber R ^ 2)) / α ^ 2) *
        oscillatoryChannelPulse Araw lam R q := by
    rw [partialFst_partialFst_filteredChannelPulse, partialSnd_partialSnd_filteredChannelPulse,
      partialFst_partialFst_oscillatoryChannelPulse,
      partialSnd_partialSnd_oscillatoryChannelPulse]
    field_simp [hα.ne']; ring
  have hratio : spectralTransfer α lam R *
      ((2 * Real.pi * α / lam) ^ 2 + α ^ 2 * transverseWavenumber R ^ 2) ≤ 1 := by
    rw [spectralTransfer_def, one_div_mul_eq_div]
    exact (div_lt_one (by positivity)).mpr (by linarith) |>.le
  have hT := (spectralTransfer_le_wideBoxTransfer α lam R).1
  have hu_le : |oscillatoryChannelPulse Araw lam R q| ≤ |Araw| := by
    rw [oscillatoryChannelPulse_def, abs_mul, abs_mul, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (abs_sin_mul_abs_cos_le_one _ _) (abs_nonneg _)).trans
      (by rw [mul_one])
  rw [hsum, abs_mul, abs_neg, abs_of_nonneg (by positivity)]
  calc
    (spectralTransfer α lam R *
        ((2 * Real.pi * α / lam) ^ 2 + α ^ 2 * transverseWavenumber R ^ 2)) / α ^ 2 *
        |oscillatoryChannelPulse Araw lam R q| ≤
      (1 / α ^ 2) * |Araw| := by gcongr
    _ = |Araw| / α ^ 2 := by ring

/-- Uniform `1 / α²` second-derivative shield for the one-dimensional wide-box filtered mode:
for all `0 < α` and `Araw, lam, x : ℝ`,
`|deriv (deriv (filteredPulse1D α Araw lam)) x| ≤ |Araw| / α²`. -/
theorem abs_deriv_deriv_filteredPulse1D_le {α : ℝ} (hα : 0 < α) (Araw lam x : ℝ) :
    |deriv (deriv (filteredPulse1D α Araw lam)) x| ≤ |Araw| / α ^ 2 := by
  have hd2 : deriv (deriv (filteredPulse1D α Araw lam)) x =
      -((wideBoxTransfer α lam * (2 * Real.pi * α / lam) ^ 2) / α ^ 2) *
        oscillatoryPulse1D Araw lam x := by
    rw [deriv_deriv_filteredPulse1D, deriv_deriv_oscillatoryPulse1D]
    field_simp [hα.ne']
  have hW_pos : 0 < wideBoxTransfer α lam := by rw [wideBoxTransfer_def]; positivity
  have hratio : wideBoxTransfer α lam * (2 * Real.pi * α / lam) ^ 2 ≤ 1 := by
    rw [wideBoxTransfer_def, one_div_mul_eq_div]; exact (sq_div_one_add_sq_lt_one _).le
  have hu_le : |oscillatoryPulse1D Araw lam x| ≤ |Araw| := by
    rw [oscillatoryPulse1D_def, abs_mul]
    exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)).trans
      (by rw [mul_one])
  rw [hd2, abs_mul, abs_neg, abs_of_nonneg (by positivity)]
  calc
    wideBoxTransfer α lam * (2 * Real.pi * α / lam) ^ 2 / α ^ 2 *
        |oscillatoryPulse1D Araw lam x| ≤
      (1 / α ^ 2) * |Araw| := by gcongr
    _ = |Araw| / α ^ 2 := by ring

private lemma deriv_deriv_nonpos_of_isLocalMax {R y₀ : ℝ} {v : ℝ → ℝ}
    (hy₀ : y₀ ∈ Set.Ioo (-R) R) (hmax : IsLocalMax v y₀)
    (hd1 : ∀ y ∈ Set.Ioo (-R) R, DifferentiableAt ℝ v y)
    (hd2 : DifferentiableAt ℝ (deriv v) y₀) :
    deriv (deriv v) y₀ ≤ 0 := by
  by_contra! hpos
  have hd0 : deriv v y₀ = 0 := hmax.deriv_eq_zero
  have hsl := (hasDerivAt_iff_tendsto_slope.mp hd2.hasDerivAt).mono_left (nhdsGT_le_nhdsNE y₀)
  rw [slope_fun_def_field] at hsl
  have hev_pos : ∀ᶠ z in 𝓝[>] y₀, 0 < (deriv v z - deriv v y₀) / (z - y₀) :=
    hsl.eventually (Ioi_mem_nhds hpos)
  have hev_max : ∀ᶠ z in 𝓝[>] y₀, v z ≤ v y₀ := nhdsWithin_le_nhds hmax
  have hev_in : ∀ᶠ z in 𝓝[>] y₀, z < R :=
    Filter.Eventually.mono (nhdsWithin_le_nhds (Ioo_mem_nhds hy₀.1 hy₀.2)) fun _ hz ↦ hz.2
  obtain ⟨b, hy₀b, hb⟩ := (nhdsGT_basis y₀).eventually_iff.mp (hev_pos.and (hev_max.and hev_in))
  set y := (y₀ + b) / 2
  have hy_mem : y ∈ Set.Ioo y₀ b := ⟨by dsimp [y]; linarith, by dsimp [y]; linarith⟩
  have hy_le : v y ≤ v y₀ := (hb hy_mem).2.1
  have hy_ltR : y < R := (hb hy_mem).2.2
  have hcont : ContinuousOn v (Set.Icc y₀ y) := fun z hz ↦
    (hd1 z ⟨lt_of_lt_of_le hy₀.1 hz.1, lt_of_le_of_lt hz.2 hy_ltR⟩).continuousAt
      |>.continuousWithinAt
  have hdiff : DifferentiableOn ℝ v (Set.Ioo y₀ y) := fun z hz ↦
    (hd1 z ⟨lt_trans hy₀.1 hz.1, lt_trans hz.2 hy_ltR⟩).differentiableWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope v hy_mem.1 hcont hdiff
  have hc_mem : c ∈ Set.Ioo y₀ b := ⟨hc.1, lt_trans hc.2 hy_mem.2⟩
  have hpos_q := (hb hc_mem).1
  rw [hd0, sub_zero, div_pos_iff_of_pos_right (sub_pos.mpr hc.1)] at hpos_q
  have hnonpos_q : (v y - v y₀) / (y - y₀) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy_le) (sub_pos.mpr hy_mem.1).le
  linarith

private lemma uBar_le_of_helmholtzOneDimOp_le {R α M : ℝ} (hR : 0 < R) (hM : 0 ≤ M)
    {v : ℝ → ℝ} (hcont : ContinuousOn v (Set.Icc (-R) R))
    (hd : ∀ y ∈ Set.Ioo (-R) R, DifferentiableAt ℝ v y ∧ DifferentiableAt ℝ (deriv v) y)
    (hL : v (-R) = 0) (hR_bc : v R = 0)
    (hpde : ∀ y ∈ Set.Ioo (-R) R, helmholtzOneDimOp α v y ≤ M) :
    ∀ y ∈ Set.Icc (-R) R, v y ≤ M := by
  have hne : (Set.Icc (-R) R).Nonempty := ⟨0, by linarith, by linarith⟩
  obtain ⟨y₀, hy₀, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hcont
  intro y hy
  refine (hmax hy).trans ?_
  rcases eq_or_lt_of_le hy₀.1 with h_eqL | h_gtL
  · rw [← h_eqL, hL]; exact hM
  · rcases eq_or_lt_of_le hy₀.2 with h_eqR | h_ltR
    · rw [h_eqR, hR_bc]; exact hM
    · have hy₀_in : y₀ ∈ Set.Ioo (-R) R := ⟨h_gtL, h_ltR⟩
      have hloc : IsLocalMax v y₀ :=
        hmax.isLocalMax (mem_of_superset (Ioo_mem_nhds h_gtL h_ltR) Ioo_subset_Icc_self)
      have hdd : deriv (deriv v) y₀ ≤ 0 :=
        deriv_deriv_nonpos_of_isLocalMax hy₀_in hloc (fun z hz ↦ (hd z hz).1) (hd y₀ hy₀_in).2
      have hα2 : 0 ≤ α ^ 2 := sq_nonneg α
      have hnonneg : 0 ≤ -α ^ 2 * deriv (deriv v) y₀ := by nlinarith
      have hval := hpde y₀ hy₀_in
      rw [helmholtzOneDimOp_def] at hval
      linarith

/-- **General 1D Elliptic Dirichlet Maximum Principle and `1 / α²` Curvature Cap**: for any
`uBar, u : ℝ → ℝ` on `[-R, R]` (`0 < R`, `0 < α`) with `uBar` continuous on `[-R, R]`, twice
differentiable on `(-R, R)`, vanishing at `±R`, and solving `ū - α² ū'' = u` on `(-R, R)` with
`|u(y)| ≤ M` (`0 ≤ M`), one has `|uBar y| ≤ M` on `[-R, R]` and
`|deriv (deriv uBar) y| ≤ 2 * M / α²` on `(-R, R)`. -/
theorem elliptic_dirichlet_helmholtzOneDimOp_bounds {R α M : ℝ} (hR : 0 < R) (hα : 0 < α)
    (hM : 0 ≤ M) {uBar u : ℝ → ℝ}
    (hcont : ContinuousOn uBar (Set.Icc (-R) R))
    (hd : ∀ y ∈ Set.Ioo (-R) R, DifferentiableAt ℝ uBar y ∧ DifferentiableAt ℝ (deriv uBar) y)
    (hbcL : uBar (-R) = 0) (hbcR : uBar R = 0)
    (hpde : ∀ y ∈ Set.Ioo (-R) R, helmholtzOneDimOp α uBar y = u y)
    (hu : ∀ y ∈ Set.Ioo (-R) R, |u y| ≤ M) :
    (∀ y ∈ Set.Icc (-R) R, |uBar y| ≤ M) ∧
      (∀ y ∈ Set.Ioo (-R) R, |deriv (deriv uBar) y| ≤ 2 * M / α ^ 2) := by
  have hupper : ∀ y ∈ Set.Icc (-R) R, uBar y ≤ M :=
    uBar_le_of_helmholtzOneDimOp_le hR hM hcont hd hbcL hbcR fun y hy ↦
      (hpde y hy).le.trans (le_abs_self (u y) |>.trans (hu y hy))
  have hd_neg : ∀ y ∈ Set.Ioo (-R) R,
      DifferentiableAt ℝ (fun z ↦ -uBar z) y ∧
        DifferentiableAt ℝ (deriv (fun z ↦ -uBar z)) y := fun y hy ↦ by
    refine ⟨(hd y hy).1.neg, ?_⟩
    have hneg_d : deriv (fun z ↦ -uBar z) = fun z ↦ -deriv uBar z :=
      funext fun _ ↦ deriv.neg
    rw [hneg_d]
    exact (hd y hy).2.neg
  have hlower : ∀ y ∈ Set.Icc (-R) R, -uBar y ≤ M :=
    uBar_le_of_helmholtzOneDimOp_le hR hM hcont.neg hd_neg
      (by simp [hbcL]) (by simp [hbcR]) fun y hy ↦ by
        rw [helmholtzOneDimOp_neg, hpde y hy]
        exact (neg_le_abs (u y)).trans (hu y hy)
  have habs : ∀ y ∈ Set.Icc (-R) R, |uBar y| ≤ M := fun y hy ↦
    abs_le.mpr ⟨by linarith [hlower y hy], hupper y hy⟩
  refine ⟨habs, fun y hy ↦ ?_⟩
  have hrel : α ^ 2 * deriv (deriv uBar) y = uBar y - u y := by
    have h := hpde y hy
    rw [helmholtzOneDimOp_def] at h
    linarith
  have hα2 : 0 < α ^ 2 := sq_pos_of_pos hα
  rw [le_div_iff₀ hα2, mul_comm, ← abs_of_pos hα2, ← abs_mul, hrel]
  calc
    |uBar y - u y| ≤ |uBar y| + |u y| := abs_sub _ _
    _ ≤ M + M := add_le_add (habs y (Ioo_subset_Icc_self hy)) (hu y hy)
    _ = 2 * M := by ring

end DerivativeShields

/-! ### 2. Self-Similar Countdown Floor Scaling Laws and Contracting-Pulse Choking -/

section CountdownFloor

/-- Countdown floor time `τ_f = C α² / ν` at which the self-similar core scale `√(ν τ)` matches a
fixed fraction `√C` of the Helmholtz filter width `α`. -/
noncomputable def floorTime (C α ν : ℝ) : ℝ :=
  C * α ^ 2 / ν

/-- Definitional unfolding of `floorTime`. -/
theorem floorTime_def (C α ν : ℝ) :
    floorTime C α ν = C * α ^ 2 / ν := rfl

@[simp, grind =]
theorem floorTime_apply (C α ν : ℝ) :
    floorTime C α ν = C * α ^ 2 / ν := rfl

/-- Strict positivity of `floorTime C α ν` for `0 < C`, `0 < α`, and `0 < ν`. -/
theorem floorTime_pos {C α ν : ℝ} (hC : 0 < C) (hα : 0 < α) (hν : 0 < ν) :
    0 < floorTime C α ν := by
  rw [floorTime_def]
  positivity

/-- Self-similar floor amplitude scaling `τ_f^{-(1/2 + h)}` with blow-up exponent
`A = 1 / 2 + h`. -/
noncomputable def floorAmplitudeScale (C α ν h : ℝ) : ℝ :=
  floorTime C α ν ^ (-(1 / 2 + h))

/-- Definitional unfolding of `floorAmplitudeScale`. -/
theorem floorAmplitudeScale_def (C α ν h : ℝ) :
    floorAmplitudeScale C α ν h = floorTime C α ν ^ (-(1 / 2 + h)) := rfl

@[simp, grind =]
theorem floorAmplitudeScale_apply (C α ν h : ℝ) :
    floorAmplitudeScale C α ν h = floorTime C α ν ^ (-(1 / 2 + h)) := rfl

/-- Strict positivity of `floorAmplitudeScale C α ν h` for `0 < C`, `0 < α`, and `0 < ν`. -/
theorem floorAmplitudeScale_pos {C α ν : ℝ} (hC : 0 < C) (hα : 0 < α) (hν : 0 < ν) (h : ℝ) :
    0 < floorAmplitudeScale C α ν h :=
  Real.rpow_pos_of_pos (floorTime_pos hC hα hν) _

/-- At the floor time `τ_f = floorTime C α ν` (`0 < C`, `0 < α`, `0 < ν`), the diffusive-to-filter
scale ratio `√(ν τ_f) / α` equals the dimensionless constant `√C`. -/
theorem sqrt_mul_floorTime_div {C α ν : ℝ} (hC : 0 < C) (hα : 0 < α) (hν : 0 < ν) :
    Real.sqrt (ν * floorTime C α ν) / α = Real.sqrt C := by
  have hprod : ν * floorTime C α ν = C * α ^ 2 := by
    rw [floorTime_def]
    field_simp [hν.ne']
  rw [hprod, Real.sqrt_mul hC.le, Real.sqrt_sq hα.le, mul_div_cancel_right₀ _ hα.ne']

/-- Explicit power-law factorization of `floorAmplitudeScale` (`0 < C`, `0 < α`, `0 < ν`):
`(C α² / ν)^{-(1/2 + h)} = C^{-(1/2 + h)} ν^{1/2 + h} α^{-(1 + 2h)}`. -/
theorem floorAmplitudeScale_eq_pow_product {C α ν : ℝ} (hC : 0 < C) (hα : 0 < α) (hν : 0 < ν)
    (h : ℝ) :
    floorAmplitudeScale C α ν h =
      C ^ (-(1 / 2 + h)) * ν ^ (1 / 2 + h) * α ^ (-(1 + 2 * h)) := by
  set e := -(1 / 2 + h)
  have h2e : (2 : ℝ) * e = -(1 + 2 * h) := by dsimp [e]; ring
  have hne : -e = 1 / 2 + h := by dsimp [e]; ring
  rw [floorAmplitudeScale_def, floorTime_def, Real.div_rpow (by positivity) hν.le,
    Real.mul_rpow hC.le (sq_nonneg α), ← Real.rpow_natCast α 2, Nat.cast_ofNat,
    ← Real.rpow_mul hα.le 2 e, h2e, div_eq_mul_inv, ← Real.rpow_neg hν.le, hne]
  ring

/-- Exact log-log slope `+2` of `floorTime` with respect to `s = log α` (`α = exp s`, `0 < C`,
`0 < ν`). -/
theorem deriv_log_floorTime_exp {C ν : ℝ} (hC : 0 < C) (hν : 0 < ν) (s : ℝ) :
    deriv (fun t ↦ Real.log (floorTime C (Real.exp t) ν)) s = 2 := by
  have hfn : (fun t ↦ Real.log (floorTime C (Real.exp t) ν)) =
      fun t ↦ Real.log (C / ν) + 2 * t := by
    ext t
    have hrewrite : floorTime C (Real.exp t) ν = (C / ν) * Real.exp (2 * t) := by
      rw [floorTime_def, ← Real.exp_nat_mul t 2]
      push_cast
      ring
    rw [hrewrite, Real.log_mul (div_pos hC hν).ne' (Real.exp_pos _).ne', Real.log_exp]
  have hd : HasDerivAt (fun t : ℝ ↦ Real.log (C / ν) + 2 * t) (0 + 2 * 1) s :=
    (hasDerivAt_const s (Real.log (C / ν))).add ((hasDerivAt_id s).const_mul 2)
  rw [hfn, hd.deriv]
  ring

/-- Exact log-log slope `-(1 + 2h)` of `floorAmplitudeScale` with respect to `s = log α`
(`α = exp s`, `0 < C`, `0 < ν`), specializing at `h = 1 / 100` to `-102 / 100`. -/
theorem deriv_log_floorAmplitudeScale_exp {C ν : ℝ} (hC : 0 < C) (hν : 0 < ν) (h s : ℝ) :
    deriv (fun t ↦ Real.log (floorAmplitudeScale C (Real.exp t) ν h)) s = -(1 + 2 * h) ∧
      deriv (fun t ↦ Real.log (floorAmplitudeScale C (Real.exp t) ν (1 / 100))) s =
        -102 / 100 := by
  have hslope : ∀ η : ℝ,
      deriv (fun t ↦ Real.log (floorAmplitudeScale C (Real.exp t) ν η)) s = -(1 + 2 * η) := by
    intro η
    have hfn : (fun t ↦ Real.log (floorAmplitudeScale C (Real.exp t) ν η)) =
        fun t ↦ -(1 / 2 + η) * Real.log (floorTime C (Real.exp t) ν) := by
      ext t
      rw [floorAmplitudeScale_def, Real.log_rpow (floorTime_pos hC (Real.exp_pos t) hν)]
    rw [hfn, deriv_const_mul_field, deriv_log_floorTime_exp hC hν s]
    ring
  refine ⟨hslope h, ?_⟩
  rw [hslope (1 / 100)]
  norm_num

/-- Choking of a self-similarly contracting oscillatory pulse along the blow-up countdown:
if a pulse shrinks at the diffusive core scale `λ(τ) = c √τ` (`0 < c`) while its injected
amplitude grows as `ε τ^{-(1/2 + h)}` (`0 < ε`, `h < 1 / 2`), then the wide-box Helmholtz
filter with width `0 < α` drives the filtered amplitude to `0` as `τ → 0⁺`. -/
theorem tendsto_filtered_selfSimilar_contracting_pulse_zero {α c ε h : ℝ}
    (hα : 0 < α) (hc : 0 < c) (hε : 0 < ε) (hh : h < 1 / 2) :
    Tendsto (fun τ ↦ wideBoxTransfer α (c * Real.sqrt τ) * (ε * τ ^ (-(1 / 2 + h))))
      (𝓝[>] 0) (𝓝 0) := by
  set K : ℝ := ε * (c ^ 2 / (4 * Real.pi ^ 2 * α ^ 2))
  have hexp_pos : 0 < 1 / 2 - h := sub_pos.mpr hh
  have hlog_mul : Tendsto (fun τ : ℝ ↦ (1 / 2 - h) * Real.log τ) (𝓝[>] 0) atBot :=
    Real.tendsto_log_nhdsGT_zero.const_mul_atBot hexp_pos
  have hrpow_zero : Tendsto (fun τ : ℝ ↦ τ ^ (1 / 2 - h)) (𝓝[>] 0) (𝓝 0) := by
    refine (Real.tendsto_exp_atBot.comp hlog_mul).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
    rw [Function.comp_apply, Real.rpow_def_of_pos hτ, mul_comm]
  have hupper_lim : Tendsto (fun τ : ℝ ↦ K * τ ^ (1 / 2 - h)) (𝓝[>] 0) (𝓝 0) := by
    simpa using hrpow_zero.const_mul K
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_lim ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
    have hW : 0 ≤ wideBoxTransfer α (c * Real.sqrt τ) := by
      rw [wideBoxTransfer_def]; positivity
    exact mul_nonneg hW (mul_nonneg hε.le (Real.rpow_pos_of_pos hτ _).le)
  · filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
    have hpi : 0 < Real.pi := Real.pi_pos
    have hκ_pos : 0 < (2 * Real.pi * α / (c * Real.sqrt τ)) ^ 2 := by positivity
    have hW_le : wideBoxTransfer α (c * Real.sqrt τ) ≤
        (c ^ 2 / (4 * Real.pi ^ 2 * α ^ 2)) * τ := by
      rw [wideBoxTransfer_def]
      calc
        1 / (1 + (2 * Real.pi * α / (c * Real.sqrt τ)) ^ 2) ≤
            1 / (2 * Real.pi * α / (c * Real.sqrt τ)) ^ 2 :=
          one_div_le_one_div_of_le hκ_pos (by linarith)
        _ = (c ^ 2 * (Real.sqrt τ) ^ 2) / (4 * Real.pi ^ 2 * α ^ 2) := by
          field_simp [hα.ne', hc.ne', hpi.ne', (Real.sqrt_pos.mpr hτ).ne']
          ring
        _ = (c ^ 2 / (4 * Real.pi ^ 2 * α ^ 2)) * τ := by
          rw [Real.sq_sqrt hτ.le]
          ring
    have hrpow_mul : τ * τ ^ (-(1 / 2 + h)) = τ ^ (1 / 2 - h) := by
      calc
        τ * τ ^ (-(1 / 2 + h)) = τ ^ (1 : ℝ) * τ ^ (-(1 / 2 + h)) := by rw [Real.rpow_one]
        _ = τ ^ ((1 : ℝ) + -(1 / 2 + h)) := (Real.rpow_add hτ _ _).symm
        _ = τ ^ (1 / 2 - h) := by congr 1; ring
    calc
      wideBoxTransfer α (c * Real.sqrt τ) * (ε * τ ^ (-(1 / 2 + h))) ≤
          ((c ^ 2 / (4 * Real.pi ^ 2 * α ^ 2)) * τ) * (ε * τ ^ (-(1 / 2 + h))) :=
        mul_le_mul_of_nonneg_right hW_le (mul_nonneg hε.le (Real.rpow_pos_of_pos hτ _).le)
      _ = K * (τ * τ ^ (-(1 / 2 + h))) := by dsimp [K]; ring
      _ = K * τ ^ (1 / 2 - h) := by rw [hrpow_mul]

/-- Divergence of a fixed-wavelength oscillatory pulse along the blow-up countdown: for fixed
filter width `0 < α`, fixed wavelength `0 < lam`, `0 < ε`, and `-1 / 2 < h`, the constant
transfer factor `wideBoxTransfer α lam` stays strictly positive, so the filtered amplitude
diverges to `+∞` as `τ → 0⁺`. -/
theorem tendsto_filtered_fixed_wavelength_pulse_atTop {α lam ε h : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hε : 0 < ε) (hh : -1 / 2 < h) :
    Tendsto (fun τ ↦ wideBoxTransfer α lam * (ε * τ ^ (-(1 / 2 + h))))
      (𝓝[>] 0) atTop := by
  have hW_pos : 0 < wideBoxTransfer α lam :=
    (spectralTransfer_pos_and_lt hα hlam zero_lt_one).1.trans
      (spectralTransfer_pos_and_lt hα hlam zero_lt_one).2.1
  have hneg : -(1 / 2 + h) < 0 := by linarith
  have hlog_mul : Tendsto (fun τ : ℝ ↦ -(1 / 2 + h) * Real.log τ) (𝓝[>] 0) atTop :=
    Real.tendsto_log_nhdsGT_zero.const_mul_atBot_of_neg hneg
  have hrpow_top : Tendsto (fun τ : ℝ ↦ τ ^ (-(1 / 2 + h))) (𝓝[>] 0) atTop := by
    refine (Real.tendsto_exp_atTop.comp hlog_mul).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
    rw [Function.comp_apply, Real.rpow_def_of_pos hτ, mul_comm]
  exact (hrpow_top.const_mul_atTop hε).const_mul_atTop hW_pos

end CountdownFloor

end Papers.arxiv_2609_16442
