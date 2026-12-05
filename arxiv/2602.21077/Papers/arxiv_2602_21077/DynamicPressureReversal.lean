module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian Constantin, Nicolas Gindrier, Otmar
   Scherzer, "Pressure beneath a periodic travelling water-wave in constant-vorticity flow over
   a flat bed", arXiv:2602.21077 (v3), https://arxiv.org/abs/2602.21077. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_21077.Defs
public import Papers.arxiv_2602_21077.HyperbolicHelpers

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Dynamic Pressure Extrema in Positive Vorticity with Flow Reversal

Formalization of Section 3.4 (`\label{sec:cas4dyn}`) of Constantin, Gindrier, and Scherzer
(`arXiv:2602.21077v3`, `cgs-revised.tex`), analyzing the spatial monotonicity and global extrema
of the principal dynamic pressure `principalDynPressure δ ω cHat γ₁` in the flow-reversal regime
(`ω > 0`, `stationaryVorticitySq δ < ω ^ 2`, `cHat = nondimSpeedMinus δ ω ∈ (0, ω)`, critical
level `y₀ = criticalLevel ω cHat ∈ (-1, 0)`).

## Main declarations

- `criticalLevel_mem_Ioo`: critical level membership in `(-1, 0)` in the flow-reversal regime.
- `reversal_surfaceFactor_neg`, `reversal_gamma_pos`: sign of the surface amplitude factor
  (`\eqref{fri1}`) and positivity of `γ₁`.
- `curriedPartialY_principalDynPressure_eq_zero_of_boundary`,
  `curriedPartialY_principalDynPressure_neg_left_above`,
  `curriedPartialY_principalDynPressure_pos_right_above`,
  `curriedPartialY_principalDynPressure_pos_left_below`,
  `curriedPartialY_principalDynPressure_neg_right_below`: exact sign partition of `p̂_y` across
  `x = 0` and `y = y₀`.
- `existsUnique_zeroHorizontalGradFunc_eq_zero`, `zeroHorizontalGradFunc_root_mem_Ioo`,
  `curriedPartialX_principalDynPressure_pos_above`,
  `curriedPartialX_principalDynPressure_eq_zero`,
  `curriedPartialX_principalDynPressure_neg_below`: unique root `y₊ ∈ (y₀, 0)` of `\eqref{y+}`
  and exact sign partition of `p̂_x`.
- `reversal_ordering_locep`, `principalDynPressure_reversal_le_max_candidates`,
  `principalDynPressure_reversal_min_candidates_le`: corner vs. critical-line ordering
  (`\eqref{locep}`) and candidate reduction to `(1/4, 0)`, `(-1/4, y₀)` (max) and `(-1/4, 0)`,
  `(1/4, y₀)` (min).
- `principalDynPressure_reversal_unique_max_of_bedSurface_le`,
  `principalDynPressure_reversal_unique_min_of_bedSurface_le`: Regime 3.4a (`\eqref{cl2}`) unique
  global extrema on the critical level `y = y₀`.
- `principalDynPressure_criticalTrough_lt_crest_iff`,
  `principalDynPressure_crest_lt_criticalTrough_iff`,
  `principalDynPressure_reversal_unique_max_of_lt_threshold`,
  `principalDynPressure_reversal_unique_min_of_lt_threshold`,
  `principalDynPressure_reversal_unique_max_of_threshold_lt`,
  `principalDynPressure_reversal_unique_min_of_threshold_lt`,
  `criticalLevel_nondimSpeedMinus_strictMonoOn`, `exists_moderate_vorticity_subregimes`:
  Regime 3.4b (`\eqref{cl1}`) algebraic threshold (`\eqref{dec}`, `\eqref{dec2}`), unique global
  extrema in both sub-regimes, strict monotonicity of `y₀(ω)`, and non-emptiness of both
  sub-regimes.

## Source correspondence

- `\label{fri1}`: `reversal_surfaceFactor_eq`, `reversal_surfaceFactor_neg`, `reversal_gamma_pos`.
- `\label{y+}`: `zeroHorizontalGradFunc_at_criticalLevel_neg`, `zeroHorizontalGradFunc_zero_pos`,
  `zeroHorizontalGradFunc_strictMonoOn`, `existsUnique_zeroHorizontalGradFunc_eq_zero`,
  `zeroHorizontalGradFunc_root_mem_Ioo`.
- `\label{locep}`: `reversal_ordering_locep`, `principalDynPressure_reversal_le_max_candidates`,
  `principalDynPressure_reversal_min_candidates_le`.
- `\label{cl2}`: `bedSurfaceVorticitySq_le_iff_surfaceFactor_le_speed`,
  `principalDynPressure_crest_lt_criticalTrough_of_bedSurface_le`,
  `principalDynPressure_reversal_unique_max_of_bedSurface_le`,
  `principalDynPressure_reversal_unique_min_of_bedSurface_le`.
- `\label{cl1}`, `\label{ctc}`, `\label{clc}`, `\label{dec}`, `\label{lsp}`, `\label{dec2}`:
  `principalDynPressure_criticalTrough_lt_crest_iff`,
  `principalDynPressure_crest_lt_criticalTrough_iff`,
  `principalDynPressure_reversal_unique_max_of_lt_threshold`,
  `principalDynPressure_reversal_unique_min_of_lt_threshold`,
  `principalDynPressure_reversal_unique_max_of_threshold_lt`,
  `principalDynPressure_reversal_unique_min_of_threshold_lt`,
  `criticalLevel_nondimSpeedMinus_strictMonoOn`,
  `criticalLevel_nondimSpeedMinus_at_stationaryVorticity`,
  `criticalLevel_nondimSpeedMinus_at_bedSurfaceVorticity`,
  `exists_moderate_vorticity_subregimes`.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2602_21077

private lemma two_pi_mul_pos {δ : ℝ} (hδ : 0 < δ) : 0 < 2 * Real.pi * δ :=
  mul_pos (mul_pos (by norm_num) Real.pi_pos) hδ

private lemma sin_two_pi_quarter : Real.sin (2 * Real.pi * (1 / 4 : ℝ)) = 1 := by
  have : 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 := by ring
  rw [this, Real.sin_pi_div_two]

private lemma sin_two_pi_neg_quarter : Real.sin (2 * Real.pi * (-1 / 4 : ℝ)) = -1 := by
  have : 2 * Real.pi * (-1 / 4 : ℝ) = -(Real.pi / 2) := by ring
  rw [this, Real.sin_neg, Real.sin_pi_div_two]

/-! ### Dispersion-branch wave speed and critical layer depth -/

/-- `nondimSpeedMinus δ ω - ω` equals `dispersionBranchMinus (tanh(2π δ) / (2π δ)) ω`. -/
theorem nondimSpeedMinus_sub_omega (δ ω : ℝ) :
    nondimSpeedMinus δ ω - ω =
      dispersionBranchMinus (Real.tanh (2 * Real.pi * δ) / (2 * Real.pi * δ)) ω := by
  rw [nondimSpeedMinus_def]; ring

/-- For `δ > 0`, `nondimSpeedMinus δ ω < ω`. -/
theorem nondimSpeedMinus_lt_omega {δ : ℝ} (hδ : 0 < δ) (ω : ℝ) :
    nondimSpeedMinus δ ω < ω := by
  have hs := two_pi_mul_pos hδ
  have hsub : nondimSpeedMinus δ ω - ω < 0 := by
    rw [nondimSpeedMinus_sub_omega]
    exact dispersionBranchMinus_neg (div_pos (tanh_pos_of_pos hs) hs) ω
  linarith

/-- For `δ > 0` and `ω > 0`, `0 < nondimSpeedMinus δ ω ↔ stationaryVorticitySq δ < ω ^ 2`. -/
private theorem nondimSpeedMinus_pos_iff {δ ω : ℝ} (hδ : 0 < δ) (hω : 0 < ω) :
    0 < nondimSpeedMinus δ ω ↔ stationaryVorticitySq δ < ω ^ 2 := by
  have hs := two_pi_mul_pos hδ
  set s := 2 * Real.pi * δ
  set t := Real.tanh s / s
  have ht_lt1 : t < 1 := (tanh_div_self_mem_Ioo hs).2
  have hstat_eq : stationaryVorticitySq δ = t / (1 - t) := by
    rw [stationaryVorticitySq_def]
    change Real.tanh s / (s - Real.tanh s) = t / (1 - t)
    dsimp [t]; field_simp [hs.ne', (sub_pos.mpr (tanh_lt_self_of_pos hs)).ne']
  rw [nondimSpeedMinus_def, dispersionBranchMinus_def, hstat_eq]
  change 0 < ω + (-(ω * t) / 2 - Real.sqrt ((ω * t) ^ 2 / 4 + t)) ↔ t / (1 - t) < ω ^ 2
  have hlin_pos : 0 < ω * (1 - t / 2) := mul_pos hω (by linarith)
  have hrad_nonneg : 0 ≤ (ω * t) ^ 2 / 4 + t := by
    have : 0 < t := (tanh_div_self_mem_Ioo hs).1
    nlinarith [sq_nonneg (ω * t)]
  constructor
  · intro hc
    have hsqrt_lt : Real.sqrt ((ω * t) ^ 2 / 4 + t) < ω * (1 - t / 2) := by linarith
    have hsq : (ω * t) ^ 2 / 4 + t < (ω * (1 - t / 2)) ^ 2 := by
      nlinarith [Real.sq_sqrt hrad_nonneg, Real.sqrt_nonneg ((ω * t) ^ 2 / 4 + t)]
    rw [div_lt_iff₀ (sub_pos.mpr ht_lt1)]; nlinarith
  · intro hgt
    rw [div_lt_iff₀ (sub_pos.mpr ht_lt1)] at hgt
    have hsqrt_lt : Real.sqrt ((ω * t) ^ 2 / 4 + t) < ω * (1 - t / 2) := by
      rw [← Real.sqrt_sq (le_of_lt hlin_pos)]
      exact Real.sqrt_lt_sqrt hrad_nonneg (by nlinarith)
    linarith

/-- At the stationary vorticity threshold `ω ^ 2 = stationaryVorticitySq δ` (`δ, ω > 0`),
`nondimSpeedMinus δ ω = 0`. -/
theorem nondimSpeedMinus_eq_zero_of_sq_eq {δ ω : ℝ} (hδ : 0 < δ) (hω : 0 < ω)
    (hsq : ω ^ 2 = stationaryVorticitySq δ) :
    nondimSpeedMinus δ ω = 0 := by
  have hs := two_pi_mul_pos hδ
  set s := 2 * Real.pi * δ
  set t := Real.tanh s / s
  have ht_pos : 0 < t := (tanh_div_self_mem_Ioo hs).1
  have ht_lt1 : t < 1 := (tanh_div_self_mem_Ioo hs).2
  have hstat_eq : stationaryVorticitySq δ = t / (1 - t) := by
    rw [stationaryVorticitySq_def]
    change Real.tanh s / (s - Real.tanh s) = t / (1 - t)
    dsimp [t]; field_simp [hs.ne', (sub_pos.mpr (tanh_lt_self_of_pos hs)).ne']
  rw [hstat_eq, eq_div_iff (sub_pos.mpr ht_lt1).ne'] at hsq
  have hlin_pos : 0 < ω * (1 - t / 2) := mul_pos hω (by linarith)
  have hsq2 : (ω * t) ^ 2 / 4 + t = (ω * (1 - t / 2)) ^ 2 := by nlinarith
  rw [nondimSpeedMinus_def, dispersionBranchMinus_def]
  change ω + (-(ω * t) / 2 - Real.sqrt ((ω * t) ^ 2 / 4 + t)) = 0
  rw [hsq2, Real.sqrt_sq (le_of_lt hlin_pos)]; ring

/-- In the flow-reversal regime (`δ > 0`, `ω > 0`, `stationaryVorticitySq δ < ω ^ 2`), the
critical level `y₀ = criticalLevel ω (nondimSpeedMinus δ ω)` lies in `(-1, 0)`. -/
theorem criticalLevel_mem_Ioo {δ ω : ℝ} (hδ : 0 < δ) (hω : 0 < ω)
    (hstat : stationaryVorticitySq δ < ω ^ 2) :
    criticalLevel ω (nondimSpeedMinus δ ω) ∈ Set.Ioo (-1) 0 := by
  have hc_pos : 0 < nondimSpeedMinus δ ω := (nondimSpeedMinus_pos_iff hδ hω).mpr hstat
  rw [criticalLevel_def, Set.mem_Ioo]
  refine ⟨?_, div_neg_of_neg_of_pos (sub_neg.mpr (nondimSpeedMinus_lt_omega hδ ω)) hω⟩
  rw [lt_div_iff₀ hω]; linarith

/-- For `ω ≠ 0`, `criticalLevel ω cHat + 1 = cHat / ω`. -/
theorem criticalLevel_add_one_eq_div {ω cHat : ℝ} (hω : ω ≠ 0) :
    criticalLevel ω cHat + 1 = cHat / ω := by
  rw [criticalLevel_def]; field_simp [hω]; ring

/-- Explicit formula (`\eqref{lsp}`) for the critical layer depth `y₀ = (ĉ_- - ω)/ω`. -/
private theorem criticalLevel_nondimSpeedMinus_eq {δ ω : ℝ} (hδ : 0 < δ) (hω : 0 < ω) :
    criticalLevel ω (nondimSpeedMinus δ ω) =
      -(Real.tanh (2 * Real.pi * δ) / (4 * Real.pi * δ)) *
        (1 + Real.sqrt (1 + 8 * Real.pi * δ / (ω ^ 2 * Real.tanh (2 * Real.pi * δ)))) := by
  have hs := two_pi_mul_pos hδ
  have hth : 0 < Real.tanh (2 * Real.pi * δ) := tanh_pos_of_pos hs
  set s := 2 * Real.pi * δ
  set th := Real.tanh s
  rw [criticalLevel_def, nondimSpeedMinus_sub_omega, dispersionBranchMinus_def]
  change (-(ω * (th / s)) / 2 - Real.sqrt ((ω * (th / s)) ^ 2 / 4 + th / s)) / ω =
    -(th / (4 * Real.pi * δ)) * (1 + Real.sqrt (1 + 8 * Real.pi * δ / (ω ^ 2 * th)))
  have h4pi : 4 * Real.pi * δ = 2 * s := by dsimp [s]; ring
  have h8pi : 8 * Real.pi * δ = 4 * s := by dsimp [s]; ring
  rw [h4pi, h8pi]
  have hscale : 0 < th / (2 * s) := div_pos hth (by linarith)
  have hrad : (ω * (th / s)) ^ 2 / 4 + th / s =
      (ω * (th / (2 * s))) ^ 2 * (1 + 4 * s / (ω ^ 2 * th)) := by
    field_simp [hs.ne', hth.ne', hω.ne']; ring
  rw [hrad, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg (le_of_lt hω) (le_of_lt hscale))]
  field_simp [hs.ne', hω.ne']; ring

/-! ### Partial derivatives of `principalDynPressure` -/

/-- Horizontal derivative of `principalDynPressure δ ω cHat γ₁` at `(x, y)` (`\eqref{lpx}`). -/
theorem hasDerivAt_principalDynPressure_x (δ ω cHat γ₁ x y : ℝ) :
    HasDerivAt (fun x' ↦ principalDynPressure δ ω cHat γ₁ x' y)
      (2 * Real.pi * δ * γ₁ * Real.cosh (2 * Real.pi * δ * (y + 1)) *
        zeroHorizontalGradFunc δ ω cHat y * Real.cos (2 * Real.pi * x)) x := by
  have hfun : (fun x' ↦ principalDynPressure δ ω cHat γ₁ x' y) =
      fun x' ↦ (-δ * γ₁ * ((cHat - ω * (1 + y)) * Real.cosh (2 * Real.pi * δ * (y + 1)) +
        (ω / (2 * Real.pi * δ)) * Real.sinh (2 * Real.pi * δ * (y + 1)))) *
        Real.sin (2 * Real.pi * x') := by
    ext x'; exact principalDynPressure_apply δ ω cHat γ₁ x' y
  rw [hfun]
  have hsin : HasDerivAt (fun x' : ℝ ↦ Real.sin (2 * Real.pi * x'))
      (Real.cos (2 * Real.pi * x) * (2 * Real.pi)) x :=
    (Real.hasDerivAt_sin (2 * Real.pi * x)).comp x
      (by simpa using (hasDerivAt_id x).const_mul (2 * Real.pi))
  convert hsin.const_mul (-δ * γ₁ * ((cHat - ω * (1 + y)) *
      Real.cosh (2 * Real.pi * δ * (y + 1)) +
      (ω / (2 * Real.pi * δ)) * Real.sinh (2 * Real.pi * δ * (y + 1)))) using 1
  rw [zeroHorizontalGradFunc_apply, Real.tanh_eq_sinh_div_cosh]
  have hc : Real.cosh (2 * Real.pi * δ * (y + 1)) ≠ 0 := (cosh_pos _).ne'
  rw [show 1 + y = y + 1 by ring]
  field_simp [hc]; ring

/-- Formula for `curriedPartialX (principalDynPressure δ ω cHat γ₁) x y` (`\eqref{lpx}`). -/
private theorem curriedPartialX_principalDynPressure (δ ω cHat γ₁ x y : ℝ) :
    curriedPartialX (principalDynPressure δ ω cHat γ₁) x y =
      2 * Real.pi * δ * γ₁ * Real.cosh (2 * Real.pi * δ * (y + 1)) *
        zeroHorizontalGradFunc δ ω cHat y * Real.cos (2 * Real.pi * x) :=
  curriedPartialX_eq_of_hasDerivAt (hasDerivAt_principalDynPressure_x δ ω cHat γ₁ x y)

/-- Vertical derivative of `principalDynPressure δ ω cHat γ₁` at `(x, y)` for `δ ≠ 0`
(`\eqref{lpy}`). -/
theorem hasDerivAt_principalDynPressure_y {δ : ℝ} (hδ : δ ≠ 0) (ω cHat γ₁ x y : ℝ) :
    HasDerivAt (fun y' ↦ principalDynPressure δ ω cHat γ₁ x y')
      (-2 * Real.pi * δ ^ 2 * γ₁ * (cHat - ω * (1 + y)) *
        Real.sinh (2 * Real.pi * δ * (y + 1)) * Real.sin (2 * Real.pi * x)) y := by
  have hfun : (fun y' ↦ principalDynPressure δ ω cHat γ₁ x y') =
      fun y' ↦ (-δ * γ₁ * Real.sin (2 * Real.pi * x)) *
        ((cHat - ω * (1 + y')) * Real.cosh (2 * Real.pi * δ * (y' + 1)) +
          (ω / (2 * Real.pi * δ)) * Real.sinh (2 * Real.pi * δ * (y' + 1))) := by
    ext y'; rw [principalDynPressure_apply]; ring
  rw [hfun]
  have hlin : HasDerivAt (fun y' : ℝ ↦ cHat - ω * (1 + y')) (-ω) y := by
    have h1 : HasDerivAt (fun y' : ℝ ↦ 1 + y') 1 y := by
      simpa using (hasDerivAt_id y).const_add 1
    convert (hasDerivAt_const y cHat).sub (h1.const_mul ω) using 1
    ring
  have harg : HasDerivAt (fun y' : ℝ ↦ 2 * Real.pi * δ * (y' + 1)) (2 * Real.pi * δ) y := by
    simpa using ((hasDerivAt_id y).add_const 1).const_mul (2 * Real.pi * δ)
  have hcosh : HasDerivAt (fun y' : ℝ ↦ Real.cosh (2 * Real.pi * δ * (y' + 1)))
      (Real.sinh (2 * Real.pi * δ * (y + 1)) * (2 * Real.pi * δ)) y :=
    (Real.hasDerivAt_cosh _).comp y harg
  have hsinh : HasDerivAt (fun y' : ℝ ↦ Real.sinh (2 * Real.pi * δ * (y' + 1)))
      (Real.cosh (2 * Real.pi * δ * (y + 1)) * (2 * Real.pi * δ)) y :=
    (Real.hasDerivAt_sinh _).comp y harg
  convert ((hlin.mul hcosh).add (hsinh.const_mul (ω / (2 * Real.pi * δ)))).const_mul
    (-δ * γ₁ * Real.sin (2 * Real.pi * x)) using 1
  have h2piδ : 2 * Real.pi * δ ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hδ
  field_simp [h2piδ]; ring

/-- Formula for `curriedPartialY (principalDynPressure δ ω cHat γ₁) x y` for `δ ≠ 0`
(`\eqref{lpy}`). -/
private theorem curriedPartialY_principalDynPressure {δ : ℝ} (hδ : δ ≠ 0) (ω cHat γ₁ x y : ℝ) :
    curriedPartialY (principalDynPressure δ ω cHat γ₁) x y =
      -2 * Real.pi * δ ^ 2 * γ₁ * (cHat - ω * (1 + y)) *
        Real.sinh (2 * Real.pi * δ * (y + 1)) * Real.sin (2 * Real.pi * x) :=
  curriedPartialY_eq_of_hasDerivAt (hasDerivAt_principalDynPressure_y hδ ω cHat γ₁ x y)

/-! ### Amplitude sign and vertical derivative partition (`\label{fri1}`) -/

/-- Exact square-root identity (`\eqref{fri1}`) for the surface amplitude factor on the `-`
dispersion branch. -/
theorem reversal_surfaceFactor_eq {δ : ℝ} (hδ : 0 < δ) (ω : ℝ) :
    (nondimSpeedMinus δ ω - ω) * Real.cosh (2 * Real.pi * δ) +
      (ω / (2 * Real.pi * δ)) * Real.sinh (2 * Real.pi * δ) =
      (ω * Real.sinh (2 * Real.pi * δ)) / (4 * Real.pi * δ) -
        Real.sqrt ((ω ^ 2 * Real.sinh (2 * Real.pi * δ) ^ 2) / (4 * Real.pi * δ) ^ 2 +
          Real.sinh (4 * Real.pi * δ) / (4 * Real.pi * δ)) := by
  have hs := two_pi_mul_pos hδ
  have hc : 0 < Real.cosh (2 * Real.pi * δ) := cosh_pos _
  set s := 2 * Real.pi * δ
  set C := Real.cosh s
  set S := Real.sinh s
  rw [nondimSpeedMinus_sub_omega, dispersionBranchMinus_def, Real.tanh_eq_sinh_div_cosh]
  change (-(ω * (S / C / s)) / 2 - Real.sqrt ((ω * (S / C / s)) ^ 2 / 4 + S / C / s)) * C +
    (ω / s) * S = (ω * S) / (4 * Real.pi * δ) -
    Real.sqrt ((ω ^ 2 * S ^ 2) / (4 * Real.pi * δ) ^ 2 +
      Real.sinh (4 * Real.pi * δ) / (4 * Real.pi * δ))
  have h4pi : 4 * Real.pi * δ = 2 * s := by dsimp [s]; ring
  have hsinh4 : Real.sinh (4 * Real.pi * δ) = 2 * S * C := by
    rw [h4pi]; exact Real.sinh_two_mul s
  rw [hsinh4, h4pi]
  have hrad : (ω * (S / C / s)) ^ 2 / 4 + S / C / s =
      ((ω ^ 2 * S ^ 2) / (2 * s) ^ 2 + (2 * S * C) / (2 * s)) / C ^ 2 := by
    field_simp [hs.ne', hc.ne']; ring
  have hnum_nonneg : 0 ≤ (ω ^ 2 * S ^ 2) / (2 * s) ^ 2 + (2 * S * C) / (2 * s) := by
    have h1 : 0 ≤ (ω ^ 2 * S ^ 2) / (2 * s) ^ 2 := by positivity
    have h2 : 0 ≤ (2 * S * C) / (2 * s) :=
      div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt (sinh_pos_of_pos hs)))
        (le_of_lt hc)) (by linarith)
    linarith
  rw [hrad, Real.sqrt_div hnum_nonneg, Real.sqrt_sq (le_of_lt hc)]
  field_simp [hs.ne', hc.ne']; ring

/-- The surface amplitude factor `(ĉ_- - ω) cosh(2π δ) + (ω / (2π δ)) sinh(2π δ)` is strictly
negative (`\eqref{fri1}`). -/
theorem reversal_surfaceFactor_neg {δ : ℝ} (hδ : 0 < δ) (ω : ℝ) :
    (nondimSpeedMinus δ ω - ω) * Real.cosh (2 * Real.pi * δ) +
      (ω / (2 * Real.pi * δ)) * Real.sinh (2 * Real.pi * δ) < 0 := by
  rw [reversal_surfaceFactor_eq hδ ω]
  have hs := two_pi_mul_pos hδ
  have h4pi : 0 < 4 * Real.pi * δ := by linarith
  have hterm : 0 < Real.sinh (4 * Real.pi * δ) / (4 * Real.pi * δ) :=
    div_pos (sinh_pos_of_pos h4pi) h4pi
  set a := (ω * Real.sinh (2 * Real.pi * δ)) / (4 * Real.pi * δ)
  have ha_sq : a ^ 2 = (ω ^ 2 * Real.sinh (2 * Real.pi * δ) ^ 2) / (4 * Real.pi * δ) ^ 2 := by
    dsimp [a]; ring
  rw [← ha_sq]
  have habs : |a| < Real.sqrt (a ^ 2 + Real.sinh (4 * Real.pi * δ) / (4 * Real.pi * δ)) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg a) (lt_add_of_pos_right _ hterm)
  linarith [le_abs_self a]

/-- Positive principal wave amplitude `A > 0` on the `-` dispersion branch entails `γ₁ > 0`. -/
theorem reversal_gamma_pos {δ ω γ₁ : ℝ} (hδ : 0 < δ)
    (hA : 0 < principalAmplitude δ ω (nondimSpeedMinus δ ω) γ₁) :
    0 < γ₁ := by
  rw [principalAmplitude_def] at hA
  set B := (nondimSpeedMinus δ ω - ω) * Real.cosh (2 * Real.pi * δ) +
    (ω / (2 * Real.pi * δ)) * Real.sinh (2 * Real.pi * δ)
  have hprod : 0 < γ₁ * (-δ * B) := by convert hA using 1; ring
  have hfac : 0 < -δ * B :=
    mul_pos_of_neg_of_neg (neg_lt_zero.mpr hδ) (reversal_surfaceFactor_neg hδ ω)
  exact pos_of_mul_pos_left hprod (le_of_lt hfac)

private lemma sin_two_pi_neg_of_mem_Ico {x : ℝ} (hx : x ∈ Set.Ico (-1 / 4 : ℝ) 0) :
    Real.sin (2 * Real.pi * x) < 0 := by
  have h2 : 2 * Real.pi * x < 0 := mul_neg_of_pos_of_neg (mul_pos (by norm_num) Real.pi_pos) hx.2
  have hpos := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr h2) (by nlinarith [hx.1, Real.pi_pos])
  rw [Real.sin_neg] at hpos; linarith

private lemma sin_two_pi_pos_of_mem_Ioc {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) (1 / 4)) :
    0 < Real.sin (2 * Real.pi * x) :=
  Real.sin_pos_of_pos_of_lt_pi (mul_pos (mul_pos (by norm_num) Real.pi_pos) hx.1)
    (by nlinarith [hx.2, Real.pi_pos])

private lemma cos_two_pi_pos_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (-1 / 4 : ℝ) (1 / 4)) :
    0 < Real.cos (2 * Real.pi * x) :=
  Real.cos_pos_of_mem_Ioo ⟨by nlinarith [hx.1, Real.pi_pos], by nlinarith [hx.2, Real.pi_pos]⟩

private lemma cos_two_pi_eq_zero_of_abs_eq_quarter {x : ℝ} (hx : x = -1 / 4 ∨ x = 1 / 4) :
    Real.cos (2 * Real.pi * x) = 0 := by
  rcases hx with rfl | rfl
  · have : 2 * Real.pi * (-1 / 4 : ℝ) = -(Real.pi / 2) := by ring
    rw [this, Real.cos_neg, Real.cos_pi_div_two]
  · have : 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 := by ring
    rw [this, Real.cos_pi_div_two]

/-- `curriedPartialY (principalDynPressure δ ω cHat γ₁) x y = 0` along `x = 0`, `y = -1`, and
the critical line `y = criticalLevel ω cHat`. -/
theorem curriedPartialY_principalDynPressure_eq_zero_of_boundary {δ ω cHat γ₁ x y : ℝ}
    (hδ : δ ≠ 0) (hω : ω ≠ 0) (hb : x = 0 ∨ y = -1 ∨ y = criticalLevel ω cHat) :
    curriedPartialY (principalDynPressure δ ω cHat γ₁) x y = 0 := by
  rw [curriedPartialY_principalDynPressure hδ]
  rcases hb with rfl | rfl | rfl
  · simp
  · simp
  · rw [criticalLevel_def]
    have hzero : cHat - ω * (1 + (cHat - ω) / ω) = 0 := by field_simp [hω]; ring
    rw [hzero]; ring

private lemma verticalFactor_pos_above {δ ω cHat γ₁ y : ℝ}
    (hδ : 0 < δ) (hω : 0 < ω) (hγ : 0 < γ₁)
    (hy₀ : -1 < criticalLevel ω cHat) (hy : criticalLevel ω cHat < y) :
    0 < -2 * Real.pi * δ ^ 2 * γ₁ * (cHat - ω * (1 + y)) *
      Real.sinh (2 * Real.pi * δ * (y + 1)) := by
  have hpre : -2 * Real.pi * δ ^ 2 * γ₁ < 0 := by
    have : 0 < 2 * Real.pi * δ ^ 2 * γ₁ := by positivity
    linarith
  have hvel : cHat - ω * (1 + y) < 0 := by
    have hy_gt : (cHat - ω) / ω < y := hy
    rw [div_lt_iff₀ hω] at hy_gt; linarith
  have hy1 : 0 < y + 1 := by linarith
  exact mul_pos (mul_pos_of_neg_of_neg hpre hvel) (sinh_pos_of_pos (by positivity))

private lemma verticalFactor_neg_below {δ ω cHat γ₁ y : ℝ}
    (hδ : 0 < δ) (hω : 0 < ω) (hγ : 0 < γ₁)
    (hy : y ∈ Set.Ioo (-1 : ℝ) (criticalLevel ω cHat)) :
    -2 * Real.pi * δ ^ 2 * γ₁ * (cHat - ω * (1 + y)) *
      Real.sinh (2 * Real.pi * δ * (y + 1)) < 0 := by
  have hpre : -2 * Real.pi * δ ^ 2 * γ₁ < 0 := by
    have : 0 < 2 * Real.pi * δ ^ 2 * γ₁ := by positivity
    linarith
  have hvel : 0 < cHat - ω * (1 + y) := by
    have hy_lt : y < (cHat - ω) / ω := hy.2
    rw [lt_div_iff₀ hω] at hy_lt; linarith
  have hy1 : 0 < y + 1 := by linarith [hy.1]
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hpre hvel) (sinh_pos_of_pos (by positivity))

/-- For `x ∈ [-1/4, 0)` and `y ∈ (y₀, 0]`,
`curriedPartialY (principalDynPressure δ ω cHat γ₁) x y < 0`. -/
theorem curriedPartialY_principalDynPressure_neg_left_above {δ ω cHat γ₁ x y : ℝ}
    (hδ : 0 < δ) (hω : 0 < ω) (hγ : 0 < γ₁) (hy₀ : -1 < criticalLevel ω cHat)
    (hx : x ∈ Set.Ico (-1 / 4 : ℝ) 0) (hy : y ∈ Set.Ioc (criticalLevel ω cHat) 0) :
    curriedPartialY (principalDynPressure δ ω cHat γ₁) x y < 0 := by
  rw [curriedPartialY_principalDynPressure hδ.ne']
  exact mul_neg_of_pos_of_neg (verticalFactor_pos_above hδ hω hγ hy₀ hy.1)
    (sin_two_pi_neg_of_mem_Ico hx)

/-- Variant of `curriedPartialY_principalDynPressure_neg_left_above` on `(-1/4, 0) × (y₀, 0)`. -/
theorem curriedPartialY_principalDynPressure_neg_left_above_Ioo {δ ω cHat γ₁ x y : ℝ}
    (hδ : 0 < δ) (hω : 0 < ω) (hγ : 0 < γ₁) (hy₀ : -1 < criticalLevel ω cHat)
    (hx : x ∈ Set.Ioo (-1 / 4 : ℝ) 0) (hy : y ∈ Set.Ioo (criticalLevel ω cHat) 0) :
    curriedPartialY (principalDynPressure δ ω cHat γ₁) x y < 0 :=
  curriedPartialY_principalDynPressure_neg_left_above hδ hω hγ hy₀
    ⟨le_of_lt hx.1, hx.2⟩ ⟨hy.1, le_of_lt hy.2⟩

/-- For `x ∈ (0, 1/4]` and `y ∈ (y₀, 0]`,
`0 < curriedPartialY (principalDynPressure δ ω cHat γ₁) x y`. -/
theorem curriedPartialY_principalDynPressure_pos_right_above {δ ω cHat γ₁ x y : ℝ}
    (hδ : 0 < δ) (hω : 0 < ω) (hγ : 0 < γ₁) (hy₀ : -1 < criticalLevel ω cHat)
    (hx : x ∈ Set.Ioc (0 : ℝ) (1 / 4)) (hy : y ∈ Set.Ioc (criticalLevel ω cHat) 0) :
    0 < curriedPartialY (principalDynPressure δ ω cHat γ₁) x y := by
  rw [curriedPartialY_principalDynPressure hδ.ne']
  exact mul_pos (verticalFactor_pos_above hδ hω hγ hy₀ hy.1) (sin_two_pi_pos_of_mem_Ioc hx)

/-- For `x ∈ [-1/4, 0)` and `y ∈ (-1, y₀)`,
`0 < curriedPartialY (principalDynPressure δ ω cHat γ₁) x y`. -/
theorem curriedPartialY_principalDynPressure_pos_left_below {δ ω cHat γ₁ x y : ℝ}
    (hδ : 0 < δ) (hω : 0 < ω) (hγ : 0 < γ₁)
    (hx : x ∈ Set.Ico (-1 / 4 : ℝ) 0) (hy : y ∈ Set.Ioo (-1 : ℝ) (criticalLevel ω cHat)) :
    0 < curriedPartialY (principalDynPressure δ ω cHat γ₁) x y := by
  rw [curriedPartialY_principalDynPressure hδ.ne']
  exact mul_pos_of_neg_of_neg (verticalFactor_neg_below hδ hω hγ hy) (sin_two_pi_neg_of_mem_Ico hx)

/-- For `x ∈ (0, 1/4]` and `y ∈ (-1, y₀)`,
`curriedPartialY (principalDynPressure δ ω cHat γ₁) x y < 0`. -/
theorem curriedPartialY_principalDynPressure_neg_right_below {δ ω cHat γ₁ x y : ℝ}
    (hδ : 0 < δ) (hω : 0 < ω) (hγ : 0 < γ₁)
    (hx : x ∈ Set.Ioc (0 : ℝ) (1 / 4)) (hy : y ∈ Set.Ioo (-1 : ℝ) (criticalLevel ω cHat)) :
    curriedPartialY (principalDynPressure δ ω cHat γ₁) x y < 0 := by
  rw [curriedPartialY_principalDynPressure hδ.ne']
  exact mul_neg_of_neg_of_pos (verticalFactor_neg_below hδ hω hγ hy) (sin_two_pi_pos_of_mem_Ioc hx)

/-! ### Horizontal-derivative root `y₊ ∈ (y₀, 0)` and horizontal derivative partition (`\label{y+}`)
-/

/-- At the critical level `y₀ = criticalLevel ω cHat > -1`,
`zeroHorizontalGradFunc δ ω cHat y₀ < 0`. -/
theorem zeroHorizontalGradFunc_at_criticalLevel_neg {δ ω cHat : ℝ} (hδ : 0 < δ) (hω : 0 < ω)
    (hy₀ : -1 < criticalLevel ω cHat) :
    zeroHorizontalGradFunc δ ω cHat (criticalLevel ω cHat) < 0 := by
  rw [zeroHorizontalGradFunc_apply, criticalLevel_def]
  have h0 : ω * (1 + (cHat - ω) / ω) - cHat = 0 := by field_simp [hω.ne']; ring
  have h1 : 0 < 1 + (cHat - ω) / ω := by rw [criticalLevel_def] at hy₀; linarith
  rw [h0, zero_sub]
  exact neg_lt_zero.mpr (mul_pos (div_pos hω (by positivity)) (tanh_pos_of_pos (by positivity)))

/-- At the flat free surface `y = 0`, `0 < zeroHorizontalGradFunc δ ω (nondimSpeedMinus δ ω) 0`. -/
theorem zeroHorizontalGradFunc_zero_pos {δ : ℝ} (hδ : 0 < δ) (ω : ℝ) :
    0 < zeroHorizontalGradFunc δ ω (nondimSpeedMinus δ ω) 0 := by
  have hB := reversal_surfaceFactor_neg hδ ω
  have hc : 0 < Real.cosh (2 * Real.pi * δ) := cosh_pos _
  rw [zeroHorizontalGradFunc_apply, add_zero, mul_one, mul_one, Real.tanh_eq_sinh_div_cosh]
  have hdiff : ω - nondimSpeedMinus δ ω -
      (ω / (2 * Real.pi * δ)) * (Real.sinh (2 * Real.pi * δ) / Real.cosh (2 * Real.pi * δ)) =
      (-((nondimSpeedMinus δ ω - ω) * Real.cosh (2 * Real.pi * δ) +
        (ω / (2 * Real.pi * δ)) * Real.sinh (2 * Real.pi * δ))) /
        Real.cosh (2 * Real.pi * δ) := by
    field_simp [hc.ne']; ring
  rw [hdiff]; exact div_pos (neg_pos.mpr hB) hc

/-- Derivative of `y ↦ zeroHorizontalGradFunc δ ω cHat y` is `ω * tanh(2π δ (1 + y))^2`
(`\eqref{y+}`). -/
theorem hasDerivAt_zeroHorizontalGradFunc {δ : ℝ} (hδ : δ ≠ 0) (ω cHat y : ℝ) :
    HasDerivAt (zeroHorizontalGradFunc δ ω cHat)
      (ω * Real.tanh (2 * Real.pi * δ * (1 + y)) ^ 2) y := by
  have hfun : zeroHorizontalGradFunc δ ω cHat = fun y' ↦
      (ω * (1 + y') - cHat) - (ω / (2 * Real.pi * δ)) * Real.tanh (2 * Real.pi * δ * (1 + y')) := by
    ext y'; exact zeroHorizontalGradFunc_apply δ ω cHat y'
  rw [hfun]
  have ha : HasDerivAt (fun y' : ℝ ↦ 1 + y') 1 y := by
    simpa using (hasDerivAt_id y).const_add 1
  have h1 : HasDerivAt (fun y' : ℝ ↦ ω * (1 + y') - cHat) ω y := by
    simpa using (ha.const_mul ω).sub_const cHat
  have harg : HasDerivAt (fun y' : ℝ ↦ 2 * Real.pi * δ * (1 + y')) (2 * Real.pi * δ) y := by
    simpa using ha.const_mul (2 * Real.pi * δ)
  have htanh : HasDerivAt (fun y' : ℝ ↦ Real.tanh (2 * Real.pi * δ * (1 + y')))
      ((Real.cosh (2 * Real.pi * δ * (1 + y)))⁻¹ ^ 2 * (2 * Real.pi * δ)) y :=
    (hasDerivAt_tanh _).comp y harg
  convert h1.sub (htanh.const_mul (ω / (2 * Real.pi * δ))) using 1
  have h2piδ : 2 * Real.pi * δ ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hδ
  have hc : Real.cosh (2 * Real.pi * δ * (1 + y)) ≠ 0 := (cosh_pos _).ne'
  rw [Real.tanh_eq_sinh_div_cosh]
  have hsq : Real.cosh (2 * Real.pi * δ * (1 + y)) ^ 2 =
      1 + Real.sinh (2 * Real.pi * δ * (1 + y)) ^ 2 := by
    linear_combination Real.cosh_sq_sub_sinh_sq (2 * Real.pi * δ * (1 + y))
  field_simp [h2piδ, hc]
  rw [hsq]
  ring

/-- For `δ > 0` and `ω > 0`, `y ↦ zeroHorizontalGradFunc δ ω cHat y` is strictly increasing on
`[-1, 0]`. -/
theorem zeroHorizontalGradFunc_strictMonoOn {δ ω : ℝ} (hδ : 0 < δ) (hω : 0 < ω) (cHat : ℝ) :
    StrictMonoOn (zeroHorizontalGradFunc δ ω cHat) (Set.Icc (-1) 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc (-1) 0) ?_ ?_
  · intro y _
    exact (hasDerivAt_zeroHorizontalGradFunc hδ.ne' ω cHat y).continuousAt.continuousWithinAt
  · intro y hy
    rw [interior_Icc, Set.mem_Ioo] at hy
    rw [(hasDerivAt_zeroHorizontalGradFunc hδ.ne' ω cHat y).deriv]
    have : 0 < 1 + y := by linarith [hy.1]
    exact mul_pos hω (sq_pos_of_pos (tanh_pos_of_pos (by positivity)))

/-- Existence and uniqueness of `y₊ ∈ [-1, 0]` solving `zeroHorizontalGradFunc δ ω ĉ_- y₊ = 0`
(`\eqref{y+}`). -/
theorem existsUnique_zeroHorizontalGradFunc_eq_zero {δ ω : ℝ} (hδ : 0 < δ) (hω : 0 < ω)
    (hstat : stationaryVorticitySq δ < ω ^ 2) :
    ∃! y_plus, y_plus ∈ Set.Icc (-1 : ℝ) 0 ∧
      zeroHorizontalGradFunc δ ω (nondimSpeedMinus δ ω) y_plus = 0 := by
  set cHat := nondimSpeedMinus δ ω
  set y₀ := criticalLevel ω cHat
  have hy₀_mem : y₀ ∈ Set.Ioo (-1) 0 := criticalLevel_mem_Ioo hδ hω hstat
  have hcont : ContinuousOn (zeroHorizontalGradFunc δ ω cHat) (Set.Icc y₀ 0) :=
    fun y _ ↦ (hasDerivAt_zeroHorizontalGradFunc hδ.ne' ω cHat y).continuousAt.continuousWithinAt
  have h0_mem : (0 : ℝ) ∈ Set.Icc (zeroHorizontalGradFunc δ ω cHat y₀)
      (zeroHorizontalGradFunc δ ω cHat 0) :=
    ⟨le_of_lt (zeroHorizontalGradFunc_at_criticalLevel_neg hδ hω hy₀_mem.1),
      le_of_lt (zeroHorizontalGradFunc_zero_pos hδ ω)⟩
  obtain ⟨y_plus, hy_sub, hy_root⟩ := intermediate_value_Icc (le_of_lt hy₀_mem.2) hcont h0_mem
  have hy_mem : y_plus ∈ Set.Icc (-1 : ℝ) 0 := ⟨by linarith [hy₀_mem.1, hy_sub.1], hy_sub.2⟩
  refine ⟨y_plus, ⟨hy_mem, hy_root⟩, ?_⟩
  rintro y' ⟨hy'_mem, hy'_root⟩
  exact (zeroHorizontalGradFunc_strictMonoOn hδ hω cHat).injOn hy'_mem hy_mem
    (hy'_root.trans hy_root.symm)

/-- The unique root `y₊ ∈ [-1, 0]` of `zeroHorizontalGradFunc δ ω ĉ_- y₊ = 0` lies strictly in
`(y₀, 0)` (`\eqref{y+}`). -/
theorem zeroHorizontalGradFunc_root_mem_Ioo {δ ω y_plus : ℝ} (hδ : 0 < δ) (hω : 0 < ω)
    (hstat : stationaryVorticitySq δ < ω ^ 2)
    (hy_mem : y_plus ∈ Set.Icc (-1 : ℝ) 0)
    (hy_root : zeroHorizontalGradFunc δ ω (nondimSpeedMinus δ ω) y_plus = 0) :
    y_plus ∈ Set.Ioo (criticalLevel ω (nondimSpeedMinus δ ω)) 0 := by
  set cHat := nondimSpeedMinus δ ω
  set y₀ := criticalLevel ω cHat
  have hy₀_mem : y₀ ∈ Set.Ioo (-1) 0 := criticalLevel_mem_Ioo hδ hω hstat
  have hmono := zeroHorizontalGradFunc_strictMonoOn hδ hω cHat
  have hf_y₀ : zeroHorizontalGradFunc δ ω cHat y₀ < zeroHorizontalGradFunc δ ω cHat y_plus := by
    rw [hy_root]; exact zeroHorizontalGradFunc_at_criticalLevel_neg hδ hω hy₀_mem.1
  have hf_0 : zeroHorizontalGradFunc δ ω cHat y_plus < zeroHorizontalGradFunc δ ω cHat 0 := by
    rw [hy_root]; exact zeroHorizontalGradFunc_zero_pos hδ ω
  refine ⟨?_, ?_⟩
  · by_contra hle; push Not at hle
    exact not_lt_of_ge (hmono.monotoneOn hy_mem ⟨le_of_lt hy₀_mem.1, le_of_lt hy₀_mem.2⟩ hle) hf_y₀
  · by_contra hle; push Not at hle
    exact not_lt_of_ge (hmono.monotoneOn ⟨by norm_num, le_rfl⟩ hy_mem hle) hf_0

/-- For `(x, y) ∈ (-1/4, 1/4) × (y₊, 0]`,
`0 < curriedPartialX (principalDynPressure δ ω cHat γ₁) x y`. -/
theorem curriedPartialX_principalDynPressure_pos_above {δ ω cHat γ₁ y_plus x y : ℝ}
    (hδ : 0 < δ) (hω : 0 < ω) (hγ : 0 < γ₁)
    (hy_mem : y_plus ∈ Set.Icc (-1 : ℝ) 0)
    (hy_root : zeroHorizontalGradFunc δ ω cHat y_plus = 0)
    (hx : x ∈ Set.Ioo (-1 / 4 : ℝ) (1 / 4)) (hy : y ∈ Set.Ioc y_plus 0) :
    0 < curriedPartialX (principalDynPressure δ ω cHat γ₁) x y := by
  rw [curriedPartialX_principalDynPressure]
  have hc := cosh_pos (2 * Real.pi * δ * (y + 1))
  have hpre : 0 < 2 * Real.pi * δ * γ₁ * Real.cosh (2 * Real.pi * δ * (y + 1)) := by positivity
  have hy_icc : y ∈ Set.Icc (-1 : ℝ) 0 := ⟨by linarith [hy_mem.1, hy.1], hy.2⟩
  have hf : 0 < zeroHorizontalGradFunc δ ω cHat y := by
    rw [← hy_root]
    exact zeroHorizontalGradFunc_strictMonoOn hδ hω cHat hy_mem hy_icc hy.1
  exact mul_pos (mul_pos hpre hf) (cos_two_pi_pos_of_mem_Ioo hx)

/-- `curriedPartialX (principalDynPressure δ ω cHat γ₁) x y = 0` along `x = ±1/4` and `y = y₊`. -/
theorem curriedPartialX_principalDynPressure_eq_zero {δ ω cHat γ₁ y_plus x y : ℝ}
    (hy_root : zeroHorizontalGradFunc δ ω cHat y_plus = 0)
    (hb : x = -1 / 4 ∨ x = 1 / 4 ∨ y = y_plus) :
    curriedPartialX (principalDynPressure δ ω cHat γ₁) x y = 0 := by
  rw [curriedPartialX_principalDynPressure]
  rcases hb with hx | hx | rfl
  · rw [cos_two_pi_eq_zero_of_abs_eq_quarter (Or.inl hx), mul_zero]
  · rw [cos_two_pi_eq_zero_of_abs_eq_quarter (Or.inr hx), mul_zero]
  · rw [hy_root]; ring

/-- For `(x, y) ∈ (-1/4, 1/4) × [-1, y₊)`,
`curriedPartialX (principalDynPressure δ ω cHat γ₁) x y < 0`. -/
theorem curriedPartialX_principalDynPressure_neg_below {δ ω cHat γ₁ y_plus x y : ℝ}
    (hδ : 0 < δ) (hω : 0 < ω) (hγ : 0 < γ₁)
    (hy_mem : y_plus ∈ Set.Icc (-1 : ℝ) 0)
    (hy_root : zeroHorizontalGradFunc δ ω cHat y_plus = 0)
    (hx : x ∈ Set.Ioo (-1 / 4 : ℝ) (1 / 4)) (hy : y ∈ Set.Ico (-1 : ℝ) y_plus) :
    curriedPartialX (principalDynPressure δ ω cHat γ₁) x y < 0 := by
  rw [curriedPartialX_principalDynPressure]
  have hc := cosh_pos (2 * Real.pi * δ * (y + 1))
  have hpre : 0 < 2 * Real.pi * δ * γ₁ * Real.cosh (2 * Real.pi * δ * (y + 1)) := by positivity
  have hy_icc : y ∈ Set.Icc (-1 : ℝ) 0 := ⟨hy.1, le_trans (le_of_lt hy.2) hy_mem.2⟩
  have hf : zeroHorizontalGradFunc δ ω cHat y < 0 := by
    rw [← hy_root]
    exact zeroHorizontalGradFunc_strictMonoOn hδ hω cHat hy_icc hy_mem hy.2
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hpre hf) (cos_two_pi_pos_of_mem_Ioo hx)

/-! ### Corner vs. critical-line ordering & candidate reduction (`\label{locep}`) -/

/-- `principalDynPressure` is odd in `x`: `p̂(-x, y) = -p̂(x, y)`. -/
theorem principalDynPressure_neg_x (δ ω cHat γ₁ x y : ℝ) :
    principalDynPressure δ ω cHat γ₁ (-x) y = -principalDynPressure δ ω cHat γ₁ x y := by
  rw [principalDynPressure_apply, principalDynPressure_apply]
  have : 2 * Real.pi * -x = -(2 * Real.pi * x) := by ring
  rw [this, Real.sin_neg]; ring

/-- Evaluation of `principalDynPressure` at the wave crest `(1/4, 0)`. -/
theorem principalDynPressure_crest (δ ω cHat γ₁ : ℝ) :
    principalDynPressure δ ω cHat γ₁ (1 / 4) 0 =
      -δ * γ₁ * ((cHat - ω) * Real.cosh (2 * Real.pi * δ) +
        (ω / (2 * Real.pi * δ)) * Real.sinh (2 * Real.pi * δ)) := by
  rw [principalDynPressure_apply, sin_two_pi_quarter]; simp

/-- Evaluation of `principalDynPressure` on the critical line beneath the trough `(-1/4, y₀)`. -/
theorem principalDynPressure_criticalTrough (δ ω cHat γ₁ : ℝ) (hω : ω ≠ 0) :
    principalDynPressure δ ω cHat γ₁ (-1 / 4) (criticalLevel ω cHat) =
      δ * γ₁ * (ω / (2 * Real.pi * δ)) * Real.sinh (2 * Real.pi * δ * cHat / ω) := by
  rw [principalDynPressure_apply, criticalLevel_def, sin_two_pi_neg_quarter]
  have hvel : cHat - ω * (1 + (cHat - ω) / ω) = 0 := by field_simp [hω]; ring
  have harg : 2 * Real.pi * δ * ((cHat - ω) / ω + 1) = 2 * Real.pi * δ * cHat / ω := by
    field_simp [hω]; ring
  rw [hvel, harg]; ring

/-- Evaluation of `principalDynPressure` on the flat bed beneath the trough `(-1/4, -1)`. -/
theorem principalDynPressure_bedTrough (δ ω cHat γ₁ : ℝ) :
    principalDynPressure δ ω cHat γ₁ (-1 / 4) (-1) = δ * γ₁ * cHat := by
  rw [principalDynPressure_apply, sin_two_pi_neg_quarter]; simp

/-- Key ordering inequality (`\eqref{locep}`) comparing the surface factor, `ĉ_-`, and the
critical-line factor `(ω / (2π δ)) sinh(2π δ ĉ_- / ω)`. -/
theorem reversal_ordering_locep {δ ω : ℝ} (hδ : 0 < δ) (hω : 0 < ω)
    (hstat : stationaryVorticitySq δ < ω ^ 2) :
    (nondimSpeedMinus δ ω - ω) * Real.cosh (2 * Real.pi * δ) +
        (ω / (2 * Real.pi * δ)) * Real.sinh (2 * Real.pi * δ) < 0 ∧
      0 < nondimSpeedMinus δ ω ∧
      nondimSpeedMinus δ ω <
        (ω / (2 * Real.pi * δ)) * Real.sinh (2 * Real.pi * δ * nondimSpeedMinus δ ω / ω) := by
  have hc_pos : 0 < nondimSpeedMinus δ ω := (nondimSpeedMinus_pos_iff hδ hω).mpr hstat
  refine ⟨reversal_surfaceFactor_neg hδ ω, hc_pos, ?_⟩
  have hu : 0 < 2 * Real.pi * δ * nondimSpeedMinus δ ω / ω := by positivity
  have hfac : 0 < ω / (2 * Real.pi * δ) := by positivity
  have hmul := mul_lt_mul_of_pos_left (self_lt_sinh_of_pos hu) hfac
  have h2piδ : 2 * Real.pi * δ ≠ 0 := by positivity
  have heq : (ω / (2 * Real.pi * δ)) * (2 * Real.pi * δ * nondimSpeedMinus δ ω / ω) =
      nondimSpeedMinus δ ω := by field_simp [h2piδ, hω.ne']
  rwa [heq] at hmul

private def depthProfile (δ ω cHat γ₁ y : ℝ) : ℝ :=
  -δ * γ₁ * ((cHat - ω * (1 + y)) * Real.cosh (2 * Real.pi * δ * (y + 1)) +
    (ω / (2 * Real.pi * δ)) * Real.sinh (2 * Real.pi * δ * (y + 1)))

private lemma hasDerivAt_depthProfile {δ : ℝ} (hδ : δ ≠ 0) (ω cHat γ₁ y : ℝ) :
    HasDerivAt (depthProfile δ ω cHat γ₁)
      (-2 * Real.pi * δ ^ 2 * γ₁ * (cHat - ω * (1 + y)) *
        Real.sinh (2 * Real.pi * δ * (y + 1))) y := by
  have h1 := hasDerivAt_principalDynPressure_y hδ ω cHat γ₁ (1 / 4) y
  have hfun : (fun y' ↦ principalDynPressure δ ω cHat γ₁ (1 / 4) y') =
      depthProfile δ ω cHat γ₁ := by
    ext y'; rw [principalDynPressure_apply, sin_two_pi_quarter, mul_one]; rfl
  rw [hfun, sin_two_pi_quarter, mul_one] at h1
  exact h1

private lemma depthProfile_strictAntiOn_below {δ ω cHat γ₁ : ℝ} (hδ : 0 < δ) (hω : 0 < ω)
    (hγ : 0 < γ₁) :
    StrictAntiOn (depthProfile δ ω cHat γ₁) (Set.Icc (-1) (criticalLevel ω cHat)) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc (-1) (criticalLevel ω cHat)) ?_ ?_
  · intro y _; exact (hasDerivAt_depthProfile hδ.ne' ω cHat γ₁ y).continuousAt.continuousWithinAt
  · intro y hy
    rw [interior_Icc] at hy
    rw [(hasDerivAt_depthProfile hδ.ne' ω cHat γ₁ y).deriv]
    exact verticalFactor_neg_below hδ hω hγ hy

private lemma depthProfile_strictMonoOn_above {δ ω cHat γ₁ : ℝ} (hδ : 0 < δ) (hω : 0 < ω)
    (hγ : 0 < γ₁) (hy₀ : -1 < criticalLevel ω cHat) :
    StrictMonoOn (depthProfile δ ω cHat γ₁) (Set.Icc (criticalLevel ω cHat) 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc (criticalLevel ω cHat) 0) ?_ ?_
  · intro y _; exact (hasDerivAt_depthProfile hδ.ne' ω cHat γ₁ y).continuousAt.continuousWithinAt
  · intro y hy
    rw [interior_Icc] at hy
    rw [(hasDerivAt_depthProfile hδ.ne' ω cHat γ₁ y).deriv]
    exact verticalFactor_pos_above hδ hω hγ hy₀ hy.1

private lemma sin_two_pi_lt_one_of_mem_Ico {x : ℝ} (hx : x ∈ Set.Ico (-1 / 4 : ℝ) (1 / 4)) :
    Real.sin (2 * Real.pi * x) < 1 := by
  have ha : 2 * Real.pi * x ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by nlinarith [hx.1, Real.pi_pos], by nlinarith [hx.2, Real.pi_pos]⟩
  have hb : Real.pi / 2 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], le_rfl⟩
  have hmono := Real.strictMonoOn_sin ha hb (by nlinarith [hx.2, Real.pi_pos])
  rwa [Real.sin_pi_div_two] at hmono

private lemma neg_one_lt_sin_two_pi_of_mem_Ioc {x : ℝ} (hx : x ∈ Set.Ioc (-1 / 4 : ℝ) (1 / 4)) :
    -1 < Real.sin (2 * Real.pi * x) := by
  have h := sin_two_pi_lt_one_of_mem_Ico (x := -x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have : 2 * Real.pi * -x = -(2 * Real.pi * x) := by ring
  rw [this, Real.sin_neg] at h; linarith

/-- On `periodicityBox`, `principalDynPressure` attains its strict upper bound among the two
candidates `(1/4, 0)` (wave crest) and `(-1/4, y₀)` (critical level beneath the trough)
(`\eqref{locep}`). -/
theorem principalDynPressure_reversal_lt_max_candidates {δ ω γ₁ : ℝ} {q : ℝ × ℝ}
    (hδ : 0 < δ) (hω : 0 < ω) (hstat : stationaryVorticitySq δ < ω ^ 2) (hγ : 0 < γ₁)
    (hq : q ∈ periodicityBox) (hne1 : q ≠ (1 / 4, 0))
    (hne2 : q ≠ (-1 / 4, criticalLevel ω (nondimSpeedMinus δ ω))) :
    principalDynPressure δ ω (nondimSpeedMinus δ ω) γ₁ q.1 q.2 <
      max (principalDynPressure δ ω (nondimSpeedMinus δ ω) γ₁ (1 / 4) 0)
        (principalDynPressure δ ω (nondimSpeedMinus δ ω) γ₁ (-1 / 4)
          (criticalLevel ω (nondimSpeedMinus δ ω))) := by
  rcases q with ⟨x, y⟩
  set cHat := nondimSpeedMinus δ ω
  set y₀ := criticalLevel ω cHat
  have hy₀_mem : y₀ ∈ Set.Ioo (-1) 0 := criticalLevel_mem_Ioo hδ hω hstat
  rw [mem_periodicityBox] at hq
  rcases hq with ⟨hx1, hx2, hy1, hy2⟩
  have hanti := depthProfile_strictAntiOn_below (cHat := cHat) hδ hω hγ
  have hmono := depthProfile_strictMonoOn_above (cHat := cHat) hδ hω hγ hy₀_mem.1
  have h_top : depthProfile δ ω cHat γ₁ 0 = principalDynPressure δ ω cHat γ₁ (1 / 4) 0 := by
    rw [principalDynPressure_crest]; dsimp [depthProfile]; simp
  have h_crit : -depthProfile δ ω cHat γ₁ y₀ = principalDynPressure δ ω cHat γ₁ (-1 / 4) y₀ := by
    rw [principalDynPressure_criticalTrough δ ω cHat γ₁ hω.ne']
    dsimp [depthProfile, y₀]; rw [criticalLevel_def]
    have hvel : cHat - ω * (1 + (cHat - ω) / ω) = 0 := by field_simp [hω.ne']; ring
    have harg : (cHat - ω) / ω + 1 = cHat / ω := by field_simp [hω.ne']; ring
    rw [hvel, harg]; simp; ring
  have h_bed : depthProfile δ ω cHat γ₁ (-1) = -δ * γ₁ * cHat := by dsimp [depthProfile]; simp
  have hc_pos : 0 < cHat := (nondimSpeedMinus_pos_iff hδ hω).mpr hstat
  have htop_pos : 0 < depthProfile δ ω cHat γ₁ 0 := by
    rw [h_top, principalDynPressure_crest]
    exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hδ) hγ)
      (reversal_surfaceFactor_neg hδ ω)
  have hcrit_pos : 0 < -depthProfile δ ω cHat γ₁ y₀ := by
    rw [h_crit, principalDynPressure_criticalTrough δ ω cHat γ₁ hω.ne']; positivity
  have hΦ_ub : depthProfile δ ω cHat γ₁ y ≤ depthProfile δ ω cHat γ₁ 0 := by
    by_cases hy_le : y ≤ y₀
    · have h1 := hanti.antitoneOn ⟨le_rfl, le_of_lt hy₀_mem.1⟩ ⟨hy1, hy_le⟩ hy1
      rw [h_bed] at h1
      have : 0 < δ * γ₁ * cHat := by positivity
      linarith
    · push Not at hy_le
      exact hmono.monotoneOn ⟨le_of_lt hy_le, hy2⟩ ⟨le_of_lt hy₀_mem.2, le_rfl⟩ hy2
  have hΦ_lb : -depthProfile δ ω cHat γ₁ y ≤ -depthProfile δ ω cHat γ₁ y₀ := by
    by_cases hy_le : y ≤ y₀
    · have := hanti.antitoneOn ⟨hy1, hy_le⟩ ⟨le_of_lt hy₀_mem.1, le_rfl⟩ hy_le
      linarith
    · push Not at hy_le
      have := hmono.monotoneOn ⟨le_rfl, le_of_lt hy₀_mem.2⟩ ⟨le_of_lt hy_le, hy2⟩ (le_of_lt hy_le)
      linarith
  change depthProfile δ ω cHat γ₁ y * Real.sin (2 * Real.pi * x) < _
  rw [← h_top, ← h_crit]
  set Φ := depthProfile δ ω cHat γ₁ y
  have hsin_le : Real.sin (2 * Real.pi * x) ≤ 1 := Real.sin_le_one _
  have hsin_ge : -1 ≤ Real.sin (2 * Real.pi * x) := Real.neg_one_le_sin _
  by_cases hΦ_pos : 0 < Φ
  · by_cases hy0 : y = 0
    · have hx_lt : x < 1 / 4 := lt_of_le_of_ne hx2 (fun h ↦ hne1 (Prod.ext h hy0))
      have hsin_lt := sin_two_pi_lt_one_of_mem_Ico ⟨hx1, hx_lt⟩
      exact lt_max_of_lt_left (lt_of_lt_of_le (by nlinarith) hΦ_ub)
    · have hy_gt : y₀ < y := by
        by_contra hle; push Not at hle
        have h1 := hanti.antitoneOn ⟨le_rfl, le_of_lt hy₀_mem.1⟩ ⟨hy1, hle⟩ hy1
        rw [h_bed] at h1
        have : 0 < δ * γ₁ * cHat := by positivity
        linarith
      have hΦ_lt := hmono ⟨le_of_lt hy_gt, hy2⟩ ⟨le_of_lt hy₀_mem.2, le_rfl⟩
        (lt_of_le_of_ne hy2 hy0)
      exact lt_max_of_lt_left (by nlinarith)
  · push Not at hΦ_pos
    by_cases hy_y₀ : y = y₀
    · have hx_gt : -1 / 4 < x := lt_of_le_of_ne hx1 (fun h ↦ hne2 (Prod.ext h.symm hy_y₀))
      have hsin_gt := neg_one_lt_sin_two_pi_of_mem_Ioc ⟨hx_gt, hx2⟩
      have hΦ_neg : Φ < 0 := by
        have : Φ = depthProfile δ ω cHat γ₁ y₀ := by dsimp [Φ]; rw [hy_y₀]
        linarith
      exact lt_max_of_lt_right (lt_of_lt_of_le (by nlinarith) hΦ_lb)
    · have hΦ_lt : -Φ < -depthProfile δ ω cHat γ₁ y₀ := by
        by_cases hy_le : y ≤ y₀
        · have := hanti ⟨hy1, hy_le⟩ ⟨le_of_lt hy₀_mem.1, le_rfl⟩ (lt_of_le_of_ne hy_le hy_y₀)
          linarith
        · push Not at hy_le
          have := hmono ⟨le_rfl, le_of_lt hy₀_mem.2⟩ ⟨le_of_lt hy_le, hy2⟩ hy_le
          linarith
      exact lt_max_of_lt_right (by nlinarith)

/-- On `periodicityBox`, `principalDynPressure` is bounded above by the maximum of its values at
`(1/4, 0)` and `(-1/4, y₀)` (`\eqref{locep}`). -/
theorem principalDynPressure_reversal_le_max_candidates {δ ω γ₁ : ℝ} {q : ℝ × ℝ}
    (hδ : 0 < δ) (hω : 0 < ω) (hstat : stationaryVorticitySq δ < ω ^ 2) (hγ : 0 < γ₁)
    (hq : q ∈ periodicityBox) :
    principalDynPressure δ ω (nondimSpeedMinus δ ω) γ₁ q.1 q.2 ≤
      max (principalDynPressure δ ω (nondimSpeedMinus δ ω) γ₁ (1 / 4) 0)
        (principalDynPressure δ ω (nondimSpeedMinus δ ω) γ₁ (-1 / 4)
          (criticalLevel ω (nondimSpeedMinus δ ω))) := by
  by_cases h1 : q = (1 / 4, 0)
  · subst h1; exact le_max_left _ _
  by_cases h2 : q = (-1 / 4, criticalLevel ω (nondimSpeedMinus δ ω))
  · subst h2; exact le_max_right _ _
  exact le_of_lt (principalDynPressure_reversal_lt_max_candidates hδ hω hstat hγ hq h1 h2)

private lemma principalDynPressure_neg_quarter_eq (δ ω cHat γ₁ y : ℝ) :
    principalDynPressure δ ω cHat γ₁ (-1 / 4) y =
      -principalDynPressure δ ω cHat γ₁ (1 / 4) y := by
  have h := principalDynPressure_neg_x δ ω cHat γ₁ (1 / 4) y
  convert h using 2
  norm_num

private lemma principalDynPressure_pos_quarter_eq (δ ω cHat γ₁ y : ℝ) :
    principalDynPressure δ ω cHat γ₁ (1 / 4) y =
      -principalDynPressure δ ω cHat γ₁ (-1 / 4) y := by
  rw [principalDynPressure_neg_quarter_eq, neg_neg]

/-- On `periodicityBox`, `principalDynPressure` attains its strict lower bound among the two
candidates `(-1/4, 0)` (wave trough) and `(1/4, y₀)` (critical level beneath the crest)
(`\eqref{locep}`). -/
theorem principalDynPressure_reversal_lt_min_candidates {δ ω γ₁ : ℝ} {q : ℝ × ℝ}
    (hδ : 0 < δ) (hω : 0 < ω) (hstat : stationaryVorticitySq δ < ω ^ 2) (hγ : 0 < γ₁)
    (hq : q ∈ periodicityBox) (hne1 : q ≠ (-1 / 4, 0))
    (hne2 : q ≠ (1 / 4, criticalLevel ω (nondimSpeedMinus δ ω))) :
    min (principalDynPressure δ ω (nondimSpeedMinus δ ω) γ₁ (-1 / 4) 0)
      (principalDynPressure δ ω (nondimSpeedMinus δ ω) γ₁ (1 / 4)
        (criticalLevel ω (nondimSpeedMinus δ ω))) <
      principalDynPressure δ ω (nondimSpeedMinus δ ω) γ₁ q.1 q.2 := by
  rcases q with ⟨x, y⟩
  have hq_neg : (-x, y) ∈ periodicityBox := by
    rw [mem_periodicityBox] at hq ⊢
    exact ⟨by linarith [hq.2.1], by linarith [hq.1], hq.2.2⟩
  have hne1' : (-x, y) ≠ (1 / 4, 0) := by
    intro heq; apply hne1; rcases Prod.mk.inj heq with ⟨h1, h2⟩; ext <;> dsimp <;> linarith
  have hne2' : (-x, y) ≠ (-1 / 4, criticalLevel ω (nondimSpeedMinus δ ω)) := by
    intro heq; apply hne2; rcases Prod.mk.inj heq with ⟨h1, h2⟩; ext <;> dsimp <;> linarith
  have hlt := principalDynPressure_reversal_lt_max_candidates hδ hω hstat hγ hq_neg hne1' hne2'
  rw [principalDynPressure_neg_x] at hlt
  have h1 := principalDynPressure_neg_quarter_eq δ ω (nondimSpeedMinus δ ω) γ₁ 0
  have h2 := principalDynPressure_pos_quarter_eq δ ω (nondimSpeedMinus δ ω) γ₁
    (criticalLevel ω (nondimSpeedMinus δ ω))
  rw [h1, h2]
  have hmin : min (-principalDynPressure δ ω (nondimSpeedMinus δ ω) γ₁ (1 / 4) 0)
      (-principalDynPressure δ ω (nondimSpeedMinus δ ω) γ₁ (-1 / 4)
        (criticalLevel ω (nondimSpeedMinus δ ω))) =
      -max (principalDynPressure δ ω (nondimSpeedMinus δ ω) γ₁ (1 / 4) 0)
        (principalDynPressure δ ω (nondimSpeedMinus δ ω) γ₁ (-1 / 4)
          (criticalLevel ω (nondimSpeedMinus δ ω))) :=
    le_antisymm
      (le_neg.mpr (max_le (le_neg.mp (min_le_left _ _)) (le_neg.mp (min_le_right _ _))))
      (le_min (neg_le_neg (le_max_left _ _)) (neg_le_neg (le_max_right _ _)))
  rw [hmin]; linarith

/-- On `periodicityBox`, `principalDynPressure` is bounded below by the minimum of its values at
`(-1/4, 0)` and `(1/4, y₀)` (`\eqref{locep}`). -/
theorem principalDynPressure_reversal_min_candidates_le {δ ω γ₁ : ℝ} {q : ℝ × ℝ}
    (hδ : 0 < δ) (hω : 0 < ω) (hstat : stationaryVorticitySq δ < ω ^ 2) (hγ : 0 < γ₁)
    (hq : q ∈ periodicityBox) :
    min (principalDynPressure δ ω (nondimSpeedMinus δ ω) γ₁ (-1 / 4) 0)
      (principalDynPressure δ ω (nondimSpeedMinus δ ω) γ₁ (1 / 4)
        (criticalLevel ω (nondimSpeedMinus δ ω))) ≤
      principalDynPressure δ ω (nondimSpeedMinus δ ω) γ₁ q.1 q.2 := by
  by_cases h1 : q = (-1 / 4, 0)
  · subst h1; exact min_le_left _ _
  by_cases h2 : q = (1 / 4, criticalLevel ω (nondimSpeedMinus δ ω))
  · subst h2; exact min_le_right _ _
  exact le_of_lt (principalDynPressure_reversal_lt_min_candidates hδ hω hstat hγ hq h1 h2)

/-! ### Regime 3.4a (`\label{cl2}`): Strong vorticity (`bedSurfaceVorticitySq δ ≤ ω ^ 2`) -/

private lemma bedSurfaceVorticitySq_comparison_data {δ ω : ℝ} (hδ : 0 < δ) (hω : 0 < ω) :
    ∃ A B D : ℝ, 0 < A ∧ 0 < B ∧ 0 < D ∧
      (bedSurfaceVorticitySq δ * D - ω ^ 2 * D = A ^ 2 - B ^ 2) ∧
      (nondimSpeedMinus δ ω - (-((nondimSpeedMinus δ ω - ω) * Real.cosh (2 * Real.pi * δ) +
        (ω / (2 * Real.pi * δ)) * Real.sinh (2 * Real.pi * δ))) = B - A) := by
  have hs := two_pi_mul_pos hδ
  set s := 2 * Real.pi * δ
  set C := Real.cosh s
  set t := Real.tanh s / s
  have hC_pos : 0 < C := cosh_pos s
  have hC_gt1 : 1 < C := one_lt_cosh_of_ne_zero hs.ne'
  have ht_pos : 0 < t := (tanh_div_self_mem_Ioo hs).1
  have ht_lt1 : t < 1 := (tanh_div_self_mem_Ioo hs).2
  set R := Real.sqrt ((ω * t) ^ 2 / 4 + t)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by nlinarith [sq_nonneg (ω * t)])
  have hR_sq : R ^ 2 = (ω * t) ^ 2 / 4 + t := Real.sq_sqrt (by nlinarith [sq_nonneg (ω * t)])
  set A := (C + 1) * R
  set B := ω * (1 + (C - 1) * t / 2)
  set D := 1 + (C - 1) * t - C * t ^ 2
  have hA_pos : 0 < A := by dsimp [A]; positivity
  have hB_pos : 0 < B := by dsimp [B]; have : 0 < C - 1 := sub_pos.mpr hC_gt1; positivity
  have hD_pos : 0 < D := by
    have : D = (1 - t) * (1 + C * t) := by dsimp [D]; ring
    rw [this]; exact mul_pos (sub_pos.mpr ht_lt1) (by positivity)
  have hbed_eq : bedSurfaceVorticitySq δ * D = (C + 1) ^ 2 * t := by
    rw [bedSurfaceVorticitySq_def]
    change ((C + 1) ^ 2 * t / D) * D = (C + 1) ^ 2 * t
    exact div_mul_cancel₀ _ hD_pos.ne'
  refine ⟨A, B, D, hA_pos, hB_pos, hD_pos, ?_, ?_⟩
  · rw [hbed_eq]; dsimp [A, B, D]
    calc
      (C + 1) ^ 2 * t - ω ^ 2 * (1 + (C - 1) * t - C * t ^ 2) =
          (C + 1) ^ 2 * ((ω * t) ^ 2 / 4 + t) - (ω * (1 + (C - 1) * t / 2)) ^ 2 := by ring
      _ = ((C + 1) * R) ^ 2 - (ω * (1 + (C - 1) * t / 2)) ^ 2 := by rw [← hR_sq]; ring
  · have hc_eq : nondimSpeedMinus δ ω = ω - (ω * t) / 2 - R := by
      rw [nondimSpeedMinus_def, dispersionBranchMinus_def]
      change ω + (-(ω * t) / 2 - R) = ω - (ω * t) / 2 - R; ring
    have hsinh_eq : Real.sinh s = t * C * s := by
      dsimp [t, C]; rw [Real.tanh_eq_sinh_div_cosh]; field_simp [hs.ne', hC_pos.ne']
    rw [hc_eq]
    change ω - (ω * t) / 2 - R -
      (-((ω - (ω * t) / 2 - R - ω) * C + (ω / s) * Real.sinh s)) = B - A
    rw [hsinh_eq]; dsimp [A, B]; field_simp [hs.ne']; ring

/-- Exact algebraic equivalence (`\eqref{bol}` / `\eqref{cl2}`) comparing `-((ĉ_- - ω) cosh(2π δ) +
(ω / (2π δ)) sinh(2π δ))` against `ĉ_-`. -/
theorem bedSurfaceVorticitySq_le_iff_surfaceFactor_le_speed {δ ω : ℝ} (hδ : 0 < δ) (hω : 0 < ω) :
    bedSurfaceVorticitySq δ ≤ ω ^ 2 ↔
      -((nondimSpeedMinus δ ω - ω) * Real.cosh (2 * Real.pi * δ) +
        (ω / (2 * Real.pi * δ)) * Real.sinh (2 * Real.pi * δ)) ≤ nondimSpeedMinus δ ω := by
  obtain ⟨A, B, D, hA, hB, hD, hdiff, hlin⟩ := bedSurfaceVorticitySq_comparison_data hδ hω
  constructor
  · intro hle
    have h1 : A ^ 2 - B ^ 2 ≤ 0 := by nlinarith
    have h2 : A ≤ B := by nlinarith
    linarith
  · intro hle
    have h2 : A ≤ B := by linarith
    have h1 : A ^ 2 - B ^ 2 ≤ 0 := by nlinarith
    nlinarith

/-- Strict version of `bedSurfaceVorticitySq_le_iff_surfaceFactor_le_speed`. -/
theorem bedSurfaceVorticitySq_lt_iff_surfaceFactor_lt_speed {δ ω : ℝ} (hδ : 0 < δ) (hω : 0 < ω) :
    bedSurfaceVorticitySq δ < ω ^ 2 ↔
      -((nondimSpeedMinus δ ω - ω) * Real.cosh (2 * Real.pi * δ) +
        (ω / (2 * Real.pi * δ)) * Real.sinh (2 * Real.pi * δ)) < nondimSpeedMinus δ ω := by
  obtain ⟨A, B, D, hA, hB, hD, hdiff, hlin⟩ := bedSurfaceVorticitySq_comparison_data hδ hω
  constructor
  · intro hlt
    have h1 : A ^ 2 - B ^ 2 < 0 := by nlinarith
    have h2 : A < B := by nlinarith
    linarith
  · intro hlt
    have h2 : A < B := by linarith
    have h1 : A ^ 2 - B ^ 2 < 0 := by nlinarith
    nlinarith

/-- In Regime 3.4a (`bedSurfaceVorticitySq δ ≤ ω ^ 2`), the dynamic pressure at the crest
`(1/4, 0)` is strictly less than at the critical level beneath the trough `(-1/4, y₀)`
(`\eqref{cl2}`). -/
theorem principalDynPressure_crest_lt_criticalTrough_of_bedSurface_le {δ ω γ₁ : ℝ}
    (hδ : 0 < δ) (hω : 0 < ω) (hγ : 0 < γ₁)
    (hbed : bedSurfaceVorticitySq δ ≤ ω ^ 2) :
    principalDynPressure δ ω (nondimSpeedMinus δ ω) γ₁ (1 / 4) 0 <
      principalDynPressure δ ω (nondimSpeedMinus δ ω) γ₁ (-1 / 4)
        (criticalLevel ω (nondimSpeedMinus δ ω)) := by
  have hstat : stationaryVorticitySq δ < ω ^ 2 :=
    lt_of_lt_of_le (stationaryVorticitySq_lt_bedSurfaceVorticitySq hδ) hbed
  have h1 := (bedSurfaceVorticitySq_le_iff_surfaceFactor_le_speed hδ hω).mp hbed
  have h2 := (reversal_ordering_locep hδ hω hstat).2.2
  rw [principalDynPressure_crest, principalDynPressure_criticalTrough δ ω _ γ₁ hω.ne']
  have hmul := mul_lt_mul_of_pos_left (lt_of_le_of_lt h1 h2) (mul_pos hδ hγ)
  convert hmul using 1 <;> ring

private lemma unique_max_criticalTrough_of_crest_lt {δ ω γ₁ : ℝ} {q : ℝ × ℝ}
    (hδ : 0 < δ) (hω : 0 < ω) (hstat : stationaryVorticitySq δ < ω ^ 2) (hγ : 0 < γ₁)
    (hlt : principalDynPressure δ ω (nondimSpeedMinus δ ω) γ₁ (1 / 4) 0 <
      principalDynPressure δ ω (nondimSpeedMinus δ ω) γ₁ (-1 / 4)
        (criticalLevel ω (nondimSpeedMinus δ ω)))
    (hq : q ∈ periodicityBox) (hne : q ≠ (-1 / 4, criticalLevel ω (nondimSpeedMinus δ ω))) :
    principalDynPressure δ ω (nondimSpeedMinus δ ω) γ₁ q.1 q.2 <
      principalDynPressure δ ω (nondimSpeedMinus δ ω) γ₁ (-1 / 4)
        (criticalLevel ω (nondimSpeedMinus δ ω)) := by
  by_cases hcrest : q = (1 / 4, 0)
  · subst hcrest; exact hlt
  · have hstrict := principalDynPressure_reversal_lt_max_candidates hδ hω hstat hγ hq hcrest hne
    exact lt_of_lt_of_le hstrict (max_le (le_of_lt hlt) le_rfl)

private lemma unique_min_criticalCrest_of_crest_lt {δ ω γ₁ : ℝ} {q : ℝ × ℝ}
    (hδ : 0 < δ) (hω : 0 < ω) (hstat : stationaryVorticitySq δ < ω ^ 2) (hγ : 0 < γ₁)
    (hlt : principalDynPressure δ ω (nondimSpeedMinus δ ω) γ₁ (1 / 4) 0 <
      principalDynPressure δ ω (nondimSpeedMinus δ ω) γ₁ (-1 / 4)
        (criticalLevel ω (nondimSpeedMinus δ ω)))
    (hq : q ∈ periodicityBox) (hne : q ≠ (1 / 4, criticalLevel ω (nondimSpeedMinus δ ω))) :
    principalDynPressure δ ω (nondimSpeedMinus δ ω) γ₁ (1 / 4)
        (criticalLevel ω (nondimSpeedMinus δ ω)) <
      principalDynPressure δ ω (nondimSpeedMinus δ ω) γ₁ q.1 q.2 := by
  have h1 := principalDynPressure_neg_quarter_eq δ ω (nondimSpeedMinus δ ω) γ₁ 0
  have h2 := principalDynPressure_pos_quarter_eq δ ω (nondimSpeedMinus δ ω) γ₁
    (criticalLevel ω (nondimSpeedMinus δ ω))
  by_cases htrough : q = (-1 / 4, 0)
  · subst htrough; rw [h1, h2]; linarith
  · have hstrict := principalDynPressure_reversal_lt_min_candidates hδ hω hstat hγ hq htrough hne
    have hmin_eq : min (principalDynPressure δ ω (nondimSpeedMinus δ ω) γ₁ (-1 / 4) 0)
        (principalDynPressure δ ω (nondimSpeedMinus δ ω) γ₁ (1 / 4)
          (criticalLevel ω (nondimSpeedMinus δ ω))) =
        principalDynPressure δ ω (nondimSpeedMinus δ ω) γ₁ (1 / 4)
          (criticalLevel ω (nondimSpeedMinus δ ω)) := by
      rw [min_eq_right_iff, h1, h2]; linarith
    rwa [hmin_eq] at hstrict

/-- Regime 3.4a (`\eqref{cl2}`): under `bedSurfaceVorticitySq δ ≤ ω ^ 2`, the global maximum of
`principalDynPressure` on `periodicityBox` is uniquely attained at `(-1/4, y₀)`. -/
theorem principalDynPressure_reversal_unique_max_of_bedSurface_le {δ ω γ₁ : ℝ} {q : ℝ × ℝ}
    (hδ : 0 < δ) (hω : 0 < ω) (hγ : 0 < γ₁)
    (hbed : bedSurfaceVorticitySq δ ≤ ω ^ 2)
    (hq : q ∈ periodicityBox) (hne : q ≠ (-1 / 4, criticalLevel ω (nondimSpeedMinus δ ω))) :
    principalDynPressure δ ω (nondimSpeedMinus δ ω) γ₁ q.1 q.2 <
      principalDynPressure δ ω (nondimSpeedMinus δ ω) γ₁ (-1 / 4)
        (criticalLevel ω (nondimSpeedMinus δ ω)) :=
  unique_max_criticalTrough_of_crest_lt hδ hω
    (lt_of_lt_of_le (stationaryVorticitySq_lt_bedSurfaceVorticitySq hδ) hbed) hγ
    (principalDynPressure_crest_lt_criticalTrough_of_bedSurface_le hδ hω hγ hbed) hq hne

/-- Regime 3.4a (`\eqref{cl2}`): under `bedSurfaceVorticitySq δ ≤ ω ^ 2`, the global minimum of
`principalDynPressure` on `periodicityBox` is uniquely attained at `(1/4, y₀)`. -/
theorem principalDynPressure_reversal_unique_min_of_bedSurface_le {δ ω γ₁ : ℝ} {q : ℝ × ℝ}
    (hδ : 0 < δ) (hω : 0 < ω) (hγ : 0 < γ₁)
    (hbed : bedSurfaceVorticitySq δ ≤ ω ^ 2)
    (hq : q ∈ periodicityBox) (hne : q ≠ (1 / 4, criticalLevel ω (nondimSpeedMinus δ ω))) :
    principalDynPressure δ ω (nondimSpeedMinus δ ω) γ₁ (1 / 4)
        (criticalLevel ω (nondimSpeedMinus δ ω)) <
      principalDynPressure δ ω (nondimSpeedMinus δ ω) γ₁ q.1 q.2 :=
  unique_min_criticalCrest_of_crest_lt hδ hω
    (lt_of_lt_of_le (stationaryVorticitySq_lt_bedSurfaceVorticitySq hδ) hbed) hγ
    (principalDynPressure_crest_lt_criticalTrough_of_bedSurface_le hδ hω hγ hbed) hq hne

/-! ### Regime 3.4b (`\label{cl1}`): Moderate vorticity -/

private lemma criticalTrough_vs_crest_algebra {δ ω : ℝ} (hδ : 0 < δ) (hω : 0 < ω)
    (hstat : stationaryVorticitySq δ < ω ^ 2) :
    let s := 2 * Real.pi * δ
    let cHat := nondimSpeedMinus δ ω
    let y₀ := criticalLevel ω cHat
    let W := -((cHat - ω) * Real.cosh s + (ω / s) * Real.sinh s)
    let Z := (ω / s) * Real.sinh (2 * Real.pi * δ * cHat / ω)
    0 < W ∧ 0 < Z ∧
      (Z < W ↔ ω ^ 2 < criticalVsCrestThreshold δ y₀) ∧
      (W < Z ↔ criticalVsCrestThreshold δ y₀ < ω ^ 2) := by
  intro s cHat y₀ W Z
  have hs := two_pi_mul_pos hδ
  have hc_pos : 0 < cHat := (nondimSpeedMinus_pos_iff hδ hω).mpr hstat
  have hc : 0 < Real.cosh s := cosh_pos s
  set t := Real.tanh s / s
  have ht_pos : 0 < t := (tanh_div_self_mem_Ioo hs).1
  set R := Real.sqrt ((ω * t) ^ 2 / 4 + t)
  have hR_sq : R ^ 2 = (ω * t) ^ 2 / 4 + t := Real.sq_sqrt (by nlinarith [sq_nonneg (ω * t)])
  set Y := (ω / s) * Real.sinh s
  have hW_pos : 0 < W := neg_pos.mpr (reversal_surfaceFactor_neg hδ ω)
  have hY_pos : 0 < Y := mul_pos (div_pos hω hs) (sinh_pos_of_pos hs)
  set u := 2 * Real.pi * δ * cHat / ω
  have hu_pos : 0 < u := by dsimp [u]; positivity
  have hu_eq : 2 * Real.pi * δ * (y₀ + 1) = u := by
    dsimp [u, y₀]; rw [criticalLevel_add_one_eq_div hω.ne']; ring
  have hZ_pos : 0 < Z := mul_pos (div_pos hω hs) (sinh_pos_of_pos hu_pos)
  have h4pi : 4 * Real.pi * δ = 2 * s := by dsimp [s]; ring
  have hsinh4 : Real.sinh (4 * Real.pi * δ) = 2 * Real.sinh s * Real.cosh s := by
    rw [h4pi]; exact Real.sinh_two_mul s
  have hs_ne : s ≠ 0 := hs.ne'
  have hdisp : W * (W + Y) = Real.sinh (4 * Real.pi * δ) / (4 * Real.pi * δ) := by
    have hsinh_eq : Real.sinh s = t * Real.cosh s * s := by
      dsimp [t]; rw [Real.tanh_eq_sinh_div_cosh]; field_simp [hs_ne, hc.ne']
    have hW_eq : W = (R - ω * t / 2) * Real.cosh s := by
      change -((nondimSpeedMinus δ ω - ω) * Real.cosh s + (ω / s) * Real.sinh s) =
        (R - ω * t / 2) * Real.cosh s
      rw [nondimSpeedMinus_sub_omega, dispersionBranchMinus_def]
      change -((-(ω * t) / 2 - R) * Real.cosh s + (ω / s) * Real.sinh s) =
        (R - ω * t / 2) * Real.cosh s
      rw [hsinh_eq]; field_simp [hs_ne]; ring
    have hY_eq : Y = ω * t * Real.cosh s := by
      dsimp [Y, t]; rw [Real.tanh_eq_sinh_div_cosh]; field_simp [hs_ne, hc.ne']
    rw [hW_eq, hY_eq, hsinh4, h4pi]
    calc
      ((R - ω * t / 2) * Real.cosh s) * ((R - ω * t / 2) * Real.cosh s + ω * t * Real.cosh s)
        = (R ^ 2 - (ω * t) ^ 2 / 4) * Real.cosh s ^ 2 := by ring
      _ = t * Real.cosh s ^ 2 := by rw [hR_sq]; ring
      _ = 2 * Real.sinh s * Real.cosh s / (2 * s) := by
        dsimp [t]; rw [Real.tanh_eq_sinh_div_cosh]; field_simp [hs_ne, hc.ne']
  have hden_pos : 0 < Real.sinh u * (Real.sinh s + Real.sinh u) :=
    mul_pos (sinh_pos_of_pos hu_pos) (add_pos (sinh_pos_of_pos hs) (sinh_pos_of_pos hu_pos))
  have hs_sq : 0 < s ^ 2 := sq_pos_of_pos hs
  have h_lhs : s ^ 2 * (Z * (Z + Y)) = ω ^ 2 * (Real.sinh u * (Real.sinh s + Real.sinh u)) := by
    dsimp [Z, Y, u]; field_simp [hs_ne]; ring
  have h_rhs : s ^ 2 * (Real.sinh (4 * Real.pi * δ) / (4 * Real.pi * δ)) =
      Real.pi * δ * Real.sinh (4 * Real.pi * δ) := by
    rw [h4pi]; field_simp [hs.ne']; ring
  refine ⟨hW_pos, hZ_pos, ?_, ?_⟩
  · rw [criticalVsCrestThreshold_def, hu_eq, lt_div_iff₀ hden_pos,
      ← h_lhs, ← h_rhs, ← hdisp, mul_lt_mul_iff_of_pos_left hs_sq]
    constructor
    · intro h; nlinarith
    · intro h
      have hdiff : 0 < (W - Z) * (W + Z + Y) := by linarith
      exact sub_pos.mp (pos_of_mul_pos_left hdiff (by linarith))
  · rw [criticalVsCrestThreshold_def, hu_eq, div_lt_iff₀ hden_pos,
      ← h_lhs, ← h_rhs, ← hdisp, mul_lt_mul_iff_of_pos_left hs_sq]
    constructor
    · intro h; nlinarith
    · intro h
      have hdiff : 0 < (Z - W) * (W + Z + Y) := by linarith
      exact sub_pos.mp (pos_of_mul_pos_left hdiff (by linarith))

/-- Algebraic equivalence (`\eqref{dec}`, `\eqref{dec2}`) comparing dynamic pressure at the
critical level `(-1/4, y₀)` against the wave crest `(1/4, 0)`. -/
theorem principalDynPressure_criticalTrough_lt_crest_iff {δ ω γ₁ : ℝ}
    (hδ : 0 < δ) (hω : 0 < ω) (hstat : stationaryVorticitySq δ < ω ^ 2) (hγ : 0 < γ₁) :
    principalDynPressure δ ω (nondimSpeedMinus δ ω) γ₁ (-1 / 4)
        (criticalLevel ω (nondimSpeedMinus δ ω)) <
      principalDynPressure δ ω (nondimSpeedMinus δ ω) γ₁ (1 / 4) 0 ↔
      ω ^ 2 < criticalVsCrestThreshold δ (criticalLevel ω (nondimSpeedMinus δ ω)) := by
  obtain ⟨_, _, hiff, _⟩ := criticalTrough_vs_crest_algebra hδ hω hstat
  rw [principalDynPressure_criticalTrough δ ω _ γ₁ hω.ne', principalDynPressure_crest]
  have h1 : δ * γ₁ * ((ω / (2 * Real.pi * δ)) *
      Real.sinh (2 * Real.pi * δ * nondimSpeedMinus δ ω / ω)) <
      δ * γ₁ * (-((nondimSpeedMinus δ ω - ω) * Real.cosh (2 * Real.pi * δ) +
        (ω / (2 * Real.pi * δ)) * Real.sinh (2 * Real.pi * δ))) ↔
      (ω / (2 * Real.pi * δ)) * Real.sinh (2 * Real.pi * δ * nondimSpeedMinus δ ω / ω) <
      -((nondimSpeedMinus δ ω - ω) * Real.cosh (2 * Real.pi * δ) +
        (ω / (2 * Real.pi * δ)) * Real.sinh (2 * Real.pi * δ)) :=
    mul_lt_mul_iff_of_pos_left (mul_pos hδ hγ)
  convert h1.trans hiff using 2 <;> ring

/-- Opposite strict inequality (`\eqref{dec}`, `\eqref{dec2}`) comparing dynamic pressure at the
wave crest `(1/4, 0)` against the critical level `(-1/4, y₀)`. -/
theorem principalDynPressure_crest_lt_criticalTrough_iff {δ ω γ₁ : ℝ}
    (hδ : 0 < δ) (hω : 0 < ω) (hstat : stationaryVorticitySq δ < ω ^ 2) (hγ : 0 < γ₁) :
    principalDynPressure δ ω (nondimSpeedMinus δ ω) γ₁ (1 / 4) 0 <
      principalDynPressure δ ω (nondimSpeedMinus δ ω) γ₁ (-1 / 4)
        (criticalLevel ω (nondimSpeedMinus δ ω)) ↔
      criticalVsCrestThreshold δ (criticalLevel ω (nondimSpeedMinus δ ω)) < ω ^ 2 := by
  obtain ⟨_, _, _, hiff⟩ := criticalTrough_vs_crest_algebra hδ hω hstat
  rw [principalDynPressure_criticalTrough δ ω _ γ₁ hω.ne', principalDynPressure_crest]
  have h1 : δ * γ₁ * (-((nondimSpeedMinus δ ω - ω) * Real.cosh (2 * Real.pi * δ) +
        (ω / (2 * Real.pi * δ)) * Real.sinh (2 * Real.pi * δ))) <
      δ * γ₁ * ((ω / (2 * Real.pi * δ)) *
      Real.sinh (2 * Real.pi * δ * nondimSpeedMinus δ ω / ω)) ↔
      -((nondimSpeedMinus δ ω - ω) * Real.cosh (2 * Real.pi * δ) +
        (ω / (2 * Real.pi * δ)) * Real.sinh (2 * Real.pi * δ)) <
      (ω / (2 * Real.pi * δ)) * Real.sinh (2 * Real.pi * δ * nondimSpeedMinus δ ω / ω) :=
    mul_lt_mul_iff_of_pos_left (mul_pos hδ hγ)
  convert h1.trans hiff using 2 <;> ring

/-- Regime 3.4b (`\eqref{cl1}`, `\eqref{dec2}`): when `ω ^ 2 < criticalVsCrestThreshold δ y₀`,
the global maximum of `principalDynPressure` on `periodicityBox` is uniquely attained at the
wave crest `(1/4, 0)`. -/
theorem principalDynPressure_reversal_unique_max_of_lt_threshold {δ ω γ₁ : ℝ} {q : ℝ × ℝ}
    (hδ : 0 < δ) (hω : 0 < ω) (hstat : stationaryVorticitySq δ < ω ^ 2) (hγ : 0 < γ₁)
    (hthresh : ω ^ 2 < criticalVsCrestThreshold δ (criticalLevel ω (nondimSpeedMinus δ ω)))
    (hq : q ∈ periodicityBox) (hne : q ≠ (1 / 4, 0)) :
    principalDynPressure δ ω (nondimSpeedMinus δ ω) γ₁ q.1 q.2 <
      principalDynPressure δ ω (nondimSpeedMinus δ ω) γ₁ (1 / 4) 0 := by
  have hlt := (principalDynPressure_criticalTrough_lt_crest_iff hδ hω hstat hγ).mpr hthresh
  by_cases hcrit : q = (-1 / 4, criticalLevel ω (nondimSpeedMinus δ ω))
  · subst hcrit; exact hlt
  · have hstrict := principalDynPressure_reversal_lt_max_candidates hδ hω hstat hγ hq hne hcrit
    exact lt_of_lt_of_le hstrict (max_le le_rfl (le_of_lt hlt))

/-- Regime 3.4b (`\eqref{cl1}`, `\eqref{dec2}`): when `ω ^ 2 < criticalVsCrestThreshold δ y₀`,
the global minimum of `principalDynPressure` on `periodicityBox` is uniquely attained at the
wave trough `(-1/4, 0)`. -/
theorem principalDynPressure_reversal_unique_min_of_lt_threshold {δ ω γ₁ : ℝ} {q : ℝ × ℝ}
    (hδ : 0 < δ) (hω : 0 < ω) (hstat : stationaryVorticitySq δ < ω ^ 2) (hγ : 0 < γ₁)
    (hthresh : ω ^ 2 < criticalVsCrestThreshold δ (criticalLevel ω (nondimSpeedMinus δ ω)))
    (hq : q ∈ periodicityBox) (hne : q ≠ (-1 / 4, 0)) :
    principalDynPressure δ ω (nondimSpeedMinus δ ω) γ₁ (-1 / 4) 0 <
      principalDynPressure δ ω (nondimSpeedMinus δ ω) γ₁ q.1 q.2 := by
  have hlt := (principalDynPressure_criticalTrough_lt_crest_iff hδ hω hstat hγ).mpr hthresh
  have h1 := principalDynPressure_neg_quarter_eq δ ω (nondimSpeedMinus δ ω) γ₁ 0
  have h2 := principalDynPressure_pos_quarter_eq δ ω (nondimSpeedMinus δ ω) γ₁
    (criticalLevel ω (nondimSpeedMinus δ ω))
  by_cases hcrit : q = (1 / 4, criticalLevel ω (nondimSpeedMinus δ ω))
  · subst hcrit; rw [h1, h2]; linarith
  · have hstrict := principalDynPressure_reversal_lt_min_candidates hδ hω hstat hγ hq hne hcrit
    have hmin_eq : min (principalDynPressure δ ω (nondimSpeedMinus δ ω) γ₁ (-1 / 4) 0)
        (principalDynPressure δ ω (nondimSpeedMinus δ ω) γ₁ (1 / 4)
          (criticalLevel ω (nondimSpeedMinus δ ω))) =
        principalDynPressure δ ω (nondimSpeedMinus δ ω) γ₁ (-1 / 4) 0 := by
      rw [min_eq_left_iff, h1, h2]; linarith
    rwa [hmin_eq] at hstrict

/-- Regime 3.4b (`\eqref{cl1}`, `\eqref{dec2}`): when `criticalVsCrestThreshold δ y₀ < ω ^ 2`,
the global maximum of `principalDynPressure` on `periodicityBox` is uniquely attained at
`(-1/4, y₀)`. -/
theorem principalDynPressure_reversal_unique_max_of_threshold_lt {δ ω γ₁ : ℝ} {q : ℝ × ℝ}
    (hδ : 0 < δ) (hω : 0 < ω) (hstat : stationaryVorticitySq δ < ω ^ 2) (hγ : 0 < γ₁)
    (hthresh : criticalVsCrestThreshold δ (criticalLevel ω (nondimSpeedMinus δ ω)) < ω ^ 2)
    (hq : q ∈ periodicityBox) (hne : q ≠ (-1 / 4, criticalLevel ω (nondimSpeedMinus δ ω))) :
    principalDynPressure δ ω (nondimSpeedMinus δ ω) γ₁ q.1 q.2 <
      principalDynPressure δ ω (nondimSpeedMinus δ ω) γ₁ (-1 / 4)
        (criticalLevel ω (nondimSpeedMinus δ ω)) :=
  unique_max_criticalTrough_of_crest_lt hδ hω hstat hγ
    ((principalDynPressure_crest_lt_criticalTrough_iff hδ hω hstat hγ).mpr hthresh) hq hne

/-- Regime 3.4b (`\eqref{cl1}`, `\eqref{dec2}`): when `criticalVsCrestThreshold δ y₀ < ω ^ 2`,
the global minimum of `principalDynPressure` on `periodicityBox` is uniquely attained at
`(1/4, y₀)`. -/
theorem principalDynPressure_reversal_unique_min_of_threshold_lt {δ ω γ₁ : ℝ} {q : ℝ × ℝ}
    (hδ : 0 < δ) (hω : 0 < ω) (hstat : stationaryVorticitySq δ < ω ^ 2) (hγ : 0 < γ₁)
    (hthresh : criticalVsCrestThreshold δ (criticalLevel ω (nondimSpeedMinus δ ω)) < ω ^ 2)
    (hq : q ∈ periodicityBox) (hne : q ≠ (1 / 4, criticalLevel ω (nondimSpeedMinus δ ω))) :
    principalDynPressure δ ω (nondimSpeedMinus δ ω) γ₁ (1 / 4)
        (criticalLevel ω (nondimSpeedMinus δ ω)) <
      principalDynPressure δ ω (nondimSpeedMinus δ ω) γ₁ q.1 q.2 :=
  unique_min_criticalCrest_of_crest_lt hδ hω hstat hγ
    ((principalDynPressure_crest_lt_criticalTrough_iff hδ hω hstat hγ).mpr hthresh) hq hne

/-! ### Monotonicity and endpoint values of `y₀(ω)` (`\label{lsp}`) -/

/-- For fixed `δ > 0`, the critical layer height `ω ↦ criticalLevel ω (nondimSpeedMinus δ ω)` is
strictly increasing on `(√(stationaryVorticitySq δ), ∞)` (`\eqref{lsp}`). -/
theorem criticalLevel_nondimSpeedMinus_strictMonoOn {δ : ℝ} (hδ : 0 < δ) :
    StrictMonoOn (fun ω ↦ criticalLevel ω (nondimSpeedMinus δ ω))
      (Set.Ioi (Real.sqrt (stationaryVorticitySq δ))) := by
  have hs := two_pi_mul_pos hδ
  have hsqrt_nonneg : 0 ≤ Real.sqrt (stationaryVorticitySq δ) := Real.sqrt_nonneg _
  intro ω₁ hω₁ ω₂ hω₂ hlt
  dsimp only
  have hω₁_pos : 0 < ω₁ := lt_of_le_of_lt hsqrt_nonneg hω₁
  have hω₂_pos : 0 < ω₂ := lt_trans hω₁_pos hlt
  rw [criticalLevel_nondimSpeedMinus_eq hδ hω₁_pos, criticalLevel_nondimSpeedMinus_eq hδ hω₂_pos]
  have hth : 0 < Real.tanh (2 * Real.pi * δ) := tanh_pos_of_pos hs
  have hfac : 0 < Real.tanh (2 * Real.pi * δ) / (4 * Real.pi * δ) := by positivity
  have hsq_lt : ω₁ ^ 2 < ω₂ ^ 2 := by nlinarith
  have hden_lt : ω₁ ^ 2 * Real.tanh (2 * Real.pi * δ) < ω₂ ^ 2 * Real.tanh (2 * Real.pi * δ) :=
    mul_lt_mul_of_pos_right hsq_lt hth
  have hdiv_lt : 8 * Real.pi * δ / (ω₂ ^ 2 * Real.tanh (2 * Real.pi * δ)) <
      8 * Real.pi * δ / (ω₁ ^ 2 * Real.tanh (2 * Real.pi * δ)) :=
    div_lt_div_of_pos_left (by positivity) (by positivity) hden_lt
  have hsqrt_lt :
      Real.sqrt (1 + 8 * Real.pi * δ / (ω₂ ^ 2 * Real.tanh (2 * Real.pi * δ))) <
        Real.sqrt (1 + 8 * Real.pi * δ / (ω₁ ^ 2 * Real.tanh (2 * Real.pi * δ))) :=
    Real.sqrt_lt_sqrt (by positivity) (by linarith)
  nlinarith

/-- At the lower vorticity threshold `ω = √(stationaryVorticitySq δ)`, the critical level lies on
the flat bed: `criticalLevel ω (nondimSpeedMinus δ ω) = -1` (`\eqref{lsp}`). -/
theorem criticalLevel_nondimSpeedMinus_at_stationaryVorticity {δ : ℝ} (hδ : 0 < δ) :
    let ω := Real.sqrt (stationaryVorticitySq δ)
    criticalLevel ω (nondimSpeedMinus δ ω) = -1 := by
  intro ω
  have hstat_pos : 0 < stationaryVorticitySq δ := by
    rw [stationaryVorticitySq_def]; exact tanh_div_sub_tanh_pos (two_pi_mul_pos hδ)
  have hω_pos : 0 < ω := Real.sqrt_pos.mpr hstat_pos
  have hsq : ω ^ 2 = stationaryVorticitySq δ := Real.sq_sqrt (le_of_lt hstat_pos)
  rw [criticalLevel_def, nondimSpeedMinus_eq_zero_of_sq_eq hδ hω_pos hsq]
  field_simp [hω_pos.ne']; ring

/-- At the upper vorticity threshold `ω = √(bedSurfaceVorticitySq δ)`, the critical level equals
`-(2π δ + sinh(2π δ)) / (2π δ + 2π δ cosh(2π δ))` (`\eqref{lsp}`). -/
theorem criticalLevel_nondimSpeedMinus_at_bedSurfaceVorticity {δ : ℝ} (hδ : 0 < δ) :
    let ω := Real.sqrt (bedSurfaceVorticitySq δ)
    criticalLevel ω (nondimSpeedMinus δ ω) =
      -((2 * Real.pi * δ + Real.sinh (2 * Real.pi * δ)) /
        (2 * Real.pi * δ + 2 * Real.pi * δ * Real.cosh (2 * Real.pi * δ))) := by
  intro ω
  have hs := two_pi_mul_pos hδ
  have hbed_pos : 0 < bedSurfaceVorticitySq δ := by
    have hstat_pos : 0 < stationaryVorticitySq δ := by
      rw [stationaryVorticitySq_def]; exact tanh_div_sub_tanh_pos hs
    exact lt_trans hstat_pos (stationaryVorticitySq_lt_bedSurfaceVorticitySq hδ)
  have hω_pos : 0 < ω := Real.sqrt_pos.mpr hbed_pos
  have hsq : ω ^ 2 = bedSurfaceVorticitySq δ := Real.sq_sqrt (le_of_lt hbed_pos)
  have heq : -((nondimSpeedMinus δ ω - ω) * Real.cosh (2 * Real.pi * δ) +
      (ω / (2 * Real.pi * δ)) * Real.sinh (2 * Real.pi * δ)) = nondimSpeedMinus δ ω := by
    apply le_antisymm
    · exact (bedSurfaceVorticitySq_le_iff_surfaceFactor_le_speed hδ hω_pos).mp (le_of_eq hsq.symm)
    · by_contra hlt; push Not at hlt
      exact lt_irrefl (ω ^ 2)
        (hsq.symm ▸ (bedSurfaceVorticitySq_lt_iff_surfaceFactor_lt_speed hδ hω_pos).mpr hlt)
  set s := 2 * Real.pi * δ
  set cHat := nondimSpeedMinus δ ω
  have hc_rel : (1 + Real.cosh s) * (cHat - ω) = -ω * (1 + Real.sinh s / s) := by
    linear_combination -heq
  rw [criticalLevel_def]
  change (cHat - ω) / ω = -((s + Real.sinh s) / (s + s * Real.cosh s))
  have hc1 : 1 + Real.cosh s ≠ 0 := by linarith [cosh_pos s]
  have hden : s + s * Real.cosh s ≠ 0 := by positivity
  rw [div_eq_iff hω_pos.ne']
  apply mul_left_cancel₀ hc1
  calc
    (1 + Real.cosh s) * (cHat - ω) = -ω * (1 + Real.sinh s / s) := hc_rel
    _ = (1 + Real.cosh s) * (-((s + Real.sinh s) / (s + s * Real.cosh s)) * ω) := by
      field_simp [hs.ne', hc1, hden]

private lemma continuous_nondimSpeedMinus {δ : ℝ} (hδ : 0 < δ) :
    Continuous (fun ω ↦ nondimSpeedMinus δ ω) := by
  have hs := two_pi_mul_pos hδ
  have ht_pos : 0 < Real.tanh (2 * Real.pi * δ) / (2 * Real.pi * δ) :=
    (tanh_div_self_mem_Ioo hs).1
  have hfun : (fun ω ↦ nondimSpeedMinus δ ω) = fun ω ↦
      ω + (-(ω * (Real.tanh (2 * Real.pi * δ) / (2 * Real.pi * δ))) / 2 -
        Real.sqrt ((ω * (Real.tanh (2 * Real.pi * δ) / (2 * Real.pi * δ))) ^ 2 / 4 +
          Real.tanh (2 * Real.pi * δ) / (2 * Real.pi * δ))) := by
    ext ω; rw [nondimSpeedMinus_def, dispersionBranchMinus_def]
  rw [hfun]; fun_prop

/-- Both sub-regimes of moderate vorticity `\eqref{cl1}` are non-empty for every `δ > 0`:
there exist `ω₁, ω₂ > 0` with `stationaryVorticitySq δ < ωᵢ ^ 2 < bedSurfaceVorticitySq δ` such
that `ω₁ ^ 2 < criticalVsCrestThreshold δ (y₀(ω₁))` (extrema at wave crest/trough) and
`criticalVsCrestThreshold δ (y₀(ω₂)) < ω₂ ^ 2` (extrema on the critical level) (`\eqref{lsp}`). -/
theorem exists_moderate_vorticity_subregimes {δ : ℝ} (hδ : 0 < δ) :
    (∃ ω₁ > 0, stationaryVorticitySq δ < ω₁ ^ 2 ∧ ω₁ ^ 2 < bedSurfaceVorticitySq δ ∧
      ω₁ ^ 2 < criticalVsCrestThreshold δ (criticalLevel ω₁ (nondimSpeedMinus δ ω₁))) ∧
    (∃ ω₂ > 0, stationaryVorticitySq δ < ω₂ ^ 2 ∧ ω₂ ^ 2 < bedSurfaceVorticitySq δ ∧
      criticalVsCrestThreshold δ (criticalLevel ω₂ (nondimSpeedMinus δ ω₂)) < ω₂ ^ 2) := by
  have hs := two_pi_mul_pos hδ
  set s := 2 * Real.pi * δ
  set ω_low := Real.sqrt (stationaryVorticitySq δ)
  set ω_high := Real.sqrt (bedSurfaceVorticitySq δ)
  have hstat_pos : 0 < stationaryVorticitySq δ := by
    rw [stationaryVorticitySq_def]; exact tanh_div_sub_tanh_pos hs
  have hstat_lt_bed : stationaryVorticitySq δ < bedSurfaceVorticitySq δ :=
    stationaryVorticitySq_lt_bedSurfaceVorticitySq hδ
  have hbed_pos : 0 < bedSurfaceVorticitySq δ := lt_trans hstat_pos hstat_lt_bed
  have hω_low_pos : 0 < ω_low := Real.sqrt_pos.mpr hstat_pos
  have hω_high_pos : 0 < ω_high := Real.sqrt_pos.mpr hbed_pos
  have hlow_lt_high : ω_low < ω_high := Real.sqrt_lt_sqrt (le_of_lt hstat_pos) hstat_lt_bed
  have hlow_sq : ω_low ^ 2 = stationaryVorticitySq δ := Real.sq_sqrt (le_of_lt hstat_pos)
  have hhigh_sq : ω_high ^ 2 = bedSurfaceVorticitySq δ := Real.sq_sqrt (le_of_lt hbed_pos)
  set y₀_fn : ℝ → ℝ := fun ω ↦ criticalLevel ω (nondimSpeedMinus δ ω)
  have hy₀_low : y₀_fn ω_low = -1 := criticalLevel_nondimSpeedMinus_at_stationaryVorticity hδ
  have hy₀_high : y₀_fn ω_high = -((s + Real.sinh s) / (s + s * Real.cosh s)) :=
    criticalLevel_nondimSpeedMinus_at_bedSurfaceVorticity hδ
  have hy₀_high_gt : -1 < y₀_fn ω_high := by
    rw [hy₀_high]
    have hsub := mul_cosh_sub_sinh_pos_of_pos hs
    have hden : 0 < s + s * Real.cosh s := by positivity
    rw [neg_lt_neg_iff, div_lt_one hden]; linarith
  have hy₀_cont : ContinuousOn y₀_fn (Set.Icc ω_low ω_high) := by
    intro ω hω
    have hω_pos : 0 < ω := lt_of_lt_of_le hω_low_pos hω.1
    have hfun : y₀_fn = fun t ↦ (nondimSpeedMinus δ t - t) / t := by
      ext t; exact criticalLevel_def t (nondimSpeedMinus δ t)
    rw [hfun]
    exact (((continuous_nondimSpeedMinus hδ).continuousAt.sub continuousAt_id).div
      continuousAt_id hω_pos.ne').continuousWithinAt
  refine ⟨?_, ?_⟩
  · set B := bedSurfaceVorticitySq δ
    set num := Real.pi * δ * Real.sinh (4 * Real.pi * δ)
    have hnum_pos : 0 < num := by
      have : 0 < 4 * Real.pi * δ := by positivity
      have := sinh_pos_of_pos this
      positivity
    have hc : 0 < Real.cosh s := cosh_pos s
    have hsh : 0 < Real.sinh s := sinh_pos_of_pos hs
    set η := min ((y₀_fn ω_high + 1) / 2)
      (num / (2 * s * Real.cosh s * (Real.sinh s + Real.sinh s) * B))
    have hη_pos : 0 < η := lt_min (by linarith) (by positivity)
    have hη_le1 : η ≤ (y₀_fn ω_high + 1) / 2 := min_le_left _ _
    have hη_lt1 : η < 1 := by
      have hy₀_high_lt0 : y₀_fn ω_high < 0 := by
        rw [hy₀_high]
        have : 0 < (s + Real.sinh s) / (s + s * Real.cosh s) := by positivity
        linarith
      linarith
    have hmem : -1 + η ∈ Set.Icc (y₀_fn ω_low) (y₀_fn ω_high) := by
      rw [hy₀_low]; exact ⟨by linarith, by linarith⟩
    obtain ⟨ω₁, hω₁_mem, hω₁_eq⟩ := intermediate_value_Icc (le_of_lt hlow_lt_high) hy₀_cont hmem
    have hω₁_gt : ω_low < ω₁ := lt_of_le_of_ne hω₁_mem.1 (fun h ↦ by
      rw [← h, hy₀_low] at hω₁_eq; linarith)
    have hω₁_lt : ω₁ < ω_high := lt_of_le_of_ne hω₁_mem.2 (fun h ↦ by
      rw [h] at hω₁_eq; linarith)
    have hω₁_pos : 0 < ω₁ := lt_trans hω_low_pos hω₁_gt
    refine ⟨ω₁, hω₁_pos, by rw [← hlow_sq]; nlinarith, by rw [← hhigh_sq]; nlinarith, ?_⟩
    change ω₁ ^ 2 < criticalVsCrestThreshold δ (y₀_fn ω₁)
    rw [hω₁_eq, criticalVsCrestThreshold_def]
    have harg_eq : 2 * Real.pi * δ * (-1 + η + 1) = s * η := by dsimp [s]; ring
    rw [harg_eq]
    have hsη_pos : 0 < s * η := mul_pos hs hη_pos
    have hsη_lt_s : s * η < s := by nlinarith
    have hsinh_ub : Real.sinh (s * η) ≤ s * η * Real.cosh s := by
      have h1 : Real.sinh (s * η) ≤ s * η * Real.cosh (s * η) :=
        le_of_lt (sub_pos.mp (mul_cosh_sub_sinh_pos_of_pos hsη_pos))
      have hcosh_mono : StrictMonoOn Real.cosh (Set.Ici 0) := by
        refine strictMonoOn_of_deriv_pos (convex_Ici 0) Real.continuous_cosh.continuousOn ?_
        intro x hx; rw [interior_Ici] at hx
        rw [(Real.hasDerivAt_cosh x).deriv]; exact sinh_pos_of_pos hx
      have h2 := hcosh_mono.monotoneOn (le_of_lt hsη_pos) (le_of_lt hs) (le_of_lt hsη_lt_s)
      nlinarith
    have hden_pos : 0 < Real.sinh (s * η) * (Real.sinh s + Real.sinh (s * η)) :=
      mul_pos (sinh_pos_of_pos hsη_pos) (add_pos hsh (sinh_pos_of_pos hsη_pos))
    change ω₁ ^ 2 < num / (Real.sinh (s * η) * (Real.sinh s + Real.sinh (s * η)))
    rw [lt_div_iff₀ hden_pos]
    have hω₁_sq_lt_B : ω₁ ^ 2 < B := by rw [← hhigh_sq]; nlinarith
    have hη_bound : η ≤ num / (2 * s * Real.cosh s * (Real.sinh s + Real.sinh s) * B) :=
      min_le_right _ _
    have hden2_pos : 0 < 2 * s * Real.cosh s * (Real.sinh s + Real.sinh s) * B := by positivity
    rw [le_div_iff₀ hden2_pos] at hη_bound
    have hsinh_lt_s : Real.sinh (s * η) < Real.sinh s := Real.sinh_lt_sinh.mpr hsη_lt_s
    have hprod_le : Real.sinh (s * η) * (Real.sinh s + Real.sinh (s * η)) ≤
        s * η * Real.cosh s * (Real.sinh s + Real.sinh s) := by
      nlinarith [sinh_pos_of_pos hsη_pos]
    nlinarith
  · have hstrict_high : criticalVsCrestThreshold δ (y₀_fn ω_high) < ω_high ^ 2 := by
      have hlt_press :=
        principalDynPressure_crest_lt_criticalTrough_of_bedSurface_le hδ hω_high_pos zero_lt_one
          (le_of_eq hhigh_sq.symm)
      have hstat_high : stationaryVorticitySq δ < ω_high ^ 2 := by
        rw [hhigh_sq]; exact hstat_lt_bed
      exact (principalDynPressure_crest_lt_criticalTrough_iff hδ hω_high_pos hstat_high
        zero_lt_one).mp hlt_press
    set gap : ℝ → ℝ := fun ω ↦ ω ^ 2 - criticalVsCrestThreshold δ (y₀_fn ω)
    have hgap_high : 0 < gap ω_high := sub_pos.mpr hstrict_high
    have hgap_cont : ContinuousWithinAt gap (Set.Icc ω_low ω_high) ω_high := by
      refine ContinuousWithinAt.sub ((continuous_pow 2).continuousAt.continuousWithinAt) ?_
      have h1 : 0 < 2 * Real.pi * δ * (y₀_fn ω_high + 1) := by
        have : 0 < y₀_fn ω_high + 1 := by linarith
        positivity
      have hden_ne : Real.sinh (2 * Real.pi * δ * (y₀_fn ω_high + 1)) *
          (Real.sinh (2 * Real.pi * δ) + Real.sinh (2 * Real.pi * δ * (y₀_fn ω_high + 1))) ≠ 0 := by
        have := sinh_pos_of_pos h1
        have := sinh_pos_of_pos hs
        positivity
      have harg_cont : ContinuousWithinAt (fun ω ↦ 2 * Real.pi * δ * (y₀_fn ω + 1))
          (Set.Icc ω_low ω_high) ω_high :=
        continuousWithinAt_const.mul ((hy₀_cont ω_high ⟨le_of_lt hlow_lt_high, le_rfl⟩).add
          continuousWithinAt_const)
      have hsinh_cont : ContinuousWithinAt
          (fun ω ↦ Real.sinh (2 * Real.pi * δ * (y₀_fn ω + 1)))
          (Set.Icc ω_low ω_high) ω_high :=
        Real.continuous_sinh.continuousAt.comp_continuousWithinAt harg_cont
      exact continuousWithinAt_const.div
        (hsinh_cont.mul (continuousWithinAt_const.add hsinh_cont)) hden_ne
    obtain ⟨r, hr_pos, hr_prop⟩ :=
      Metric.continuousWithinAt_iff.mp hgap_cont (gap ω_high / 2) (half_pos hgap_high)
    set d := min ((ω_high - ω_low) / 2) (r / 2)
    have hd_pos : 0 < d := lt_min (by linarith) (by linarith)
    set ω₂ := ω_high - d
    have hω₂_gt : ω_low < ω₂ := by linarith [min_le_left ((ω_high - ω_low) / 2) (r / 2)]
    have hω₂_lt : ω₂ < ω_high := by linarith
    have hω₂_mem : ω₂ ∈ Set.Icc ω_low ω_high := ⟨le_of_lt hω₂_gt, le_of_lt hω₂_lt⟩
    have hω₂_dist : dist ω₂ ω_high < r := by
      rw [Real.dist_eq, abs_of_neg (by linarith)]
      linarith [min_le_right ((ω_high - ω_low) / 2) (r / 2)]
    have hdist_gap : dist (gap ω₂) (gap ω_high) < gap ω_high / 2 := hr_prop hω₂_mem hω₂_dist
    rw [Real.dist_eq, abs_sub_lt_iff] at hdist_gap
    have hgap₂ : 0 < gap ω₂ := by linarith [hdist_gap.2]
    have hω₂_pos : 0 < ω₂ := lt_trans hω_low_pos hω₂_gt
    refine ⟨ω₂, hω₂_pos, by rw [← hlow_sq]; nlinarith, by rw [← hhigh_sq]; nlinarith,
      sub_pos.mp hgap₂⟩

end Papers.arxiv_2602_21077
