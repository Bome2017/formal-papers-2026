module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Michael C. Dallaston, "Self-similar smoothing of a discontinuity by degenerate cross-diffusion",
arXiv:2606.15228 (2026), https://arxiv.org/abs/2606.15228. Original paper copyright (c) 2026
Michael C. Dallaston, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2606_15228.Defs
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Similarity Solution Structure and Non-Existence of Moving Interfaces

Formalization of the far-field linearization, near-zero singular expansion, one-sided gluing,
qualitative ODE structure, apparent interface existence, and non-existence of positive-speed
moving interfaces for the idealized degenerate cross-diffusion similarity system.

## Main declarations

- **Far-field linearization**:
  - `CrossDiffusion.farFieldLinearG`, `CrossDiffusion.farFieldLinearG_def`,
    `CrossDiffusion.farFieldLinearG_apply`, `CrossDiffusion.hasDerivAt_farFieldLinearG`,
    `CrossDiffusion.farFieldLinearG_ode`, `CrossDiffusion.eq_farFieldLinearG_of_ode`,
    `CrossDiffusion.tendsto_farFieldLinearG_atTop`,
    `CrossDiffusion.tendsto_farFieldLinearG_atBot`.
  - `CrossDiffusion.farFieldLinearF`, `CrossDiffusion.farFieldLinearF_def`,
    `CrossDiffusion.farFieldLinearF_apply`, `CrossDiffusion.tendsto_farFieldLinearF_atTop_iff`,
    `CrossDiffusion.tendsto_farFieldLinearF_atBot_iff`,
    `CrossDiffusion.tendsto_farFieldLinearF_cocompact_iff`.
- **Near-zero singular expansion**:
  - `CrossDiffusion.nearZeroF`, `CrossDiffusion.nearZeroF_def`, `CrossDiffusion.nearZeroF_apply`,
    `CrossDiffusion.nearZeroG`, `CrossDiffusion.nearZeroG_def`, `CrossDiffusion.nearZeroG_apply`,
    `CrossDiffusion.continuousAt_nearZeroF_zero`,
    `CrossDiffusion.not_differentiableAt_nearZeroF_zero`,
    `CrossDiffusion.nearZeroF_sub_mul_deriv`, `CrossDiffusion.tendsto_nearZeroFlux`.
- **Left-side gluing and non-comparison observations**:
  - `CrossDiffusion.isSimilarityOdeSol_piecewise_glue`,
    `CrossDiffusion.isSimilarityOdeSol_piecewise_glue_of_eqOn`,
    `CrossDiffusion.similarity_piecewise_glue_witness`,
    `CrossDiffusion.similarity_non_comparison_pde`,
    `CrossDiffusion.similarity_left_invariance_pde`.
- **Qualitative ODE structure and no moving interface**:
  - `CrossDiffusion.similarity_flux_eq_mul_exp`, `CrossDiffusion.similarity_strictAnti_g`,
    `CrossDiffusion.similarity_range_g`, `CrossDiffusion.similarity_g_lt_f_neg`,
    `CrossDiffusion.similarity_f_lt_g_pos`, `CrossDiffusion.similarity_strictAnti_f`,
    `CrossDiffusion.similarity_g_strictly_concave_neg`,
    `CrossDiffusion.similarity_tendsto_deriv_f_nhdsGT_zero`,
    `CrossDiffusion.similarity_tendsto_deriv_f_atTop`,
    `CrossDiffusion.similarity_tendsto_deriv_g_atTop`,
    `CrossDiffusion.similarity_exists_apparentInterface`,
    `CrossDiffusion.no_positive_moving_interface`,
    `CrossDiffusion.no_positive_moving_interface_pde`.

## Source correspondence

Corresponds to `article.tex` (Abstract, Section 1, and
Sections 2.1–2.3):
- Far-field linearization (`\label{eq:farFieldBehaviour}`, Eq. (10), lines 133–139):
  `farFieldLinearG`, `farFieldLinearG_ode`, `eq_farFieldLinearG_of_ode`, `farFieldLinearF`,
  `tendsto_farFieldLinearF_cocompact_iff`.
- Near-zero singular expansion (`\label{eq:expansionNearZero}`, Eq. (11), lines 140–150):
  `nearZeroF`, `nearZeroG`, `continuousAt_nearZeroF_zero`, `not_differentiableAt_nearZeroF_zero`,
  `nearZeroF_sub_mul_deriv`, `tendsto_nearZeroFlux`.
- Qualitative structure, apparent interface `η*`, gluing, and non-comparison (lines 190–230):
  `isSimilarityOdeSol_piecewise_glue`, `similarity_non_comparison_pde`,
  `similarity_left_invariance_pde`, `similarity_strictAnti_g`, `similarity_g_lt_f_neg`,
  `similarity_f_lt_g_pos`, `similarity_g_strictly_concave_neg`,
  `similarity_exists_apparentInterface`.
- Non-existence of positive-speed moving interfaces (Abstract, Section 1):
  `no_positive_moving_interface`, `no_positive_moving_interface_pde`.

-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2606_15228

noncomputable section

/-! ### 1. Far-Field Linearization -/

section FarFieldLinearization

/-- Far-field linearized velocity profile
`gTilde(η) = A + B * erf(η / √(2 * C₀))` solving `C₀ * gTilde'' + η * gTilde' = 0`. -/
def farFieldLinearG (C₀ A B : ℝ) (η : ℝ) : ℝ :=
  A + B * TauCeti.Real.erf (η / √(2 * C₀))

/-- Definitional equality for `CrossDiffusion.farFieldLinearG`. -/
theorem farFieldLinearG_def (C₀ A B : ℝ) :
    farFieldLinearG C₀ A B = fun η ↦ A + B * TauCeti.Real.erf (η / √(2 * C₀)) :=
  rfl

@[simp, grind =]
theorem farFieldLinearG_apply (C₀ A B η : ℝ) :
    farFieldLinearG C₀ A B η = A + B * TauCeti.Real.erf (η / √(2 * C₀)) :=
  rfl

private lemma sqrt_factor_eq {C₀ : ℝ} (hC₀ : 0 < C₀) :
    2 / √Real.pi * (√(2 * C₀))⁻¹ = √(2 / (Real.pi * C₀)) := by
  refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
  rw [mul_pow, div_pow, inv_pow, Real.sq_sqrt Real.pi_pos.le,
    Real.sq_sqrt (by positivity : 0 ≤ 2 * C₀),
    Real.sq_sqrt (by positivity : 0 ≤ 2 / (Real.pi * C₀))]
  field_simp [Real.pi_pos.ne', hC₀.ne']

/-- Derivative of `farFieldLinearG C₀ A B` when `0 < C₀`. -/
theorem hasDerivAt_farFieldLinearG {C₀ : ℝ} (hC₀ : 0 < C₀) (A B η : ℝ) :
    HasDerivAt (farFieldLinearG C₀ A B)
      (B * √(2 / (Real.pi * C₀)) * Real.exp (-(η ^ 2 / (2 * C₀)))) η := by
  have hlin : HasDerivAt (fun x : ℝ ↦ x / √(2 * C₀)) (√(2 * C₀))⁻¹ η := by
    simpa only [one_div] using (hasDerivAt_id' η).div_const √(2 * C₀)
  have htot := (hasDerivAt_const η A).add
    (((TauCeti.Real.hasDerivAt_erf (η / √(2 * C₀))).comp η hlin).const_mul B)
  refine htot.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv ?_
  have hsq : (η / √(2 * C₀)) ^ 2 = η ^ 2 / (2 * C₀) := by
    rw [div_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * C₀)]
  rw [zero_add, hsq]
  calc B * (2 / √Real.pi * Real.exp (-(η ^ 2 / (2 * C₀))) * (√(2 * C₀))⁻¹)
    _ = B * (2 / √Real.pi * (√(2 * C₀))⁻¹) * Real.exp (-(η ^ 2 / (2 * C₀))) := by ring
    _ = B * √(2 / (Real.pi * C₀)) * Real.exp (-(η ^ 2 / (2 * C₀))) := by rw [sqrt_factor_eq hC₀]

/-- For `0 < C₀`, `farFieldLinearG C₀ A B` satisfies `C₀ * g'' + η * g' = 0` everywhere. -/
theorem farFieldLinearG_ode {C₀ : ℝ} (hC₀ : 0 < C₀) (A B η : ℝ) :
    C₀ * deriv (deriv (farFieldLinearG C₀ A B)) η +
      η * deriv (farFieldLinearG C₀ A B) η = 0 := by
  have hd1 : deriv (farFieldLinearG C₀ A B) =
      fun x ↦ B * √(2 / (Real.pi * C₀)) * Real.exp (-(x ^ 2 / (2 * C₀))) :=
    funext fun x ↦ (hasDerivAt_farFieldLinearG hC₀ A B x).deriv
  have hdexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-(x ^ 2 / (2 * C₀))))
      (-(η / C₀) * Real.exp (-(η ^ 2 / (2 * C₀)))) η := by
    refine (((hasDerivAt_pow 2 η).div_const (2 * C₀)).fun_neg).exp.congr_deriv ?_
    field_simp [hC₀.ne']
    ring
  have hd2 : HasDerivAt (deriv (farFieldLinearG C₀ A B))
      (B * √(2 / (Real.pi * C₀)) * (-(η / C₀) * Real.exp (-(η ^ 2 / (2 * C₀))))) η := by
    rw [hd1]
    exact hdexp.const_mul (B * √(2 / (Real.pi * C₀)))
  rw [hd2.deriv, hd1]
  field_simp [hC₀.ne']
  ring

/-- Any twice-differentiable solution `gTilde` of `C₀ * gTilde'' + η * gTilde' = 0` on `ℝ`
(`0 < C₀`) equals `farFieldLinearG C₀ (gTilde 0) (deriv gTilde 0 * √(Real.pi * C₀ / 2))`. -/
theorem eq_farFieldLinearG_of_ode {C₀ : ℝ} (hC₀ : 0 < C₀) {gTilde : ℝ → ℝ}
    (hg : Differentiable ℝ gTilde) (hg' : Differentiable ℝ (deriv gTilde))
    (hode : ∀ η : ℝ, C₀ * deriv (deriv gTilde) η + η * deriv gTilde η = 0) :
    gTilde = farFieldLinearG C₀ (gTilde 0) (deriv gTilde 0 * √(Real.pi * C₀ / 2)) := by
  let φ : ℝ → ℝ := fun η ↦ Real.exp (η ^ 2 / (2 * C₀)) * deriv gTilde η
  have hφ_deriv : ∀ η : ℝ, HasDerivAt φ 0 η := fun η ↦ by
    have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (x ^ 2 / (2 * C₀)))
        (Real.exp (η ^ 2 / (2 * C₀)) * (η / C₀)) η := by
      refine ((hasDerivAt_pow 2 η).div_const (2 * C₀)).exp.congr_deriv ?_
      field_simp [hC₀.ne']
      ring
    refine (hexp.mul (hg' η).hasDerivAt).congr_deriv ?_
    have hmul := hode η
    field_simp [hC₀.ne']
    linear_combination Real.exp (η ^ 2 / (2 * C₀)) * hmul
  have hd_gTilde : ∀ η : ℝ, deriv gTilde η = deriv gTilde 0 * Real.exp (-(η ^ 2 / (2 * C₀))) :=
    fun η ↦ by
      have hconst := is_const_of_deriv_eq_zero (fun x ↦ (hφ_deriv x).differentiableAt)
        (fun x ↦ (hφ_deriv x).deriv) η 0
      have hφ0 : φ 0 = deriv gTilde 0 := by simp [φ]
      have hmul := congrArg (· * Real.exp (-(η ^ 2 / (2 * C₀)))) (hconst.trans hφ0)
      dsimp only [φ] at hmul
      rw [mul_comm (Real.exp (η ^ 2 / (2 * C₀))), mul_assoc, ← Real.exp_add, add_neg_cancel,
        Real.exp_zero, mul_one] at hmul
      exact hmul
  let B : ℝ := deriv gTilde 0 * √(Real.pi * C₀ / 2)
  let g₀ : ℝ → ℝ := farFieldLinearG C₀ (gTilde 0) B
  have hB_coeff : B * √(2 / (Real.pi * C₀)) = deriv gTilde 0 := by
    have hsq : √(Real.pi * C₀ / 2) * √(2 / (Real.pi * C₀)) = 1 := by
      rw [← Real.sqrt_mul (by positivity : 0 ≤ Real.pi * C₀ / 2)]
      rw [show Real.pi * C₀ / 2 * (2 / (Real.pi * C₀)) = 1 by field_simp [Real.pi_pos.ne', hC₀.ne'],
        Real.sqrt_one]
    dsimp [B]
    rw [mul_assoc, hsq, mul_one]
  have hd_diff : ∀ η : ℝ, deriv (fun x ↦ gTilde x - g₀ x) η = 0 := fun η ↦ by
    have hg₀ : HasDerivAt g₀ (deriv gTilde 0 * Real.exp (-(η ^ 2 / (2 * C₀)))) η := by
      simpa only [hB_coeff] using hasDerivAt_farFieldLinearG hC₀ (gTilde 0) B η
    rw [((hg η).hasDerivAt.fun_sub hg₀).deriv, hd_gTilde η, sub_self]
  ext η
  have hconst := is_const_of_deriv_eq_zero
    (fun x ↦ (hg x).sub (hasDerivAt_farFieldLinearG hC₀ (gTilde 0) B x).differentiableAt)
    hd_diff η 0
  change gTilde η - g₀ η = gTilde 0 - g₀ 0 at hconst
  have hg₀0 : g₀ 0 = gTilde 0 := by simp [g₀, farFieldLinearG_apply]
  linarith

/-- Right-hand far-field limit of `farFieldLinearG C₀ A B` as `η → +∞`. -/
theorem tendsto_farFieldLinearG_atTop {C₀ : ℝ} (hC₀ : 0 < C₀) (A B : ℝ) :
    Tendsto (farFieldLinearG C₀ A B) atTop (𝓝 (A + B)) := by
  have herf : Tendsto (fun η : ℝ ↦ TauCeti.Real.erf (η / √(2 * C₀))) atTop (𝓝 1) :=
    TauCeti.Real.tendsto_erf_atTop.comp
      (tendsto_id.atTop_div_const (Real.sqrt_pos.mpr (by positivity)))
  have hlim : Tendsto (fun η ↦ A + B * TauCeti.Real.erf (η / √(2 * C₀))) atTop (𝓝 (A + B * 1)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul herf)
  rw [mul_one] at hlim
  exact hlim.congr fun η ↦ (farFieldLinearG_apply C₀ A B η).symm

/-- Left-hand far-field limit of `farFieldLinearG C₀ A B` as `η → -∞`. -/
theorem tendsto_farFieldLinearG_atBot {C₀ : ℝ} (hC₀ : 0 < C₀) (A B : ℝ) :
    Tendsto (farFieldLinearG C₀ A B) atBot (𝓝 (A - B)) := by
  have herf : Tendsto (fun η : ℝ ↦ TauCeti.Real.erf (η / √(2 * C₀))) atBot (𝓝 (-1)) :=
    TauCeti.Real.tendsto_erf_atBot.comp
      (tendsto_id.atBot_div_const (Real.sqrt_pos.mpr (by positivity)))
  have hlim : Tendsto (fun η ↦ A + B * TauCeti.Real.erf (η / √(2 * C₀))) atBot
      (𝓝 (A + B * (-1))) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul herf)
  rw [show A + B * (-1) = A - B by ring] at hlim
  exact hlim.congr fun η ↦ (farFieldLinearG_apply C₀ A B η).symm

/-- Far-field linearized form `f(η) = C₀ + C₁ * η + fTail η` combining a constant limit, an
algebraically growing mode `C₁ * η`, and a decaying tail `fTail`. -/
def farFieldLinearF (C₀ C₁ : ℝ) (fTail : ℝ → ℝ) (η : ℝ) : ℝ :=
  C₀ + C₁ * η + fTail η

/-- Definitional equality for `CrossDiffusion.farFieldLinearF`. -/
theorem farFieldLinearF_def (C₀ C₁ : ℝ) (fTail : ℝ → ℝ) :
    farFieldLinearF C₀ C₁ fTail = fun η ↦ C₀ + C₁ * η + fTail η :=
  rfl

@[simp, grind =]
theorem farFieldLinearF_apply (C₀ C₁ : ℝ) (fTail : ℝ → ℝ) (η : ℝ) :
    farFieldLinearF C₀ C₁ fTail η = C₀ + C₁ * η + fTail η :=
  rfl

/-- If `fTail → 0` as `η → +∞`, then `farFieldLinearF C₀ C₁ fTail` approaches `C₀` as `η → +∞`
if and only if the growing mode vanishes (`C₁ = 0`). -/
theorem tendsto_farFieldLinearF_atTop_iff {C₀ C₁ : ℝ} {fTail : ℝ → ℝ}
    (hf : Tendsto fTail atTop (𝓝 0)) :
    Tendsto (farFieldLinearF C₀ C₁ fTail) atTop (𝓝 C₀) ↔ C₁ = 0 := by
  rw [farFieldLinearF_def]
  constructor
  · intro hlim
    by_contra hC₁
    have hsub : Tendsto (fun η : ℝ ↦ C₁ * η) atTop (𝓝 0) := by
      have h := (hlim.sub_const C₀).sub hf
      rw [sub_self, sub_zero] at h
      exact h.congr fun η ↦ by ring
    have hid : Tendsto (fun η : ℝ ↦ η) atTop (𝓝 0) := by
      simpa only [zero_div, mul_div_cancel_left₀ _ hC₁] using hsub.div_const C₁
    exact not_tendsto_nhds_of_tendsto_atTop tendsto_id 0 hid
  · rintro rfl
    simpa only [zero_mul, add_zero] using (tendsto_const_nhds (x := C₀)).add hf

/-- If `fTail → 0` as `η → -∞`, then `farFieldLinearF C₀ C₁ fTail` approaches `C₀` as `η → -∞`
if and only if the growing mode vanishes (`C₁ = 0`). -/
theorem tendsto_farFieldLinearF_atBot_iff {C₀ C₁ : ℝ} {fTail : ℝ → ℝ}
    (hf : Tendsto fTail atBot (𝓝 0)) :
    Tendsto (farFieldLinearF C₀ C₁ fTail) atBot (𝓝 C₀) ↔ C₁ = 0 := by
  rw [farFieldLinearF_def]
  constructor
  · intro hlim
    by_contra hC₁
    have hsub : Tendsto (fun η : ℝ ↦ C₁ * η) atBot (𝓝 0) := by
      have h := (hlim.sub_const C₀).sub hf
      rw [sub_self, sub_zero] at h
      exact h.congr fun η ↦ by ring
    have hid : Tendsto (fun η : ℝ ↦ η) atBot (𝓝 0) := by
      simpa only [zero_div, mul_div_cancel_left₀ _ hC₁] using hsub.div_const C₁
    exact not_tendsto_nhds_of_tendsto_atBot tendsto_id 0 hid
  · rintro rfl
    simpa only [zero_mul, add_zero] using (tendsto_const_nhds (x := C₀)).add hf

/-- If `fTail → 0` as `|η| → ∞`, then `farFieldLinearF C₀ C₁ fTail` approaches `C₀` as
`|η| → ∞` if and only if the growing mode vanishes (`C₁ = 0`). -/
theorem tendsto_farFieldLinearF_cocompact_iff {C₀ C₁ : ℝ} {fTail : ℝ → ℝ}
    (hf : Tendsto fTail (cocompact ℝ) (𝓝 0)) :
    Tendsto (farFieldLinearF C₀ C₁ fTail) (cocompact ℝ) (𝓝 C₀) ↔ C₁ = 0 := by
  have htop_le : (atTop : Filter ℝ) ≤ cocompact ℝ := by
    rw [cocompact_eq_atBot_atTop]
    exact le_sup_right
  constructor
  · intro hlim
    exact (tendsto_farFieldLinearF_atTop_iff (hf.mono_left htop_le)).mp (hlim.mono_left htop_le)
  · rintro rfl
    rw [farFieldLinearF_def]
    simpa only [zero_mul, add_zero] using (tendsto_const_nhds (x := C₀)).add hf

end FarFieldLinearization

/-! ### 2. Near-Zero Singular Expansion -/

section NearZeroExpansion

/-- Leading singular near-zero expansion `a₀ + a₁ η log |η| + a₂^± η` for `f`. -/
def nearZeroF (a₀ a₁ a₂Minus a₂Plus : ℝ) (η : ℝ) : ℝ :=
  a₀ + a₁ * η * Real.log |η| + (if η < 0 then a₂Minus else a₂Plus) * η

/-- Definitional equality for `CrossDiffusion.nearZeroF`. -/
theorem nearZeroF_def (a₀ a₁ a₂Minus a₂Plus : ℝ) :
    nearZeroF a₀ a₁ a₂Minus a₂Plus =
      fun η ↦ a₀ + a₁ * η * Real.log |η| + (if η < 0 then a₂Minus else a₂Plus) * η :=
  rfl

@[simp, grind =]
theorem nearZeroF_apply (a₀ a₁ a₂Minus a₂Plus η : ℝ) :
    nearZeroF a₀ a₁ a₂Minus a₂Plus η =
      a₀ + a₁ * η * Real.log |η| + (if η < 0 then a₂Minus else a₂Plus) * η :=
  rfl

/-- Leading near-zero expansion `a₀ - a₁ η` for `g`. -/
def nearZeroG (a₀ a₁ : ℝ) (η : ℝ) : ℝ :=
  a₀ - a₁ * η

/-- Definitional equality for `CrossDiffusion.nearZeroG`. -/
theorem nearZeroG_def (a₀ a₁ : ℝ) :
    nearZeroG a₀ a₁ = fun η ↦ a₀ - a₁ * η :=
  rfl

@[simp, grind =]
theorem nearZeroG_apply (a₀ a₁ η : ℝ) :
    nearZeroG a₀ a₁ η = a₀ - a₁ * η :=
  rfl

/-- The near-zero singular profile `nearZeroF` is continuous at `η = 0`, even when
`a₂Minus ≠ a₂Plus` and `a₁ ≠ 0`. -/
theorem continuousAt_nearZeroF_zero (a₀ a₁ a₂Minus a₂Plus : ℝ) :
    ContinuousAt (nearZeroF a₀ a₁ a₂Minus a₂Plus) 0 := by
  have hlog : Tendsto (fun η : ℝ ↦ η * Real.log |η|) (𝓝 0) (𝓝 0) := by
    have hnorm : Tendsto (fun η : ℝ ↦ ‖|η| * Real.log |η|‖) (𝓝 0) (𝓝 0) := by
      have hc := (Real.continuous_mul_log.comp continuous_abs).continuousAt (x := 0)
      simpa only [Function.comp_def, abs_zero, Real.log_zero, mul_zero, norm_zero] using
        hc.tendsto.norm
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (hnorm.congr fun η ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_abs]
  have hlin : Tendsto (fun η : ℝ ↦ (if η < 0 then a₂Minus else a₂Plus) * η) (𝓝 0) (𝓝 0) := by
    have hbd : ∀ η : ℝ, ‖(if η < 0 then a₂Minus else a₂Plus) * η‖ ≤
        max |a₂Minus| |a₂Plus| * ‖η‖ := fun η ↦ by
      rw [norm_mul, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg η)
      split_ifs <;> simp
    refine squeeze_zero_norm hbd ?_
    simpa only [norm_zero, mul_zero] using (tendsto_const_nhds (x := max |a₂Minus| |a₂Plus|)).mul
      (continuous_norm.continuousAt (x := (0 : ℝ))).tendsto
  have hsum := ((tendsto_const_nhds (x := a₀)).add ((tendsto_const_nhds (x := a₁)).mul hlog)).add
    hlin
  have hval : nearZeroF a₀ a₁ a₂Minus a₂Plus 0 = a₀ := by simp [nearZeroF_apply]
  simpa only [ContinuousAt, hval, mul_zero, add_zero] using
    hsum.congr fun η ↦ by simp [nearZeroF_apply, mul_assoc]

/-- Whenever `a₁ ≠ 0`, `nearZeroF` fails to be differentiable at `η = 0`. -/
theorem not_differentiableAt_nearZeroF_zero (a₀ : ℝ) {a₁ : ℝ} (ha₁ : a₁ ≠ 0)
    (a₂Minus a₂Plus : ℝ) :
    ¬ DifferentiableAt ℝ (nearZeroF a₀ a₁ a₂Minus a₂Plus) 0 := by
  intro hdiff
  have hslope := hdiff.hasDerivAt.tendsto_slope.mono_left (nhdsGT_le_nhdsNE 0)
  have hev : (fun η : ℝ ↦ (slope (nearZeroF a₀ a₁ a₂Minus a₂Plus) 0 η - a₂Plus) / a₁) =ᶠ[𝓝[>] 0]
      Real.log := by
    filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
    rw [slope_def_field, sub_zero, nearZeroF_apply, nearZeroF_apply, abs_of_pos hη]
    simp only [not_lt.mpr hη.le, ↓reduceIte, mul_zero, lt_self_iff_false, add_zero]
    field_simp [hη.ne', ha₁]
    ring
  exact not_tendsto_nhds_of_tendsto_atBot Real.tendsto_log_nhdsGT_zero _
    (((hslope.sub_const a₂Plus).div_const a₁).congr' hev)

/-- Away from `η = 0`, `nearZeroF - η * nearZeroF' = nearZeroG` identically, even when
`a₂Minus ≠ a₂Plus`. -/
theorem nearZeroF_sub_mul_deriv (a₀ a₁ a₂Minus a₂Plus : ℝ) {η : ℝ} (hη : η ≠ 0) :
    nearZeroF a₀ a₁ a₂Minus a₂Plus η - η * deriv (nearZeroF a₀ a₁ a₂Minus a₂Plus) η =
      nearZeroG a₀ a₁ η := by
  have hlog_abs : HasDerivAt (fun ξ : ℝ ↦ ξ * Real.log |ξ|) (Real.log η + 1) η := by
    refine ((hasDerivAt_id' η).fun_mul (Real.hasDerivAt_log hη)).congr_of_eventuallyEq
      (Eventually.of_forall fun ξ ↦ by rw [Real.log_abs]) |>.congr_deriv ?_
    field_simp [hη]
  have hd_f : HasDerivAt (nearZeroF a₀ a₁ a₂Minus a₂Plus)
      (a₁ * (Real.log η + 1) + (if η < 0 then a₂Minus else a₂Plus)) η := by
    rcases lt_or_gt_of_ne hη with hlt | hgt
    · have hev : nearZeroF a₀ a₁ a₂Minus a₂Plus =ᶠ[𝓝 η]
          fun ξ ↦ a₀ + a₁ * (ξ * Real.log |ξ|) + a₂Minus * ξ := by
        filter_upwards [Iio_mem_nhds hlt] with ξ (hξ : ξ < 0)
        dsimp only [nearZeroF_apply]
        rw [mul_assoc]
        split_ifs
        rfl
      have hd := ((hasDerivAt_const η a₀).fun_add (hlog_abs.const_mul a₁)).fun_add
        ((hasDerivAt_id' η).const_mul a₂Minus)
      refine hd.congr_of_eventuallyEq hev |>.congr_deriv ?_
      simp [hlt]
    · have hev : nearZeroF a₀ a₁ a₂Minus a₂Plus =ᶠ[𝓝 η]
          fun ξ ↦ a₀ + a₁ * (ξ * Real.log |ξ|) + a₂Plus * ξ := by
        filter_upwards [Ioi_mem_nhds hgt] with ξ (hξ : 0 < ξ)
        dsimp only [nearZeroF_apply]
        rw [mul_assoc]
        split_ifs with h
        · exact absurd h (not_lt.mpr hξ.le)
        · rfl
      have hd := ((hasDerivAt_const η a₀).fun_add (hlog_abs.const_mul a₁)).fun_add
        ((hasDerivAt_id' η).const_mul a₂Plus)
      refine hd.congr_of_eventuallyEq hev |>.congr_deriv ?_
      simp [not_lt.mpr hgt.le]
  rw [hd_f.deriv, nearZeroF_apply, nearZeroG_apply, Real.log_abs]
  ring

/-- The near-zero flux `nearZeroF * (nearZeroG)'` converges to `-(a₀ * a₁)` as `η → 0`
(`η ≠ 0`). -/
theorem tendsto_nearZeroFlux (a₀ a₁ a₂Minus a₂Plus : ℝ) :
    Tendsto (fun η ↦ nearZeroF a₀ a₁ a₂Minus a₂Plus η * deriv (nearZeroG a₀ a₁) η)
      (𝓝[≠] 0) (𝓝 (-(a₀ * a₁))) := by
  have hd_g : ∀ η : ℝ, deriv (nearZeroG a₀ a₁) η = -a₁ := fun η ↦
    ((hasDerivAt_const η a₀).fun_sub ((hasDerivAt_id' η).const_mul a₁)
      |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
      |>.congr_deriv (by ring)).deriv
  have hf0 : Tendsto (nearZeroF a₀ a₁ a₂Minus a₂Plus) (𝓝[≠] 0) (𝓝 a₀) := by
    have hc := (continuousAt_nearZeroF_zero a₀ a₁ a₂Minus a₂Plus).tendsto.mono_left
      (nhdsWithin_le_nhds (s := {0}ᶜ))
    simpa only [nearZeroF_apply, mul_zero, zero_mul, Real.log_zero, lt_self_iff_false,
      ↓reduceIte, add_zero] using hc
  have hlim : Tendsto (fun η ↦ nearZeroF a₀ a₁ a₂Minus a₂Plus η * (-a₁)) (𝓝[≠] 0)
      (𝓝 (a₀ * (-a₁))) :=
    hf0.mul tendsto_const_nhds
  rw [show a₀ * (-a₁) = -(a₀ * a₁) by ring] at hlim
  exact hlim.congr fun η ↦ by rw [hd_g η]

end NearZeroExpansion

/-! ### 3. Left-Side Gluing and Non-Comparison Observations -/

section GluingAndComparison

private lemma isSimilarityOdeSol_at_of_eqOn {f f₀ g g₀ : ℝ → ℝ} {U : Set ℝ} {η : ℝ}
    (hU : IsOpen U) (hηU : η ∈ U) (hη0 : η ≠ 0) (hsol : IsSimilarityOdeSol f₀ g₀)
    (hf : EqOn f f₀ U) (hg : EqOn g g₀ U) :
    DifferentiableAt ℝ f η ∧ DifferentiableAt ℝ g η ∧
      DifferentiableAt ℝ (fun ξ ↦ f ξ * deriv g ξ) η ∧
      f η - η * deriv f η = g η ∧ -(η * deriv g η) = deriv (fun ξ ↦ f ξ * deriv g ξ) η := by
  rw [isSimilarityOdeSol_iff, isSimilarityOdeSolOn_iff] at hsol
  obtain ⟨hf_d, hg_d, hfg_d, heq1, heq2⟩ := hsol η hη0
  have hf_ev : f =ᶠ[𝓝 η] f₀ := (hU.eventually_mem hηU).mono hf
  have hg_ev : g =ᶠ[𝓝 η] g₀ := (hU.eventually_mem hηU).mono hg
  have hfg_ev : (fun ξ ↦ f ξ * deriv g ξ) =ᶠ[𝓝 η] (fun ξ ↦ f₀ ξ * deriv g₀ ξ) := by
    filter_upwards [hU.eventually_mem hηU] with ξ hξ
    have hξ_ev : g =ᶠ[𝓝 ξ] g₀ := (hU.eventually_mem hξ).mono hg
    rw [hf hξ, hξ_ev.deriv_eq]
  refine ⟨hf_d.congr_of_eventuallyEq hf_ev, hg_d.congr_of_eventuallyEq hg_ev,
    hfg_d.congr_of_eventuallyEq hfg_ev, ?_, ?_⟩
  · rw [hf_ev.deriv_eq, hf hηU, hg hηU, heq1]
  · rw [hg_ev.deriv_eq, hfg_ev.deriv_eq, heq2]

/-- Gluing two similarity ODE solutions `(f₁, g₁)` on `(-∞, 0]` and `(f₂, g₂)` on `(0, ∞)` that
share the same value `g₁ 0 = g₂ 0` and common derivative `d` at `0` produces a global
`IsSimilarityOdeSol` whose `g`-component is differentiable at `0`. -/
theorem isSimilarityOdeSol_piecewise_glue {f₁ f₂ g₁ g₂ : ℝ → ℝ} {d : ℝ}
    (h₁ : IsSimilarityOdeSol f₁ g₁) (h₂ : IsSimilarityOdeSol f₂ g₂)
    (hg₀ : g₁ 0 = g₂ 0) (hd₁ : HasDerivAt g₁ d 0) (hd₂ : HasDerivAt g₂ d 0) :
    let f : ℝ → ℝ := fun η ↦ if η ≤ 0 then f₁ η else f₂ η
    let g : ℝ → ℝ := fun η ↦ if η ≤ 0 then g₁ η else g₂ η
    IsSimilarityOdeSol f g ∧ HasDerivAt g d 0 ∧ DifferentiableAt ℝ g 0 := by
  intro f g
  have hsol : IsSimilarityOdeSol f g := by
    rw [isSimilarityOdeSol_iff, isSimilarityOdeSolOn_iff]
    intro η (hη : η ≠ 0)
    rcases lt_or_gt_of_ne hη with hlt | hgt
    · exact isSimilarityOdeSol_at_of_eqOn isOpen_Iio hlt hη h₁
        (fun ξ (hξ : ξ < 0) ↦ by simp [f, hξ.le]) (fun ξ (hξ : ξ < 0) ↦ by simp [g, hξ.le])
    · exact isSimilarityOdeSol_at_of_eqOn isOpen_Ioi hgt hη h₂
        (fun ξ (hξ : 0 < ξ) ↦ by simp [f, not_le.mpr hξ])
        (fun ξ (hξ : 0 < ξ) ↦ by simp [g, not_le.mpr hξ])
  have hd_g : HasDerivAt g d 0 := by
    rw [hasDerivAt_iff_tendsto_slope_left_right]
    refine ⟨(hd₁.tendsto_slope.mono_left (nhdsLT_le_nhdsNE 0)).congr' ?_,
      (hd₂.tendsto_slope.mono_left (nhdsGT_le_nhdsNE 0)).congr' ?_⟩
    · filter_upwards [self_mem_nhdsWithin] with η (hη : η < 0)
      simp only [slope_def_field, sub_zero, g, hη.le, ↓reduceIte, le_rfl]
    · filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
      simp only [slope_def_field, sub_zero, g, not_le.mpr hη, ↓reduceIte, le_rfl, hg₀]
  exact ⟨hsol, hd_g, hd_g.differentiableAt⟩

/-- Gluing two similarity ODE solutions `(f₁, g₁)` and `(f₂, g₂)` whose `g`-profiles agree on
`(-∞, 0]` and are differentiable at `0` produces a global `IsSimilarityOdeSol` differentiable at
`0`. -/
theorem isSimilarityOdeSol_piecewise_glue_of_eqOn {f₁ f₂ g₁ g₂ : ℝ → ℝ}
    (h₁ : IsSimilarityOdeSol f₁ g₁) (h₂ : IsSimilarityOdeSol f₂ g₂)
    (hg_eqOn : EqOn g₁ g₂ (Iic 0)) (hd₁ : DifferentiableAt ℝ g₁ 0)
    (hd₂ : DifferentiableAt ℝ g₂ 0) :
    let f : ℝ → ℝ := fun η ↦ if η ≤ 0 then f₁ η else f₂ η
    let g : ℝ → ℝ := fun η ↦ if η ≤ 0 then g₁ η else g₂ η
    IsSimilarityOdeSol f g ∧ DifferentiableAt ℝ g 0 ∧ deriv g 0 = deriv g₁ 0 := by
  have hg₀ : g₁ 0 = g₂ 0 := hg_eqOn (by simp)
  have hd_eq : deriv g₁ 0 = deriv g₂ 0 := (uniqueDiffWithinAt_Iic (0 : ℝ)).eq_deriv _
    (hd₁.hasDerivAt.hasDerivWithinAt.congr (fun x hx ↦ (hg_eqOn hx).symm) hg₀.symm)
    hd₂.hasDerivAt.hasDerivWithinAt
  obtain ⟨hsol, hd_g, hdiff_g⟩ := isSimilarityOdeSol_piecewise_glue h₁ h₂ hg₀ hd₁.hasDerivAt
    (hd_eq ▸ hd₂.hasDerivAt)
  exact ⟨hsol, hdiff_g, hd_g.deriv⟩

/-- Concrete non-vacuity witness for `isSimilarityOdeSol_piecewise_glue`: gluing the two
linear-constant solutions `(1 - η, 1)` and `(1 + η, 1)` gives `f(η) = 1 + |η|`, `g(η) = 1`, which
solves `IsSimilarityOdeSol` with `g` differentiable at `0` while `f` is continuous and not
differentiable at `0`. -/
theorem similarity_piecewise_glue_witness :
    let f : ℝ → ℝ := fun η ↦ if η ≤ 0 then 1 - η else 1 + η
    let g : ℝ → ℝ := fun η ↦ if η ≤ 0 then (1 : ℝ) else 1
    IsSimilarityOdeSol f g ∧ Continuous f ∧ (∀ η, 0 < f η) ∧
      Differentiable ℝ g ∧ ¬ DifferentiableAt ℝ f 0 := by
  obtain ⟨hsol, _, _⟩ := isSimilarityOdeSol_piecewise_glue
    (isSimilarityOdeSol_linear_const 1 (-1)) (isSimilarityOdeSol_linear_const 1 1) rfl
    (hasDerivAt_const 0 1) (hasDerivAt_const 0 1)
  have hf_eq : (fun η : ℝ ↦ if η ≤ 0 then 1 - η else 1 + η) = fun η ↦ 1 + |η| := by
    ext η; split_ifs with h
    · rw [abs_of_nonpos h]; ring
    · rw [abs_of_pos (lt_of_not_ge h)]
  have hg_eq : (fun η : ℝ ↦ if η ≤ 0 then (1 : ℝ) else 1) = fun _ ↦ 1 := by
    ext η; split_ifs <;> rfl
  have hsol' : IsSimilarityOdeSol (fun η ↦ if η ≤ 0 then 1 - η else 1 + η)
      (fun η ↦ if η ≤ 0 then (1 : ℝ) else 1) := by
    convert hsol using 1
    ext η; split_ifs <;> ring
  refine ⟨hsol', ?_, ?_, ?_, ?_⟩
  · rw [hf_eq]; exact continuous_const.add continuous_abs
  · intro η; rw [hf_eq]; linarith [abs_nonneg η]
  · rw [hg_eq]; exact differentiable_const 1
  · rw [hf_eq]; exact fun hdiff ↦ not_differentiableAt_abs_zero (by simpa using hdiff.const_sub 1)

/-- PDE-level failure of the comparison principle from non-monotone dependence on `ε`: if two
similarity solutions have far-field heights `ε₁ < ε₂` while `g₂ η₀ < g₁ η₀` at some `η₀ : ℝ`,
then their self-similar PDE evolutions satisfy `v₁(x, 0⁺) ≤ v₂(x, 0⁺)` for all `x ≠ x₀`, yet
`v₂(x, t) < v₁(x, t)` along the ray `x = x₀ + η₀ t` for every `t > 0`. -/
theorem similarity_non_comparison_pde {f₁ f₂ g₁ g₂ : ℝ → ℝ} {ε₁ ε₂ η₀ : ℝ}
    (x₀ : ℝ) (hε : ε₁ < ε₂) (hflip : g₂ η₀ < g₁ η₀)
    (h₁ : IsSimilarityOdeSol f₁ g₁) (h₂ : IsSimilarityOdeSol f₂ g₂)
    (hff₁ : HasSimilarityFarField f₁ g₁ ε₁) (hff₂ : HasSimilarityFarField f₂ g₂ ε₂) :
    let u₁ := fun x t ↦ t * f₁ ((x - x₀) / t)
    let v₁ := fun x t ↦ g₁ ((x - x₀) / t)
    let u₂ := fun x t ↦ t * f₂ ((x - x₀) / t)
    let v₂ := fun x t ↦ g₂ ((x - x₀) / t)
    IsIdealizedCrossDiffusionSol u₁ v₁ {p | 0 < p.2 ∧ (p.1 - x₀) / p.2 ≠ 0} ∧
      IsIdealizedCrossDiffusionSol u₂ v₂ {p | 0 < p.2 ∧ (p.1 - x₀) / p.2 ≠ 0} ∧
      HasStepInitialCondition x₀ ε₁ u₁ v₁ ∧ HasStepInitialCondition x₀ ε₂ u₂ v₂ ∧
      ε₁ < ε₂ ∧ ∀ t > 0, v₂ (x₀ + η₀ * t) t < v₁ (x₀ + η₀ * t) t := by
  intro u₁ v₁ u₂ v₂
  rw [isSimilarityOdeSol_iff] at h₁ h₂
  refine ⟨(isIdealizedCrossDiffusionSol_similarity_iff isOpen_compl_singleton (by simp) x₀).mpr h₁,
    (isIdealizedCrossDiffusionSol_similarity_iff isOpen_compl_singleton (by simp) x₀).mpr h₂,
    hasStepInitialCondition_of_hasSimilarityFarField x₀ hff₁,
    hasStepInitialCondition_of_hasSimilarityFarField x₀ hff₂, hε, fun t ht ↦ ?_⟩
  simpa [v₁, v₂, mul_div_cancel_right₀ _ ht.ne'] using hflip

/-- One-sided PDE invariance: if two similarity solutions agree on `(-∞, 0]`, then their
self-similar PDE evolutions coincide identically on `{x ≤ x₀, t > 0}` for all `t > 0`, even when
their right-hand far-field limits differ. -/
theorem similarity_left_invariance_pde {f₁ f₂ g₁ g₂ : ℝ → ℝ}
    (hf : EqOn f₁ f₂ (Iic 0)) (hg : EqOn g₁ g₂ (Iic 0)) (x₀ : ℝ) :
    ∀ x t, 0 < t → x ≤ x₀ →
      t * f₁ ((x - x₀) / t) = t * f₂ ((x - x₀) / t) ∧
        g₁ ((x - x₀) / t) = g₂ ((x - x₀) / t) := fun _ t ht hx ↦
  let hη := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) ht.le
  ⟨congrArg (t * ·) (hf hη), hg hη⟩

end GluingAndComparison

/-! ### 4. Qualitative ODE Structure, Apparent Interface, and No Moving Interface -/

section QualitativeAndNoMovingInterface

/-- Integrating-factor identity across `η = 0`: for any similarity ODE solution `(f, g)` with `f`
continuous and positive and `g ∈ C¹`, the scaled flux satisfies
`f(η) g'(η) = f(0) g'(0) exp (-∫_{0}^{η} s / f(s) ds)` for all `η : ℝ`. -/
theorem similarity_flux_eq_mul_exp {f g : ℝ → ℝ}
    (hode : IsSimilarityOdeSol f g) (hf_cont : Continuous f) (hf_pos : ∀ η, 0 < f η)
    (hg'_cont : Continuous (deriv g)) :
    ∀ η : ℝ, f η * deriv g η = (f 0 * deriv g 0) * Real.exp (-(∫ s in (0 : ℝ)..η, s / f s)) := by
  rw [isSimilarityOdeSol_iff, isSimilarityOdeSolOn_iff] at hode
  let q : ℝ → ℝ := fun s ↦ s / f s
  let Q : ℝ → ℝ := fun η ↦ ∫ s in (0 : ℝ)..η, q s
  have hq_cont : Continuous q := continuous_id.div hf_cont fun η ↦ (hf_pos η).ne'
  have hQ_deriv : ∀ η : ℝ, HasDerivAt Q (q η) η := fun η ↦
    (hq_cont.integral_hasStrictDerivAt 0 η).hasDerivAt
  have hQ_cont : Continuous Q :=
    continuous_iff_continuousAt.mpr fun η ↦ (hQ_deriv η).continuousAt
  let Φ : ℝ → ℝ := fun η ↦ (f η * deriv g η) * Real.exp (Q η)
  have hΦ_cont : Continuous Φ := (hf_cont.mul hg'_cont).mul (Real.continuous_exp.comp hQ_cont)
  have hΦ_deriv_ne : ∀ η : ℝ, η ≠ 0 → HasDerivAt Φ 0 η := fun η hη ↦ by
    obtain ⟨_, _, hfg_d, _, heq2⟩ := hode η hη
    refine (hfg_d.hasDerivAt.mul (hQ_deriv η).exp).congr_deriv ?_
    rw [← heq2]; dsimp [q]; field_simp [(hf_pos η).ne']; ring
  obtain ⟨Cpos, hCpos⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero
    (convex_Ioi (0 : ℝ)).isPreconnected
    (fun η (hη : 0 < η) ↦ (hΦ_deriv_ne η hη.ne').differentiableAt.differentiableWithinAt)
    (fun η (hη : 0 < η) ↦ (hΦ_deriv_ne η hη.ne').deriv)
  obtain ⟨Cneg, hCneg⟩ := isOpen_Iio.exists_is_const_of_deriv_eq_zero
    (convex_Iio (0 : ℝ)).isPreconnected
    (fun η (hη : η < 0) ↦ (hΦ_deriv_ne η hη.ne).differentiableAt.differentiableWithinAt)
    (fun η (hη : η < 0) ↦ (hΦ_deriv_ne η hη.ne).deriv)
  have hCpos_eq : Cpos = Φ 0 := (tendsto_nhds_unique
    (hΦ_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with η hη; exact (hCpos η hη).symm))).symm
  have hCneg_eq : Cneg = Φ 0 := (tendsto_nhds_unique
    (hΦ_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with η hη; exact (hCneg η hη).symm))).symm
  have hΦ0 : Φ 0 = f 0 * deriv g 0 := by simp [Φ, Q]
  intro η
  have hΦη : Φ η = f 0 * deriv g 0 := by
    rcases lt_trichotomy η 0 with hlt | rfl | hgt
    · rw [hCneg η hlt, hCneg_eq, hΦ0]
    · exact hΦ0
    · rw [hCpos η hgt, hCpos_eq, hΦ0]
  have hcalc : f η * deriv g η = Φ η * Real.exp (-Q η) := by
    dsimp [Φ]; rw [Real.exp_neg, mul_assoc, mul_inv_cancel₀ (Real.exp_pos _).ne', mul_one]
  rw [hcalc, hΦη]

/-- Global strict monotonicity (decreasing) of `g`: under the standing similarity assumptions with
`ε < 1`, `deriv g η < 0` everywhere, `StrictAnti g`, `ε < g 0 < 1`, and `0 < -deriv g 0`. -/
theorem similarity_strictAnti_g {f g : ℝ → ℝ} {ε : ℝ}
    (hode : IsSimilarityOdeSol f g) (hf_cont : Continuous f) (hf_pos : ∀ η, 0 < f η)
    (hg_diff : Differentiable ℝ g) (hg'_cont : Continuous (deriv g))
    (hff : HasSimilarityFarField f g ε) (hε : ε < 1) :
    (∀ η : ℝ, deriv g η < 0) ∧ StrictAnti g ∧ ε < g 0 ∧ g 0 < 1 ∧ 0 < -deriv g 0 := by
  rw [hasSimilarityFarField_iff] at hff
  obtain ⟨_, hg_bot, _, hg_top⟩ := hff
  have hflux := similarity_flux_eq_mul_exp hode hf_cont hf_pos hg'_cont
  have hd0_neg : deriv g 0 < 0 := by
    rcases lt_trichotomy (deriv g 0) 0 with hlt | heq | hgt
    · exact hlt
    · exfalso
      have hg_deriv_zero : ∀ η : ℝ, deriv g η = 0 := fun η ↦ by
        have h := hflux η; rw [heq, mul_zero, zero_mul] at h
        exact (mul_eq_zero.mp h).resolve_left (hf_pos η).ne'
      have hconst : ∀ η : ℝ, g η = g 0 := fun η ↦
        is_const_of_deriv_eq_zero hg_diff hg_deriv_zero η 0
      linarith [tendsto_nhds_unique hg_bot (tendsto_const_nhds.congr fun η ↦ (hconst η).symm),
        tendsto_nhds_unique hg_top (tendsto_const_nhds.congr fun η ↦ (hconst η).symm)]
    · exfalso
      have hmono : StrictMono g := strictMono_of_deriv_pos fun η ↦ by
        have hpos_rhs : 0 < (f 0 * deriv g 0) * Real.exp (-(∫ s in (0 : ℝ)..η, s / f s)) :=
          mul_pos (mul_pos (hf_pos 0) hgt) (Real.exp_pos _)
        rw [← hflux η] at hpos_rhs
        exact pos_of_mul_pos_right hpos_rhs (hf_pos η).le
      have hbot1 : 1 ≤ g (-1) := le_of_tendsto hg_bot (by
        filter_upwards [eventually_le_atBot (-1 : ℝ)] with η hη; exact hmono.monotone hη)
      have htop1 : g 1 ≤ ε := ge_of_tendsto hg_top (by
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with η hη; exact hmono.monotone hη)
      linarith [hmono (by norm_num : (-1 : ℝ) < 1)]
  have hderiv_neg : ∀ η : ℝ, deriv g η < 0 := fun η ↦ by
    have hneg_rhs : (f 0 * deriv g 0) * Real.exp (-(∫ s in (0 : ℝ)..η, s / f s)) < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (hf_pos 0) hd0_neg) (Real.exp_pos _)
    rw [← hflux η] at hneg_rhs
    exact neg_of_mul_neg_right hneg_rhs (hf_pos η).le
  have hanti : StrictAnti g := strictAnti_of_deriv_neg hderiv_neg
  have hε0 : ε < g 0 := by
    have hle : ε ≤ g 1 := le_of_tendsto hg_top (by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with η hη; exact hanti.antitone hη)
    linarith [hanti zero_lt_one]
  have h01 : g 0 < 1 := by
    have hle : g (-1) ≤ 1 := ge_of_tendsto hg_bot (by
      filter_upwards [eventually_le_atBot (-1 : ℝ)] with η hη; exact hanti.antitone hη)
    linarith [hanti (by norm_num : (-1 : ℝ) < 0)]
  exact ⟨hderiv_neg, hanti, hε0, h01, neg_pos.mpr hd0_neg⟩

/-- Pointwise far-field bounds `ε < g η < 1` for all `η : ℝ`. -/
theorem similarity_range_g {f g : ℝ → ℝ} {ε : ℝ}
    (hode : IsSimilarityOdeSol f g) (hf_cont : Continuous f) (hf_pos : ∀ η, 0 < f η)
    (hg_diff : Differentiable ℝ g) (hg'_cont : Continuous (deriv g))
    (hff : HasSimilarityFarField f g ε) (hε : ε < 1) (η : ℝ) :
    ε < g η ∧ g η < 1 := by
  obtain ⟨_, hanti, _, _, _⟩ :=
    similarity_strictAnti_g hode hf_cont hf_pos hg_diff hg'_cont hff hε
  rw [hasSimilarityFarField_iff] at hff
  have hεη : ε ≤ g (η + 1) := le_of_tendsto hff.2.2.2 (by
    filter_upwards [eventually_ge_atTop (η + 1)] with ξ hξ; exact hanti.antitone hξ)
  have hη1 : g (η - 1) ≤ 1 := ge_of_tendsto hff.2.1 (by
    filter_upwards [eventually_le_atBot (η - 1)] with ξ hξ; exact hanti.antitone hξ)
  exact ⟨by linarith [hanti (lt_add_one η)], by linarith [hanti (sub_one_lt η)]⟩

private lemma integral_g_div_sq {f g : ℝ → ℝ} {S : Set ℝ} {a b : ℝ}
    (hode : IsSimilarityOdeSolOn f g S) (hg_cont : ContinuousOn g (Icc a b))
    (hsub : Icc a b ⊆ S) (hab : a ≤ b) (hne : ∀ s ∈ Icc a b, s ≠ 0) :
    ∫ s in a..b, g s / s ^ 2 = f a / a - f b / b := by
  rw [isSimilarityOdeSolOn_iff] at hode
  have hderiv : ∀ s ∈ uIcc a b, HasDerivAt (fun x ↦ f x / x) (-g s / s ^ 2) s := fun s hs ↦ by
    rw [uIcc_of_le hab] at hs
    obtain ⟨hf_d, _, _, heq1, _⟩ := hode s (hsub hs)
    refine (hf_d.hasDerivAt.div (hasDerivAt_id' s) (hne s hs)).congr_deriv ?_
    rw [← heq1]; field_simp [hne s hs]; ring
  have hcont : ContinuousOn (fun s ↦ -g s / s ^ 2) (Icc a b) :=
    hg_cont.neg.div (continuous_pow 2).continuousOn fun s hs ↦ pow_ne_zero 2 (hne s hs)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable_of_Icc hab)
  have hint_neg := intervalIntegral.integral_neg (μ := MeasureTheory.volume) (a := a) (b := b)
    (f := fun s ↦ g s / s ^ 2)
  have hfn : (fun s : ℝ ↦ -(g s / s ^ 2)) = fun s ↦ -g s / s ^ 2 :=
    funext fun s ↦ (neg_div (s ^ 2) (g s)).symm
  rw [hfn, hint] at hint_neg
  linarith

private lemma integral_const_div_sq {a b : ℝ} (hab : a ≤ b) (hne : ∀ s ∈ Icc a b, s ≠ 0)
    (c : ℝ) :
    ∫ s in a..b, c / s ^ 2 = c * (a⁻¹ - b⁻¹) := by
  have hderiv : ∀ s ∈ uIcc a b, HasDerivAt (fun x ↦ -(c / x)) (c / s ^ 2) s := fun s hs ↦ by
    rw [uIcc_of_le hab] at hs
    refine (((hasDerivAt_inv (hne s hs)).const_mul c).neg).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ by dsimp; rw [div_eq_mul_inv]) |>.congr_deriv ?_
    field_simp [hne s hs]
  have hcont : ContinuousOn (fun s ↦ c / s ^ 2) (Icc a b) :=
    continuousOn_const.div (continuous_pow 2).continuousOn fun s hs ↦ pow_ne_zero 2 (hne s hs)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable_of_Icc hab)]
  field_simp [hne a (left_mem_Icc.mpr hab), hne b (right_mem_Icc.mpr hab)]; ring

private lemma integral_g_div_sq_ge_split {g : ℝ → ℝ} {a m b c₁ c₂ : ℝ}
    (hg_cont : ContinuousOn g (Icc a b)) (ham : a ≤ m) (hmb : m ≤ b)
    (hne : ∀ s ∈ Icc a b, s ≠ 0)
    (hc₁ : ∀ s ∈ Icc a m, c₁ ≤ g s) (hc₂ : ∀ s ∈ Icc m b, c₂ ≤ g s) :
    c₁ * (a⁻¹ - m⁻¹) + c₂ * (m⁻¹ - b⁻¹) ≤ ∫ s in a..b, g s / s ^ 2 := by
  have hne₁ : ∀ s ∈ Icc a m, s ≠ 0 := fun s hs ↦ hne s (Icc_subset_Icc_right hmb hs)
  have hne₂ : ∀ s ∈ Icc m b, s ≠ 0 := fun s hs ↦ hne s (Icc_subset_Icc_left ham hs)
  have hc_full : ContinuousOn (fun s ↦ g s / s ^ 2) (Icc a b) :=
    hg_cont.div (continuous_pow 2).continuousOn fun s hs ↦ pow_ne_zero 2 (hne s hs)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    ((hc_full.mono (Icc_subset_Icc_right hmb)).intervalIntegrable_of_Icc ham)
    ((hc_full.mono (Icc_subset_Icc_left ham)).intervalIntegrable_of_Icc hmb)
  have h1 : c₁ * (a⁻¹ - m⁻¹) ≤ ∫ s in a..m, g s / s ^ 2 := by
    rw [← integral_const_div_sq ham hne₁ c₁]
    exact intervalIntegral.integral_mono_on ham
      ((continuousOn_const.div (continuous_pow 2).continuousOn
        fun s hs ↦ pow_ne_zero 2 (hne₁ s hs)).intervalIntegrable_of_Icc ham)
      ((hc_full.mono (Icc_subset_Icc_right hmb)).intervalIntegrable_of_Icc ham)
      fun s hs ↦ div_le_div_of_nonneg_right (hc₁ s hs) (sq_nonneg s)
  have h2 : c₂ * (m⁻¹ - b⁻¹) ≤ ∫ s in m..b, g s / s ^ 2 := by
    rw [← integral_const_div_sq hmb hne₂ c₂]
    exact intervalIntegral.integral_mono_on hmb
      ((continuousOn_const.div (continuous_pow 2).continuousOn
        fun s hs ↦ pow_ne_zero 2 (hne₂ s hs)).intervalIntegrable_of_Icc hmb)
      ((hc_full.mono (Icc_subset_Icc_left ham)).intervalIntegrable_of_Icc hmb)
      fun s hs ↦ div_le_div_of_nonneg_right (hc₂ s hs) (sq_nonneg s)
  linarith

private lemma integral_g_div_sq_le_split {g : ℝ → ℝ} {a m b c₁ c₂ : ℝ}
    (hg_cont : ContinuousOn g (Icc a b)) (ham : a ≤ m) (hmb : m ≤ b)
    (hne : ∀ s ∈ Icc a b, s ≠ 0)
    (hc₁ : ∀ s ∈ Icc a m, g s ≤ c₁) (hc₂ : ∀ s ∈ Icc m b, g s ≤ c₂) :
    ∫ s in a..b, g s / s ^ 2 ≤ c₁ * (a⁻¹ - m⁻¹) + c₂ * (m⁻¹ - b⁻¹) := by
  have hne₁ : ∀ s ∈ Icc a m, s ≠ 0 := fun s hs ↦ hne s (Icc_subset_Icc_right hmb hs)
  have hne₂ : ∀ s ∈ Icc m b, s ≠ 0 := fun s hs ↦ hne s (Icc_subset_Icc_left ham hs)
  have hc_full : ContinuousOn (fun s ↦ g s / s ^ 2) (Icc a b) :=
    hg_cont.div (continuous_pow 2).continuousOn fun s hs ↦ pow_ne_zero 2 (hne s hs)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    ((hc_full.mono (Icc_subset_Icc_right hmb)).intervalIntegrable_of_Icc ham)
    ((hc_full.mono (Icc_subset_Icc_left ham)).intervalIntegrable_of_Icc hmb)
  have h1 : ∫ s in a..m, g s / s ^ 2 ≤ c₁ * (a⁻¹ - m⁻¹) := by
    rw [← integral_const_div_sq ham hne₁ c₁]
    exact intervalIntegral.integral_mono_on ham
      ((hc_full.mono (Icc_subset_Icc_right hmb)).intervalIntegrable_of_Icc ham)
      ((continuousOn_const.div (continuous_pow 2).continuousOn
        fun s hs ↦ pow_ne_zero 2 (hne₁ s hs)).intervalIntegrable_of_Icc ham)
      fun s hs ↦ div_le_div_of_nonneg_right (hc₁ s hs) (sq_nonneg s)
  have h2 : ∫ s in m..b, g s / s ^ 2 ≤ c₂ * (m⁻¹ - b⁻¹) := by
    rw [← integral_const_div_sq hmb hne₂ c₂]
    exact intervalIntegral.integral_mono_on hmb
      ((hc_full.mono (Icc_subset_Icc_left ham)).intervalIntegrable_of_Icc hmb)
      ((continuousOn_const.div (continuous_pow 2).continuousOn
        fun s hs ↦ pow_ne_zero 2 (hne₂ s hs)).intervalIntegrable_of_Icc hmb)
      fun s hs ↦ div_le_div_of_nonneg_right (hc₂ s hs) (sq_nonneg s)
  linarith

/-- For `η < 0`, the similarity diffusivity profile lies strictly above the velocity profile:
`g η < f η`. -/
theorem similarity_g_lt_f_neg {f g : ℝ → ℝ} {ε : ℝ}
    (hode : IsSimilarityOdeSol f g) (hf_cont : Continuous f) (hf_pos : ∀ η, 0 < f η)
    (hg_diff : Differentiable ℝ g) (hg'_cont : Continuous (deriv g))
    (hff : HasSimilarityFarField f g ε) (hε : ε < 1) {η : ℝ} (hη : η < 0) :
    g η < f η := by
  obtain ⟨_, hanti, _, _, _⟩ :=
    similarity_strictAnti_g hode hf_cont hf_pos hg_diff hg'_cont hff hε
  rw [hasSimilarityFarField_iff] at hff
  rw [isSimilarityOdeSol_iff] at hode
  have h2η : 2 * η < η := by linarith
  have hbound : ∀ᶠ L in atBot, f η / η ≤ (f L - g (2 * η)) / L +
      (g (2 * η) - g η) / (2 * η) + g η / η := by
    filter_upwards [eventually_lt_atBot (2 * η)] with L hL
    have hne : ∀ s ∈ Icc L η, s ≠ 0 := fun s hs ↦ (hs.2.trans_lt hη).ne
    have hint := integral_g_div_sq hode hg_diff.continuous.continuousOn
      (fun s hs ↦ hne s hs) (hL.trans h2η).le hne
    have hge := integral_g_div_sq_ge_split hg_diff.continuous.continuousOn hL.le h2η.le hne
      (fun s hs ↦ hanti.antitone hs.2) (fun s hs ↦ hanti.antitone hs.2)
    have hLne : L ≠ 0 := (by linarith : L < 0).ne
    have halg : (f L - g (2 * η)) / L + (g (2 * η) - g η) / (2 * η) + g η / η =
        f L / L - (g (2 * η) * (L⁻¹ - (2 * η)⁻¹) + g η * ((2 * η)⁻¹ - η⁻¹)) := by
      field_simp [hLne, hη.ne]; ring
    linarith
  have hlim_rhs :
      Tendsto (fun L : ℝ ↦ (f L - g (2 * η)) / L + (g (2 * η) - g η) / (2 * η) + g η / η)
      atBot (𝓝 ((g (2 * η) - g η) / (2 * η) + g η / η)) := by
    have h1 : Tendsto (fun L : ℝ ↦ (f L - g (2 * η)) * L⁻¹) atBot (𝓝 ((1 - g (2 * η)) * 0)) :=
      (hff.1.sub tendsto_const_nhds).mul tendsto_inv_atBot_zero
    rw [mul_zero] at h1
    simpa only [div_eq_mul_inv, zero_add] using (h1.add tendsto_const_nhds).add tendsto_const_nhds
  have hle_lim : f η / η ≤ (g (2 * η) - g η) / (2 * η) + g η / η :=
    ge_of_tendsto hlim_rhs hbound
  have hgap : (g (2 * η) - g η) / (2 * η) < 0 :=
    div_neg_of_pos_of_neg (sub_pos.mpr (hanti h2η)) (by linarith)
  have hdiv_lt : f η / η < g η / η := by linarith
  have hmul := mul_lt_mul_of_pos_right hdiv_lt (neg_pos.mpr hη)
  have h1 : f η / η * -η = -f η := by field_simp [hη.ne]
  have h2 : g η / η * -η = -g η := by field_simp [hη.ne]
  linarith

/-- For `η > 0`, the similarity diffusivity profile lies strictly between `ε` and `g η`:
`ε < f η ∧ f η < g η`. -/
theorem similarity_f_lt_g_pos {f g : ℝ → ℝ} {ε : ℝ}
    (hode : IsSimilarityOdeSol f g) (hf_cont : Continuous f) (hf_pos : ∀ η, 0 < f η)
    (hg_diff : Differentiable ℝ g) (hg'_cont : Continuous (deriv g))
    (hff : HasSimilarityFarField f g ε) (hε : ε < 1) {η : ℝ} (hη : 0 < η) :
    ε < f η ∧ f η < g η := by
  obtain ⟨_, hanti, _, _, _⟩ :=
    similarity_strictAnti_g hode hf_cont hf_pos hg_diff hg'_cont hff hε
  have hrange := similarity_range_g hode hf_cont hf_pos hg_diff hg'_cont hff hε
  rw [hasSimilarityFarField_iff] at hff
  rw [isSimilarityOdeSol_iff] at hode
  have h2η : η < 2 * η := by linarith
  have hbound_hi : ∀ᶠ R in atTop, f η / η - f R / R ≤
      g η / η - (g η - g (2 * η)) / (2 * η) - g (2 * η) / R := by
    filter_upwards [eventually_gt_atTop (2 * η)] with R hR
    have hne : ∀ s ∈ Icc η R, s ≠ 0 := fun s hs ↦ (hη.trans_le hs.1).ne'
    have hint := integral_g_div_sq hode hg_diff.continuous.continuousOn
      (fun s hs ↦ hne s hs) (h2η.trans hR).le hne
    have hle := integral_g_div_sq_le_split hg_diff.continuous.continuousOn h2η.le hR.le hne
      (fun s hs ↦ hanti.antitone hs.1) (fun s hs ↦ hanti.antitone hs.1)
    have halg : g η / η - (g η - g (2 * η)) / (2 * η) - g (2 * η) / R =
        g η * (η⁻¹ - (2 * η)⁻¹) + g (2 * η) * ((2 * η)⁻¹ - R⁻¹) := by
      field_simp [hη.ne', (by linarith : 0 < R).ne']; ring
    linarith
  have hbound_lo : ∀ᶠ R in atTop, ε / η + (g (2 * η) - ε) / (2 * η) - ε / R ≤
      f η / η - f R / R := by
    filter_upwards [eventually_gt_atTop (2 * η)] with R hR
    have hne : ∀ s ∈ Icc η R, s ≠ 0 := fun s hs ↦ (hη.trans_le hs.1).ne'
    have hint := integral_g_div_sq hode hg_diff.continuous.continuousOn
      (fun s hs ↦ hne s hs) (h2η.trans hR).le hne
    have hge := integral_g_div_sq_ge_split hg_diff.continuous.continuousOn h2η.le hR.le hne
      (fun s hs ↦ hanti.antitone hs.2) (fun s hs ↦ (hrange s).1.le)
    have halg : ε / η + (g (2 * η) - ε) / (2 * η) - ε / R =
        g (2 * η) * (η⁻¹ - (2 * η)⁻¹) + ε * ((2 * η)⁻¹ - R⁻¹) := by
      field_simp [hη.ne', (by linarith : 0 < R).ne']; ring
    linarith
  have hfR_lim : Tendsto (fun R : ℝ ↦ f η / η - f R / R) atTop (𝓝 (f η / η)) := by
    have hdiv : Tendsto (fun R : ℝ ↦ f R * R⁻¹) atTop (𝓝 (ε * 0)) :=
      hff.2.2.1.mul tendsto_inv_atTop_zero
    rw [mul_zero] at hdiv
    simpa only [div_eq_mul_inv, sub_zero] using (tendsto_const_nhds (x := f η / η)).sub hdiv
  have hrhs_hi : Tendsto (fun R : ℝ ↦ g η / η - (g η - g (2 * η)) / (2 * η) - g (2 * η) / R)
      atTop (𝓝 (g η / η - (g η - g (2 * η)) / (2 * η))) := by
    simpa only [div_eq_mul_inv, mul_zero, sub_zero] using
      (tendsto_const_nhds (x := g η / η - (g η - g (2 * η)) / (2 * η))).sub
        ((tendsto_const_nhds (x := g (2 * η))).mul tendsto_inv_atTop_zero)
  have hlhs_lo : Tendsto (fun R : ℝ ↦ ε / η + (g (2 * η) - ε) / (2 * η) - ε / R)
      atTop (𝓝 (ε / η + (g (2 * η) - ε) / (2 * η))) := by
    simpa only [div_eq_mul_inv, mul_zero, sub_zero] using
      (tendsto_const_nhds (x := ε / η + (g (2 * η) - ε) / (2 * η))).sub
        ((tendsto_const_nhds (x := ε)).mul tendsto_inv_atTop_zero)
  have hle_hi := le_of_tendsto_of_tendsto hfR_lim hrhs_hi hbound_hi
  have hle_lo := le_of_tendsto_of_tendsto hlhs_lo hfR_lim hbound_lo
  have hgap_hi : 0 < (g η - g (2 * η)) / (2 * η) :=
    div_pos (sub_pos.mpr (hanti h2η)) (by linarith)
  have hgap_lo : 0 < (g (2 * η) - ε) / (2 * η) :=
    div_pos (sub_pos.mpr (hrange (2 * η)).1) (by linarith)
  exact ⟨(div_lt_div_iff_of_pos_right hη).mp (by linarith),
    (div_lt_div_iff_of_pos_right hη).mp (by linarith)⟩

/-- Global strict monotonicity (decreasing) of `f` and continuity match `f 0 = g 0` at the
singular point. -/
theorem similarity_strictAnti_f {f g : ℝ → ℝ} {ε : ℝ}
    (hode : IsSimilarityOdeSol f g) (hf_cont : Continuous f) (hf_pos : ∀ η, 0 < f η)
    (hg_diff : Differentiable ℝ g) (hg'_cont : Continuous (deriv g))
    (hff : HasSimilarityFarField f g ε) (hε : ε < 1) :
    (∀ {η : ℝ}, η ≠ 0 → deriv f η < 0) ∧ StrictAnti f ∧ f 0 = g 0 := by
  have hderiv_neg : ∀ {η : ℝ}, η ≠ 0 → deriv f η < 0 := fun {η} hη ↦ by
    have hode' := hode
    rw [isSimilarityOdeSol_iff, isSimilarityOdeSolOn_iff] at hode'
    obtain ⟨_, _, _, heq1, _⟩ := hode' η hη
    rw [show deriv f η = (f η - g η) / η by field_simp [hη]; linarith]
    rcases lt_or_gt_of_ne hη with hlt | hgt
    · exact div_neg_of_pos_of_neg
        (sub_pos.mpr (similarity_g_lt_f_neg hode hf_cont hf_pos hg_diff hg'_cont hff hε hlt)) hlt
    · exact div_neg_of_neg_of_pos
        (sub_neg.mpr (similarity_f_lt_g_pos hode hf_cont hf_pos hg_diff hg'_cont hff hε hgt).2) hgt
  have hanti_le : StrictAntiOn f (Iic 0) :=
    strictAntiOn_of_deriv_neg (convex_Iic 0) hf_cont.continuousOn fun x hx ↦ by
      rw [interior_Iic] at hx; exact hderiv_neg hx.ne
  have hanti_ge : StrictAntiOn f (Ici 0) :=
    strictAntiOn_of_deriv_neg (convex_Ici 0) hf_cont.continuousOn fun x hx ↦ by
      rw [interior_Ici] at hx; exact hderiv_neg hx.ne'
  have hanti : StrictAnti f := fun a b hab ↦ by
    rcases le_or_gt b 0 with hb0 | hb0
    · exact hanti_le (hab.le.trans hb0) hb0 hab
    · rcases le_or_gt 0 a with ha0 | ha0
      · exact hanti_ge ha0 (ha0.trans hab.le) hab
      · exact (hanti_ge le_rfl hb0.le hb0).trans (hanti_le ha0.le le_rfl ha0)
  have hpos_ev : ∀ᶠ η in 𝓝[>] (0 : ℝ), f η ≤ g η := by
    filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
    exact (similarity_f_lt_g_pos hode hf_cont hf_pos hg_diff hg'_cont hff hε hη).2.le
  have hneg_ev : ∀ᶠ η in 𝓝[<] (0 : ℝ), g η ≤ f η := by
    filter_upwards [self_mem_nhdsWithin] with η (hη : η < 0)
    exact (similarity_g_lt_f_neg hode hf_cont hf_pos hg_diff hg'_cont hff hε hη).le
  have hle0 := le_of_tendsto_of_tendsto
    (hf_cont.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
    (hg_diff.continuous.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))) hpos_ev
  have hge0 := le_of_tendsto_of_tendsto
    (hg_diff.continuous.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 0)))
    (hf_cont.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 0))) hneg_ev
  exact ⟨hderiv_neg, hanti, le_antisymm hle0 hge0⟩

private lemma similarity_f_mul_deriv2_g {f g : ℝ → ℝ}
    (hode : IsSimilarityOdeSol f g) (hg'_diff : DifferentiableOn ℝ (deriv g) ({0}ᶜ))
    {η : ℝ} (hη : η ≠ 0) :
    f η * deriv (deriv g) η = -(η + deriv f η) * deriv g η := by
  rw [isSimilarityOdeSol_iff, isSimilarityOdeSolOn_iff] at hode
  obtain ⟨hf_d, _, _, _, heq2⟩ := hode η hη
  have hg'_d := hg'_diff.differentiableAt (isOpen_compl_singleton.mem_nhds hη)
  linarith [(hf_d.hasDerivAt.fun_mul hg'_d.hasDerivAt).deriv]

/-- Strict concavity of `g` on `(-∞, 0)`: `deriv (deriv g) η < 0` for all `η < 0`. -/
theorem similarity_g_strictly_concave_neg {f g : ℝ → ℝ} {ε : ℝ}
    (hode : IsSimilarityOdeSol f g) (hf_cont : Continuous f) (hf_pos : ∀ η, 0 < f η)
    (hg_diff : Differentiable ℝ g) (hg'_cont : Continuous (deriv g))
    (hg'_diff : DifferentiableOn ℝ (deriv g) ({0}ᶜ))
    (hff : HasSimilarityFarField f g ε) (hε : ε < 1) {η : ℝ} (hη : η < 0) :
    deriv (deriv g) η < 0 := by
  obtain ⟨hg'_neg, _, _, _, _⟩ :=
    similarity_strictAnti_g hode hf_cont hf_pos hg_diff hg'_cont hff hε
  obtain ⟨hf'_neg, _, _⟩ :=
    similarity_strictAnti_f hode hf_cont hf_pos hg_diff hg'_cont hff hε
  have hprod_neg : f η * deriv (deriv g) η < 0 := by
    rw [similarity_f_mul_deriv2_g hode hg'_diff hη.ne]
    have hsum : η + deriv f η < 0 := add_neg hη (hf'_neg hη.ne)
    nlinarith [hg'_neg η]
  exact neg_of_mul_neg_right hprod_neg (hf_pos η).le

/-- Logarithmic blow-up of the right-hand slope of `f` at `η = 0⁺`:
`Tendsto (deriv f) (𝓝[>] 0) atBot`. -/
theorem similarity_tendsto_deriv_f_nhdsGT_zero {f g : ℝ → ℝ} {ε : ℝ}
    (hode : IsSimilarityOdeSol f g) (hf_cont : Continuous f) (hf_pos : ∀ η, 0 < f η)
    (hg_diff : Differentiable ℝ g) (hg'_cont : Continuous (deriv g))
    (hff : HasSimilarityFarField f g ε) (hε : ε < 1) :
    Tendsto (deriv f) (𝓝[>] 0) atBot := by
  obtain ⟨_, _, _, _, ha₁_pos⟩ :=
    similarity_strictAnti_g hode hf_cont hf_pos hg_diff hg'_cont hff hε
  have hrange := similarity_range_g hode hf_cont hf_pos hg_diff hg'_cont hff hε
  obtain ⟨_, hanti_f, _⟩ :=
    similarity_strictAnti_f hode hf_cont hf_pos hg_diff hg'_cont hff hε
  rw [hasSimilarityFarField_iff] at hff
  let c : ℝ := (-deriv g 0) / 2
  have hc_pos : 0 < c := by dsimp [c]; linarith
  have hnhds : ∀ᶠ x in 𝓝 (0 : ℝ), deriv g x < -c :=
    hg'_cont.continuousAt.tendsto (Iio_mem_nhds (by dsimp [c]; linarith))
  rw [Metric.eventually_nhds_iff] at hnhds
  obtain ⟨δ, hδ_pos, hδ_lt⟩ := hnhds
  let R₀ : ℝ := δ / 2
  have hR₀_pos : 0 < R₀ := by dsimp [R₀]; positivity
  have hdg_le : ∀ x ∈ Icc 0 R₀, deriv g x ≤ -c := fun x hx ↦
    (hδ_lt (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hx.1]
      dsimp [R₀] at hx; linarith [hx.2])).le
  have hf_lt1 : f R₀ < 1 := by
    have hle : f (R₀ - 1) ≤ 1 := ge_of_tendsto hff.1 (by
      filter_upwards [eventually_le_atBot (R₀ - 1)] with ξ hξ; exact hanti_f.antitone hξ)
    linarith [hanti_f (sub_one_lt R₀)]
  have hbound : ∀ᶠ η in 𝓝[>] (0 : ℝ),
      deriv f η ≤ (1 - ε) / R₀ - c * (Real.log R₀ - Real.log η - 1 + η / R₀) := by
    filter_upwards [Ioo_mem_nhdsGT hR₀_pos] with η ⟨hη_pos, hη_lt⟩
    have hη_le : η ≤ R₀ := hη_lt.le
    have hne : ∀ s ∈ Icc η R₀, s ≠ 0 := fun s hs ↦ (hη_pos.trans_le hs.1).ne'
    have hode' := hode
    rw [isSimilarityOdeSol_iff] at hode'
    have hint_g := integral_g_div_sq hode' hg_diff.continuous.continuousOn
      (fun s hs ↦ hne s hs) hη_le hne
    have hint_const := integral_const_div_sq hη_le hne (g η)
    rw [isSimilarityOdeSolOn_iff] at hode'
    have hfη_eq : f η - η * deriv f η = g η := (hode' η hη_pos.ne').2.2.2.1
    have hsub_int : ∫ s in η..R₀, (g η - g s) / s ^ 2 =
        (∫ s in η..R₀, g η / s ^ 2) - ∫ s in η..R₀, g s / s ^ 2 := by
      have hc1 : ContinuousOn (fun s ↦ g η / s ^ 2) (Icc η R₀) :=
        continuousOn_const.div (continuous_pow 2).continuousOn fun s hs ↦ pow_ne_zero 2 (hne s hs)
      have hc2 : ContinuousOn (fun s ↦ g s / s ^ 2) (Icc η R₀) :=
        hg_diff.continuous.continuousOn.div (continuous_pow 2).continuousOn
          fun s hs ↦ pow_ne_zero 2 (hne s hs)
      rw [← intervalIntegral.integral_sub (hc1.intervalIntegrable_of_Icc hη_le)
        (hc2.intervalIntegrable_of_Icc hη_le)]
      congr 1 with s; ring
    have heq_f' : -deriv f η = (g η - f R₀) / R₀ + ∫ s in η..R₀, (g η - g s) / s ^ 2 := by
      rw [hsub_int, hint_const, hint_g]
      have hdiv_f : -deriv f η = (g η - f η) / η := by field_simp [hη_pos.ne']; linarith
      rw [hdiv_f]; field_simp [hη_pos.ne', hR₀_pos.ne']; ring
    have hint_ker : ∫ s in η..R₀, c * (1 / s - η / s ^ 2) =
        c * (Real.log R₀ - Real.log η - 1 + η / R₀) := by
      have hderiv : ∀ s ∈ uIcc η R₀,
          HasDerivAt (fun x ↦ c * (Real.log x + η / x)) (c * (1 / s - η / s ^ 2)) s := fun s hs ↦ by
        rw [uIcc_of_le hη_le] at hs
        have hd_sum := (Real.hasDerivAt_log (hne s hs)).fun_add
          ((hasDerivAt_inv (hne s hs)).const_mul η)
        refine (hd_sum.const_mul c).congr_of_eventuallyEq
          (Eventually.of_forall fun x ↦ by rw [div_eq_mul_inv]) |>.congr_deriv ?_
        field_simp [hne s hs]; ring
      have hcont : ContinuousOn (fun s ↦ c * (1 / s - η / s ^ 2)) (Icc η R₀) :=
        continuousOn_const.mul ((continuousOn_const.div continuousOn_id hne).sub
          (continuousOn_const.div (continuous_pow 2).continuousOn
            fun s hs ↦ pow_ne_zero 2 (hne s hs)))
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (hcont.intervalIntegrable_of_Icc hη_le)]
      field_simp [hη_pos.ne', hR₀_pos.ne']; ring
    have hker_ge : c * (Real.log R₀ - Real.log η - 1 + η / R₀) ≤
        ∫ s in η..R₀, (g η - g s) / s ^ 2 := by
      rw [← hint_ker]
      refine intervalIntegral.integral_mono_on hη_le
        ((continuousOn_const.mul ((continuousOn_const.div continuousOn_id hne).sub
          (continuousOn_const.div (continuous_pow 2).continuousOn
            fun s hs ↦ pow_ne_zero 2 (hne s hs)))).intervalIntegrable_of_Icc hη_le)
        (((continuousOn_const.sub hg_diff.continuous.continuousOn).div
          (continuous_pow 2).continuousOn
          fun s hs ↦ pow_ne_zero 2 (hne s hs)).intervalIntegrable_of_Icc hη_le)
        fun s hs ↦ ?_
      have hmvt := (convex_Icc η s).image_sub_le_mul_sub_of_deriv_le hg_diff.continuous.continuousOn
        hg_diff.differentiableOn (fun x hx ↦ by
          have hx' := interior_subset hx
          exact hdg_le x ⟨hη_pos.le.trans hx'.1, hx'.2.trans hs.2⟩)
        η (left_mem_Icc.mpr hs.1) s (right_mem_Icc.mpr hs.1) hs.1
      have hdiv := div_le_div_of_nonneg_right (by linarith : c * (s - η) ≤ g η - g s) (sq_nonneg s)
      have halg : c * (1 / s - η / s ^ 2) = c * (s - η) / s ^ 2 := by
        field_simp [(hη_pos.trans_le hs.1).ne']
      linarith
    have hrem : (ε - 1) / R₀ ≤ (g η - f R₀) / R₀ :=
      div_le_div_of_nonneg_right (by linarith [(hrange η).1, hf_lt1]) hR₀_pos.le
    have hneg_rem : -((ε - 1) / R₀) = (1 - ε) / R₀ := by ring
    linarith
  have hrhs_lim : Tendsto
      (fun η : ℝ ↦ (1 - ε) / R₀ - c * (Real.log R₀ - Real.log η - 1 + η / R₀))
      (𝓝[>] 0) atBot := by
    have h1 : Tendsto (fun η : ℝ ↦ Real.log R₀ - Real.log η) (𝓝[>] 0) atTop := by
      simpa only [Function.comp_def, sub_eq_add_neg] using
        tendsto_atTop_add_const_left (𝓝[>] 0) (Real.log R₀)
          (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
    have h2 : Tendsto (fun η : ℝ ↦ -1 + η / R₀) (𝓝[>] 0) (𝓝 (-1 + 0 / R₀)) :=
      tendsto_const_nhds.add ((tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi 0))).div_const R₀)
    have hinner : Tendsto (fun η : ℝ ↦ Real.log R₀ - Real.log η - 1 + η / R₀) (𝓝[>] 0) atTop :=
      (h1.atTop_add h2).congr fun η ↦ by ring
    have hmul := tendsto_neg_atTop_atBot.comp (hinner.const_mul_atTop hc_pos)
    have hadd := tendsto_atBot_add_const_left (𝓝[>] 0) ((1 - ε) / R₀) hmul
    exact hadd.congr fun η ↦ by simp [sub_eq_add_neg]
  exact tendsto_atBot_mono' (𝓝[>] 0) hbound hrhs_lim

/-- Far-field decay of `deriv f`: `Tendsto (deriv f) atTop (𝓝 0)`. -/
theorem similarity_tendsto_deriv_f_atTop {f g : ℝ → ℝ} {ε : ℝ}
    (hode : IsSimilarityOdeSol f g) (hff : HasSimilarityFarField f g ε) :
    Tendsto (deriv f) atTop (𝓝 0) := by
  rw [hasSimilarityFarField_iff] at hff
  rw [isSimilarityOdeSol_iff, isSimilarityOdeSolOn_iff] at hode
  have hlim : Tendsto (fun η : ℝ ↦ (f η - g η) * η⁻¹) atTop (𝓝 ((ε - ε) * 0)) :=
    (hff.2.2.1.sub hff.2.2.2).mul tendsto_inv_atTop_zero
  rw [sub_self, zero_mul] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with η (hη : 0 < η)
  obtain ⟨_, _, _, heq1, _⟩ := hode η hη.ne'
  rw [← div_eq_mul_inv]; field_simp [hη.ne']; linarith

/-- Far-field decay of `deriv g` when `0 < ε`: `Tendsto (deriv g) atTop (𝓝 0)`. -/
theorem similarity_tendsto_deriv_g_atTop {f g : ℝ → ℝ} {ε : ℝ}
    (hode : IsSimilarityOdeSol f g) (hf_cont : Continuous f) (hf_pos : ∀ η, 0 < f η)
    (hg_diff : Differentiable ℝ g) (hg'_cont : Continuous (deriv g))
    (hff : HasSimilarityFarField f g ε) (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    Tendsto (deriv g) atTop (𝓝 0) := by
  have hflux := similarity_flux_eq_mul_exp hode hf_cont hf_pos hg'_cont
  obtain ⟨_, hanti_f, _⟩ :=
    similarity_strictAnti_f hode hf_cont hf_pos hg_diff hg'_cont hff hε₁
  have hf_lt1 : ∀ η > 0, f η < 1 := fun η hη ↦ by
    rw [hasSimilarityFarField_iff] at hff
    have hle : f (-1) ≤ 1 := ge_of_tendsto hff.1 (by
      filter_upwards [eventually_le_atBot (-1 : ℝ)] with ξ hξ; exact hanti_f.antitone hξ)
    linarith [hanti_f (by linarith : (-1 : ℝ) < η)]
  have hmaj : Tendsto (fun η : ℝ ↦ (|f 0 * deriv g 0| / ε) * Real.exp (-(η ^ 2 / 2)))
      atTop (𝓝 0) := by
    have hsq : Tendsto (fun η : ℝ ↦ -(η ^ 2 / 2)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp
        ((tendsto_pow_atTop (α := ℝ) (n := 2) (by norm_num)).atTop_div_const (by norm_num))
    simpa only [Function.comp_def, mul_zero] using
      tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hsq)
  refine squeeze_zero_norm' ?_ hmaj
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with η (hη : 0 < η)
  have hf_ε : ε < f η :=
    (similarity_f_lt_g_pos hode hf_cont hf_pos hg_diff hg'_cont hff hε₁ hη).1
  have hQ_ge : η ^ 2 / 2 ≤ ∫ s in (0 : ℝ)..η, s / f s := by
    have hint_id : ∫ s in (0 : ℝ)..η, s = η ^ 2 / 2 := by
      have hd : ∀ s ∈ uIcc (0 : ℝ) η, HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) s s := fun s _ ↦ by
        simpa only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] using
          ((hasDerivAt_pow 2 s).div_const 2).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (continuous_id.intervalIntegrable 0 η)]
      norm_num
    rw [← hint_id]
    refine intervalIntegral.integral_mono_on hη.le (continuous_id.intervalIntegrable 0 η)
      ((continuous_id.div hf_cont fun s ↦ (hf_pos s).ne').intervalIntegrable 0 η) fun s hs ↦ ?_
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · simp
    · exact (le_div_iff₀ (hf_pos s)).mpr (mul_le_of_le_one_right hs.1 (hf_lt1 s hs_pos).le)
  have hdg_eq : deriv g η = (f 0 * deriv g 0) * Real.exp (-(∫ s in (0 : ℝ)..η, s / f s)) / f η :=
    eq_div_of_mul_eq (hf_pos η).ne' (by linarith [hflux η])
  rw [hdg_eq, norm_div, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_nonneg _),
    Real.norm_of_nonneg (hf_pos η).le]
  calc |f 0 * deriv g 0| * Real.exp (-(∫ s in (0 : ℝ)..η, s / f s)) / f η
    _ ≤ |f 0 * deriv g 0| * Real.exp (-(η ^ 2 / 2)) / f η :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (neg_le_neg hQ_ge)) (abs_nonneg _)) (hf_pos η).le
    _ ≤ |f 0 * deriv g 0| * Real.exp (-(η ^ 2 / 2)) / ε :=
      div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg _) (Real.exp_nonneg _)) hε₀ hf_ε.le
    _ = |f 0 * deriv g 0| / ε * Real.exp (-(η ^ 2 / 2)) := by ring

/-- Existence of the steepest-slope apparent interface `ηStar > 0` when `0 < ε < 1`:
`deriv g` attains its minimum on `(0, ∞)` at some `ηStar > 0`, where `deriv (deriv g) ηStar = 0`,
`deriv f ηStar = -ηStar`, and `ηStar ^ 2 = g ηStar - f ηStar`. -/
theorem similarity_exists_apparentInterface {f g : ℝ → ℝ} {ε : ℝ}
    (hode : IsSimilarityOdeSol f g) (hf_cont : Continuous f) (hf_pos : ∀ η, 0 < f η)
    (hg_diff : Differentiable ℝ g) (hg'_cont : Continuous (deriv g))
    (hg'_diff : DifferentiableOn ℝ (deriv g) ({0}ᶜ))
    (hff : HasSimilarityFarField f g ε) (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    ∃ ηStar > 0, IsMinOn (deriv g) (Ioi 0) ηStar ∧
      deriv (deriv g) ηStar = 0 ∧ deriv f ηStar = -ηStar ∧ ηStar ^ 2 = g ηStar - f ηStar := by
  obtain ⟨hg'_neg, _, _, _, _⟩ :=
    similarity_strictAnti_g hode hf_cont hf_pos hg_diff hg'_cont hff hε₁
  have hf'_bot :=
    similarity_tendsto_deriv_f_nhdsGT_zero hode hf_cont hf_pos hg_diff hg'_cont hff hε₁
  have hg'_top :=
    similarity_tendsto_deriv_g_atTop hode hf_cont hf_pos hg_diff hg'_cont hff hε₀ hε₁
  have hd0_neg : deriv g 0 < 0 := hg'_neg 0
  obtain ⟨R₀, hR₀⟩ :=
    eventually_atTop.mp (hg'_top.eventually (Ioi_mem_nhds (by linarith : deriv g 0 / 2 < 0)))
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have hR_ge : ∀ η ≥ R, deriv g 0 / 2 < deriv g η := fun η hη ↦ hR₀ η ((le_max_left R₀ 1).trans hη)
  obtain ⟨ηStar, hηStar_mem, hηStar_min⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hR_pos.le) hg'_cont.continuousOn
  have hsum_bot : Tendsto (fun η : ℝ ↦ deriv f η + η) (𝓝[>] 0) atBot :=
    hf'_bot.atBot_add (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
  have hneg_ev : ∀ᶠ η in 𝓝[>] (0 : ℝ), deriv f η + η < 0 := hsum_bot (eventually_lt_atBot 0)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hneg_ev
  obtain ⟨δ, hδ_pos, hδ⟩ := hneg_ev
  let η₁ : ℝ := min (δ / 2) (R / 2)
  have hη₁_pos : 0 < η₁ := lt_min (by positivity) (by positivity)
  have hanti_g' : StrictAntiOn (deriv g) (Icc 0 η₁) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 η₁) hg'_cont.continuousOn fun x hx ↦ ?_
    rw [interior_Icc] at hx
    have hx_dist : dist x 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hx.1]
      exact hx.2.trans_le ((min_le_left _ _).trans (by linarith))
    have hsum_neg : deriv f x + x < 0 := hδ hx_dist hx.1
    have hprod_neg : f x * deriv (deriv g) x < 0 := by
      rw [similarity_f_mul_deriv2_g hode hg'_diff hx.1.ne']
      exact mul_neg_of_pos_of_neg (by linarith) (hg'_neg x)
    exact neg_of_mul_neg_right hprod_neg (hf_pos x).le
  have hmin_lt0 : deriv g ηStar < deriv g 0 :=
    (hηStar_min ⟨hη₁_pos.le, (min_le_right _ _).trans (by linarith)⟩).trans_lt
      (hanti_g' (left_mem_Icc.mpr hη₁_pos.le) (right_mem_Icc.mpr hη₁_pos.le) hη₁_pos)
  have hηStar_pos : 0 < ηStar := by
    rcases eq_or_lt_of_le hηStar_mem.1 with h0 | hpos
    · rw [← h0] at hmin_lt0; exact absurd hmin_lt0 (lt_irrefl _)
    · exact hpos
  have hmin_Ioi : IsMinOn (deriv g) (Ioi 0) ηStar := fun η (hη : 0 < η) ↦ by
    rcases le_or_gt η R with hle | hgt
    · exact hηStar_min ⟨hη.le, hle⟩
    · have h1 : deriv g 0 / 2 < deriv g η := hR_ge η hgt.le
      have h2 : deriv g ηStar ≤ deriv g 0 := hηStar_min (left_mem_Icc.mpr hR_pos.le)
      have h3 : deriv g 0 < deriv g 0 / 2 := by linarith [hd0_neg]
      exact (h2.trans_lt (h3.trans h1)).le
  have hloc : IsLocalMin (deriv g) ηStar :=
    Filter.eventually_of_mem (Ioi_mem_nhds hηStar_pos) fun η hη ↦ hmin_Ioi hη
  have hd2_zero : deriv (deriv g) ηStar = 0 := hloc.deriv_eq_zero
  have hid := similarity_f_mul_deriv2_g hode hg'_diff hηStar_pos.ne'
  rw [hd2_zero, mul_zero] at hid
  have hf'_eq : deriv f ηStar = -ηStar := by
    rcases mul_eq_zero.mp hid.symm with hneg | hdg0
    · linarith
    · exact absurd hdg0 (hg'_neg ηStar).ne
  have hode' := hode
  rw [isSimilarityOdeSol_iff, isSimilarityOdeSolOn_iff] at hode'
  have heq1 : f ηStar - ηStar * deriv f ηStar = g ηStar :=
    (hode' ηStar hηStar_pos.ne').2.2.2.1
  rw [hf'_eq] at heq1
  exact ⟨ηStar, hηStar_pos, hmin_Ioi, hd2_zero, hf'_eq, by linarith⟩

/-- Central non-existence theorem: for any `η₀ > 0`, there does not exist a positive similarity
solution `(f, g)` on `(0, η₀)` such that both `f(η) → 0` and `g(η) → 0` as `η → η₀⁻`. Thus the
idealized cross-diffusion PDE admits no self-similar solution with a positive-speed moving
interface. -/
theorem no_positive_moving_interface {η₀ : ℝ} (hη₀ : 0 < η₀) :
    ¬ ∃ f g : ℝ → ℝ,
      IsSimilarityOdeSolOn f g (Ioo 0 η₀) ∧
        (∀ η ∈ Ioo 0 η₀, 0 < f η ∧ 0 < g η) ∧
        Tendsto f (𝓝[<] η₀) (𝓝 0) ∧
        Tendsto g (𝓝[<] η₀) (𝓝 0) := by
  rintro ⟨f, g, hode, hpos, hf_lim, hg_lim⟩
  have hf_cont : ContinuousOn f (Ioo 0 η₀) := fun η hη ↦
    (hode η hη).1.continuousAt.continuousWithinAt
  have hg_cont : ContinuousOn g (Ioo 0 η₀) := fun η hη ↦
    (hode η hη).2.1.continuousAt.continuousWithinAt
  let h : ℝ → ℝ := fun s ↦ f s * deriv g s
  have hh_cont : ContinuousOn h (Ioo 0 η₀) := fun η hη ↦
    (hode η hη).2.2.1.continuousAt.continuousWithinAt
  have hg'_cont : ContinuousOn (deriv g) (Ioo 0 η₀) :=
    (hh_cont.div hf_cont fun η hη ↦ (hpos η hη).1.ne').congr fun η hη ↦ by
      dsimp [h]; field_simp [(hpos η hη).1.ne']
  let η₁ : ℝ := η₀ / 2
  have hη₁ : η₁ ∈ Ioo 0 η₀ := ⟨by dsimp [η₁]; positivity, by dsimp [η₁]; linarith⟩
  let q : ℝ → ℝ := fun s ↦ s / f s
  let Q : ℝ → ℝ := fun η ↦ ∫ s in η₁..η, q s
  have hq_cont : ContinuousOn q (Ioo 0 η₀) :=
    continuousOn_id.div hf_cont fun s hs ↦ (hpos s hs).1.ne'
  have hQ_deriv : ∀ η ∈ Ioo 0 η₀, HasDerivAt Q (q η) η := fun η hη ↦
    (intervalIntegral.integral_hasStrictDerivAt_right
      ((hq_cont.mono ((convex_Ioo 0 η₀).ordConnected.uIcc_subset hη₁ hη)).intervalIntegrable)
      (hq_cont.stronglyMeasurableAtFilter isOpen_Ioo η hη)
      (hq_cont.continuousAt (isOpen_Ioo.mem_nhds hη))).hasDerivAt
  let Φ : ℝ → ℝ := fun η ↦ h η * Real.exp (Q η)
  have hΦ_deriv : ∀ η ∈ Ioo 0 η₀, HasDerivAt Φ 0 η := fun η hη ↦ by
    obtain ⟨_, _, hfg_d, _, heq2⟩ := hode η hη
    refine (hfg_d.hasDerivAt.mul (hQ_deriv η hη).exp).congr_deriv ?_
    rw [← heq2]; dsimp [h, q]; field_simp [(hpos η hη).1.ne']; ring
  have hh_eq : ∀ η ∈ Ioo 0 η₀, h η = h η₁ * Real.exp (-Q η) := fun η hη ↦ by
    have heq := isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo 0 η₀).isPreconnected
      (fun x hx ↦ (hΦ_deriv x hx).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ (hΦ_deriv x hx).deriv) hη hη₁
    have hQ1 : Q η₁ = 0 := by simp [Q]
    have hΦη : h η * Real.exp (Q η) = h η₁ := by simpa [Φ, hQ1] using heq
    rw [← hΦη, Real.exp_neg, mul_assoc, mul_inv_cancel₀ (Real.exp_pos _).ne', mul_one]
  have hh₁_neg : h η₁ < 0 := by
    rcases lt_trichotomy (h η₁) 0 with hlt | heq | hgt
    · exact hlt
    · exfalso
      have hg'_zero : ∀ η ∈ Ioo 0 η₀, deriv g η = 0 := fun η hη ↦ by
        have h1 := hh_eq η hη; rw [heq, zero_mul] at h1
        exact (mul_eq_zero.mp h1).resolve_left (hpos η hη).1.ne'
      have hg_const : ∀ η ∈ Ioo 0 η₀, g η = g η₁ := fun η hη ↦
        isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo 0 η₀).isPreconnected
          (fun x hx ↦ (hode x hx).2.1.differentiableWithinAt) hg'_zero hη hη₁
      have hlim_c : Tendsto g (𝓝[<] η₀) (𝓝 (g η₁)) := tendsto_const_nhds.congr' (by
        filter_upwards [Ioo_mem_nhdsLT hη₀] with η hη; exact (hg_const η hη).symm)
      linarith [(hpos η₁ hη₁).2, tendsto_nhds_unique hlim_c hg_lim]
    · exfalso
      have hmono : StrictMonoOn g (Ioo 0 η₀) :=
        strictMonoOn_of_deriv_pos (convex_Ioo 0 η₀) hg_cont fun x hx ↦ by
          rw [interior_Ioo] at hx
          have hpos_rhs : 0 < h η₁ * Real.exp (-Q x) := mul_pos hgt (Real.exp_pos _)
          rw [← hh_eq x hx] at hpos_rhs
          exact pos_of_mul_pos_right hpos_rhs (hpos x hx).1.le
      have hle0 : g η₁ ≤ 0 := ge_of_tendsto hg_lim (by
        filter_upwards [Ioo_mem_nhdsLT hη₁.2] with η hη
        exact (hmono hη₁ ⟨hη₁.1.trans hη.1, hη.2⟩ hη.1).le)
      linarith [(hpos η₁ hη₁).2]
  have hg'_neg : ∀ η ∈ Ioo 0 η₀, deriv g η < 0 := fun η hη ↦ by
    have hneg_rhs : h η₁ * Real.exp (-Q η) < 0 := mul_neg_of_neg_of_pos hh₁_neg (Real.exp_pos _)
    rw [← hh_eq η hη] at hneg_rhs
    exact neg_of_mul_neg_right hneg_rhs (hpos η hη).1.le
  have hanti_g : StrictAntiOn g (Ioo 0 η₀) :=
    strictAntiOn_of_deriv_neg (convex_Ioo 0 η₀) hg_cont fun x hx ↦ by
      rw [interior_Ioo] at hx; exact hg'_neg x hx
  have hf_le_g : ∀ η ∈ Ioo 0 η₀, f η ≤ (η₀ - η) / η₀ * g η := by
    intro η hη
    have hbound : ∀ᶠ b in 𝓝[<] η₀, f η / η - f b / b ≤ g η * (η⁻¹ - b⁻¹) := by
      filter_upwards [Ioo_mem_nhdsLT hη.2] with b hb
      have hsub : Icc η b ⊆ Ioo 0 η₀ := fun s hs ↦ ⟨hη.1.trans_le hs.1, hs.2.trans_lt hb.2⟩
      have hne : ∀ s ∈ Icc η b, s ≠ 0 := fun s hs ↦ (hsub hs).1.ne'
      have hint := integral_g_div_sq hode (hg_cont.mono hsub) hsub hb.1.le hne
      have hint_c := integral_const_div_sq hb.1.le hne (g η)
      have hmono_int : ∫ s in η..b, g s / s ^ 2 ≤ ∫ s in η..b, g η / s ^ 2 :=
        intervalIntegral.integral_mono_on hb.1.le
          (((hg_cont.mono hsub).div (continuous_pow 2).continuousOn
            fun s hs ↦ pow_ne_zero 2 (hne s hs)).intervalIntegrable_of_Icc hb.1.le)
          ((continuousOn_const.div (continuous_pow 2).continuousOn
            fun s hs ↦ pow_ne_zero 2 (hne s hs)).intervalIntegrable_of_Icc hb.1.le)
          fun s hs ↦ div_le_div_of_nonneg_right (hanti_g.antitoneOn hη (hsub hs) hs.1) (sq_nonneg s)
      linarith
    have hid : Tendsto (fun b : ℝ ↦ b) (𝓝[<] η₀) (𝓝 η₀) :=
      tendsto_id.mono_left (nhdsWithin_le_nhds (s := Iio η₀))
    have hlhs : Tendsto (fun b : ℝ ↦ f η / η - f b / b) (𝓝[<] η₀) (𝓝 (f η / η)) := by
      have hdiv : Tendsto (fun b : ℝ ↦ f b / b) (𝓝[<] η₀) (𝓝 (0 / η₀)) :=
        hf_lim.div hid hη₀.ne'
      rw [zero_div] at hdiv
      simpa only [sub_zero] using (tendsto_const_nhds (x := f η / η)).sub hdiv
    have hrhs : Tendsto (fun b : ℝ ↦ g η * (η⁻¹ - b⁻¹)) (𝓝[<] η₀) (𝓝 (g η * (η⁻¹ - η₀⁻¹))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.sub (hid.inv₀ hη₀.ne'))
    have hmul := mul_le_mul_of_nonneg_left (le_of_tendsto_of_tendsto hlhs hrhs hbound) hη.1.le
    have h1 : η * (f η / η) = f η := by field_simp [hη.1.ne']
    have h2 : η * (g η * (η⁻¹ - η₀⁻¹)) = (η₀ - η) / η₀ * g η := by
      field_simp [hη.1.ne', hη₀.ne']
    linarith
  have hflux_ge : ∀ η ∈ Ioo 0 η₀, η * g η ≤ -h η := by
    intro η hη
    have hbound : ∀ᶠ b in 𝓝[<] η₀, η * (g η - g b) ≤ -h η := by
      filter_upwards [Ioo_mem_nhdsLT hη.2] with b hb
      have hsub : Icc η b ⊆ Ioo 0 η₀ := fun s hs ↦ ⟨hη.1.trans_le hs.1, hs.2.trans_lt hb.2⟩
      have hd_h : ∀ s ∈ uIcc η b, HasDerivAt h (-(s * deriv g s)) s := fun s hs ↦ by
        rw [uIcc_of_le hb.1.le] at hs
        obtain ⟨_, _, hfg_d, _, heq2⟩ := hode s (hsub hs)
        exact hfg_d.hasDerivAt.congr_deriv heq2.symm
      have hd_g : ∀ s ∈ uIcc η b, HasDerivAt (fun x ↦ -(η * g x)) (-(η * deriv g s)) s :=
        fun s hs ↦ by
          rw [uIcc_of_le hb.1.le] at hs
          exact ((hode s (hsub hs)).2.1.hasDerivAt.const_mul η).neg
      have hc_h : ContinuousOn (fun s ↦ -(s * deriv g s)) (Icc η b) :=
        (continuousOn_id.mul (hg'_cont.mono hsub)).neg
      have hc_g : ContinuousOn (fun s ↦ -(η * deriv g s)) (Icc η b) :=
        (continuousOn_const.mul (hg'_cont.mono hsub)).neg
      have hint_h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_h
        (hc_h.intervalIntegrable_of_Icc hb.1.le)
      have hint_g := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_g
        (hc_g.intervalIntegrable_of_Icc hb.1.le)
      have hmono_int : ∫ s in η..b, -(η * deriv g s) ≤ ∫ s in η..b, -(s * deriv g s) :=
        intervalIntegral.integral_mono_on hb.1.le
          (hc_g.intervalIntegrable_of_Icc hb.1.le) (hc_h.intervalIntegrable_of_Icc hb.1.le)
          fun s hs ↦ by nlinarith [hs.1, (hg'_neg s (hsub hs)).le]
      have hb' : b ∈ Ioo 0 η₀ := ⟨hη.1.trans hb.1, hb.2⟩
      have hb_neg : h b < 0 := mul_neg_of_pos_of_neg (hpos b hb').1 (hg'_neg b hb')
      linarith
    have hlhs : Tendsto (fun b : ℝ ↦ η * (g η - g b)) (𝓝[<] η₀) (𝓝 (η * g η)) := by
      simpa only [sub_zero] using tendsto_const_nhds.mul (tendsto_const_nhds.sub hg_lim)
    exact le_of_tendsto hlhs hbound
  have hderiv_bound : ∀ η ∈ Ioo 0 η₀, η * η₀ / (η₀ - η) ≤ -deriv g η := fun η hη ↦ by
    have hdg_pos : 0 < -deriv g η := neg_pos.mpr (hg'_neg η hη)
    have h4 : η * g η ≤ ((η₀ - η) / η₀ * g η) * (-deriv g η) := by
      have h1 := hflux_ge η hη
      have h2 : -h η = f η * (-deriv g η) := by dsimp [h]; ring
      linarith [mul_le_mul_of_nonneg_right (hf_le_g η hη) hdg_pos.le]
    have h4mul := mul_le_mul_of_nonneg_right h4 hη₀.le
    have hcancel : ((η₀ - η) / η₀ * g η) * (-deriv g η) * η₀ =
        g η * ((η₀ - η) * (-deriv g η)) := by
      field_simp [hη₀.ne']
    rw [hcancel] at h4mul
    have hg_pos : 0 < g η := (hpos η hη).2
    rw [div_le_iff₀ (sub_pos.mpr hη.2)]
    nlinarith
  have hlog_bound : ∀ b ∈ Ioo η₁ η₀,
      η₁ * η₀ * (Real.log (η₀ - η₁) - Real.log (η₀ - b)) < g η₁ := fun b hb ↦ by
    have hsub : Icc η₁ b ⊆ Ioo 0 η₀ := fun s hs ↦ ⟨hη₁.1.trans_le hs.1, hs.2.trans_lt hb.2⟩
    have hd_log : ∀ s ∈ uIcc η₁ b,
        HasDerivAt (fun x ↦ -(η₁ * η₀ * Real.log (η₀ - x))) (η₁ * η₀ / (η₀ - s)) s := fun s hs ↦ by
      rw [uIcc_of_le hb.1.le] at hs
      have hs_lt : η₀ - s ≠ 0 := (sub_pos.mpr (hsub hs).2).ne'
      have hsub_d : HasDerivAt (fun x ↦ η₀ - x) (-1) s :=
        ((hasDerivAt_const s η₀).fun_sub (hasDerivAt_id' s)).congr_deriv (by ring)
      refine (((Real.hasDerivAt_log hs_lt).comp s hsub_d).const_mul (η₁ * η₀)).neg.congr_deriv ?_
      field_simp [hs_lt]
    have hc_log : ContinuousOn (fun s ↦ η₁ * η₀ / (η₀ - s)) (Icc η₁ b) :=
      continuousOn_const.div (continuousOn_const.sub continuousOn_id)
        fun s hs ↦ (sub_pos.mpr (hsub hs).2).ne'
    have hint_log := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_log
      (hc_log.intervalIntegrable_of_Icc hb.1.le)
    have hd_g : ∀ s ∈ uIcc η₁ b, HasDerivAt (fun x ↦ -g x) (-deriv g s) s := fun s hs ↦ by
      rw [uIcc_of_le hb.1.le] at hs; exact (hode s (hsub hs)).2.1.hasDerivAt.neg
    have hc_g : ContinuousOn (fun s ↦ -deriv g s) (Icc η₁ b) := (hg'_cont.mono hsub).neg
    have hint_g := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_g
      (hc_g.intervalIntegrable_of_Icc hb.1.le)
    have hmono_int : ∫ s in η₁..b, η₁ * η₀ / (η₀ - s) ≤ ∫ s in η₁..b, -deriv g s :=
      intervalIntegral.integral_mono_on hb.1.le (hc_log.intervalIntegrable_of_Icc hb.1.le)
        (hc_g.intervalIntegrable_of_Icc hb.1.le) fun s hs ↦
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hs.1 hη₀.le)
          (sub_pos.mpr (hsub hs).2).le).trans (hderiv_bound s (hsub hs))
    rw [hint_log, hint_g] at hmono_int
    have hdist : η₁ * η₀ * (Real.log (η₀ - η₁) - Real.log (η₀ - b)) =
        -(η₁ * η₀ * Real.log (η₀ - b)) - -(η₁ * η₀ * Real.log (η₀ - η₁)) := by ring
    have hgb_pos : 0 < g b := (hpos b ⟨hη₁.1.trans hb.1, hb.2⟩).2
    linarith
  have hdiverge : Tendsto
      (fun b : ℝ ↦ η₁ * η₀ * (Real.log (η₀ - η₁) - Real.log (η₀ - b))) (𝓝[<] η₀) atTop := by
    have hsub_lim : Tendsto (fun b : ℝ ↦ η₀ - b) (𝓝[<] η₀) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨by
        have hid : Tendsto (fun b : ℝ ↦ b) (𝓝[<] η₀) (𝓝 η₀) :=
          tendsto_id.mono_left (nhdsWithin_le_nhds (s := Iio η₀))
        simpa only [sub_self] using (tendsto_const_nhds (x := η₀)).sub hid,
        by filter_upwards [self_mem_nhdsWithin] with b (hb : b < η₀); exact sub_pos.mpr hb⟩
    have hdiff_top : Tendsto (fun b : ℝ ↦ Real.log (η₀ - η₁) - Real.log (η₀ - b))
        (𝓝[<] η₀) atTop := by
      have h1 := tendsto_atTop_add_const_left (𝓝[<] η₀) (Real.log (η₀ - η₁))
        (tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hsub_lim))
      exact h1.congr fun b ↦ by simp [Function.comp_def, sub_eq_add_neg]
    exact hdiff_top.const_mul_atTop (mul_pos hη₁.1 hη₀)
  have hev_gt : ∀ᶠ b in 𝓝[<] η₀,
      g η₁ < η₁ * η₀ * (Real.log (η₀ - η₁) - Real.log (η₀ - b)) :=
    hdiverge.eventually (eventually_gt_atTop (g η₁))
  obtain ⟨b, hb_gt, hb_mem⟩ := (hev_gt.and (Ioo_mem_nhdsLT hη₁.2)).exists
  exact absurd (hlog_bound b hb_mem) (not_lt.mpr hb_gt.le)

/-- PDE-level consequence of `no_positive_moving_interface`: for any `η₀ > 0` and `x₀ : ℝ`,
there is no self-similar solution `(u(x, t) = t f((x - x₀)/t), v(x, t) = g((x - x₀)/t))` of the
idealized cross-diffusion PDE on `{0 < t ∧ (x - x₀)/t ∈ (0, η₀)}` that remains positive there
and vanishes as `x → (x₀ + η₀ t)⁻`. -/
theorem no_positive_moving_interface_pde {η₀ : ℝ} (hη₀ : 0 < η₀) (x₀ : ℝ) :
    ¬ ∃ f g : ℝ → ℝ,
      IsIdealizedCrossDiffusionSol (fun x t ↦ t * f ((x - x₀) / t))
          (fun x t ↦ g ((x - x₀) / t)) {p | 0 < p.2 ∧ (p.1 - x₀) / p.2 ∈ Ioo 0 η₀} ∧
        (∀ η ∈ Ioo 0 η₀, 0 < f η ∧ 0 < g η) ∧
        (∀ t > 0, Tendsto (fun x ↦ t * f ((x - x₀) / t)) (𝓝[<] (x₀ + η₀ * t)) (𝓝 0)) ∧
        (∀ t > 0, Tendsto (fun x ↦ g ((x - x₀) / t)) (𝓝[<] (x₀ + η₀ * t)) (𝓝 0)) := by
  rintro ⟨f, g, hpde, hpos, hf_t, hg_t⟩
  have hode := (isIdealizedCrossDiffusionSol_similarity_iff isOpen_Ioo (by simp) x₀).mp hpde
  have hmap : Tendsto (fun η : ℝ ↦ x₀ + η * 1) (𝓝[<] η₀) (𝓝[<] (x₀ + η₀ * 1)) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      have hid : Tendsto (fun η : ℝ ↦ η) (𝓝[<] η₀) (𝓝 η₀) :=
        tendsto_id.mono_left (nhdsWithin_le_nhds (s := Iio η₀))
      simpa only [mul_one] using (tendsto_const_nhds (x := x₀)).add hid,
      by filter_upwards [self_mem_nhdsWithin] with η (hη : η < η₀)
         simpa only [mul_one, mem_Iio] using add_lt_add_right hη x₀⟩
  exact no_positive_moving_interface hη₀ ⟨f, g, hode, hpos,
    ((hf_t 1 zero_lt_one).comp hmap).congr fun η ↦ by simp,
    ((hg_t 1 zero_lt_one).comp hmap).congr fun η ↦ by simp⟩

end QualitativeAndNoMovingInterface

end

end Papers.arxiv_2606_15228
