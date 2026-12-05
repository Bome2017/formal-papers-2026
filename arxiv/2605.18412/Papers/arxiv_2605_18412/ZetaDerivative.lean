module

/- Source paper provenance (adapted work):
Krzysztof Piejko, Janusz Sokół, and Katarzyna Trąbka-Więcław,
"Hadamard product of convex functions and Jackson operator", arXiv:2605.18412 (2026-05-18),
https://arxiv.org/abs/2605.18412. Dedicated to the public domain under Creative Commons CC0 1.0
Universal (https://creativecommons.org/publicdomain/zero/1.0/; legalcode:
https://creativecommons.org/publicdomain/zero/1.0/legalcode), provided without warranties
(CC0 1.0 Section 4(b)). Modifications: AI-generated Lean 4 formalization adapted from the source
preprint; no endorsement by the original authors is implied. See Papers/arxiv-2605.18412/README.md.
-/

public import Papers.arxiv_2605_18412.HadamardKernel

import PaperLib.Analysis.UnivalentFunctions.CloseToConvex
import PaperLib.Analysis.UnivalentFunctions.Convexity
import PaperLib.Analysis.UnivalentFunctions.Starlike
import Mathlib.Analysis.Complex.RemovableSingularity
import TauCeti.Analysis.Analytic.OfScalars

/-!
# The $\zeta$-Derivative Operator, Noshiro–Warschawski Failure, and $\mathcal{R}(\zeta, \alpha)$

Formalizes the second half of Section 2 of Piejko, Sokół, and Trąbka-Więcław (`arXiv:2605.18412`):
- the $\zeta$-derivative operator $\mathrm{d}_\zeta f(z) = \mathrm{dslope}(f \odot h_\zeta, 0)(z)$,
  its Taylor expansion $\sum_{n \ge 0} [n + 1]_\zeta a_{n + 1} z^n$, difference-quotient formula,
  specialization to `deriv f` at $\zeta = 1$ and to `QCalculus.qDeriv ζ f` for $\zeta \neq 1$,
  parameter analyticity and derivative at $\zeta = 1$, starlikeness of $z \mathrm{d}_\zeta f(z)$,
  nonvanishing of $\mathrm{d}_\zeta f(z)$ for convex univalent $f$, and closed-form evaluation on
  `koebeConvex`;
- the rotated Noshiro–Warschawski univalence criterion on convex domains and its failure for
  $\mathrm{d}_\zeta$ via $f(z) = z + (1 + \zeta)^{-1} z^2$ when $\|\zeta\| < 1$;
- the ratio class $\mathcal{R}(\zeta, \alpha)$ (`IsZetaDerivRatioClass`), its characterization at
  $\zeta = 1$ (Remark 1), explicit counterexamples and sharp repair for Remark 2 on
  `koebeConvex`, and power-series ratio characterization (Remark 3).

## Main declarations

- $\zeta$-derivative operator: `zetaDeriv`, `zetaDeriv_def`, `zetaDeriv_apply`,
  `zetaDeriv_of_ne_zero`, `mul_zetaDeriv_eq_hadamardProd`, `zetaDeriv_congr_ball`,
  `hasSum_mul_zetaDeriv`, `hasSum_mul_zetaDeriv_of_norm_le_one`, `zetaDeriv_zero`,
  `zetaDeriv_zero_of_isNormalizedAnalytic`, `hasSum_zetaDeriv`,
  `hasSum_zetaDeriv_of_norm_le_one`, `dslope_hadamardProd_zetaKoebeKernel_one`,
  `zetaDeriv_one_eq_deriv`, `differentiableOn_zetaDeriv_ball`, `zetaDeriv_eq_div_sub`,
  `zetaDeriv_eq_qDeriv`, `zetaDeriv_eq_dslope_comp`, `zetaDeriv_zero_param_eq_dslope`,
  `differentiableOn_zetaDeriv_param`, `deriv_zetaDeriv_param_one`,
  `isStarlikeOfOrder_mul_zetaDeriv`, `isStarlikeOfOrder_zero_mul_zetaDeriv`,
  `zetaDeriv_ne_zero`, `zetaDeriv_ne_zero_of_norm_le_one`, `zetaDeriv_koebeConvex`,
  `deriv_div_zetaDeriv_koebeConvex`.
- Noshiro–Warschawski & quadratic threshold: `injOn_convex_of_re_exp_mul_I_mul_deriv_pos`,
  `injOn_add_mul_sq_ball_iff`, `zetaDeriv_add_inv_one_add_mul_sq`,
  `re_zetaDeriv_add_inv_one_add_mul_sq_pos`, `not_injOn_add_inv_one_add_mul_sq`.
- Ratio class $\mathcal{R}(\zeta, \alpha)$: `IsZetaDerivRatioClass`, `isZetaDerivRatioClass_def`,
  `isZetaDerivRatioClass_iff`, `isZetaDerivRatioClass_iff_of_nonneg`,
  `isZetaDerivRatioClass_one_iff`, `re_deriv_div_zetaDeriv_koebeConvex_neg_half_lt`,
  `not_isZetaDerivRatioClass_koebeConvex_neg_half`,
  `not_isZetaDerivRatioClass_koebeConvex_half_I`, `isZetaDerivRatioClass_koebeConvex_ofReal`,
  `isZetaDerivRatioClass_koebeConvex_abs_iff`, `isZetaDerivRatioClass_iff_tsum_ratio`.

## Source correspondence

In `KTW1325.tex`:
- `\label{a1}`, `\label{a2}`, `\label{a3}`, `\label{J1}`, `\label{J2}` (lines 163–234):
  `zetaDeriv` and its series, difference-quotient, $q$-derivative, parameter-analyticity,
  starlikeness, nonvanishing, and `koebeConvex` API.
- Lines 193–212: `injOn_convex_of_re_exp_mul_I_mul_deriv_pos`, `injOn_add_mul_sq_ball_iff`,
  `zetaDeriv_add_inv_one_add_mul_sq`, `re_zetaDeriv_add_inv_one_add_mul_sq_pos`,
  `not_injOn_add_inv_one_add_mul_sq`.
- `\label{DEF}`, Remarks 1–3, `\label{DEF2}` (lines 236–260): `IsZetaDerivRatioClass` and
  companion lemmas.
-/

public section

open Complex Filter Metric Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2605_18412

section PrivateHelpers

private lemma one_sub_ne_zero_of_mem_ball {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) : 1 - w ≠ 0 :=
  (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp hw)).ne_zero

private lemma mul_mem_ball_of_norm_le_one {ζ z : ℂ} (hζ : ‖ζ‖ ≤ 1) (hz : z ∈ ball (0 : ℂ) 1) :
    ζ * z ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg z) hζ).trans_lt (mem_ball_zero_iff.mp hz)

private lemma small_radius_pos_and_mem (ζ : ℂ) :
    ∃ r : ℝ, 0 < r ∧ ∀ w ∈ ball (0 : ℂ) r, w ∈ ball (0 : ℂ) 1 ∧ ζ * w ∈ ball (0 : ℂ) 1 := by
  refine ⟨if ζ = 0 then 1 else min 1 ‖ζ‖⁻¹, by by_cases h : ζ = 0 <;> simp [h], fun w hw ↦ ?_⟩
  have hwr : ‖w‖ < if ζ = 0 then 1 else min 1 ‖ζ‖⁻¹ := mem_ball_zero_iff.mp hw
  by_cases hζ0 : ζ = 0
  · subst hζ0; simp only [↓reduceIte] at hwr; exact ⟨mem_ball_zero_iff.mpr hwr, by simp⟩
  · simp only [hζ0, ↓reduceIte, lt_min_iff] at hwr
    refine ⟨mem_ball_zero_iff.mpr hwr.1, ?_⟩
    rw [mem_ball_zero_iff, norm_mul]
    exact (mul_lt_mul_of_pos_left hwr.2 (norm_pos_iff.mpr hζ0)).trans_eq
      (mul_inv_cancel₀ (norm_ne_zero_iff.mpr hζ0))

private lemma radius_ofScalars_pos_of_summable_at {a : ℕ → ℂ} {s : ℝ} (hs : 0 < s)
    (hsum : Summable fun k : ℕ ↦ a k * (s : ℂ) ^ k) :
    ENNReal.ofReal s ≤ (FormalMultilinearSeries.ofScalars ℂ a).radius := by
  rw [ENNReal.ofReal_eq_coe_nnreal hs.le]
  refine (FormalMultilinearSeries.ofScalars ℂ a).le_radius_of_summable_norm (hsum.norm.congr ?_)
  intro k; rw [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg hs.le]; rfl

end PrivateHelpers

section ZetaDerivative

/-- The $\zeta$-derivative convolution operator
$\mathrm{d}_\zeta f(z) = \mathrm{dslope}(f \odot h_\zeta, 0)(z)$. -/
noncomputable def zetaDeriv (ζ : ℂ) (f : ℂ → ℂ) : ℂ → ℂ :=
  dslope (hadamardProd f (zetaKoebeKernel ζ)) 0

/-- Definitional formula for `zetaDeriv`. -/
theorem zetaDeriv_def (ζ : ℂ) (f : ℂ → ℂ) :
    zetaDeriv ζ f = dslope (hadamardProd f (zetaKoebeKernel ζ)) 0 := by rw [zetaDeriv]

/-- Pointwise evaluation of `zetaDeriv`. -/
@[simp, grind =] theorem zetaDeriv_apply (ζ : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    zetaDeriv ζ f z = dslope (hadamardProd f (zetaKoebeKernel ζ)) 0 z := by rw [zetaDeriv]

private lemma hadamardProd_zetaKoebeKernel_zero (ζ : ℂ) (f : ℂ → ℂ) :
    hadamardProd f (zetaKoebeKernel ζ) 0 = 0 := by
  rw [hadamardProd_apply, tsum_eq_single 0 (fun n hn ↦ by simp [zero_pow hn])]; simp

/-- Away from `0`, `zetaDeriv ζ f z = hadamardProd f (zetaKoebeKernel ζ) z / z`. -/
theorem zetaDeriv_of_ne_zero (ζ : ℂ) (f : ℂ → ℂ) {z : ℂ} (hz : z ≠ 0) :
    zetaDeriv ζ f z = hadamardProd f (zetaKoebeKernel ζ) z / z := by
  rw [zetaDeriv_apply, dslope_of_ne _ hz, slope_def_field, hadamardProd_zetaKoebeKernel_zero,
    sub_zero, sub_zero]

/-- Multiplication identity `z * zetaDeriv ζ f z = hadamardProd f (zetaKoebeKernel ζ) z`. -/
theorem mul_zetaDeriv_eq_hadamardProd (ζ : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    z * zetaDeriv ζ f z = hadamardProd f (zetaKoebeKernel ζ) z := by
  by_cases hz : z = 0
  · subst hz; rw [zero_mul, hadamardProd_zetaKoebeKernel_zero]
  · rw [zetaDeriv_of_ne_zero ζ f hz, mul_div_cancel₀ _ hz]

/-- Agreement on `Metric.ball (0 : ℂ) 1` preserves `zetaDeriv`. -/
theorem zetaDeriv_congr_ball {ζ : ℂ} {f₁ f₂ : ℂ → ℂ} (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) :
    zetaDeriv ζ f₁ = zetaDeriv ζ f₂ := by
  have hhad : hadamardProd f₁ (zetaKoebeKernel ζ) = hadamardProd f₂ (zetaKoebeKernel ζ) := by
    ext w; rw [hadamardProd_apply, hadamardProd_apply]; congr 1 with n
    rw [taylorCoeffZero_def f₁, taylorCoeffZero_def f₂,
      (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos))).iteratedDeriv_eq]
  rw [zetaDeriv_def, zetaDeriv_def, hhad]

private lemma hasSum_deriv_on_ball {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * taylorCoeffZero f (n + 1) * z ^ n) (deriv f z) :=
  (hasSum_taylorCoeffZero_mul_pow (hf.deriv isOpen_ball) hz).congr_fun fun n ↦ by
    rw [taylorCoeffZero_def, taylorCoeffZero_def, ← iteratedDeriv_succ', Nat.factorial_succ,
      Nat.cast_mul]
    field_simp [show ((n + 1 : ℕ) : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)]

private lemma hasSum_hadamardProd_zetaKoebeKernel_aux {ζ z : ℂ} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hz : z ∈ ball (0 : ℂ) 1)
    (hζz : ζ * z ∈ ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ QAnalogue.qInt ζ (n + 1) * taylorCoeffZero f (n + 1) * z ^ (n + 1))
      (hadamardProd f (zetaKoebeKernel ζ) z) := by
  suffices hfull : HasSum (fun k : ℕ ↦ taylorCoeffZero f k * QAnalogue.qInt ζ k * z ^ k)
      (hadamardProd f (zetaKoebeKernel ζ) z) by
    have hshift := (hasSum_nat_add_iff' 1).mpr hfull
    simp only [Finset.sum_range_one, QAnalogue.qInt_zero, mul_zero, zero_mul, sub_zero] at hshift
    exact hshift.congr_fun fun n ↦ by ring
  by_cases hζ1 : ζ = 1
  · subst hζ1
    have hfull : HasSum (fun k : ℕ ↦ taylorCoeffZero f k * QAnalogue.qInt 1 k * z ^ k)
        (z * deriv f z) := by
      refine (hasSum_nat_add_iff' 1).mp ?_
      simp only [Finset.sum_range_one, QAnalogue.qInt_zero, mul_zero, zero_mul, sub_zero]
      exact ((hasSum_deriv_on_ball hf hz).mul_left z).congr_fun fun n ↦ by
        rw [QAnalogue.qInt_one_left, pow_succ]; ring
    have htsum : hadamardProd f (zetaKoebeKernel 1) z = z * deriv f z := by
      rw [hadamardProd_apply]; simpa only [taylorCoeffZero_zetaKoebeKernel] using hfull.tsum_eq
    rwa [htsum]
  · have hsub : 1 - ζ ≠ 0 := sub_ne_zero.mpr (Ne.symm hζ1)
    have hcomb : HasSum (fun k : ℕ ↦ taylorCoeffZero f k * QAnalogue.qInt ζ k * z ^ k)
        ((1 - ζ)⁻¹ * (f z - f (ζ * z))) :=
      (((hasSum_taylorCoeffZero_mul_pow hf hz).sub
        (hasSum_taylorCoeffZero_mul_pow hf hζz)).mul_left (1 - ζ)⁻¹).congr_fun fun k ↦ by
          rw [QCalculus.qInt_eq_one_sub_pow_div hζ1, mul_pow]; field_simp [hsub]
    have htsum : hadamardProd f (zetaKoebeKernel ζ) z = (1 - ζ)⁻¹ * (f z - f (ζ * z)) := by
      rw [hadamardProd_apply]; simpa only [taylorCoeffZero_zetaKoebeKernel] using hcomb.tsum_eq
    rwa [htsum]

/-- Power series `∑_{n ≥ 0} [n + 1]_ζ a_{n + 1} z ^ (n + 1) = z * zetaDeriv ζ f z`. -/
theorem hasSum_mul_zetaDeriv {ζ z : ℂ} {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (hζz : ζ * z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ QAnalogue.qInt ζ (n + 1) * taylorCoeffZero f (n + 1) * z ^ (n + 1))
      (z * zetaDeriv ζ f z) := by
  rw [mul_zetaDeriv_eq_hadamardProd]; exact hasSum_hadamardProd_zetaKoebeKernel_aux hf hz hζz

/-- Power series of `z ↦ z * zetaDeriv ζ f z` on `Metric.ball 0 1` when `‖ζ‖ ≤ 1`. -/
theorem hasSum_mul_zetaDeriv_of_norm_le_one {ζ z : ℂ} (hζ : ‖ζ‖ ≤ 1) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ QAnalogue.qInt ζ (n + 1) * taylorCoeffZero f (n + 1) * z ^ (n + 1))
      (z * zetaDeriv ζ f z) :=
  hasSum_mul_zetaDeriv hf hz (mul_mem_ball_of_norm_le_one hζ hz)

/-- At `z = 0`, `zetaDeriv ζ f 0 = deriv f 0` for `ζ : ℂ` and `f` holomorphic on `ball 0 1`. -/
theorem zetaDeriv_zero (ζ : ℂ) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) :
    zetaDeriv ζ f 0 = deriv f 0 := by
  let c : ℕ → ℂ := fun n ↦ QAnalogue.qInt ζ (n + 1) * taylorCoeffZero f (n + 1)
  obtain ⟨r, hr_pos, hmem⟩ := small_radius_pos_and_mem ζ
  have hsum_ne : ∀ w ∈ ball (0 : ℂ) r, w ≠ 0 →
      HasSum (fun n : ℕ ↦ c n * w ^ n) (hadamardProd f (zetaKoebeKernel ζ) w / w) :=
    fun w hw hw0 ↦ by
      obtain ⟨hb1, hb2⟩ := hmem w hw
      exact ((hasSum_hadamardProd_zetaKoebeKernel_aux hf hb1 hb2).div_const w).congr_fun fun n ↦ by
        dsimp only [c]; rw [pow_succ]; field_simp [hw0]
  have hw₀ : ((r / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg (half_pos hr_pos).le]; linarith
  have hw₀_ne : ((r / 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (half_pos hr_pos).ne'
  have hrad := radius_ofScalars_pos_of_summable_at (half_pos hr_pos) (hsum_ne _ hw₀ hw₀_ne).summable
  let S : ℂ → ℂ := FormalMultilinearSeries.ofScalarsSum (E := ℂ) c
  have hS_an : AnalyticAt ℂ S 0 :=
    ((FormalMultilinearSeries.ofScalars ℂ c).hasFPowerSeriesOnBall
      ((ENNReal.ofReal_pos.mpr (half_pos hr_pos)).trans_le hrad)).analyticAt
  have hev : hadamardProd f (zetaKoebeKernel ζ) =ᶠ[𝓝 (0 : ℂ)] fun w ↦ w * S w := by
    filter_upwards [ball_mem_nhds (0 : ℂ) hr_pos] with w hw
    by_cases hw0 : w = 0
    · subst hw0; rw [zero_mul, hadamardProd_zetaKoebeKernel_zero]
    · dsimp only [S]; rw [FormalMultilinearSeries.ofScalars_sum_eq]
      have hts : (∑' n : ℕ, c n • w ^ n) = hadamardProd f (zetaKoebeKernel ζ) w / w := by
        simpa only [smul_eq_mul] using (hsum_ne w hw hw0).tsum_eq
      rw [hts, mul_div_cancel₀ _ hw0]
  have hd0 : HasDerivAt (fun w ↦ w * S w) (S 0) 0 := by
    simpa using (hasDerivAt_id' (0 : ℂ)).fun_mul hS_an.differentiableAt.hasDerivAt
  have hS0 : S 0 = deriv f 0 := by
    dsimp only [S, c]; rw [FormalMultilinearSeries.ofScalars_sum_eq]
    rw [tsum_eq_single 0 (fun n hn ↦ by simp [zero_pow hn])]; simp
  rw [zetaDeriv_apply, dslope_same, hev.deriv_eq, hd0.deriv, hS0]

/-- For `f ∈ Complex.IsNormalizedAnalytic`, `zetaDeriv ζ f 0 = 1` for every `ζ : ℂ`. -/
theorem zetaDeriv_zero_of_isNormalizedAnalytic {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    (ζ : ℂ) : zetaDeriv ζ f 0 = 1 := by
  rw [zetaDeriv_zero ζ hf.differentiableOn, hf.deriv_zero]

/-- Power series `∑_{n ≥ 0} [n + 1]_ζ a_{n + 1} z ^ n = zetaDeriv ζ f z` for
`z, ζ * z ∈ ball 0 1`. -/
theorem hasSum_zetaDeriv {ζ z : ℂ} {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (hζz : ζ * z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ QAnalogue.qInt ζ (n + 1) * taylorCoeffZero f (n + 1) * z ^ n)
      (zetaDeriv ζ f z) := by
  by_cases hz0 : z = 0
  · subst hz0; rw [zetaDeriv_zero ζ hf]
    exact (hasSum_ite_eq (0 : ℕ) (deriv f 0)).congr_fun fun n ↦ by cases n <;> simp
  · have h := (hasSum_mul_zetaDeriv hf hz hζz).div_const z
    rw [mul_div_cancel_left₀ _ hz0] at h
    exact h.congr_fun fun n ↦ by rw [pow_succ]; field_simp [hz0]

/-- Power series of `zetaDeriv ζ f` on `Metric.ball (0 : ℂ) 1` when `‖ζ‖ ≤ 1`. -/
theorem hasSum_zetaDeriv_of_norm_le_one {ζ z : ℂ} (hζ : ‖ζ‖ ≤ 1) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ QAnalogue.qInt ζ (n + 1) * taylorCoeffZero f (n + 1) * z ^ n)
      (zetaDeriv ζ f z) :=
  hasSum_zetaDeriv hf hz (mul_mem_ball_of_norm_le_one hζ hz)

/-- At `ζ = 1`, `dslope (hadamardProd f (zetaKoebeKernel 1)) 0` equals `deriv f` on `ball 0 1`. -/
theorem dslope_hadamardProd_zetaKoebeKernel_one {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    dslope (hadamardProd f (zetaKoebeKernel 1)) 0 z = deriv f z := by
  rw [← zetaDeriv_apply]
  exact (hasSum_zetaDeriv hf hz (by simpa using hz)).unique
    ((hasSum_deriv_on_ball hf hz).congr_fun fun n ↦ by rw [QAnalogue.qInt_one_left])

/-- Specialization `zetaDeriv 1 f z = deriv f z` on `Metric.ball (0 : ℂ) 1` for holomorphic `f`. -/
theorem zetaDeriv_one_eq_deriv {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : zetaDeriv 1 f z = deriv f z :=
  dslope_hadamardProd_zetaKoebeKernel_one hf hz

/-- For `‖ζ‖ ≤ 1` and holomorphic `f`, `zetaDeriv ζ f` is holomorphic on `ball 0 1`. -/
theorem differentiableOn_zetaDeriv_ball {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) :
    DifferentiableOn ℂ (zetaDeriv ζ f) (Metric.ball 0 1) := by
  rw [zetaDeriv_def]
  exact (_root_.Complex.differentiableOn_dslope
    (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr
    (differentiableOn_hadamardProd hf (isNormalizedAnalytic_zetaKoebeKernel hζ).differentiableOn)

/-- Difference-quotient formula `zetaDeriv ζ f z = (f (ζ * z) - f z) / ((ζ - 1) * z)` for `z ≠ 0`
and `ζ ≠ 1`. -/
theorem zetaDeriv_eq_div_sub {ζ z : ℂ} {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (hζz : ζ * z ∈ Metric.ball (0 : ℂ) 1) (hz0 : z ≠ 0)
    (hζ1 : ζ ≠ 1) : zetaDeriv ζ f z = (f (ζ * z) - f z) / ((ζ - 1) * z) := by
  have hsub1 : 1 - ζ ≠ 0 := sub_ne_zero.mpr hζ1.symm; have hsub2 : ζ - 1 ≠ 0 := sub_ne_zero.mpr hζ1
  have hcomb : HasSum (fun k : ℕ ↦ taylorCoeffZero f k * QAnalogue.qInt ζ k * z ^ k)
      ((1 - ζ)⁻¹ * (f z - f (ζ * z))) :=
    (((hasSum_taylorCoeffZero_mul_pow hf hz).sub
      (hasSum_taylorCoeffZero_mul_pow hf hζz)).mul_left (1 - ζ)⁻¹).congr_fun fun k ↦ by
        rw [QCalculus.qInt_eq_one_sub_pow_div hζ1, mul_pow]; field_simp [hsub1]
  have hhad : hadamardProd f (zetaKoebeKernel ζ) z = (1 - ζ)⁻¹ * (f z - f (ζ * z)) := by
    rw [hadamardProd_apply]; simpa only [taylorCoeffZero_zetaKoebeKernel] using hcomb.tsum_eq
  rw [zetaDeriv_of_ne_zero ζ f hz0, hhad]; field_simp [hsub1, hsub2, hz0]; ring

/-- Bridge to Jackson's $q$-derivative: `zetaDeriv ζ f z = QCalculus.qDeriv ζ f z` for `ζ ≠ 1`. -/
theorem zetaDeriv_eq_qDeriv {ζ z : ℂ} {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (hζz : ζ * z ∈ Metric.ball (0 : ℂ) 1) (hζ1 : ζ ≠ 1) :
    zetaDeriv ζ f z = QCalculus.qDeriv ζ f z := by
  by_cases hz0 : z = 0
  · subst hz0; rw [zetaDeriv_zero ζ hf, QCalculus.qDeriv_zero]
  · rw [zetaDeriv_eq_div_sub hf hz hζz hz0 hζ1, QCalculus.qDeriv_of_ne_zero hz0]
    field_simp [sub_ne_zero.mpr hζ1.symm, sub_ne_zero.mpr hζ1, hz0]; ring

/-- Unified `dslope` representation `zetaDeriv ζ f z = dslope (fun ξ ↦ f (ξ * z)) 1 ζ / z` for
`z ≠ 0`. -/
theorem zetaDeriv_eq_dslope_comp {ζ z : ℂ} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (hζz : ζ * z ∈ Metric.ball (0 : ℂ) 1) (hz0 : z ≠ 0) :
    zetaDeriv ζ f z = dslope (fun ξ ↦ f (ξ * z)) 1 ζ / z := by
  by_cases hζ1 : ζ = 1
  · subst hζ1; rw [zetaDeriv_one_eq_deriv hf hz, dslope_same]
    have hf_at : HasDerivAt f (deriv f z) ((1 : ℂ) * z) := by
      rw [one_mul]; exact (hf.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hd_comp : HasDerivAt (fun ξ : ℂ ↦ f (ξ * z)) (deriv f z * z) 1 :=
      hf_at.comp (1 : ℂ) ((hasDerivAt_id' (1 : ℂ)).mul_const z |>.congr_deriv (one_mul z))
    rw [hd_comp.deriv, mul_div_cancel_right₀ _ hz0]
  · rw [zetaDeriv_eq_div_sub hf hz hζz hz0 hζ1, dslope_of_ne _ hζ1, slope_def_field, one_mul,
      div_div]

/-- At `ζ = 0`, `zetaDeriv 0 f` equals `dslope f 0` on `ball 0 1` when `f 0 = 0`. -/
theorem zetaDeriv_zero_param_eq_dslope {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hf0 : f 0 = 0) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    zetaDeriv 0 f z = dslope f 0 z := by
  by_cases hz0 : z = 0
  · subst hz0; rw [zetaDeriv_zero 0 hf, dslope_same]
  · rw [zetaDeriv_of_ne_zero 0 f hz0, zetaKoebeKernel_zero_param,
      hadamardProd_koebeConvex_right hf hf0 hz, dslope_of_ne _ hz0, slope_def_field, hf0, sub_zero,
      sub_zero]

/-- Analyticity in `ξ`: for `f` holomorphic on `ball 0 1`, `z ∈ ball 0 1`, `0 < R`, and
`R * ‖z‖ ≤ 1`, `ξ ↦ zetaDeriv ξ f z` is complex differentiable on `ball 0 R`. -/
theorem differentiableOn_zetaDeriv_param {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) {R : ℝ} (hR : 0 < R) (hRz : R * ‖z‖ ≤ 1) :
    DifferentiableOn ℂ (fun ξ ↦ zetaDeriv ξ f z) (Metric.ball 0 R) := by
  by_cases hz0 : z = 0
  · subst hz0
    exact (differentiableOn_const (zetaDeriv 0 f 0)).congr fun ξ _ ↦
      have : (0 : ℂ) ∈ ball (0 : ℂ) R := mem_ball_self hR
      (zetaDeriv_zero ξ hf).trans (zetaDeriv_zero 0 hf).symm
  · let U : Set ℂ := {ξ : ℂ | ξ * z ∈ ball (0 : ℂ) 1}
    have hU_open : IsOpen U := isOpen_ball.preimage (continuous_id.mul continuous_const)
    have h1U : (1 : ℂ) ∈ U := by simpa [U] using hz
    have hsub : ball (0 : ℂ) R ⊆ U := fun ξ hξ ↦ by
      rw [Set.mem_ofPred_eq, mem_ball_zero_iff, norm_mul]
      exact (mul_lt_mul_of_pos_right (mem_ball_zero_iff.mp hξ)
        (norm_pos_iff.mpr hz0)).trans_le (by linarith [hR])
    have hg_diff : DifferentiableOn ℂ (fun ξ ↦ f (ξ * z)) U :=
      hf.comp (differentiableOn_id.mul_const z) fun _ hξ ↦ hξ
    exact ((((_root_.Complex.differentiableOn_dslope (hU_open.mem_nhds h1U)).mpr hg_diff).div_const
      z).mono hsub).congr fun ξ hξ ↦ zetaDeriv_eq_dslope_comp hf hz (hsub hξ) hz0

/-- Parameter derivative `deriv (fun ξ ↦ zetaDeriv ξ f z) 1 = z * deriv (deriv f) z / 2` on
`Metric.ball (0 : ℂ) 1`. -/
theorem deriv_zetaDeriv_param_one {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    deriv (fun ξ ↦ zetaDeriv ξ f z) 1 = z * deriv (deriv f) z / 2 := by
  by_cases hz0 : z = 0
  · subst hz0
    rw [show (fun ξ : ℂ ↦ zetaDeriv ξ f 0) = fun _ ↦ deriv f 0 from
      funext fun ξ ↦ zetaDeriv_zero ξ hf, deriv_const]; simp
  · let U : Set ℂ := {ξ : ℂ | ξ * z ∈ ball (0 : ℂ) 1}
    have hU_open : IsOpen U := isOpen_ball.preimage (continuous_id.mul continuous_const)
    have h1U : (1 : ℂ) ∈ U := by simpa [U] using hz
    let g : ℂ → ℂ := fun ξ ↦ f (ξ * z); let ψ : ℂ → ℂ := dslope g 1
    have hg_diff : DifferentiableOn ℂ g U :=
      hf.comp (differentiableOn_id.mul_const z) fun _ hξ ↦ hξ
    have hψ_diff : DifferentiableOn ℂ ψ U :=
      (_root_.Complex.differentiableOn_dslope (hU_open.mem_nhds h1U)).mpr hg_diff
    have hg_id : ∀ ξ : ℂ, g ξ = g 1 + (ξ - 1) * ψ ξ := fun ξ ↦ by
      have h := sub_smul_dslope g 1 ξ; rw [smul_eq_mul] at h; linear_combination -h
    have hg'_ev : deriv g =ᶠ[𝓝 (1 : ℂ)] fun ξ ↦ ψ ξ + (ξ - 1) * deriv ψ ξ := by
      filter_upwards [hU_open.mem_nhds h1U] with ξ hξ
      have hψ_at := (hψ_diff.differentiableAt (hU_open.mem_nhds hξ)).hasDerivAt
      have hprod := (((hasDerivAt_id' ξ).sub_const 1).fun_mul hψ_at).const_add (g 1)
      rw [show (fun w : ℂ ↦ g 1 + (w - 1) * ψ w) = g from funext fun w ↦ (hg_id w).symm] at hprod
      simpa [one_mul] using hprod.deriv
    have hψ_at1 := (hψ_diff.differentiableAt (hU_open.mem_nhds h1U)).hasDerivAt
    have hψ'_at1 := ((hψ_diff.deriv hU_open).differentiableAt (hU_open.mem_nhds h1U)).hasDerivAt
    have hg''_1 : deriv (deriv g) 1 = 2 * deriv ψ 1 := by
      rw [hg'_ev.deriv_eq,
        (hψ_at1.fun_add (((hasDerivAt_id' (1 : ℂ)).sub_const 1).fun_mul hψ'_at1)).deriv]; ring
    have hg'_formula : deriv g =ᶠ[𝓝 (1 : ℂ)] fun ξ ↦ deriv f (ξ * z) * z := by
      filter_upwards [hU_open.mem_nhds h1U] with ξ hξ
      have hmul : HasDerivAt (fun w : ℂ ↦ w * z) z ξ :=
        ((hasDerivAt_id' ξ).mul_const z).congr_deriv (one_mul z)
      exact ((hf.differentiableAt (isOpen_ball.mem_nhds hξ)).hasDerivAt.comp ξ hmul).deriv
    have hg''_formula : deriv (deriv g) 1 = z ^ 2 * deriv (deriv f) z := by
      rw [hg'_formula.deriv_eq]
      have hf'_at : HasDerivAt (deriv f) (deriv (deriv f) z) ((1 : ℂ) * z) := by
        rw [one_mul]
        exact ((hf.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
      have hmul1 : HasDerivAt (fun w : ℂ ↦ w * z) z (1 : ℂ) :=
        ((hasDerivAt_id' (1 : ℂ)).mul_const z).congr_deriv (one_mul z)
      have hd_comp : HasDerivAt (fun ξ : ℂ ↦ deriv f (ξ * z)) (deriv (deriv f) z * z) (1 : ℂ) := by
        simpa [Function.comp_def] using hf'_at.comp (1 : ℂ) hmul1
      rw [(hd_comp.mul_const z).deriv]; ring
    have hζ_ev : (fun ξ ↦ zetaDeriv ξ f z) =ᶠ[𝓝 (1 : ℂ)] fun ξ ↦ ψ ξ / z := by
      filter_upwards [hU_open.mem_nhds h1U] with ξ hξ
      exact zetaDeriv_eq_dslope_comp hf hz hξ hz0
    rw [hζ_ev.deriv_eq, (hψ_at1.div_const z).deriv]
    have hψ1_eq : deriv ψ 1 = z ^ 2 * deriv (deriv f) z / 2 := by
      linear_combination (hg''_formula - hg''_1) / 2
    rw [hψ1_eq]; field_simp [hz0]

/-- If `f` is convex univalent and `‖ζ‖ ≤ 1`, then `z ↦ z * zetaDeriv ζ f z` is starlike of order
`(1 - ‖ζ‖) / (2 * (1 + ‖ζ‖))`. -/
theorem isStarlikeOfOrder_mul_zetaDeriv {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) {f : ℂ → ℂ}
    (hf : IsConvexAnalytic f) :
    IsStarlikeOfOrder ((1 - ‖ζ‖) / (2 * (1 + ‖ζ‖))) (fun z ↦ z * zetaDeriv ζ f z) := by
  rw [funext (mul_zetaDeriv_eq_hadamardProd ζ f)]
  exact hadamardProd_isStarlikeOfOrder hf (isStarlikeOfOrder_zetaKoebeKernel hζ)
    (div_nonneg (sub_nonneg.mpr hζ) (by positivity))

/-- If `f` is convex univalent and `‖ζ‖ ≤ 1`, then `z ↦ z * zetaDeriv ζ f z` is starlike of order
`0`. -/
theorem isStarlikeOfOrder_zero_mul_zetaDeriv {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) {f : ℂ → ℂ}
    (hf : IsConvexAnalytic f) : IsStarlikeOfOrder 0 (fun z ↦ z * zetaDeriv ζ f z) :=
  have h := isStarlikeOfOrder_mul_zetaDeriv hζ hf
  ⟨h.1, h.2.1, fun z hz ↦ (div_nonneg (sub_nonneg.mpr hζ) (by positivity)).trans_lt (h.2.2 z hz)⟩

/-- For convex univalent `f`, `zetaDeriv ζ f z ≠ 0` whenever `z, ζ * z ∈ Metric.ball 0 1`. -/
theorem zetaDeriv_ne_zero {ζ z : ℂ} {f : ℂ → ℂ} (hf : IsConvexAnalytic f)
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (hζz : ζ * z ∈ Metric.ball (0 : ℂ) 1) :
    zetaDeriv ζ f z ≠ 0 := by
  by_cases hz0 : z = 0
  · subst hz0
    rw [zetaDeriv_zero_of_isNormalizedAnalytic hf.isNormalizedAnalytic ζ]
    exact one_ne_zero
  by_cases hζ1 : ζ = 1
  · subst hζ1
    rw [zetaDeriv_one_eq_deriv hf.isNormalizedAnalytic.differentiableOn hz]
    exact hf.deriv_ne_zero hz
  rw [zetaDeriv_eq_div_sub hf.isNormalizedAnalytic.differentiableOn hz hζz hz0 hζ1]
  have hneq : ζ * z ≠ z := fun h ↦ hζ1 (mul_right_cancel₀ hz0 (h.trans (one_mul z).symm))
  exact div_ne_zero (sub_ne_zero.mpr fun hfeq ↦ hneq (hf.isSchlicht.injOn hζz hz hfeq))
    (mul_ne_zero (sub_ne_zero.mpr hζ1) hz0)

/-- For convex univalent `f` and `‖ζ‖ ≤ 1`, `zetaDeriv ζ f` is nonvanishing on `ball 0 1`. -/
theorem zetaDeriv_ne_zero_of_norm_le_one {ζ z : ℂ} (hζ : ‖ζ‖ ≤ 1) {f : ℂ → ℂ}
    (hf : IsConvexAnalytic f) (hz : z ∈ Metric.ball (0 : ℂ) 1) : zetaDeriv ζ f z ≠ 0 :=
  zetaDeriv_ne_zero hf hz (mul_mem_ball_of_norm_le_one hζ hz)

/-- Explicit $\zeta$-derivative `zetaDeriv ζ koebeConvex z = 1 / ((1 - ζ * z) * (1 - z))`. -/
theorem zetaDeriv_koebeConvex {ζ z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (hζz : ζ * z ∈ Metric.ball (0 : ℂ) 1) :
    zetaDeriv ζ koebeConvex z = 1 / ((1 - ζ * z) * (1 - z)) := by
  have h1z := one_sub_ne_zero_of_mem_ball hz; have h1ζz := one_sub_ne_zero_of_mem_ball hζz
  by_cases hz0 : z = 0
  · subst hz0; rw [zetaDeriv_zero_of_isNormalizedAnalytic isNormalizedAnalytic_koebeConvex ζ]; simp
  by_cases hζ1 : ζ = 1
  · subst hζ1
    rw [zetaDeriv_one_eq_deriv isNormalizedAnalytic_koebeConvex.differentiableOn hz,
      deriv_koebeConvex (fun h ↦ h1z (sub_eq_zero.mpr h.symm)), one_mul, sq]
  rw [zetaDeriv_eq_div_sub isNormalizedAnalytic_koebeConvex.differentiableOn hz hζz hz0 hζ1,
    koebeConvex_apply, koebeConvex_apply]
  field_simp [h1z, h1ζz, sub_ne_zero.mpr hζ1, hz0]; ring

/-- Explicit ratio `deriv koebeConvex z / zetaDeriv ζ koebeConvex z = (1 - ζ * z) / (1 - z)`. -/
theorem deriv_div_zetaDeriv_koebeConvex {ζ z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (hζz : ζ * z ∈ Metric.ball (0 : ℂ) 1) :
    deriv koebeConvex z / zetaDeriv ζ koebeConvex z = (1 - ζ * z) / (1 - z) := by
  have h1z := one_sub_ne_zero_of_mem_ball hz; have h1ζz := one_sub_ne_zero_of_mem_ball hζz
  rw [deriv_koebeConvex (fun h ↦ h1z (sub_eq_zero.mpr h.symm)), zetaDeriv_koebeConvex hz hζz]
  field_simp [h1z, h1ζz]

end ZetaDerivative

section NoshiroWarschawskiAndRatioClass

/-- **Rotated Noshiro–Warschawski univalence criterion on convex domains**: if `U ⊆ ℂ` is convex
over `ℝ` and `0 < (exp (α * I) * deriv f z).re` for all `z ∈ U`, then `f` is injective on `U`. -/
theorem injOn_convex_of_re_exp_mul_I_mul_deriv_pos {U : Set ℂ} (hU : Convex ℝ U) (α : ℝ)
    {f : ℂ → ℂ} (hf : ∀ z ∈ U, 0 < (Complex.exp ((α : ℂ) * I) * deriv f z).re) :
    Set.InjOn f U := by
  let g : ℂ → ℂ := fun z ↦ Complex.exp ((α : ℂ) * I) * f z
  have hg_re : ∀ z ∈ U, 0 < (deriv g z).re := fun z hz ↦ by
    have hd_ne : deriv f z ≠ 0 := fun h0 ↦ by simpa [h0] using hf z hz
    rw [((differentiableAt_of_deriv_ne_zero hd_ne).hasDerivAt.const_mul _).deriv]; exact hf z hz
  intro z₁ hz₁ z₂ hz₂ hfeq; by_contra hne
  have hpos := re_div_sub_pos_of_convex_of_deriv_re_pos hU hg_re hz₁ hz₂ hne
  have hgeq : g z₂ = g z₁ := congrArg (Complex.exp ((α : ℂ) * I) * ·) hfeq.symm
  rw [hgeq, sub_self, zero_div, zero_re] at hpos; exact lt_irrefl 0 hpos

/-- Exact univalence threshold `Set.InjOn (fun z ↦ z + a * z ^ 2) (ball 0 1) ↔ ‖a‖ ≤ 1 / 2`. -/
theorem injOn_add_mul_sq_ball_iff {a : ℂ} :
    Set.InjOn (fun z : ℂ ↦ z + a * z ^ 2) (Metric.ball 0 1) ↔ ‖a‖ ≤ 1 / 2 := by
  refine ⟨fun hinj ↦ ?_, fun ha z₁ hz₁ z₂ hz₂ heq ↦ ?_⟩
  · by_contra hgt; push Not at hgt
    have ha_pos : 0 < ‖a‖ := by linarith
    have ha0 : a ≠ 0 := norm_ne_zero_iff.mp ha_pos.ne'
    let c : ℂ := -a⁻¹ / 2
    have hc_lt : ‖c‖ < 1 := by
      dsimp only [c]; rw [norm_div, norm_neg, norm_inv, norm_ofNat, div_lt_one two_pos]
      exact (inv_lt_iff_one_lt_mul₀ ha_pos).mpr (by linarith)
    let ε : ℝ := (1 - ‖c‖) / 2; have hε_pos : 0 < ε := by dsimp [ε]; linarith
    let z₁ : ℂ := c + (ε : ℂ); let z₂ : ℂ := c - (ε : ℂ)
    have hz₁ : z₁ ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr <| (norm_add_le c ε).trans_lt
      (by rw [norm_real, Real.norm_of_nonneg hε_pos.le]; dsimp [ε]; linarith)
    have hz₂ : z₂ ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr <| (norm_sub_le c ε).trans_lt
      (by rw [norm_real, Real.norm_of_nonneg hε_pos.le]; dsimp [ε]; linarith)
    have hfeq : z₁ + a * z₁ ^ 2 = z₂ + a * z₂ ^ 2 := by
      have hfac : (z₁ + a * z₁ ^ 2) - (z₂ + a * z₂ ^ 2) = (z₁ - z₂) * (1 + a * (z₁ + z₂)) := by
        ring
      have hzero : 1 + a * (z₁ + z₂) = 0 := by
        rw [show z₁ + z₂ = -a⁻¹ by dsimp [z₁, z₂, c]; ring, mul_neg, mul_inv_cancel₀ ha0,
          add_neg_cancel]
      linear_combination -hfac + (z₁ - z₂) * hzero
    have heq_z := hinj hz₁ hz₂ hfeq
    have hdiff : (2 : ℂ) * (ε : ℂ) = 0 := by dsimp [z₁, z₂] at heq_z; linear_combination heq_z
    exact (mul_eq_zero.mp hdiff).elim (by norm_num) fun hε0 ↦ hε_pos.ne' (ofReal_eq_zero.mp hε0)
  · rcases mul_eq_zero.mp
        (show (z₁ - z₂) * (1 + a * (z₁ + z₂)) = 0 by linear_combination heq) with h1 | h2
    · exact sub_eq_zero.mp h1
    · exfalso
      have hnorm1 : ‖a * (z₁ + z₂)‖ = 1 := by
        rw [show a * (z₁ + z₂) = -1 by linear_combination h2, norm_neg, norm_one]
      have hsum_lt : ‖z₁ + z₂‖ < 2 := (norm_add_le z₁ z₂).trans_lt
        (by linarith [mem_ball_zero_iff.mp hz₁, mem_ball_zero_iff.mp hz₂])
      rw [norm_mul] at hnorm1; nlinarith [norm_nonneg a, norm_nonneg (z₁ + z₂)]

/-- For `‖ζ‖ < 1`, `zetaDeriv ζ (fun w ↦ w + (1 + ζ)⁻¹ * w ^ 2) z = 1 + z`. -/
theorem zetaDeriv_add_inv_one_add_mul_sq {ζ : ℂ} (hζ : ‖ζ‖ < 1) (z : ℂ) :
    zetaDeriv ζ (fun w : ℂ ↦ w + (1 + ζ)⁻¹ * w ^ 2) z = 1 + z := by
  have h1ζ : 1 + ζ ≠ 0 := fun h0 ↦ by
    rw [show ζ = -1 by linear_combination h0, norm_neg, norm_one] at hζ; exact lt_irrefl 1 hζ
  let f : ℂ → ℂ := fun w ↦ w + (1 + ζ)⁻¹ * w ^ 2
  let a : ℕ → ℂ := fun k ↦ if k = 1 then 1 else if k = 2 then (1 + ζ)⁻¹ else 0
  have hf_sum : ∀ w ∈ ball (0 : ℂ) 1, HasSum (fun k : ℕ ↦ a k * w ^ k) (f w) := fun w _ ↦ by
    have hfin : HasSum (fun k : ℕ ↦ a k * w ^ k) (∑ k ∈ Finset.range 3, a k * w ^ k) :=
      hasSum_sum_of_ne_finset_zero fun k hk ↦ by
        have hk3 : 3 ≤ k := not_lt.mp (Finset.mem_range.not.mp hk); dsimp only [a]
        rw [ite_eq_right_iff.mpr fun h ↦ by omega, ite_eq_right_iff.mpr fun h ↦ by omega, zero_mul]
    simpa [Finset.sum_range_succ, a, f] using hfin
  have hcoeff : ∀ k : ℕ, taylorCoeffZero f k = a k := taylorCoeffZero_eq_of_hasSum_on_ball hf_sum
  have hhad : hadamardProd f (zetaKoebeKernel ζ) = fun w : ℂ ↦ w + w ^ 2 := by
    ext w
    have hfin : HasSum (fun k : ℕ ↦ taylorCoeffZero f k * taylorCoeffZero (zetaKoebeKernel ζ) k *
          w ^ k)
        (∑ k ∈ Finset.range 3, taylorCoeffZero f k * taylorCoeffZero (zetaKoebeKernel ζ) k *
          w ^ k) :=
      hasSum_sum_of_ne_finset_zero fun k hk ↦ by
        have hk3 : 3 ≤ k := not_lt.mp (Finset.mem_range.not.mp hk); rw [hcoeff k]; dsimp only [a]
        rw [ite_eq_right_iff.mpr fun h ↦ by omega, ite_eq_right_iff.mpr fun h ↦ by omega,
          zero_mul, zero_mul]
    rw [hadamardProd_apply, hfin.tsum_eq]
    have hq2 : QAnalogue.qInt ζ 2 = 1 + ζ := by
      rw [QAnalogue.qInt_succ, QAnalogue.qInt_one_right, pow_one]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hcoeff, a,
      taylorCoeffZero_zetaKoebeKernel, Nat.reduceEqDiff, ↓reduceIte, zero_mul,
      QAnalogue.qInt_one_right, mul_one, pow_one, hq2, inv_mul_cancel₀ h1ζ, one_mul]
  rw [zetaDeriv_apply, hhad]
  by_cases hz0 : z = 0
  · subst hz0; rw [dslope_same]
    exact (((hasDerivAt_id' (0 : ℂ)).fun_add ((hasDerivAt_id' (0 : ℂ)).pow 2)).deriv).trans
      (by simp)
  · rw [dslope_of_ne _ hz0, slope_def_field]; field_simp [hz0]; ring

/-- For `‖ζ‖ < 1`, `0 < (zetaDeriv ζ (fun w ↦ w + (1 + ζ)⁻¹ * w ^ 2) z).re` on `ball 0 1`. -/
theorem re_zetaDeriv_add_inv_one_add_mul_sq_pos {ζ : ℂ} (hζ : ‖ζ‖ < 1) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    0 < (zetaDeriv ζ (fun w : ℂ ↦ w + (1 + ζ)⁻¹ * w ^ 2) z).re := by
  rw [zetaDeriv_add_inv_one_add_mul_sq hζ z, add_re, one_re]
  linarith [(abs_le.mp (abs_re_le_norm z)).1, mem_ball_zero_iff.mp hz]

/-- Failure of Noshiro–Warschawski for `zetaDeriv`: when `‖ζ‖ < 1`,
`z ↦ z + (1 + ζ)⁻¹ * z ^ 2` is not injective on `Metric.ball (0 : ℂ) 1`. -/
theorem not_injOn_add_inv_one_add_mul_sq {ζ : ℂ} (hζ : ‖ζ‖ < 1) :
    ¬ Set.InjOn (fun z : ℂ ↦ z + (1 + ζ)⁻¹ * z ^ 2) (Metric.ball 0 1) := by
  rw [injOn_add_mul_sq_ball_iff, norm_inv]; intro hle
  have h1ζ_ne : 1 + ζ ≠ 0 := fun h0 ↦ by
    rw [show ζ = -1 by linear_combination h0, norm_neg, norm_one] at hζ; exact lt_irrefl 1 hζ
  have hlt2 : ‖1 + ζ‖ < 2 := (norm_add_le 1 ζ).trans_lt (by rw [norm_one]; linarith)
  linarith [(inv_le_iff_one_le_mul₀ (norm_pos_iff.mpr h1ζ_ne)).mp hle]

/-- The Piejko–Sokół ratio class $\mathcal{R}(\zeta, \alpha)$ on `Metric.ball (0 : ℂ) 1`:
`Complex.IsNormalizedAnalytic f`, `zetaDeriv ζ f z ≠ 0`, and `α < (deriv f z / zetaDeriv ζ f z).re`.
-/
def IsZetaDerivRatioClass (ζ : ℂ) (α : ℝ) (f : ℂ → ℂ) : Prop :=
  IsNormalizedAnalytic f ∧ (∀ z ∈ Metric.ball (0 : ℂ) 1, zetaDeriv ζ f z ≠ 0) ∧
    ∀ z ∈ Metric.ball (0 : ℂ) 1, α < (deriv f z / zetaDeriv ζ f z).re

/-- Definitional characterization of `IsZetaDerivRatioClass`. -/
theorem isZetaDerivRatioClass_def {ζ : ℂ} {α : ℝ} {f : ℂ → ℂ} :
    IsZetaDerivRatioClass ζ α f ↔
      IsNormalizedAnalytic f ∧ (∀ z ∈ Metric.ball (0 : ℂ) 1, zetaDeriv ζ f z ≠ 0) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, α < (deriv f z / zetaDeriv ζ f z).re := Iff.rfl

/-- Definitional characterization of `IsZetaDerivRatioClass`. -/
@[simp, grind =] theorem isZetaDerivRatioClass_iff {ζ : ℂ} {α : ℝ} {f : ℂ → ℂ} :
    IsZetaDerivRatioClass ζ α f ↔
      IsNormalizedAnalytic f ∧ (∀ z ∈ Metric.ball (0 : ℂ) 1, zetaDeriv ζ f z ≠ 0) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, α < (deriv f z / zetaDeriv ζ f z).re := Iff.rfl

/-- Any `f ∈ IsZetaDerivRatioClass ζ α` forces `α < 1` via evaluation at `z = 0`. -/
theorem isZetaDerivRatioClass_lt_one {ζ : ℂ} {α : ℝ} {f : ℂ → ℂ}
    (hf : IsZetaDerivRatioClass ζ α f) : α < 1 := by
  have h0 := hf.2.2 0 (mem_ball_self one_pos)
  rwa [hf.1.deriv_zero, zetaDeriv_zero_of_isNormalizedAnalytic hf.1 ζ, div_one, one_re] at h0

/-- When `0 ≤ α`, `zetaDeriv ζ f z ≠ 0` follows automatically in `IsZetaDerivRatioClass`. -/
theorem isZetaDerivRatioClass_iff_of_nonneg {ζ : ℂ} {α : ℝ} (hα : 0 ≤ α) {f : ℂ → ℂ} :
    IsZetaDerivRatioClass ζ α f ↔
      IsNormalizedAnalytic f ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, α < (deriv f z / zetaDeriv ζ f z).re := by
  rw [isZetaDerivRatioClass_iff]
  refine ⟨fun ⟨hfA, _, hre⟩ ↦ ⟨hfA, hre⟩, fun ⟨hfA, hre⟩ ↦ ⟨hfA, fun z hz h0 ↦ ?_, hre⟩⟩
  have hgt := hre z hz; rw [h0, div_zero, zero_re] at hgt; linarith

/-- Membership in `IsZetaDerivRatioClass ζ α` is preserved by agreement on `ball 0 1`. -/
theorem isZetaDerivRatioClass_congr {ζ : ℂ} {α : ℝ} {f₁ f₂ : ℂ → ℂ}
    (hf : IsZetaDerivRatioClass ζ α f₁) (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) :
    IsZetaDerivRatioClass ζ α f₂ := by
  have hd : Set.EqOn (deriv f₁) (deriv f₂) (ball 0 1) :=
    fun _ hz ↦ (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq
  have hzD := zetaDeriv_congr_ball (ζ := ζ) heq
  exact ⟨hf.1.congr heq, fun z hz ↦ by rw [← hzD]; exact hf.2.1 z hz,
    fun z hz ↦ by rw [← hd hz, ← hzD]; exact hf.2.2 z hz⟩

/-- Characterization of $\mathcal{R}(1, \alpha)$ for `α < 1`: `IsZetaDerivRatioClass 1 α f` holds if
and only if `f ∈ Complex.IsNormalizedAnalytic` and `deriv f` is nonvanishing on `ball 0 1`. -/
theorem isZetaDerivRatioClass_one_iff {α : ℝ} (hα : α < 1) {f : ℂ → ℂ} :
    IsZetaDerivRatioClass 1 α f ↔
      IsNormalizedAnalytic f ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0 := by
  rw [isZetaDerivRatioClass_iff]
  refine ⟨fun ⟨hfA, hne, _⟩ ↦ ⟨hfA, fun z hz ↦ ?_⟩, fun ⟨hfA, hd⟩ ↦ ⟨hfA, ?_, ?_⟩⟩
  · rw [← zetaDeriv_one_eq_deriv hfA.differentiableOn hz]; exact hne z hz
  · intro z hz; rw [zetaDeriv_one_eq_deriv hfA.differentiableOn hz]; exact hd z hz
  · intro z hz
    rw [zetaDeriv_one_eq_deriv hfA.differentiableOn hz, div_self (hd z hz), one_re]; exact hα

/-- Explicit evaluation refuting `(1 + ‖ζ‖) / 2` on `koebeConvex` at `ζ = -1 / 2`, `z = -4 / 5`. -/
theorem re_deriv_div_zetaDeriv_koebeConvex_neg_half_lt :
    (deriv koebeConvex (-4 / 5) / zetaDeriv (-1 / 2) koebeConvex (-4 / 5)).re <
      (1 + ‖(-1 / 2 : ℂ)‖) / 2 := by
  have hz : (-4 / 5 : ℂ) ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
  have hζ : ‖(-1 / 2 : ℂ)‖ ≤ 1 := by norm_num
  rw [deriv_div_zetaDeriv_koebeConvex hz (mul_mem_ball_of_norm_le_one hζ hz)]; norm_num

/-- Counterexample at `ζ = -1 / 2`: `koebeConvex ∉ IsZetaDerivRatioClass (-1 / 2) (3 / 4)`. -/
theorem not_isZetaDerivRatioClass_koebeConvex_neg_half :
    ¬ IsZetaDerivRatioClass (-1 / 2) ((1 + ‖(-1 / 2 : ℂ)‖) / 2) koebeConvex := fun h ↦ by
  have hz : (-4 / 5 : ℂ) ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
  linarith [h.2.2 (-4 / 5) hz, re_deriv_div_zetaDeriv_koebeConvex_neg_half_lt]

/-- Counterexample at `ζ = I / 2`: `koebeConvex ∉ IsZetaDerivRatioClass (I / 2) α` for `α ≥ 0`. -/
theorem not_isZetaDerivRatioClass_koebeConvex_half_I {α : ℝ} (hα : 0 ≤ α) :
    ¬ IsZetaDerivRatioClass (I / 2) α koebeConvex := fun h ↦ by
  let z : ℂ := (9 - 3 * I) / 10
  have hz : z ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, ← sq_lt_sq₀ (norm_nonneg z) zero_le_one, one_pow, ← normSq_eq_norm_sq]
    simp [z, normSq_apply]; norm_num
  have hζ : ‖(I / 2 : ℂ)‖ ≤ 1 := by norm_num [norm_div]
  have hgt := h.2.2 z hz
  rw [deriv_div_zetaDeriv_koebeConvex hz (mul_mem_ball_of_norm_le_one hζ hz)] at hgt
  have hval : (1 - (I / 2) * z) / (1 - z) = (-1 / 2 : ℂ) - 3 * I := by
    rw [div_eq_iff (one_sub_ne_zero_of_mem_ball hz)]; dsimp only [z]
    linear_combination (((21 : ℂ) / 20)) * I_sq
  rw [hval] at hgt
  simp only [sub_re, div_ofNat_re, neg_re, one_re, mul_re, re_ofNat, I_re, mul_zero, im_ofNat,
    I_im, mul_one, sub_self, sub_zero] at hgt
  linarith

/-- For `q ∈ Set.Ico (0 : ℝ) 1`, `koebeConvex ∈ IsZetaDerivRatioClass (q : ℂ) ((1 + q) / 2)`. -/
theorem isZetaDerivRatioClass_koebeConvex_ofReal {q : ℝ} (hq : q ∈ Set.Ico (0 : ℝ) 1) :
    IsZetaDerivRatioClass (q : ℂ) ((1 + q) / 2) koebeConvex := by
  have hq_norm : ‖(q : ℂ)‖ ≤ 1 := by rw [norm_real, Real.norm_of_nonneg hq.1]; exact hq.2.le
  refine ⟨isNormalizedAnalytic_koebeConvex,
    fun z hz ↦ zetaDeriv_ne_zero_of_norm_le_one hq_norm isConvexAnalytic_koebeConvex hz,
    fun z hz ↦ ?_⟩
  rw [deriv_div_zetaDeriv_koebeConvex hz (mul_mem_ball_of_norm_le_one hq_norm hz)]
  have h1z := one_sub_ne_zero_of_mem_ball hz
  rw [show (1 - (q : ℂ) * z) / (1 - z) = (q : ℂ) + ((1 - q : ℝ) : ℂ) * (1 - z)⁻¹ by
    push_cast; field_simp [h1z]; ring, add_re, ofReal_re, re_ofReal_mul]
  nlinarith [sub_pos.mpr hq.2, one_half_lt_re_inv_one_sub hz]

/-- Sharp repaired characterization of Remark 2: for `‖ζ‖ ≤ 1`,
`IsZetaDerivRatioClass ζ ((1 + ‖ζ‖) / 2) koebeConvex` holds iff `ζ.im = 0 ∧ 0 ≤ ζ.re ∧ ζ.re < 1`. -/
theorem isZetaDerivRatioClass_koebeConvex_abs_iff {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) :
    IsZetaDerivRatioClass ζ ((1 + ‖ζ‖) / 2) koebeConvex ↔
      ζ.im = 0 ∧ 0 ≤ ζ.re ∧ ζ.re < 1 := by
  refine ⟨fun h ↦ ?_, fun ⟨him, hre0, hre1⟩ ↦ ?_⟩
  · have hlt1 : ‖ζ‖ < 1 := by linarith [isZetaDerivRatioClass_lt_one h]
    have hre_lt1 : ζ.re < 1 := (re_le_norm ζ).trans_lt hlt1
    have hu_test : ∀ u : ℂ, 0 < u.re →
        (1 + ‖ζ‖) / 2 < (1 + ζ.re) / 2 + (1 - ζ.re) * u.re + ζ.im * u.im := fun u hu ↦ by
      have hden_ne : u + (1 / 2 : ℂ) ≠ 0 := fun h0 ↦ by
        have hre0 := congrArg re h0; simp only [add_re, div_ofNat_re, one_re, zero_re] at hre0
        linarith
      let z : ℂ := (u - (1 / 2 : ℂ)) / (u + (1 / 2 : ℂ))
      have hz : z ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_div, div_lt_one (norm_pos_iff.mpr hden_ne),
          ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), ← normSq_eq_norm_sq, ← normSq_eq_norm_sq]
        simp only [normSq_apply, add_re, sub_re, div_ofNat_re, one_re, add_im, sub_im,
          div_ofNat_im, one_im, zero_div, add_zero, sub_zero]; nlinarith
      have hgt := h.2.2 z hz
      rw [deriv_div_zetaDeriv_koebeConvex hz (mul_mem_ball_of_norm_le_one hζ hz)] at hgt
      have h1z : (1 - z) * (u + (1 / 2 : ℂ)) = 1 := by
        dsimp only [z]; rw [sub_mul, one_mul, div_mul_cancel₀ _ hden_ne]; ring
      have hnum : (1 - ζ * z) * (u + (1 / 2 : ℂ)) = (1 + ζ) / 2 + (1 - ζ) * u := by
        dsimp only [z]; rw [sub_mul, one_mul, mul_div_assoc', div_mul_cancel₀ _ hden_ne]; ring
      rw [← mul_div_mul_right _ _ hden_ne, hnum, h1z, div_one] at hgt; convert hgt using 1
      simp only [add_re, div_ofNat_re, one_re, mul_re, sub_re, sub_im, one_im, zero_sub]; ring
    have him0 : ζ.im = 0 := by
      by_contra him_ne
      let u : ℂ := 1 + ((-4 / ζ.im : ℝ) : ℂ) * I
      have hu_re : u.re = 1 := by simp [u]
      have hu_im : u.im = -4 / ζ.im := by simp [u]
      have h1 := hu_test u (by rw [hu_re]; exact zero_lt_one)
      rw [hu_re, hu_im, mul_one, mul_div_cancel₀ (-4) him_ne] at h1
      linarith [(abs_le.mp (abs_re_le_norm ζ)).1, norm_nonneg ζ]
    have hre_nonneg : 0 ≤ ζ.re := by
      by_contra hneg; push Not at hneg
      have hζ_eq : ζ = (ζ.re : ℂ) := Complex.ext rfl (by simp [him0])
      have hnorm_eq : ‖ζ‖ = -ζ.re := by
        conv_lhs => rw [hζ_eq]; rw [norm_real, Real.norm_eq_abs, abs_of_neg hneg]
      let u : ℂ := ((-ζ.re / 4 : ℝ) : ℂ)
      have h1 := hu_test u (by simp [u]; linarith)
      simp only [u, ofReal_re, ofReal_im, mul_zero, add_zero, hnorm_eq] at h1
      nlinarith [(abs_le.mp (abs_re_le_norm ζ)).1]
    exact ⟨him0, hre_nonneg, hre_lt1⟩
  · have hζ_eq : ζ = (ζ.re : ℂ) := Complex.ext rfl (by simp [him])
    have hnorm_eq : ‖ζ‖ = ζ.re := by
      conv_lhs => rw [hζ_eq]; rw [norm_real, Real.norm_of_nonneg hre0]
    rw [hnorm_eq, hζ_eq]; exact isZetaDerivRatioClass_koebeConvex_ofReal ⟨hre0, hre1⟩

/-- Power-series-ratio characterization of `IsZetaDerivRatioClass ζ α` when `‖ζ‖ ≤ 1`. -/
theorem isZetaDerivRatioClass_iff_tsum_ratio {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) {α : ℝ} {f : ℂ → ℂ} :
    IsZetaDerivRatioClass ζ α f ↔
      IsNormalizedAnalytic f ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1,
          1 + (∑' n : ℕ, QAnalogue.qInt ζ (n + 2) * taylorCoeffZero f (n + 2) * z ^ (n + 1)) ≠
            0) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1,
          α < ((1 + ∑' n : ℕ,
                ((n + 2 : ℕ) : ℂ) * taylorCoeffZero f (n + 2) * z ^ (n + 1)) /
              (1 + ∑' n : ℕ,
                QAnalogue.qInt ζ (n + 2) * taylorCoeffZero f (n + 2) * z ^ (n + 1))).re := by
  have hser : ∀ (hfA : IsNormalizedAnalytic f), ∀ ξ : ℂ, ‖ξ‖ ≤ 1 → ∀ z ∈ ball (0 : ℂ) 1,
      zetaDeriv ξ f z =
        1 + ∑' n : ℕ, QAnalogue.qInt ξ (n + 2) * taylorCoeffZero f (n + 2) * z ^ (n + 1) :=
    fun hfA ξ hξ z hz ↦ by
      have hs := (hasSum_nat_add_iff' 1).mpr
        (hasSum_zetaDeriv_of_norm_le_one hξ hfA.differentiableOn hz)
      have h0 : (∑ i ∈ Finset.range 1,
          QAnalogue.qInt ξ (i + 1) * taylorCoeffZero f (i + 1) * z ^ i) = 1 := by
        rw [Finset.sum_range_one, zero_add, pow_zero, mul_one, QAnalogue.qInt_one_right,
          taylorCoeffZero_one, hfA.deriv_zero, one_mul]
      rw [h0] at hs; linear_combination -hs.tsum_eq
  rw [isZetaDerivRatioClass_iff]
  refine ⟨fun ⟨hfA, hne, hre⟩ ↦ ⟨hfA, fun z hz ↦ ?_, fun z hz ↦ ?_⟩,
    fun ⟨hfA, hne, hre⟩ ↦ ⟨hfA, fun z hz ↦ ?_, fun z hz ↦ ?_⟩⟩
  · rw [← hser hfA ζ hζ z hz]; exact hne z hz
  · have hd : deriv f z =
        1 + ∑' n : ℕ, ((n + 2 : ℕ) : ℂ) * taylorCoeffZero f (n + 2) * z ^ (n + 1) := by
      simpa only [QAnalogue.qInt_one_left] using
        (zetaDeriv_one_eq_deriv hfA.differentiableOn hz).symm.trans (hser hfA 1 (by norm_num) z hz)
    rw [← hd, ← hser hfA ζ hζ z hz]; exact hre z hz
  · rw [hser hfA ζ hζ z hz]; exact hne z hz
  · have hd : deriv f z =
        1 + ∑' n : ℕ, ((n + 2 : ℕ) : ℂ) * taylorCoeffZero f (n + 2) * z ^ (n + 1) := by
      simpa only [QAnalogue.qInt_one_left] using
        (zetaDeriv_one_eq_deriv hfA.differentiableOn hz).symm.trans (hser hfA 1 (by norm_num) z hz)
    rw [hd, hser hfA ζ hζ z hz]; exact hre z hz

end NoshiroWarschawskiAndRatioClass

end Papers.arxiv_2605_18412
