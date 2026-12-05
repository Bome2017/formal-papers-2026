/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dan Pirjol, "The logistic-normal integral
   and the moments of the logistic-normal distribution", arXiv:2607.07889 (v2),
   https://arxiv.org/abs/2607.07889. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2607_07889.AppellLerchSeries
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import TauCeti.Analysis.SpecialFunctions.Gaussian.Basic

/-!
# Unconditional Modular Transformation of the Level-One Appell--Lerch Sum

This module proves the unconditional general-$\tau$ modular transformation identity for the
level-one Appell--Lerch sum $A_1(u, v; \tau)$ on the upper half-plane (Section 3, repaired
Eq. (13), `\label{A1mod}`; Zwegers Proposition 1.5), expressed against `ModularForm.mordellIntegral`
on `UpperHalfPlane` and derived by $\tau$-analytic continuation from Proposition 3.2
(`coshGaussianIntegral_appellLerch_general`, `\label{prop:gen}`, `\label{vgeneral}`, Eq. (12)).

## Main declarations

- `Papers.arxiv_2607_07889.appellLerch_mordell_identity`: General-$\tau$ modular transformation
  identity relating $A_1(u, v; \tau)$, $A_1(u/\tau, v/\tau; -1/\tau)$, and
  $\vartheta_1(v\pi; \tau)\,\mathrm{ModularForm.mordellIntegral}(u - v, \tau)$ on the upper
  half-plane (repaired Eq. (13), `\label{A1mod}`).

## Source correspondence

- `paperR1.tex` (`arXiv:2607.07889v2`), Section 3
  (`\label{prop:gen}`, `\label{vgeneral}`, Eq. (12), lines 340–350; `\label{A1mod}`, Eq. (13),
  lines 356–360; `\label{g2hp}`, Eq. (14), lines 364–366).

## Source notes

- Section 3, `\label{A1mod}` (Eq. (13), `paperR1.tex`, lines 356–360) prints
  $-\frac{i}{2}\vartheta_1(v\pi; \tau) h(u - v; \tau)$ on the right-hand side; under the paper's
  Whittaker--Watson $\vartheta_1(v\pi; \tau)$ convention used in `\label{vgeneral}` (Eq. (12),
  lines 342–348) and `\label{g2hp}` (Eq. (14), lines 364–366), the consistent sign is
  $+\frac{i}{2}\vartheta_1(v\pi; \tau) h(u - v; \tau)$ (`appellLerch_mordell_identity`; see
  `README.md`, `## Formalization Notes`, and `Errata`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2607_07889

open MeasureTheory ProbabilityTheory Real Complex Set Filter
open scoped ENNReal NNReal BigOperators Topology

/-! ### Unconditional Modular Transformation of $A_1(u, v; \tau)$ (Eq. (13), `\label{A1mod}`) -/

private lemma not_isAppellPole_neg_add_Ioo {w τ : ℂ} (hτ : 0 < τ.im) {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) :
    ¬ isAppellPole w τ (-w + (c : ℂ)) := by
  rintro ⟨k, hk⟩
  have h2pi0 : 2 * (Real.pi : ℂ) * I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hadd : -w + (c : ℂ) + w = (c : ℂ) := by ring
  rw [hadd] at hk
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hk
  have hkm : (k : ℂ) * τ + (c : ℂ) = (m : ℂ) := mul_left_cancel₀ h2pi0 (by
    calc 2 * (Real.pi : ℂ) * I * ((k : ℂ) * τ + (c : ℂ)) = (m : ℂ) * (2 * Real.pi * I) := hm
      _ = 2 * (Real.pi : ℂ) * I * (m : ℂ) := by ring)
  have him := congrArg Complex.im hkm
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
    add_zero, Complex.ofReal_im] at him
  have hk0 : k = 0 := Int.cast_eq_zero.mp ((mul_eq_zero.mp him).resolve_right hτ.ne')
  subst hk0
  have hre := congrArg Complex.re hkm
  simp only [Int.cast_zero, zero_mul, zero_add, Complex.ofReal_re, Complex.intCast_re] at hre
  have hm0 : 0 < m := by exact_mod_cast (hre ▸ hc.1 : (0 : ℝ) < (m : ℝ))
  have hm1 : m < 1 := by exact_mod_cast (hre ▸ hc.2 : (m : ℝ) < 1)
  omega

private lemma norm_one_sub_ge_of_norm_le {Z : ℂ} {δ : ℝ} (hδ : 0 < δ) (hZ : ‖Z‖ ≤ 1 - δ) :
    1 - Z ≠ 0 ∧ δ ≤ ‖1 - Z‖ ∧ ‖Z / (1 - Z)‖ ≤ δ⁻¹ := by
  have htri := norm_sub_norm_le (1 : ℂ) Z
  rw [norm_one] at htri
  have hdg : δ ≤ ‖1 - Z‖ := by linarith
  have hd0 : 1 - Z ≠ 0 := fun h ↦ by rw [h, norm_zero] at hdg; linarith
  refine ⟨hd0, hdg, ?_⟩
  rw [norm_div, inv_eq_one_div]
  exact div_le_div₀ zero_le_one (by linarith) hδ hdg

private lemma norm_one_sub_ge_of_le_mul_norm {Z : ℂ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hZ : 1 ≤ (1 - δ) * ‖Z‖) :
    1 - Z ≠ 0 ∧ δ * ‖Z‖ ≤ ‖1 - Z‖ ∧ ‖Z / (1 - Z)‖ ≤ δ⁻¹ := by
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
  have hZpos : 0 < ‖Z‖ := by nlinarith
  have htri := norm_sub_norm_le Z (1 : ℂ)
  rw [norm_one, norm_sub_rev] at htri
  have hdg : δ * ‖Z‖ ≤ ‖1 - Z‖ := by linarith
  have hd0 : 1 - Z ≠ 0 := fun h ↦ by rw [h, norm_zero] at hdg; nlinarith
  refine ⟨hd0, hdg, ?_⟩
  rw [norm_div]
  refine (div_le_div_of_nonneg_left hZpos.le (by positivity) hdg).trans ?_
  rw [mul_comm δ ‖Z‖, div_mul_eq_div_div, div_self hZpos.ne', one_div]

private lemma im_ge_half_of_mem_ball {τ₀ τ : ℂ}
    (hτ : τ ∈ Metric.ball τ₀ (τ₀.im / 2)) : τ₀.im / 2 ≤ τ.im := by
  rw [Metric.mem_ball, dist_eq_norm] at hτ
  have him : |(τ - τ₀).im| ≤ τ₀.im / 2 := (Complex.abs_im_le_norm _).trans hτ.le
  have hsub : τ.im - τ₀.im = (τ - τ₀).im := by simp
  linarith [(abs_le.mp him).1]

private lemma differentiableOn_mordellIntegral_snd (w : ℂ) :
    DifferentiableOn ℂ
      (fun τ : ℂ ↦ if h : 0 < τ.im then ModularForm.mordellIntegral w ⟨τ, h⟩ else 0)
      {τ : ℂ | 0 < τ.im} := by
  intro τ₀ hτ₀
  have hτ₀_im : 0 < τ₀.im := hτ₀
  let r : ℝ := τ₀.im / 2
  have hr : 0 < r := half_pos hτ₀_im
  let c : ℝ := Real.pi * r
  have hc : 0 < c := mul_pos Real.pi_pos hr
  let B : ℝ := 2 * Real.pi * (-w).re
  let M : ℝ := (Nat.factorial 2 : ℝ) / ((c / 2) / 2) ^ 2 * Real.exp (c / 2)
  let bound : ℝ → ℝ := fun x ↦ (2 * Real.pi * M) * Real.exp (-(c / 2) * x ^ 2 + B * x)
  have hbound_int : Integrable bound := by
    have hlin : Integrable (fun x : ℝ ↦ Real.exp (-(c / 2) * x ^ 2 + B * x)) := by
      have hg : Integrable (fun x : ℝ ↦
          Real.exp (B ^ 2 / (4 * (c / 2))) *
            Real.exp (-(c / 2) * (x - B / (2 * (c / 2))) ^ 2)) :=
        ((integrable_exp_neg_mul_sq (half_pos hc)).comp_sub_right _).const_mul _
      refine hg.congr (ae_of_all _ fun x ↦ ?_)
      dsimp only; rw [← Real.exp_add]; congr 1; field_simp [hc.ne']; ring
    exact hlin.const_mul _
  let F : ℂ → ℝ → ℂ := fun τ x ↦
    Complex.exp (Real.pi * I * (x : ℂ) ^ 2 * τ - 2 * Real.pi * (x : ℂ) * w) *
      (Complex.cosh (Real.pi * (x : ℂ)))⁻¹
  let F' : ℂ → ℝ → ℂ := fun τ x ↦ (Real.pi * I * (x : ℂ) ^ 2) * F τ x
  have hF₀_int : Integrable (F τ₀) := by
    refine (ModularForm.integrable_mordellIntegrand w ⟨τ₀, hτ₀_im⟩).congr
      (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [ModularForm.mordellIntegrand_def, Complex.ofReal_cosh, Complex.ofReal_mul, div_eq_mul_inv]
  have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℂ) (F := F) (F' := F')
    (Metric.ball_mem_nhds τ₀ hr)
    (Filter.Eventually.of_forall fun τ ↦ by dsimp only [F]; fun_prop)
    hF₀_int
    (by dsimp only [F', F]; fun_prop)
    (ae_of_all _ fun x τ hτ ↦ by
      have hτ_im : r ≤ τ.im := im_ge_half_of_mem_ball hτ
      dsimp only [F', F]
      rw [norm_mul, norm_mul (Complex.exp _)]
      have hpre : ‖(Real.pi : ℂ) * I * (x : ℂ) ^ 2‖ = Real.pi * x ^ 2 := by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
          Complex.norm_I, mul_one, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have hre : (Real.pi * I * (x : ℂ) ^ 2 * τ - 2 * Real.pi * (x : ℂ) * w).re =
          -(Real.pi * τ.im) * x ^ 2 + B * x := by
        dsimp only [B]; simp [Complex.mul_re, sq]; ring
      rw [hpre, Complex.norm_exp, hre]
      have hcosh : ‖(Complex.cosh (Real.pi * (x : ℂ)))⁻¹‖ ≤ 2 := by
        refine (norm_inv_cosh_pi_le x).trans ?_
        have h1 : Real.exp (-Real.pi * |x|) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, abs_nonneg x])
        linarith
      have hpoly : x ^ 2 * Real.exp (-(c / 2) * x ^ 2) ≤ M := by
        have h1 := TauCeti.one_add_pow_mul_exp_neg_mul_sq_le (half_pos hc) 2 (r := |x|)
        rw [sq_abs] at h1
        have hsq : x ^ 2 ≤ (1 + |x|) ^ 2 := by nlinarith [abs_nonneg x, sq_abs x]
        exact (mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le).trans h1
      have hexp_split : Real.exp (-(Real.pi * τ.im) * x ^ 2 + B * x) ≤
          Real.exp (-(c / 2) * x ^ 2) * Real.exp (-(c / 2) * x ^ 2 + B * x) := by
        rw [← Real.exp_add, Real.exp_le_exp]
        have hcr : c * x ^ 2 ≤ Real.pi * τ.im * x ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hτ_im Real.pi_pos.le)
            (sq_nonneg x)
        linarith
      calc Real.pi * x ^ 2 * (Real.exp (-(Real.pi * τ.im) * x ^ 2 + B * x) *
            ‖(Complex.cosh (Real.pi * (x : ℂ)))⁻¹‖)
          ≤ Real.pi * x ^ 2 * (Real.exp (-(c / 2) * x ^ 2) *
              Real.exp (-(c / 2) * x ^ 2 + B * x) * 2) := by gcongr
        _ = 2 * Real.pi * (x ^ 2 * Real.exp (-(c / 2) * x ^ 2)) *
              Real.exp (-(c / 2) * x ^ 2 + B * x) := by ring
        _ ≤ bound x := by dsimp only [bound]; gcongr)
    hbound_int
    (ae_of_all _ fun x τ _ ↦ by
      dsimp only [F', F]
      have harg : HasDerivAt
          (fun t : ℂ ↦ Real.pi * I * (x : ℂ) ^ 2 * t - 2 * Real.pi * (x : ℂ) * w)
          (Real.pi * I * (x : ℂ) ^ 2) τ := by
        simpa using ((hasDerivAt_id τ).const_mul (Real.pi * I * (x : ℂ) ^ 2)).sub_const
          (2 * Real.pi * (x : ℂ) * w)
      refine (harg.cexp.mul_const _).congr_deriv ?_; ring)
  have heq :
      (fun τ : ℂ ↦ if h : 0 < τ.im then ModularForm.mordellIntegral w ⟨τ, h⟩ else 0) =ᶠ[𝓝 τ₀]
        fun τ : ℂ ↦ ∫ x : ℝ, F τ x := by
    filter_upwards [Metric.ball_mem_nhds τ₀ hr] with τ hτ
    have hτ_im : 0 < τ.im := lt_of_lt_of_le hr (im_ge_half_of_mem_ball hτ)
    split_ifs
    exact ModularForm.mordellIntegral_eq_complex_cosh w ⟨τ, hτ_im⟩
  exact (hdiff.2.differentiableAt.congr_of_eventuallyEq heq).differentiableWithinAt

private lemma differentiableOn_jacobiTheta1_snd (v : ℂ) :
    DifferentiableOn ℂ (fun τ : ℂ ↦ jacobiTheta1 (v * Real.pi) τ) {τ : ℂ | 0 < τ.im} := by
  intro τ hτ
  have hth2 : DifferentiableAt ℂ
      (fun t : ℂ ↦ jacobiTheta₂ (v * Real.pi / Real.pi + t / 2 + 1 / 2) t) τ :=
    ((hasFDerivAt_jacobiTheta₂ _ hτ).differentiableAt).comp
      (g := fun p : ℂ × ℂ ↦ jacobiTheta₂ p.1 p.2)
      (f := fun t : ℂ ↦ (v * Real.pi / Real.pi + t / 2 + 1 / 2, t)) τ (by fun_prop)
  have h1 : DifferentiableAt ℂ (fun t : ℂ ↦ jacobiTheta1 (v * Real.pi) t) τ := by
    unfold jacobiTheta1
    exact (by fun_prop : DifferentiableAt ℂ (fun t : ℂ ↦
      -I * Complex.exp (Real.pi * I * t / 4 + I * (v * Real.pi))) τ).mul hth2
  exact h1.differentiableWithinAt

private lemma differentiableOn_appellLerchA1_linear {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1)
    (u₀ u₁ : ℝ) (hu : (u₀ = c ∧ u₁ = 0) ∨ (u₀ = 0 ∧ u₁ = -c)) (v₀ v₁ : ℂ) :
    DifferentiableOn ℂ
      (fun τ : ℂ ↦ appellLerchA1 ((u₀ : ℂ) + (u₁ : ℂ) * τ) (v₀ + v₁ * τ) τ)
      {τ : ℂ | 0 < τ.im} := by
  have hu₁_nonpos : u₁ ≤ 0 := by rcases hu with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> linarith [hc.1]
  have hu₁_abs : |u₁| ≤ 1 := by
    rcases hu with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · simp
    · rw [abs_neg, abs_of_pos hc.1]; exact hc.2.le
  intro τ₀ hτ₀
  have hτ₀_im : 0 < τ₀.im := hτ₀
  let r : ℝ := τ₀.im / 2
  have hr : 0 < r := half_pos hτ₀_im
  let R : ℝ := ‖τ₀‖ + r
  let S : ℝ := ‖v₀‖ + ‖v₁‖ * R
  have hS0 : 0 ≤ S := by dsimp only [S, R]; positivity
  let η : ℝ := min c (1 - c)
  have hη : 0 < η := lt_min hc.1 (sub_pos.mpr hc.2)
  have hη_le1 : η ≤ 1 := (min_le_left c (1 - c)).trans hc.2.le
  let δ : ℝ := 1 - Real.exp (-2 * Real.pi * η * r)
  have hneg : -2 * Real.pi * η * r < 0 := by linarith [mul_pos (mul_pos Real.pi_pos hη) hr]
  have hδ0 : 0 < δ := sub_pos.mpr (Real.exp_lt_one_iff.mpr hneg)
  have hδ1 : δ < 1 := by dsimp only [δ]; linarith [Real.exp_pos (-2 * Real.pi * η * r)]
  let Z : ℤ → ℂ → ℂ := fun k τ ↦
    Complex.exp (2 * Real.pi * I * (k : ℂ) * τ + 2 * Real.pi * I * ((u₀ : ℂ) + (u₁ : ℂ) * τ))
  have hZ_norm : ∀ (k : ℤ) (τ : ℂ),
      ‖Z k τ‖ = Real.exp (-2 * Real.pi * ((k : ℝ) + u₁) * τ.im) := by
    intro k τ; dsimp only [Z]; rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re]; ring
  have hball_bounds : ∀ (k : ℤ), ¬ (u₁ = 0 ∧ k = 0) → ∀ τ ∈ Metric.ball τ₀ r,
      (1 - Z k τ ≠ 0) ∧ ‖Z k τ / (1 - Z k τ)‖ ≤ δ⁻¹ ∧
        ‖appellLerchA1Term ((u₀ : ℂ) + (u₁ : ℂ) * τ) (v₀ + v₁ * τ) τ k‖ ≤
          δ⁻¹ * Real.exp (-Real.pi * (r * (k : ℝ) ^ 2 - 2 * S * |(k : ℝ)|)) := by
    intro k hk_ne τ hτ
    have hτ_im : r ≤ τ.im := im_ge_half_of_mem_ball hτ
    have hτ_norm : ‖τ‖ ≤ R := by
      have htri := norm_sub_norm_le τ τ₀
      rw [Metric.mem_ball, dist_eq_norm] at hτ
      dsimp only [R]; linarith
    have hv_im : |(v₀ + v₁ * τ).im| ≤ S := by
      calc |(v₀ + v₁ * τ).im| ≤ ‖v₀ + v₁ * τ‖ := Complex.abs_im_le_norm _
        _ ≤ ‖v₀‖ + ‖v₁ * τ‖ := norm_add_le _ _
        _ ≤ ‖v₀‖ + ‖v₁‖ * R := by rw [norm_mul]; gcongr
    have hk_im_le : -((k : ℝ) * (v₀ + v₁ * τ).im) ≤ |(k : ℝ)| * S := by
      calc -((k : ℝ) * (v₀ + v₁ * τ).im) = (-(k : ℝ)) * (v₀ + v₁ * τ).im := by ring
        _ ≤ |(-(k : ℝ)) * (v₀ + v₁ * τ).im| := le_abs_self _
        _ = |(k : ℝ)| * |(v₀ + v₁ * τ).im| := by rw [abs_mul, abs_neg]
        _ ≤ |(k : ℝ)| * S := mul_le_mul_of_nonneg_left hv_im (abs_nonneg _)
    have hsign : ‖(-1 : ℂ) ^ k‖ = 1 := by rw [norm_zpow, norm_neg, norm_one, one_zpow]
    have hnum_norm :
        ‖Complex.exp (Real.pi * I * τ * ((k : ℂ) ^ 2 + (k : ℂ)) +
          2 * Real.pi * I * (k : ℂ) * (v₀ + v₁ * τ))‖ =
        Real.exp (-Real.pi * τ.im * ((k : ℝ) ^ 2 + (k : ℝ)) -
          2 * Real.pi * (k : ℝ) * (v₀ + v₁ * τ).im) := by
      rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re, sq]; ring
    rcases le_or_gt k 0 with hk0 | hk1
    · have hk_diff : η ≤ -((k : ℝ) + u₁) := by
        rcases hu with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · have hk_lt : k < 0 := lt_of_le_of_ne hk0 (fun h ↦ hk_ne ⟨rfl, h⟩)
          have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk_lt
          linarith
        · have hk_r : (k : ℝ) ≤ 0 := by exact_mod_cast hk0
          have : η ≤ c := min_le_left _ _
          linarith
      have hZ_ge : 1 ≤ (1 - δ) * ‖Z k τ‖ := by
        rw [hZ_norm]
        have h1δ : 1 - δ = Real.exp (-2 * Real.pi * η * r) := by dsimp only [δ]; ring
        rw [h1δ, ← Real.exp_add, Real.one_le_exp_iff]
        have hprod : η * r ≤ -((k : ℝ) + u₁) * τ.im :=
          (mul_le_mul_of_nonneg_right hk_diff hr.le).trans
            (mul_le_mul_of_nonneg_left hτ_im (by linarith))
        nlinarith [Real.pi_pos]
      obtain ⟨hd0, hdg, hrat⟩ := norm_one_sub_ge_of_le_mul_norm hδ0 hδ1 hZ_ge
      refine ⟨hd0, hrat, ?_⟩
      unfold appellLerchA1Term; rw [norm_mul, hsign, one_mul, norm_div, hnum_norm]
      change _ / ‖1 - Z k τ‖ ≤ _
      have hden_pos : 0 < δ * ‖Z k τ‖ :=
        mul_pos hδ0 (norm_pos_iff.mpr (Complex.exp_ne_zero _))
      calc _ ≤ Real.exp (-Real.pi * τ.im * ((k : ℝ) ^ 2 + (k : ℝ)) -
                2 * Real.pi * (k : ℝ) * (v₀ + v₁ * τ).im) / (δ * ‖Z k τ‖) :=
              div_le_div_of_nonneg_left (Real.exp_pos _).le hden_pos hdg
        _ = δ⁻¹ * Real.exp (-Real.pi * (τ.im * ((k : ℝ) ^ 2 - (k : ℝ)) -
              2 * u₁ * τ.im + 2 * (k : ℝ) * (v₀ + v₁ * τ).im)) := by
            rw [hZ_norm, div_mul_eq_div_div, div_right_comm, ← Real.exp_sub, div_eq_inv_mul]
            congr 2; ring
        _ ≤ δ⁻¹ * Real.exp (-Real.pi * (r * (k : ℝ) ^ 2 - 2 * S * |(k : ℝ)|)) := by
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (inv_nonneg.mpr hδ0.le)
            have hk_r : (k : ℝ) ≤ 0 := by exact_mod_cast hk0
            have hk2 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 - (k : ℝ) := by linarith
            have h2 := (mul_le_mul_of_nonneg_right hτ_im (sq_nonneg _)).trans
              (mul_le_mul_of_nonneg_left hk2 (by linarith))
            have hu_pos : 0 ≤ -2 * u₁ * τ.im := by nlinarith
            nlinarith [Real.pi_pos]
    · have hk_diff : η ≤ (k : ℝ) + u₁ := by
        rcases hu with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · have hk_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
          linarith
        · have hk_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
          have : η ≤ 1 - c := min_le_right _ _
          linarith
      have hZ_le : ‖Z k τ‖ ≤ 1 - δ := by
        rw [hZ_norm]
        have h1δ : 1 - δ = Real.exp (-2 * Real.pi * η * r) := by dsimp only [δ]; ring
        rw [h1δ, Real.exp_le_exp]
        have hprod : η * r ≤ ((k : ℝ) + u₁) * τ.im :=
          (mul_le_mul_of_nonneg_right hk_diff hr.le).trans
            (mul_le_mul_of_nonneg_left hτ_im (by linarith))
        nlinarith [Real.pi_pos]
      obtain ⟨hd0, hdg, hrat⟩ := norm_one_sub_ge_of_norm_le hδ0 hZ_le
      refine ⟨hd0, hrat, ?_⟩
      unfold appellLerchA1Term; rw [norm_mul, hsign, one_mul, norm_div, hnum_norm]
      change _ / ‖1 - Z k τ‖ ≤ _
      calc _ ≤ Real.exp (-Real.pi * τ.im * ((k : ℝ) ^ 2 + (k : ℝ)) -
                2 * Real.pi * (k : ℝ) * (v₀ + v₁ * τ).im) / δ :=
              div_le_div_of_nonneg_left (Real.exp_pos _).le hδ0 hdg
        _ = δ⁻¹ * Real.exp (-Real.pi * (τ.im * ((k : ℝ) ^ 2 + (k : ℝ)) +
              2 * (k : ℝ) * (v₀ + v₁ * τ).im)) := by
            rw [div_eq_inv_mul]; congr 2; ring
        _ ≤ δ⁻¹ * Real.exp (-Real.pi * (r * (k : ℝ) ^ 2 - 2 * S * |(k : ℝ)|)) := by
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (inv_nonneg.mpr hδ0.le)
            have hk_r : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1.le
            have hk2 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 + (k : ℝ) := by linarith
            have h2 := (mul_le_mul_of_nonneg_right hτ_im (sq_nonneg _)).trans
              (mul_le_mul_of_nonneg_left hk2 (by linarith))
            nlinarith [Real.pi_pos]
  let g : ℤ → ℂ → ℂ := fun k τ ↦ appellLerchA1Term ((u₀ : ℂ) + (u₁ : ℂ) * τ) (v₀ + v₁ * τ) τ k
  let g' : ℤ → ℂ → ℂ := fun k τ ↦ if u₁ = 0 ∧ k = 0 then 0 else
    (-1 : ℂ) ^ k *
      (Complex.exp (Real.pi * I * τ * ((k : ℂ) ^ 2 + (k : ℂ)) +
        2 * Real.pi * I * (k : ℂ) * (v₀ + v₁ * τ)) / (1 - Z k τ)) *
      (Real.pi * I * (((k : ℂ) ^ 2 + (k : ℂ)) + 2 * (k : ℂ) * v₁) +
        2 * Real.pi * I * ((k : ℂ) + (u₁ : ℂ)) * (Z k τ / (1 - Z k τ)))
  have hg_deriv : ∀ (k : ℤ), ∀ τ ∈ Metric.ball τ₀ r, HasDerivAt (g k) (g' k τ) τ := by
    intro k τ hτ
    by_cases hk_ne : u₁ = 0 ∧ k = 0
    · obtain ⟨hu₁0, hk0⟩ := hk_ne; subst hk0
      have hconst : g 0 = fun _ ↦ (1 - Complex.exp (2 * Real.pi * I * (u₀ : ℂ)))⁻¹ := by
        ext t; simp [g, appellLerchA1Term, hu₁0]
      rw [hconst]; simp only [g', hu₁0, true_and, ↓reduceIte, hasDerivAt_const]
    · simp only [g', hk_ne, ↓reduceIte]
      have hd0 := (hball_bounds k hk_ne τ hτ).1
      have hnum_d : HasDerivAt
          (fun t : ℂ ↦ Complex.exp (Real.pi * I * t * ((k : ℂ) ^ 2 + (k : ℂ)) +
            2 * Real.pi * I * (k : ℂ) * (v₀ + v₁ * t)))
          (Complex.exp (Real.pi * I * τ * ((k : ℂ) ^ 2 + (k : ℂ)) +
            2 * Real.pi * I * (k : ℂ) * (v₀ + v₁ * τ)) *
            (Real.pi * I * (((k : ℂ) ^ 2 + (k : ℂ)) + 2 * (k : ℂ) * v₁))) τ := by
        have h1 := ((hasDerivAt_id τ).const_mul (Real.pi * I)).mul_const ((k : ℂ) ^ 2 + (k : ℂ))
        have h2 := (((hasDerivAt_id τ).const_mul v₁).const_add v₀).const_mul
          (2 * Real.pi * I * (k : ℂ))
        exact ((h1.add h2).congr_deriv (by ring)).cexp
      have hden_d : HasDerivAt (fun t : ℂ ↦ 1 - Z k t)
          (-(Z k τ * (2 * Real.pi * I * ((k : ℂ) + (u₁ : ℂ))))) τ := by
        have h1 := (hasDerivAt_id τ).const_mul (2 * Real.pi * I * (k : ℂ))
        have h2 := (((hasDerivAt_id τ).const_mul (u₁ : ℂ)).const_add (u₀ : ℂ)).const_mul
          (2 * Real.pi * I)
        exact ((h1.add h2).congr_deriv (by ring)).cexp.const_sub 1
      refine ((hnum_d.div hden_d hd0).const_mul ((-1 : ℂ) ^ k)).congr_deriv ?_
      set N := Complex.exp (Real.pi * I * τ * ((k : ℂ) ^ 2 + (k : ℂ)) +
        2 * Real.pi * I * (k : ℂ) * (v₀ + v₁ * τ))
      field_simp [hd0]; ring
  let u : ℤ → ℝ := fun k ↦
    (δ⁻¹ * Real.pi * |(k : ℝ)| ^ 2 +
      δ⁻¹ * Real.pi * (1 + 2 * ‖v₁‖ + 2 * δ⁻¹) * |(k : ℝ)| +
      2 * Real.pi * δ⁻¹ * δ⁻¹) *
      Real.exp (-Real.pi * (r * (k : ℝ) ^ 2 - 2 * S * |(k : ℝ)|))
  have hu_summ : Summable u := by
    have hs0 := (summable_pow_mul_jacobiTheta₂_term_bound S hr 0).mul_left
      (2 * Real.pi * δ⁻¹ * δ⁻¹)
    have hs1 := (summable_pow_mul_jacobiTheta₂_term_bound S hr 1).mul_left
      (δ⁻¹ * Real.pi * (1 + 2 * ‖v₁‖ + 2 * δ⁻¹))
    have hs2 := (summable_pow_mul_jacobiTheta₂_term_bound S hr 2).mul_left (δ⁻¹ * Real.pi)
    refine ((hs2.add hs1).add hs0).congr fun k ↦ ?_
    dsimp only [u]; simp only [pow_zero, pow_one, one_mul, Int.cast_abs]; ring
  have hg'_bound : ∀ (k : ℤ), ∀ τ ∈ Metric.ball τ₀ r, ‖g' k τ‖ ≤ u k := by
    intro k τ hτ
    by_cases hk_ne : u₁ = 0 ∧ k = 0
    · dsimp only [g']; split_ifs; rw [norm_zero]; dsimp only [u]; positivity
    · simp only [g', hk_ne, ↓reduceIte]
      obtain ⟨_, hrat, hterm⟩ := hball_bounds k hk_ne τ hτ
      have hsign : ‖(-1 : ℂ) ^ k‖ = 1 := by rw [norm_zpow, norm_neg, norm_one, one_zpow]
      have hku : ‖(k : ℂ) + (u₁ : ℂ)‖ ≤ |(k : ℝ)| + 1 := by
        have hu_le : ‖(u₁ : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_eq_abs]; exact hu₁_abs
        calc ‖(k : ℂ) + (u₁ : ℂ)‖ ≤ ‖(k : ℂ)‖ + ‖(u₁ : ℂ)‖ := norm_add_le _ _
          _ ≤ |(k : ℝ)| + 1 := by rw [Complex.norm_intCast]; linarith
      have h1 : ‖Real.pi * I * (((k : ℂ) ^ 2 + (k : ℂ)) + 2 * (k : ℂ) * v₁)‖ ≤
          Real.pi * (|(k : ℝ)| ^ 2 + |(k : ℝ)| + 2 * |(k : ℝ)| * ‖v₁‖) := by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
          Complex.norm_I, mul_one]
        refine mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le
        calc ‖(k : ℂ) ^ 2 + (k : ℂ) + 2 * (k : ℂ) * v₁‖
            ≤ ‖(k : ℂ) ^ 2 + (k : ℂ)‖ + ‖2 * (k : ℂ) * v₁‖ := norm_add_le _ _
          _ ≤ (‖(k : ℂ) ^ 2‖ + ‖(k : ℂ)‖) + 2 * |(k : ℝ)| * ‖v₁‖ := by
              gcongr
              · exact norm_add_le _ _
              · rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_intCast]
          _ = |(k : ℝ)| ^ 2 + |(k : ℝ)| + 2 * |(k : ℝ)| * ‖v₁‖ := by
              rw [norm_pow, Complex.norm_intCast]
      have h2 : ‖2 * Real.pi * I * ((k : ℂ) + (u₁ : ℂ)) * (Z k τ / (1 - Z k τ))‖ ≤
          2 * Real.pi * (|(k : ℝ)| + 1) * δ⁻¹ := by
        rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hku (by positivity)) hrat
          (norm_nonneg _) (by positivity)
      have hfac_norm :
          ‖Real.pi * I * (((k : ℂ) ^ 2 + (k : ℂ)) + 2 * (k : ℂ) * v₁) +
            2 * Real.pi * I * ((k : ℂ) + (u₁ : ℂ)) * (Z k τ / (1 - Z k τ))‖ ≤
          Real.pi * |(k : ℝ)| ^ 2 + Real.pi * (1 + 2 * ‖v₁‖ + 2 * δ⁻¹) * |(k : ℝ)| +
            2 * Real.pi * δ⁻¹ := by
        calc _ ≤ ‖Real.pi * I * (((k : ℂ) ^ 2 + (k : ℂ)) + 2 * (k : ℂ) * v₁)‖ +
                ‖2 * Real.pi * I * ((k : ℂ) + (u₁ : ℂ)) * (Z k τ / (1 - Z k τ))‖ :=
              norm_add_le _ _
          _ ≤ Real.pi * (|(k : ℝ)| ^ 2 + |(k : ℝ)| + 2 * |(k : ℝ)| * ‖v₁‖) +
                2 * Real.pi * (|(k : ℝ)| + 1) * δ⁻¹ := by gcongr
          _ = _ := by ring
      have hterm' :
          ‖Complex.exp (Real.pi * I * τ * ((k : ℂ) ^ 2 + (k : ℂ)) +
              2 * Real.pi * I * (k : ℂ) * (v₀ + v₁ * τ)) / (1 - Z k τ)‖ =
          ‖appellLerchA1Term ((u₀ : ℂ) + (u₁ : ℂ) * τ) (v₀ + v₁ * τ) τ k‖ := by
        unfold appellLerchA1Term; rw [norm_mul, hsign, one_mul]
      rw [norm_mul, norm_mul, hsign, one_mul, hterm']
      calc _ ≤ (δ⁻¹ * Real.exp (-Real.pi * (r * (k : ℝ) ^ 2 - 2 * S * |(k : ℝ)|))) *
              (Real.pi * |(k : ℝ)| ^ 2 + Real.pi * (1 + 2 * ‖v₁‖ + 2 * δ⁻¹) * |(k : ℝ)| +
                2 * Real.pi * δ⁻¹) := by gcongr
        _ = u k := by dsimp only [u]; ring
  have hsum_diff : DifferentiableAt ℂ (fun τ : ℂ ↦ ∑' k : ℤ, g k τ) τ₀ :=
    (hasDerivAt_tsum_of_isPreconnected hu_summ Metric.isOpen_ball
      (convex_ball τ₀ r).isPreconnected hg_deriv hg'_bound
      (Metric.mem_ball_self hr) (summable_appellLerchA1Term_of_im_pos hτ₀_im)
      (Metric.mem_ball_self hr)).differentiableAt
  have heq : (fun τ : ℂ ↦ appellLerchA1 ((u₀ : ℂ) + (u₁ : ℂ) * τ) (v₀ + v₁ * τ) τ) =
      fun τ : ℂ ↦ Complex.exp (Real.pi * I * ((u₀ : ℂ) + (u₁ : ℂ) * τ)) * ∑' k : ℤ, g k τ := by
    ext τ; rfl
  rw [heq]; exact ((by fun_prop : DifferentiableAt ℂ
    (fun τ : ℂ ↦ Complex.exp (Real.pi * I * ((u₀ : ℂ) + (u₁ : ℂ) * τ))) τ₀).mul
      hsum_diff).differentiableWithinAt

private lemma jacobiTheta1_pi_mul_not_identically_zero {τ : ℂ} (hτ : 0 < τ.im) :
    ∃ z : ℂ, jacobiTheta1 (z * Real.pi) τ ≠ 0 := by
  by_contra h; push Not at h
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hth2_zero : ∀ u : ℂ, jacobiTheta₂ u τ = 0 := by
    intro u
    have hz := h (u - τ / 2 - 1 / 2)
    unfold jacobiTheta1 at hz
    have harg : (u - τ / 2 - 1 / 2) * Real.pi / Real.pi + τ / 2 + 1 / 2 = u := by
      field_simp [hpi0]; ring
    rw [harg] at hz
    exact (mul_eq_zero.mp hz).resolve_left
      (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.exp_ne_zero _))
  have hint_zero : (∫ x : ℝ in (0 : ℝ)..1, jacobiTheta₂ (x : ℂ) τ) = 0 := by simp [hth2_zero]
  have hsumm : Summable (fun n : ℤ ↦ Real.exp (-Real.pi * (n : ℝ) ^ 2 * τ.im)) := by
    refine (summable_pow_mul_jacobiTheta₂_term_bound 0 hτ 0).congr fun n ↦ ?_
    simp only [Int.cast_abs, pow_zero, one_mul, mul_zero, zero_mul, sub_zero]; ring_nf
  have hint_series :
      HasSum (fun n : ℤ ↦ ∫ x : ℝ in (0 : ℝ)..1, jacobiTheta₂_term n (x : ℂ) τ)
        (∫ x : ℝ in (0 : ℝ)..1, jacobiTheta₂ (x : ℂ) τ) := by
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    refine hasSum_integral_of_dominated_convergence
      (ι := ℤ) (μ := volume.restrict (Ioc (0 : ℝ) 1))
      (fun n _ ↦ Real.exp (-Real.pi * (n : ℝ) ^ 2 * τ.im))
      (fun n ↦ by
        unfold jacobiTheta₂_term
        exact (by fun_prop : Continuous fun x : ℝ ↦
          Complex.exp (2 * Real.pi * I * (n : ℂ) * (x : ℂ) +
            Real.pi * I * (n : ℂ) ^ 2 * τ)).aestronglyMeasurable)
      (fun n ↦ ae_of_all _ fun x ↦ by
        convert norm_jacobiTheta₂_term_le hτ (z := (x : ℂ)) (S := 0) (by simp) le_rfl n using 2
        ring)
      (ae_of_all _ fun _ ↦ hsumm) (integrable_const _)
      (ae_of_all _ fun x ↦ hasSum_jacobiTheta₂_term (x : ℂ) hτ)
  have hterm_int : ∀ n : ℤ,
      (∫ x : ℝ in (0 : ℝ)..1, jacobiTheta₂_term n (x : ℂ) τ) = if n = 0 then 1 else 0 := by
    intro n; split_ifs with hn
    · subst hn; simp [jacobiTheta₂_term]
    · have hn0 : (2 * Real.pi * I * (n : ℂ)) ≠ 0 := mul_ne_zero
        (mul_ne_zero (mul_ne_zero two_ne_zero hpi0) Complex.I_ne_zero) (Int.cast_ne_zero.mpr hn)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := (1 : ℝ))
        (f := fun x : ℝ ↦ (2 * Real.pi * I * (n : ℂ))⁻¹ *
          Complex.exp (2 * Real.pi * I * (n : ℂ) * (x : ℂ) + Real.pi * I * (n : ℂ) ^ 2 * τ))
        (f' := fun x : ℝ ↦ jacobiTheta₂_term n (x : ℂ) τ)
        (fun x _ ↦ by
          have hlin : HasDerivAt (fun t : ℝ ↦
              2 * Real.pi * I * (n : ℂ) * (t : ℂ) + Real.pi * I * (n : ℂ) ^ 2 * τ)
              (2 * Real.pi * I * (n : ℂ)) x := by
            simpa using ((Complex.ofRealCLM.hasDerivAt).const_mul
              (2 * Real.pi * I * (n : ℂ))).add_const (Real.pi * I * (n : ℂ) ^ 2 * τ)
          convert (hlin.cexp.const_mul (2 * Real.pi * I * (n : ℂ))⁻¹) using 1
          dsimp only [jacobiTheta₂_term]
          rw [mul_comm (Complex.exp _) _, ← mul_assoc, inv_mul_cancel₀ hn0, one_mul])
        (by
          unfold jacobiTheta₂_term
          exact (by fun_prop : Continuous fun x : ℝ ↦
            Complex.exp (2 * Real.pi * I * (n : ℂ) * (x : ℂ) +
              Real.pi * I * (n : ℂ) ^ 2 * τ)).intervalIntegrable 0 1)
      have hexp1 : Complex.exp (2 * Real.pi * I * (n : ℂ) * ((1 : ℝ) : ℂ) +
          Real.pi * I * (n : ℂ) ^ 2 * τ) =
          Complex.exp (2 * Real.pi * I * (n : ℂ) * ((0 : ℝ) : ℂ) +
            Real.pi * I * (n : ℂ) ^ 2 * τ) := by
        have hsplit : 2 * Real.pi * I * (n : ℂ) * ((1 : ℝ) : ℂ) + Real.pi * I * (n : ℂ) ^ 2 * τ =
            (2 * Real.pi * I * (n : ℂ) * ((0 : ℝ) : ℂ) + Real.pi * I * (n : ℂ) ^ 2 * τ) +
              (n : ℂ) * (2 * Real.pi * I) := by simp; ring
        rw [hsplit, Complex.exp_add, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow,
          mul_one]
      rw [hftc, hexp1, sub_self]
  simp_rw [hterm_int] at hint_series
  rw [hint_zero] at hint_series
  exact zero_ne_one (hint_series.unique (hasSum_ite_eq (0 : ℤ) (1 : ℂ)))

private lemma appellLerch_mordell_identity_Ioo_anchor (w τ : ℂ) (hτ : 0 < τ.im)
    {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) :
    let v₀ : ℂ := -w + (c : ℂ)
    appellLerchA1 (v₀ + w) v₀ τ -
      (1 / τ) * Complex.exp (Real.pi * I / τ * (w ^ 2 - v₀ ^ 2)) *
        appellLerchA1 ((v₀ + w) / τ) (v₀ / τ) (-1 / τ) -
      (I / 2) * jacobiTheta1 (v₀ * Real.pi) τ * ModularForm.mordellIntegral w ⟨τ, hτ⟩ = 0 := by
  intro v₀
  have hv₀_w : v₀ + w = (c : ℂ) := by dsimp only [v₀]; ring
  rw [hv₀_w]
  let U : Set ℂ := {τ : ℂ | 0 < τ.im}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hU_pre : IsPreconnected U := (convex_halfSpace_im_gt 0).isPreconnected
  let H : ℂ → ℂ := fun t ↦
    appellLerchA1 (c : ℂ) v₀ t -
      (1 / t) * Complex.exp (Real.pi * I / t * (w ^ 2 - v₀ ^ 2)) *
        appellLerchA1 ((c : ℂ) / t) (v₀ / t) (-1 / t) -
      (I / 2) * jacobiTheta1 (v₀ * Real.pi) t *
        (if h : 0 < t.im then ModularForm.mordellIntegral w ⟨t, h⟩ else 0)
  have hH_diff : DifferentiableOn ℂ H U := by
    have hd1 : DifferentiableOn ℂ (fun t : ℂ ↦ appellLerchA1 (c : ℂ) v₀ t) U :=
      (differentiableOn_appellLerchA1_linear hc c 0 (Or.inl ⟨rfl, rfl⟩) v₀ 0).congr
        fun t _ ↦ by simp
    have hd2_pref : DifferentiableOn ℂ (fun t : ℂ ↦
        (1 / t) * Complex.exp (Real.pi * I / t * (w ^ 2 - v₀ ^ 2))) U := fun t ht ↦
      have ht0 : t ≠ 0 := fun h ↦ by simp [U, h] at ht
      (by fun_prop (disch := exact ht0) : DifferentiableAt ℂ (fun s : ℂ ↦
        (1 / s) * Complex.exp (Real.pi * I / s * (w ^ 2 - v₀ ^ 2))) t).differentiableWithinAt
    have hd2_sum : DifferentiableOn ℂ (fun t : ℂ ↦
        appellLerchA1 ((c : ℂ) / t) (v₀ / t) (-1 / t)) U := by
      have hσ := differentiableOn_appellLerchA1_linear hc 0 (-c) (Or.inr ⟨rfl, rfl⟩) 0 (-v₀)
      intro t ht
      have ht0 : t ≠ 0 := fun h ↦ by simp [U, h] at ht
      have hinv_im : 0 < (-1 / t).im := by
        rw [neg_div, Complex.neg_im, one_div, Complex.inv_im, neg_div, neg_neg]
        exact div_pos ht (Complex.normSq_pos.mpr ht0)
      have hcomp := (hσ.differentiableAt (hU_open.mem_nhds hinv_im)).comp t
        (by fun_prop (disch := exact ht0) : DifferentiableAt ℂ (fun s : ℂ ↦ -1 / s) t)
      exact hcomp.differentiableWithinAt.congr
        (fun s _ ↦ by
          dsimp only [Function.comp_apply]; push_cast; simp only [zero_add]; congr 1 <;> ring)
        (by dsimp only [Function.comp_apply]; push_cast; simp only [zero_add]; congr 1 <;> ring)
    exact (hd1.sub (hd2_pref.mul hd2_sum)).sub
      (((differentiableOn_jacobiTheta1_snd v₀).const_mul (I / 2)).mul
        (differentiableOn_mordellIntegral_snd w))
  have hH_imag : ∀ t : ℝ, 0 < t → H (I * (t : ℂ) / (2 * Real.pi)) = 0 := by
    intro t ht
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    let τ_t : ℂ := I * (t : ℂ) / (2 * Real.pi)
    have hτ_t_im : 0 < τ_t.im := by
      have : τ_t = ((t / (2 * Real.pi) : ℝ) : ℂ) * I := by dsimp only [τ_t]; push_cast; ring
      rw [this, Complex.mul_I_im, Complex.ofReal_re]; positivity
    let z : ℂ := -2 * Real.pi * I * w
    have hz_w : I * z / (2 * Real.pi) = w := by
      dsimp only [z]; field_simp [hpi0]; ring_nf; simp
    have hv₁ : ∀ k : ℤ,
        Complex.exp (2 * Real.pi * I * ((k : ℂ) * τ_t + (v₀ + I * z / (2 * Real.pi)))) ≠ 1 := by
      intro k hk
      exact not_isAppellPole_neg_add_Ioo (w := w) hτ_t_im hc ⟨k, by rwa [hz_w] at hk⟩
    have hgen := coshGaussianIntegral_appellLerch_general ht z v₀ hv₁
    rw [coshGaussianIntegral_eq_mordellIntegral_imag_half ht z, hz_w] at hgen
    have h1 : 1 / τ_t = -(2 * Real.pi * I / (t : ℂ)) := by
      dsimp only [τ_t]; field_simp [ht0, hpi0, Complex.I_ne_zero]; ring_nf; simp
    have h2 : Real.pi * I / τ_t * (w ^ 2 - v₀ ^ 2) =
        -z ^ 2 / (2 * (t : ℂ)) - 2 * Real.pi ^ 2 * v₀ ^ 2 / (t : ℂ) := by
      dsimp only [τ_t, z]; field_simp [ht0, hpi0, Complex.I_ne_zero]; ring_nf; simp
    have h3 : (c : ℂ) / τ_t = z / (t : ℂ) + 2 * Real.pi * v₀ / (I * (t : ℂ)) := by
      dsimp only [τ_t, z]; rw [← hv₀_w]; field_simp [ht0, hpi0, Complex.I_ne_zero]; ring_nf; simp
    have h4 : v₀ / τ_t = 2 * Real.pi * v₀ / (I * (t : ℂ)) := by
      dsimp only [τ_t]; field_simp [ht0, hpi0, Complex.I_ne_zero]
    have h5 : -1 / τ_t = 2 * Real.pi * I / (t : ℂ) := by
      dsimp only [τ_t]; field_simp [ht0, hpi0, Complex.I_ne_zero]; ring_nf; simp
    dsimp only [H]
    change appellLerchA1 (c : ℂ) v₀ τ_t -
        (1 / τ_t) * Complex.exp (Real.pi * I / τ_t * (w ^ 2 - v₀ ^ 2)) *
          appellLerchA1 ((c : ℂ) / τ_t) (v₀ / τ_t) (-1 / τ_t) -
        (I / 2) * jacobiTheta1 (v₀ * Real.pi) τ_t *
          (if h : 0 < τ_t.im then ModularForm.mordellIntegral w ⟨τ_t, h⟩ else 0) = 0
    split_ifs
    rw [h1, h2, h3, h4, h5]
    dsimp only [τ_t]
    rw [hv₀_w] at hgen
    linear_combination -hgen
  have hfreq : ∃ᶠ t in 𝓝[≠] I, H t = 0 := by
    rw [Filter.frequently_iff]; intro s hs
    obtain ⟨ε, hε0, hε_sub⟩ := Metric.mem_nhdsWithin_iff.mp hs
    let δ : ℝ := min (ε / 2) (1 / 2)
    have hδ0 : 0 < δ := lt_min (half_pos hε0) (by norm_num)
    let τ_pt : ℂ := I * ((2 * Real.pi * (1 + δ) : ℝ) : ℂ) / (2 * Real.pi)
    have hτ_pt_eq : τ_pt = I + (δ : ℂ) * I := by
      have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      dsimp only [τ_pt]; push_cast; field_simp [hpi0]
    have hdist : dist τ_pt I < ε := by
      rw [hτ_pt_eq, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hδ0.le, Complex.norm_I, mul_one]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε0)
    have hne : τ_pt ≠ I := fun heq ↦ hδ0.ne' <| Complex.ofReal_eq_zero.mp <|
      (mul_eq_zero.mp (by linear_combination heq - hτ_pt_eq : (δ : ℂ) * I = 0)).resolve_right
        Complex.I_ne_zero
    exact ⟨τ_pt, hε_sub ⟨hdist, hne⟩, hH_imag (2 * Real.pi * (1 + δ)) (by positivity)⟩
  have hH_zero := AnalyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero
    (hH_diff.analyticOnNhd hU_open) hU_pre (by simp [U]) hfreq hτ
  dsimp only [H] at hH_zero
  simp only [Pi.zero_apply] at hH_zero
  split_ifs at hH_zero
  exact hH_zero

/-- Zwegers's modular transformation identity for the level-one Appell--Lerch sum (Section 3,
repaired Eq. (13), `\label{A1mod}`, `paperR1.tex`, lines 356–360, consistent with
`\label{vgeneral}`, Eq. (12), and `\label{g2hp}`, Eq. (14); `arXiv:2607.07889v2`; Zwegers
Proposition 1.5; see `README.md`, `## Formalization Notes`, and `Errata`):
for every $\tau \in \mathbb{C}$ with $\mathrm{Im}(\tau) > 0$ and all $u, v \in \mathbb{C}$ with
$u \notin \mathbb{Z}\tau + \mathbb{Z}$,
$$A_1(u, v; \tau) - \frac{1}{\tau} e^{\frac{\pi i}{\tau}(u^2 - 2 u v)}
A_1\left(\frac{u}{\tau}, \frac{v}{\tau}; -\frac{1}{\tau}\right) =
\frac{i}{2} \vartheta_1(v\pi; \tau) h(u - v; \tau).$$ -/
theorem appellLerch_mordell_identity {u v τ : ℂ} (hτ : 0 < τ.im)
    (hu : ∀ k : ℤ, Complex.exp (2 * Real.pi * I * ((k : ℂ) * τ + u)) ≠ 1) :
    appellLerchA1 u v τ -
      (1 / τ) * Complex.exp (Real.pi * I / τ * (u ^ 2 - 2 * u * v)) *
        appellLerchA1 (u / τ) (v / τ) (-1 / τ) =
      (I / 2) * jacobiTheta1 (v * Real.pi) τ * ModularForm.mordellIntegral (u - v) ⟨τ, hτ⟩ := by
  let w : ℂ := u - v
  have hanchor_exists : ∃ c ∈ Ioo (0 : ℝ) 1, jacobiTheta1 ((-w + (c : ℂ)) * Real.pi) τ ≠ 0 := by
    by_contra hall; push Not at hall
    let f : ℂ → ℂ := fun z ↦ jacobiTheta1 ((-w + z) * Real.pi) τ
    have hf_diff : Differentiable ℂ f := fun z ↦ by
      unfold f jacobiTheta1
      exact (by fun_prop : DifferentiableAt ℂ (fun s : ℂ ↦
        -I * Complex.exp (Real.pi * I * τ / 4 + I * ((-w + s) * Real.pi))) z).mul
        ((differentiableAt_jacobiTheta₂_fst _ hτ).comp z (by fun_prop))
    have hmem_cl : ((1 / 2 : ℝ) : ℂ) ∈ closure ({z : ℂ | f z = 0} \ {((1 / 2 : ℝ) : ℂ)}) := by
      rw [Metric.mem_closure_iff]; intro ε hε
      let c : ℝ := 1 / 2 + min (ε / 2) (1 / 4)
      have hc_mem : c ∈ Ioo (0 : ℝ) 1 := by
        dsimp only [c]
        exact ⟨by linarith [lt_min (half_pos hε) (by norm_num : (0 : ℝ) < 1 / 4)],
          by linarith [min_le_right (ε / 2) (1 / 4)]⟩
      have hne : (c : ℂ) ≠ ((1 / 2 : ℝ) : ℂ) := fun h ↦ by
        have h' := Complex.ofReal_injective h; dsimp only [c] at h'
        linarith [lt_min (half_pos hε) (by norm_num : (0 : ℝ) < 1 / 4)]
      refine ⟨(c : ℂ), ⟨hall c hc_mem, hne⟩, ?_⟩
      rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        show (1 / 2 : ℝ) - c = -min (ε / 2) (1 / 4) by dsimp only [c]; ring,
        abs_neg, abs_of_nonneg (by positivity)]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
    have hf_zero := AnalyticOnNhd.eqOn_zero_of_preconnected_of_mem_closure
      (fun z _ ↦ hf_diff.analyticAt z) isPreconnected_univ (mem_univ ((1 / 2 : ℝ) : ℂ)) hmem_cl
    obtain ⟨z₀, hz₀⟩ := jacobiTheta1_pi_mul_not_identically_zero hτ
    have hval := hf_zero (mem_univ (w + z₀))
    dsimp only [f, Pi.zero_apply] at hval
    rw [show -w + (w + z₀) = z₀ by ring] at hval
    exact hz₀ hval
  obtain ⟨c, hc_mem, hth_v₀⟩ := hanchor_exists
  let v₀ : ℂ := -w + (c : ℂ)
  have h0 := appellLerch_mordell_identity_Ioo_anchor w τ hτ hc_mem
  have hv_np : ¬ isAppellPole w τ v := fun ⟨k, hk⟩ ↦
    hu k (by convert hk using 3; dsimp only [w]; ring)
  have hid := appellLerch_mordell_identity_of_anchor hτ
    (not_isAppellPole_neg_add_Ioo (w := w) hτ hc_mem) h0 hth_v₀ v hv_np
  rw [show v + w = u by dsimp only [w]; ring,
    show w ^ 2 - v ^ 2 = u ^ 2 - 2 * u * v by dsimp only [w]; ring] at hid
  exact sub_eq_zero.mp hid

end Papers.arxiv_2607_07889
