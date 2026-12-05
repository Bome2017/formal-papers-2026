module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessio Catanzaro, Remco van der Hofstad,
   Diego Garlaschelli, "Clustering without geometry in sparse networks with independent edges",
   arXiv:2603.13159, https://arxiv.org/abs/2603.13159v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_13159.AnnealedTail

import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! # Gaussian Saddle-Point Window Estimates

Formalizes the change-of-variables Jacobian identity, remainder increment bounds, and local
binomial-to-Gaussian sandwich estimates on the central Pareto weight window
`(w_-(n, k_n), w_+(n, k_n))` (equations (S25)–(S29) of Supplementary Information Section I
`app:firstMoments` in `draft_short.tex`).

## Main declarations

* `tendsto_window_cov_and_jac`: change-of-variables integral identity in `u = (z - z_*) / √k`
  and Jacobian-times-Pareto simplification.
* `tendsto_window_rem_and_mean`: uniform remainder and conditional mean bounds across
  `|u| < k_n^{1/8}`.
* `tendsto_window_gauss_sandwich`: uniform two-sided Gaussian approximation on the central window.

## Source correspondence

* Supplementary Information Section I (`app:firstMoments`), equations (S25)–(S29) in
  `draft_short.tex`.
-/

public section

open scoped Topology
open MeasureTheory Real Set Filter ProbabilityTheory

namespace Papers.arxiv_2603_13159

private lemma abs_rpow_one_div_sub_one_le {α x : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hx : |x| ≤ 1 / 2) :
    |(1 + x) ^ (1 / α) - 1| ≤ ((2 : ℝ) ^ (1 / α) / α) * |x| := by
  have hx_lo : -(1 / 2 : ℝ) ≤ x := (abs_le.mp hx).1
  have hx_hi : x ≤ 1 / 2 := (abs_le.mp hx).2
  set C := (2 : ℝ) ^ (1 / α) / α
  have hderiv_le : ∀ y ∈ Icc (-(1 / 2 : ℝ)) (1 / 2),
      |(1 / α) * (1 + y) ^ (1 / α - 1)| ≤ C := by
    intro y hy
    have hy1 : 0 < 1 + y := by linarith [hy.1]
    have hy2 : 1 + y ≤ 2 := by linarith [hy.2]
    have hexp_pos : 0 ≤ 1 / α - 1 := by
      have : 1 < 1 / α := one_lt_one_div hα0 hα1
      linarith
    rw [abs_of_nonneg (mul_nonneg (by positivity) (rpow_nonneg hy1.le _))]
    calc (1 / α) * (1 + y) ^ (1 / α - 1)
        ≤ (1 / α) * (2 : ℝ) ^ (1 / α - 1) :=
          mul_le_mul_of_nonneg_left (rpow_le_rpow hy1.le hy2 hexp_pos) (by positivity)
      _ ≤ (1 / α) * (2 : ℝ) ^ (1 / α) :=
          mul_le_mul_of_nonneg_left
            (rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) (by positivity)
      _ = C := by dsimp [C]; ring
  have hhas_deriv : ∀ y ∈ Icc (-(1 / 2 : ℝ)) (1 / 2),
      HasDerivWithinAt (fun t : ℝ ↦ (1 + t) ^ (1 / α))
        ((1 / α) * (1 + y) ^ (1 / α - 1)) (Icc (-(1 / 2 : ℝ)) (1 / 2)) y := by
    intro y hy
    have hy1 : 0 < 1 + y := by linarith [hy.1]
    have hd := ((hasDerivAt_id y).const_add 1).rpow_const (p := 1 / α) (Or.inl hy1.ne')
    simpa [mul_comm] using hd.hasDerivWithinAt
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t : ℝ ↦ (1 + t) ^ (1 / α))
    (f' := fun y : ℝ ↦ (1 / α) * (1 + y) ^ (1 / α - 1))
    (s := Icc (-(1 / 2 : ℝ)) (1 / 2)) (C := C)
    (x := (0 : ℝ)) (y := x)
    (fun y hy ↦ hhas_deriv y hy)
    (fun y hy ↦ by rw [Real.norm_eq_abs]; exact hderiv_le y hy)
    (convex_Icc _ _) ⟨by norm_num, by norm_num⟩ ⟨hx_lo, hx_hi⟩
  simpa [Real.norm_eq_abs, add_zero, one_rpow, sub_zero] using hmvt

/-- Half-width `k^{1/8}` of the rescaled central window in `u = (z - z_*) / √k`. -/
noncomputable def windowL (k : ℕ) : ℝ :=
  (k : ℝ) ^ (1 / 8 : ℝ)

lemma windowL_def (k : ℕ) : windowL k = (k : ℝ) ^ (1 / 8 : ℝ) := by
  dsimp [windowL]

/-- Change-of-variables map `w = φ_{n,α,k}(u) = ((z_* + u √k) / Γ(1 - α))^{1/α}`. -/
noncomputable def windowPhi (n : ℕ) (α : ℝ) (k : ℕ) (u : ℝ) : ℝ :=
  ((windowCenterZ n α k + u * Real.sqrt k) / Real.Gamma (1 - α)) ^ (1 / α)

/-- Derivative `∂_u φ_{n,α,k}(u)` of the central-window weight map. -/
@[expose]
noncomputable def windowPhiDeriv (n : ℕ) (α : ℝ) (k : ℕ) (u : ℝ) : ℝ :=
  (Real.sqrt k / (α * Real.Gamma (1 - α))) *
    ((windowCenterZ n α k + u * Real.sqrt k) / Real.Gamma (1 - α)) ^ (1 / α - 1)

@[simp]
lemma windowPhiDeriv_apply (n : ℕ) (α : ℝ) (k : ℕ) (u : ℝ) :
    windowPhiDeriv n α k u =
      (Real.sqrt k / (α * Real.Gamma (1 - α))) *
        ((windowCenterZ n α k + u * Real.sqrt k) / Real.Gamma (1 - α)) ^ (1 / α - 1) :=
  rfl

/-- Shifted binomial probability mass `Binom(n - c_m, k - c_k; q_w)` at weight `w`. -/
@[expose]
noncomputable def shiftedBinomPmf (n : ℕ) (α : ℝ) (k c_m c_k : ℕ) (w : ℝ) : ℝ :=
  (Nat.choose (n - c_m) (k - c_k) : ℝ) * successProb n α w ^ (k - c_k) *
    (1 - successProb n α w) ^ ((n - c_m) - (k - c_k))

/-- Rescaled central-window integrand in the standardized coordinate `u = (z - z_*) / √k`. -/
@[expose]
noncomputable def windowIntegrand (n : ℕ) (α : ℝ) (k c_m c_k : ℕ) (u : ℝ) : ℝ :=
  (Ioo (-windowL k) (windowL k)).indicator
    (fun u ↦ (k : ℝ) ^ 2 *
      (windowPhiDeriv n α k u *
        (shiftedBinomPmf n α k c_m c_k (windowPhi n α k u) *
          paretoPDFReal 1 α (windowPhi n α k u)))) u

@[simp]
lemma windowIntegrand_apply (n : ℕ) (α : ℝ) (k c_m c_k : ℕ) (u : ℝ) :
    windowIntegrand n α k c_m c_k u =
      (Ioo (-windowL k) (windowL k)).indicator
        (fun u ↦ (k : ℝ) ^ 2 *
          (windowPhiDeriv n α k u *
            (shiftedBinomPmf n α k c_m c_k (windowPhi n α k u) *
              paretoPDFReal 1 α (windowPhi n α k u)))) u :=
  rfl

/-- Relative remainder rate bounding `|n q_{φ(u)} - k - u √k| / (|u| √k)` on the window. -/
noncomputable def windowRemRate (n : ℕ) (α : ℝ) (k : ℕ) : ℝ :=
  ((α / (1 - α)) * ((2 : ℝ) ^ (1 / α) / α) * (Real.Gamma (1 - α))⁻¹) *
    ((windowCenterZ n α k / (k : ℝ)) * ((k : ℝ) / (n : ℝ)) /
      Real.Gamma (1 - α)) ^ ((1 - α) / α)

/-- Uniform log-error envelope `1 / k + 8 k^{-3/8} + 36 k^{-1/8}` for the local CLT sandwich. -/
noncomputable def windowErrMax (k : ℕ) : ℝ :=
  1 / (k : ℝ) + 8 * (k : ℝ) ^ (-(3 / 8 : ℝ)) + 36 * (k : ℝ) ^ (-(1 / 8 : ℝ))

/-- Local Gaussian approximation to `windowIntegrand` on the central window (eq. `(S28)`). -/
@[expose]
noncomputable def windowGaussApprox (n : ℕ) (α : ℝ) (k c_m c_k : ℕ) (u : ℝ) : ℝ :=
  Real.Gamma (1 - α) / (windowCenterZ n α k / (k : ℝ) + u / Real.sqrt k) ^ 2 *
    (Real.sqrt k *
      (2 * π * ((n - c_m : ℕ) : ℝ) * successProb n α (windowPhi n α k u) *
        (1 - successProb n α (windowPhi n α k u))) ^ (-(1 / 2 : ℝ))) *
    Real.exp (-(((k - c_k : ℕ) : ℝ) -
        ((n - c_m : ℕ) : ℝ) * successProb n α (windowPhi n α k u)) ^ 2 /
      (2 * ((n - c_m : ℕ) : ℝ) * successProb n α (windowPhi n α k u) *
        (1 - successProb n α (windowPhi n α k u))))

@[simp]
lemma windowGaussApprox_apply (n : ℕ) (α : ℝ) (k c_m c_k : ℕ) (u : ℝ) :
    windowGaussApprox n α k c_m c_k u =
      Real.Gamma (1 - α) / (windowCenterZ n α k / (k : ℝ) + u / Real.sqrt k) ^ 2 *
        (Real.sqrt k *
          (2 * π * ((n - c_m : ℕ) : ℝ) * successProb n α (windowPhi n α k u) *
            (1 - successProb n α (windowPhi n α k u))) ^ (-(1 / 2 : ℝ))) *
        Real.exp (-(((k - c_k : ℕ) : ℝ) -
            ((n - c_m : ℕ) : ℝ) * successProb n α (windowPhi n α k u)) ^ 2 /
          (2 * ((n - c_m : ℕ) : ℝ) * successProb n α (windowPhi n α k u) *
            (1 - successProb n α (windowPhi n α k u)))) :=
  rfl

private lemma windowL_mul_sqrt {k : ℕ} (hkR : (0 : ℝ) < k) :
    windowL k * Real.sqrt k = (k : ℝ) ^ windowExp := by
  dsimp [windowL]
  rw [Real.sqrt_eq_rpow, ← rpow_add hkR, windowExp_def]
  congr 1; norm_num

private lemma rpow_windowExp_div {k : ℕ} (hkR : (0 : ℝ) < k) :
    (k : ℝ) ^ windowExp / (k : ℝ) = (k : ℝ) ^ (-(3 / 8 : ℝ)) := by
  rw [div_eq_mul_inv, ← rpow_neg_one (k : ℝ), ← rpow_add hkR, windowExp_def]
  congr 1; norm_num

lemma tendsto_windowRemRate_zero {α a : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ha : 0 < a)
    {k : ℕ → ℕ} (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / Real.sqrt n) atTop (𝓝 a)) :
    Tendsto (fun n : ℕ ↦ windowRemRate n α (k n)) atTop (𝓝 0) := by
  have hz_lim := tendsto_windowCenterZ_div_k hα0 hα1 ha hk
  have hexp_pos : 0 < (1 - α) / α := div_pos (by linarith) hα0
  have hbase0 : Tendsto (fun n : ℕ ↦
      (windowCenterZ n α (k n) / (k n : ℝ)) * ((k n : ℝ) / (n : ℝ)) / Real.Gamma (1 - α))
      atTop (𝓝 (1 * 0 / Real.Gamma (1 - α))) :=
    (hz_lim.mul (tendsto_div_n_zero_of_div_sqrt_tendsto hk)).div_const _
  simp only [mul_zero, zero_div] at hbase0
  have hr := (Real.continuousAt_rpow_const 0 ((1 - α) / α) (Or.inr hexp_pos.le)).tendsto.comp
    hbase0
  rw [zero_rpow hexp_pos.ne'] at hr
  simpa [windowRemRate, mul_zero] using tendsto_const_nhds.mul hr

lemma tendsto_windowErrMax_zero {a : ℝ} (ha : 0 < a)
    {k : ℕ → ℕ} (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / Real.sqrt n) atTop (𝓝 a)) :
    Tendsto (fun n : ℕ ↦ windowErrMax (k n)) atTop (𝓝 0) := by
  have hk_top : Tendsto (fun n : ℕ ↦ (k n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_nat_of_div_sqrt_tendsto ha hk)
  have h1 : Tendsto (fun n : ℕ ↦ 1 / (k n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hk_top
  have h2 : Tendsto (fun n : ℕ ↦ 8 * (k n : ℝ) ^ (-(3 / 8 : ℝ))) atTop (𝓝 0) := by
    simpa [mul_zero] using tendsto_const_nhds.mul
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 8)).comp hk_top)
  have h3 : Tendsto (fun n : ℕ ↦ 36 * (k n : ℝ) ^ (-(1 / 8 : ℝ))) atTop (𝓝 0) := by
    simpa [mul_zero] using tendsto_const_nhds.mul
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp hk_top)
  simpa [windowErrMax] using (h1.add h2).add h3

lemma tendsto_windowLower_eventually_gt_one {α a : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (ha : 0 < a) {k : ℕ → ℕ} (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / Real.sqrt n) atTop (𝓝 a)) :
    ∀ᶠ n : ℕ in atTop, 1 < windowLower n α (k n) := by
  have hwl_lim := tendsto_windowLower_rescaled hα0 hα1 ha hk
  have hc_pos : 0 < a ^ (1 / α) * tauConst α :=
    mul_pos (rpow_pos_of_pos ha _) (tauConst_pos hα1)
  have h1 : ∀ᶠ n : ℕ in atTop,
      (a ^ (1 / α) * tauConst α) / 2 < windowLower n α (k n) * (n : ℝ) ^ (-(1 / (2 * α))) :=
    (tendsto_order.mp hwl_lim).1 _ (by linarith)
  have h2 : ∀ᶠ n : ℕ in atTop,
      2 / (a ^ (1 / α) * tauConst α) < (n : ℝ) ^ (1 / (2 * α)) :=
    ((tendsto_rpow_atTop (by positivity : 0 < 1 / (2 * α))).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_gt_atTop _)
  filter_upwards [eventually_gt_atTop 0, h1, h2] with n hn h1n h2n
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hmul := mul_lt_mul'' h1n h2n (div_nonneg hc_pos.le zero_le_two)
    (div_nonneg zero_le_two hc_pos.le)
  have hcan1 : ((a ^ (1 / α) * tauConst α) / 2) * (2 / (a ^ (1 / α) * tauConst α)) = 1 :=
    (div_mul_div_cancel₀' hc_pos.ne' 2 2).trans (div_self two_ne_zero)
  have hcan2 : windowLower n α (k n) * (n : ℝ) ^ (-(1 / (2 * α))) *
      (n : ℝ) ^ (1 / (2 * α)) = windowLower n α (k n) := by
    rw [mul_assoc, ← rpow_add hnR, neg_add_cancel, rpow_zero, mul_one]
  rwa [hcan1, hcan2] at hmul

private lemma rpow_windowExp_lt_div_sixteen {k : ℕ} (hkR : (0 : ℝ) < k)
    (hk38 : (k : ℝ) ^ (-(3 / 8 : ℝ)) < 1 / 16) :
    (k : ℝ) ^ windowExp < (k : ℝ) / 16 := by
  have hdiv : (k : ℝ) ^ windowExp / (k : ℝ) = (k : ℝ) ^ (-(3 / 8 : ℝ)) := rpow_windowExp_div hkR
  have := (div_lt_iff₀ hkR).mp (hdiv.symm ▸ hk38)
  linarith

lemma tendsto_window_cov_and_jac {α a : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ha : 0 < a)
    {k : ℕ → ℕ} (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / Real.sqrt n) atTop (𝓝 a))
    (c_m c_k : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      ((k n : ℝ) ^ 2 *
          ∫ w in Ioo (windowLower n α (k n)) (windowUpper n α (k n)),
            shiftedBinomPmf n α (k n) c_m c_k w * paretoPDFReal 1 α w =
        ∫ u : ℝ, windowIntegrand n α (k n) c_m c_k u) ∧
      AEStronglyMeasurable (windowIntegrand n α (k n) c_m c_k) volume ∧
      (∀ u ∈ Ioo (-windowL (k n)) (windowL (k n)),
        1 < windowPhi n α (k n) u ∧
        (3 / 4 : ℝ) * (k n : ℝ) ≤ windowCenterZ n α (k n) + u * Real.sqrt (k n) ∧
        windowIntegrand n α (k n) c_m c_k u =
          ((Real.Gamma (1 - α) /
              (windowCenterZ n α (k n) / (k n : ℝ) + u / Real.sqrt (k n)) ^ 2) *
            Real.sqrt (k n)) *
            shiftedBinomPmf n α (k n) c_m c_k (windowPhi n α (k n) u)) := by
  have hG : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hk_nat := tendsto_nat_of_div_sqrt_tendsto ha hk
  have hk_top : Tendsto (fun n : ℕ ↦ (k n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hk_nat
  have hz_lim := tendsto_windowCenterZ_div_k hα0 hα1 ha hk
  have hk_rpow_small : ∀ᶠ n : ℕ in atTop, (k n : ℝ) ^ (-(3 / 8 : ℝ)) < 1 / 16 :=
    (tendsto_order.mp ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 8)).comp hk_top)).2
      (1 / 16) (by norm_num)
  filter_upwards [hk_nat.eventually (eventually_gt_atTop 16),
    tendsto_windowLower_eventually_gt_one hα0 hα1 ha hk, hk_rpow_small,
    (tendsto_order.mp hz_lim).1 (7 / 8) (by norm_num),
    (tendsto_order.mp hz_lim).2 (9 / 8) (by norm_num)] with
    n hk_ck hwl1 hk_r38 hz_lo hz_hi
  have hk_pos : 0 < k n := by omega
  have hkR : (0 : ℝ) < k n := Nat.cast_pos.mpr hk_pos
  have hsqrt_pos : 0 < Real.sqrt (k n) := Real.sqrt_pos.mpr hkR
  have hL_pos : 0 < windowL (k n) := rpow_pos_of_pos hkR _
  have hL_sqrt : windowL (k n) * Real.sqrt (k n) = (k n : ℝ) ^ windowExp :=
    windowL_mul_sqrt hkR
  have hk_th_lt : (k n : ℝ) ^ windowExp < (k n : ℝ) / 16 :=
    rpow_windowExp_lt_div_sixteen hkR hk_r38
  have hz_gt_k : (7 / 8 : ℝ) * (k n : ℝ) < windowCenterZ n α (k n) := by
    have := (lt_div_iff₀ hkR).mp hz_lo; linarith
  have hz_lt_k : windowCenterZ n α (k n) < (9 / 8 : ℝ) * (k n : ℝ) := by
    have := (div_lt_iff₀ hkR).mp hz_hi; linarith
  have hzu_bounds : ∀ u ∈ Icc (-windowL (k n)) (windowL (k n)),
      (3 / 4 : ℝ) * (k n : ℝ) ≤ windowCenterZ n α (k n) + u * Real.sqrt (k n) ∧
      windowCenterZ n α (k n) + u * Real.sqrt (k n) ≤ (5 / 4 : ℝ) * (k n : ℝ) := by
    intro u hu
    have hu1 : -(k n : ℝ) ^ windowExp ≤ u * Real.sqrt (k n) := by
      calc -(k n : ℝ) ^ windowExp = (-windowL (k n)) * Real.sqrt (k n) := by rw [← hL_sqrt]; ring
        _ ≤ u * Real.sqrt (k n) := mul_le_mul_of_nonneg_right hu.1 hsqrt_pos.le
    have hu2 : u * Real.sqrt (k n) ≤ (k n : ℝ) ^ windowExp := by
      calc u * Real.sqrt (k n) ≤ windowL (k n) * Real.sqrt (k n) :=
            mul_le_mul_of_nonneg_right hu.2 hsqrt_pos.le
        _ = (k n : ℝ) ^ windowExp := hL_sqrt
    exact ⟨by linarith, by linarith⟩
  have hφ_end_lo : windowPhi n α (k n) (-windowL (k n)) = windowLower n α (k n) := by
    dsimp [windowPhi]
    rw [windowLower_def, neg_mul, hL_sqrt, sub_eq_add_neg]
    rfl
  have hφ_end_hi : windowPhi n α (k n) (windowL (k n)) = windowUpper n α (k n) := by
    dsimp [windowPhi]
    rw [windowUpper_def, hL_sqrt]
  have hφ_strictMono :
      StrictMonoOn (windowPhi n α (k n)) (Icc (-windowL (k n)) (windowL (k n))) := by
    intro u₁ hu₁ u₂ hu₂ hlt
    dsimp [windowPhi]
    have hpos1 : 0 < (windowCenterZ n α (k n) + u₁ * Real.sqrt (k n)) / Real.Gamma (1 - α) :=
      div_pos (by linarith [(hzu_bounds u₁ hu₁).1]) hG
    have hlt_inner : (windowCenterZ n α (k n) + u₁ * Real.sqrt (k n)) / Real.Gamma (1 - α) <
        (windowCenterZ n α (k n) + u₂ * Real.sqrt (k n)) / Real.Gamma (1 - α) :=
      div_lt_div_of_pos_right (by nlinarith) hG
    exact rpow_lt_rpow hpos1.le hlt_inner (by positivity)
  have hφ_gt_one : ∀ u ∈ Ioo (-windowL (k n)) (windowL (k n)), 1 < windowPhi n α (k n) u := by
    intro u hu
    calc (1 : ℝ) < windowLower n α (k n) := hwl1
      _ = windowPhi n α (k n) (-windowL (k n)) := hφ_end_lo.symm
      _ < windowPhi n α (k n) u := hφ_strictMono ⟨le_rfl, by linarith⟩ ⟨hu.1.le, hu.2.le⟩ hu.1
  have hφ_deriv : ∀ u ∈ Ioo (-windowL (k n)) (windowL (k n)),
      HasDerivAt (windowPhi n α (k n)) (windowPhiDeriv n α (k n) u) u := by
    intro u hu
    have hpos : 0 < (windowCenterZ n α (k n) + u * Real.sqrt (k n)) / Real.Gamma (1 - α) :=
      div_pos (by linarith [(hzu_bounds u ⟨hu.1.le, hu.2.le⟩).1]) hG
    have hd_lin : HasDerivAt
        (fun t : ℝ ↦ (windowCenterZ n α (k n) + t * Real.sqrt (k n)) / Real.Gamma (1 - α))
        (Real.sqrt (k n) / Real.Gamma (1 - α)) u := by
      have h1 := ((hasDerivAt_id u).mul_const (Real.sqrt (k n))).const_add
        (windowCenterZ n α (k n))
      simpa [one_mul] using h1.div_const (Real.Gamma (1 - α))
    have hd := hd_lin.rpow_const (p := 1 / α) (Or.inl hpos.ne')
    refine hd.congr_deriv ?_
    dsimp [windowPhiDeriv]
    field_simp [hα0.ne', hG.ne']
  have hφ_image : windowPhi n α (k n) '' Ioo (-windowL (k n)) (windowL (k n)) =
      Ioo (windowLower n α (k n)) (windowUpper n α (k n)) := by
    ext w
    simp only [mem_image, mem_Ioo]
    constructor
    · rintro ⟨u, ⟨hu1, hu2⟩, rfl⟩
      rw [← hφ_end_lo, ← hφ_end_hi]
      exact ⟨hφ_strictMono ⟨le_rfl, by linarith⟩ ⟨hu1.le, hu2.le⟩ hu1,
        hφ_strictMono ⟨hu1.le, hu2.le⟩ ⟨by linarith, le_rfl⟩ hu2⟩
    · rintro ⟨hw1, hw2⟩
      have hw_pos : 0 < w := zero_lt_one.trans (hwl1.trans hw1)
      let u := (w ^ α * Real.Gamma (1 - α) - windowCenterZ n α (k n)) / Real.sqrt (k n)
      have hwl_alpha : (windowLower n α (k n)) ^ α * Real.Gamma (1 - α) =
          windowCenterZ n α (k n) - windowL (k n) * Real.sqrt (k n) := by
        rw [windowLower_def, hL_sqrt, ← rpow_mul (div_nonneg (by linarith) hG.le),
          one_div_mul_cancel hα0.ne', rpow_one, div_mul_cancel₀ _ hG.ne']
      have hwu_alpha : (windowUpper n α (k n)) ^ α * Real.Gamma (1 - α) =
          windowCenterZ n α (k n) + windowL (k n) * Real.sqrt (k n) := by
        rw [windowUpper_def, hL_sqrt,
          ← rpow_mul (div_nonneg (by linarith [rpow_nonneg hkR.le windowExp]) hG.le),
          one_div_mul_cancel hα0.ne', rpow_one, div_mul_cancel₀ _ hG.ne']
      have hwa_lo : (windowLower n α (k n)) ^ α * Real.Gamma (1 - α) <
          w ^ α * Real.Gamma (1 - α) :=
        mul_lt_mul_of_pos_right (rpow_lt_rpow (zero_le_one.trans hwl1.le) hw1 hα0) hG
      have hwa_hi : w ^ α * Real.Gamma (1 - α) <
          (windowUpper n α (k n)) ^ α * Real.Gamma (1 - α) :=
        mul_lt_mul_of_pos_right (rpow_lt_rpow hw_pos.le hw2 hα0) hG
      have hu_mem : -windowL (k n) < u ∧ u < windowL (k n) := by
        dsimp [u]
        rw [lt_div_iff₀ hsqrt_pos, div_lt_iff₀ hsqrt_pos]
        refine ⟨by linarith, by linarith⟩
      refine ⟨u, hu_mem, ?_⟩
      dsimp [windowPhi, u]
      have hnum : windowCenterZ n α (k n) +
          (w ^ α * Real.Gamma (1 - α) - windowCenterZ n α (k n)) / Real.sqrt (k n) *
            Real.sqrt (k n) = w ^ α * Real.Gamma (1 - α) := by
        rw [div_mul_cancel₀ _ hsqrt_pos.ne']; ring
      rw [hnum, mul_div_cancel_right₀ _ hG.ne', ← rpow_mul hw_pos.le,
        mul_one_div_cancel hα0.ne', rpow_one]
  have hjac_pareto : ∀ u ∈ Ioo (-windowL (k n)) (windowL (k n)),
      (k n : ℝ) ^ 2 * (windowPhiDeriv n α (k n) u * paretoPDFReal 1 α (windowPhi n α (k n) u)) =
        (Real.Gamma (1 - α) /
          (windowCenterZ n α (k n) / (k n : ℝ) + u / Real.sqrt (k n)) ^ 2) *
          Real.sqrt (k n) := by
    intro u hu
    have hgt1 := hφ_gt_one u hu
    have hpdf : paretoPDFReal 1 α (windowPhi n α (k n) u) =
        α * (windowPhi n α (k n) u) ^ (-(α + 1)) := by
      rw [paretoPDFReal, ite_eq_left hgt1.le, one_rpow, mul_one]
    set Z := (windowCenterZ n α (k n) + u * Real.sqrt (k n)) / Real.Gamma (1 - α)
    have hZ_pos : 0 < Z := div_pos (by linarith [(hzu_bounds u ⟨hu.1.le, hu.2.le⟩).1]) hG
    have hpow_Z : Z ^ (1 / α - 1) * (Z ^ (1 / α)) ^ (-(α + 1)) = Z ^ (-2 : ℝ) := by
      rw [← rpow_mul hZ_pos.le, ← rpow_add hZ_pos]
      congr 1; field_simp [hα0.ne']; ring
    have hZ_inv2 : Z ^ (-2 : ℝ) = (Real.Gamma (1 - α)) ^ 2 /
        (windowCenterZ n α (k n) + u * Real.sqrt (k n)) ^ 2 := by
      have hnum_pos : 0 < windowCenterZ n α (k n) + u * Real.sqrt (k n) :=
        by linarith [(hzu_bounds u ⟨hu.1.le, hu.2.le⟩).1]
      have h1 : Z ^ (-2 : ℝ) = (Z ^ (2 : ℕ))⁻¹ := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, rpow_neg hZ_pos.le, rpow_natCast]
      rw [h1]
      dsimp [Z]
      field_simp [hnum_pos.ne', hG.ne']
    have hden_scale : (windowCenterZ n α (k n) + u * Real.sqrt (k n)) =
        (k n : ℝ) * (windowCenterZ n α (k n) / (k n : ℝ) + u / Real.sqrt (k n)) := by
      rw [mul_add, mul_div_cancel₀ _ hkR.ne']
      congr 1
      have hsqk : (k n : ℝ) = Real.sqrt (k n) * Real.sqrt (k n) := (Real.mul_self_sqrt hkR.le).symm
      nth_rw 2 [hsqk]
      field_simp [hsqrt_pos.ne']
    rw [hpdf]
    dsimp only [windowPhiDeriv, windowPhi]
    change (k n : ℝ) ^ 2 * ((Real.sqrt (k n) / (α * Real.Gamma (1 - α))) *
        Z ^ (1 / α - 1) * (α * (Z ^ (1 / α)) ^ (-(α + 1)))) = _
    have h1 : (Real.sqrt (k n) / (α * Real.Gamma (1 - α))) *
        Z ^ (1 / α - 1) * (α * (Z ^ (1 / α)) ^ (-(α + 1))) =
        (Real.sqrt (k n) / Real.Gamma (1 - α)) *
          (Z ^ (1 / α - 1) * (Z ^ (1 / α)) ^ (-(α + 1))) := by
      field_simp [hα0.ne', hG.ne']
    rw [h1, hpow_Z, hZ_inv2, hden_scale]
    have hnum_ne : windowCenterZ n α (k n) / (k n : ℝ) + u / Real.sqrt (k n) ≠ 0 := by
      have hpos : 0 < (k n : ℝ) * (windowCenterZ n α (k n) / (k n : ℝ) + u / Real.sqrt (k n)) := by
        rw [← hden_scale]; linarith [(hzu_bounds u ⟨hu.1.le, hu.2.le⟩).1]
      exact fun h0 ↦ by rw [h0, mul_zero] at hpos; exact lt_irrefl 0 hpos
    field_simp [hG.ne', hkR.ne', hnum_ne]
  have hcov : (k n : ℝ) ^ 2 *
      (∫ w in Ioo (windowLower n α (k n)) (windowUpper n α (k n)),
        shiftedBinomPmf n α (k n) c_m c_k w * paretoPDFReal 1 α w) =
      ∫ u : ℝ, windowIntegrand n α (k n) c_m c_k u := by
    rw [← hφ_image, integral_image_eq_integral_deriv_smul_of_monotoneOn
      measurableSet_Ioo
      (fun u hu ↦ (hφ_deriv u hu).hasDerivWithinAt)
      (hφ_strictMono.mono Ioo_subset_Icc_self).monotoneOn]
    simp only [smul_eq_mul]
    rw [← integral_const_mul]
    dsimp [windowIntegrand]
    rw [integral_indicator measurableSet_Ioo]
  have hF_meas : AEStronglyMeasurable (windowIntegrand n α (k n) c_m c_k) volume := by
    have hcont_inner : ContinuousOn
        (fun u ↦ (k n : ℝ) ^ 2 * (windowPhiDeriv n α (k n) u *
          (shiftedBinomPmf n α (k n) c_m c_k (windowPhi n α (k n) u) *
            paretoPDFReal 1 α (windowPhi n α (k n) u))))
        (Ioo (-windowL (k n)) (windowL (k n))) := by
      have hφ_cont : ContinuousOn (windowPhi n α (k n))
          (Ioo (-windowL (k n)) (windowL (k n))) := by
        refine ContinuousOn.rpow_const (by fun_prop) (fun u hu ↦ Or.inl ?_)
        exact (div_pos (by linarith [(hzu_bounds u ⟨hu.1.le, hu.2.le⟩).1]) hG).ne'
      have hφ'_cont : ContinuousOn (windowPhiDeriv n α (k n))
          (Ioo (-windowL (k n)) (windowL (k n))) := by
        refine continuousOn_const.mul (ContinuousOn.rpow_const (by fun_prop) (fun u hu ↦ Or.inl ?_))
        exact (div_pos (by linarith [(hzu_bounds u ⟨hu.1.le, hu.2.le⟩).1]) hG).ne'
      have hsp_cont : ContinuousOn (fun u ↦ successProb n α (windowPhi n α (k n) u))
          (Ioo (-windowL (k n)) (windowL (k n))) :=
        (continuousOn_successProb n hα0).comp hφ_cont
          (fun u hu ↦ zero_le_one.trans (hφ_gt_one u hu).le)
      have hpmf_cont : ContinuousOn
          (fun u ↦ shiftedBinomPmf n α (k n) c_m c_k (windowPhi n α (k n) u))
          (Ioo (-windowL (k n)) (windowL (k n))) :=
        (continuousOn_const.mul (hsp_cont.pow _)).mul ((continuousOn_const.sub hsp_cont).pow _)
      have hpdf_eq : EqOn (fun u ↦ paretoPDFReal 1 α (windowPhi n α (k n) u))
          (fun u ↦ α * (windowPhi n α (k n) u) ^ (-(α + 1)))
          (Ioo (-windowL (k n)) (windowL (k n))) := by
        intro u hu
        dsimp only
        have hgt1 := hφ_gt_one u hu
        rw [paretoPDFReal, ite_eq_left hgt1.le, one_rpow, mul_one]
      have hpdf_cont : ContinuousOn (fun u ↦ paretoPDFReal 1 α (windowPhi n α (k n) u))
          (Ioo (-windowL (k n)) (windowL (k n))) :=
        (continuousOn_const.mul
          (hφ_cont.rpow_const fun u hu ↦ Or.inl (zero_lt_one.trans (hφ_gt_one u hu)).ne')).congr
          hpdf_eq
      exact continuousOn_const.mul (hφ'_cont.mul (hpmf_cont.mul hpdf_cont))
    exact (aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr
      (hcont_inner.aestronglyMeasurable measurableSet_Ioo)
  refine ⟨hcov, hF_meas, fun u hu ↦ ⟨hφ_gt_one u hu, (hzu_bounds u ⟨hu.1.le, hu.2.le⟩).1, ?_⟩⟩
  dsimp [windowIntegrand]
  rw [Set.indicator_of_mem hu]
  calc (k n : ℝ) ^ 2 * (windowPhiDeriv n α (k n) u *
        (shiftedBinomPmf n α (k n) c_m c_k (windowPhi n α (k n) u) *
          paretoPDFReal 1 α (windowPhi n α (k n) u)))
      = ((k n : ℝ) ^ 2 * (windowPhiDeriv n α (k n) u *
          paretoPDFReal 1 α (windowPhi n α (k n) u))) *
          shiftedBinomPmf n α (k n) c_m c_k (windowPhi n α (k n) u) := by ring
    _ = _ := by rw [hjac_pareto u hu]

lemma tendsto_window_rem_and_mean {α a : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ha : 0 < a)
    {k : ℕ → ℕ} (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / Real.sqrt n) atTop (𝓝 a))
    (c_m c_k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ u ∈ Ioo (-windowL (k n)) (windowL (k n)),
      |(n : ℝ) * successProb n α (windowPhi n α (k n) u) - (k n : ℝ) - u * Real.sqrt (k n)| ≤
        windowRemRate n α (k n) * |u| * Real.sqrt (k n) ∧
      (3 / 4 : ℝ) * (k n : ℝ) ≤ ((n - c_m : ℕ) : ℝ) * successProb n α (windowPhi n α (k n) u) ∧
      ((n - c_m : ℕ) : ℝ) * successProb n α (windowPhi n α (k n) u) ≤ (5 / 4 : ℝ) * (k n : ℝ) ∧
      successProb n α (windowPhi n α (k n) u) ≤ 3 * ((k n : ℝ) / (n : ℝ)) := by
  have hG : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hk_nat := tendsto_nat_of_div_sqrt_tendsto ha hk
  have hk_top : Tendsto (fun n : ℕ ↦ (k n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hk_nat
  have hz_lim := tendsto_windowCenterZ_div_k hα0 hα1 ha hk
  have hk_rpow_small : ∀ᶠ n : ℕ in atTop, (k n : ℝ) ^ (-(3 / 8 : ℝ)) < 1 / 16 :=
    (tendsto_order.mp ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 8)).comp hk_top)).2
      (1 / 16) (by norm_num)
  have hk_sqrt_gt : ∀ᶠ n : ℕ in atTop, 4 * ((c_k : ℝ) + (c_m : ℝ) + 4) < Real.sqrt (k n) :=
    (Real.tendsto_sqrt_atTop.comp hk_top).eventually (eventually_gt_atTop _)
  have hk_div_n_small : ∀ᶠ n : ℕ in atTop, (k n : ℝ) / (n : ℝ) < 1 / 16 :=
    (tendsto_order.mp (tendsto_div_n_zero_of_div_sqrt_tendsto hk)).2 (1 / 16) (by norm_num)
  filter_upwards [eventually_gt_atTop (c_m + 4),
    hk_nat.eventually (eventually_gt_atTop (c_k + 16)),
    hk_rpow_small, hk_sqrt_gt, hk_div_n_small,
    (tendsto_order.mp hz_lim).1 (7 / 8) (by norm_num),
    (tendsto_order.mp (tendsto_windowRemRate_zero hα0 hα1 ha hk)).2 (1 / 4) (by norm_num),
    tendsto_window_cov_and_jac hα0 hα1 ha hk c_m c_k] with
    n hn_cm hk_ck hk_r38 hk_sqrt hk_dn hz_lo hε_lt ⟨_, _, hjac_u⟩
  have hn_pos : 0 < n := by omega
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hk_pos : 0 < k n := by omega
  have hkR : (0 : ℝ) < k n := Nat.cast_pos.mpr hk_pos
  have hsqrt_pos : 0 < Real.sqrt (k n) := Real.sqrt_pos.mpr hkR
  have hL_sqrt : windowL (k n) * Real.sqrt (k n) = (k n : ℝ) ^ windowExp :=
    windowL_mul_sqrt hkR
  have hk_th_lt : (k n : ℝ) ^ windowExp < (k n : ℝ) / 16 :=
    rpow_windowExp_lt_div_sixteen hkR hk_r38
  have hz_gt_k : (7 / 8 : ℝ) * (k n : ℝ) < windowCenterZ n α (k n) := by
    have := (lt_div_iff₀ hkR).mp hz_lo; linarith
  have hz_pos : 0 < windowCenterZ n α (k n) := by linarith
  have hk_lt_n_now : k n < n := by
    have := (div_lt_iff₀ hnR).mp hk_dn
    have : (k n : ℝ) < (n : ℝ) := by linarith
    exact_mod_cast this
  have hcast_m : ((n - c_m : ℕ) : ℝ) = (n : ℝ) - (c_m : ℝ) := Nat.cast_sub (by omega)
  intro u hu
  obtain ⟨hφ_gt1, hzu_lo, _⟩ := hjac_u u hu
  have hu_abs_lt : |u| < windowL (k n) := abs_lt.mpr hu
  have hu_sqrt_lt : |u| * Real.sqrt (k n) < (k n : ℝ) ^ windowExp := by
    calc |u| * Real.sqrt (k n) < windowL (k n) * Real.sqrt (k n) :=
          mul_lt_mul_of_pos_right hu_abs_lt hsqrt_pos
      _ = (k n : ℝ) ^ windowExp := hL_sqrt
  set t_u := u * Real.sqrt (k n) / windowCenterZ n α (k n)
  have ht_u_abs : |t_u| ≤ 1 / 2 := by
    dsimp [t_u]
    rw [abs_div, abs_mul, abs_of_pos hsqrt_pos, abs_of_pos hz_pos, div_le_iff₀ hz_pos]
    linarith
  have hws_eq : saddleWeight n α (k n) =
      (windowCenterZ n α (k n) / Real.Gamma (1 - α)) ^ (1 / α) := by
    rw [windowCenterZ_def, mul_div_cancel_right₀ _ hG.ne',
      ← rpow_mul (saddleWeight_nonneg n α (k n)), mul_one_div_cancel hα0.ne', rpow_one]
  have hφ_factor : windowPhi n α (k n) u = saddleWeight n α (k n) * (1 + t_u) ^ (1 / α) := by
    rw [hws_eq]
    dsimp [windowPhi, t_u]
    have h1_pos : 0 < 1 + u * Real.sqrt (k n) / windowCenterZ n α (k n) := by
      have := (abs_le.mp ht_u_abs).1
      dsimp [t_u] at this; linarith
    rw [← mul_rpow (div_nonneg hz_pos.le hG.le) h1_pos.le]
    congr 1
    field_simp [hz_pos.ne', hG.ne']
  have hφ_sub_ws : |windowPhi n α (k n) u - saddleWeight n α (k n)| ≤
      saddleWeight n α (k n) * (((2 : ℝ) ^ (1 / α) / α) * |t_u|) := by
    have h1 : windowPhi n α (k n) u - saddleWeight n α (k n) =
        saddleWeight n α (k n) * ((1 + t_u) ^ (1 / α) - 1) := by
      rw [hφ_factor]; ring
    rw [h1, abs_mul, abs_of_nonneg (saddleWeight_nonneg n α (k n))]
    exact mul_le_mul_of_nonneg_left (abs_rpow_one_div_sub_one_le hα0 hα1 ht_u_abs)
      (saddleWeight_nonneg n α (k n))
  have hφ_alpha : (windowPhi n α (k n) u) ^ α * Real.Gamma (1 - α) =
      windowCenterZ n α (k n) + u * Real.sqrt (k n) := by
    dsimp [windowPhi]
    have hpos : 0 ≤ (windowCenterZ n α (k n) + u * Real.sqrt (k n)) / Real.Gamma (1 - α) :=
      div_nonneg (by linarith) hG.le
    rw [← rpow_mul hpos, one_div_mul_cancel hα0.ne', rpow_one, div_mul_cancel₀ _ hG.ne']
  have hφ_nn : 0 ≤ windowPhi n α (k n) u := zero_le_one.trans hφ_gt1.le
  have hrem_lip := abs_mul_successProb_rem_sub_le (n := n) hα0 hα1 hn_pos
    (saddleWeight_nonneg n α (k n)) hφ_nn
  rw [hφ_alpha, mul_successProb_saddleWeight hα0 hk_pos hk_lt_n_now, ← windowCenterZ_def]
    at hrem_lip
  have hlhs_eq : |(windowCenterZ n α (k n) + u * Real.sqrt (k n) -
        (n : ℝ) * successProb n α (windowPhi n α (k n) u)) -
      (windowCenterZ n α (k n) - (k n : ℝ))| =
      |(n : ℝ) * successProb n α (windowPhi n α (k n) u) - (k n : ℝ) - u * Real.sqrt (k n)| := by
    rw [← abs_neg]; congr 1; ring
  rw [hlhs_eq] at hrem_lip
  have hscale_ws : (α / (1 - α)) *
      (saddleWeight n α (k n) * (((2 : ℝ) ^ (1 / α) / α) * |t_u|)) *
      (n : ℝ) * msmScale n α = windowRemRate n α (k n) * |u| * Real.sqrt (k n) := by
    set X := windowCenterZ n α (k n) / Real.Gamma (1 - α)
    have hX_pos : 0 < X := div_pos hz_pos hG
    have hXz : windowCenterZ n α (k n) = X * Real.Gamma (1 - α) := by
      dsimp [X]; exact (div_mul_cancel₀ _ hG.ne').symm
    have hXk : (windowCenterZ n α (k n) / (k n : ℝ)) * ((k n : ℝ) / (n : ℝ)) /
        Real.Gamma (1 - α) = X / (n : ℝ) := by
      dsimp [X]; field_simp [hkR.ne', hnR.ne', hG.ne']
    have hpowX : X ^ (1 / α) * X⁻¹ = X ^ ((1 - α) / α) := by
      rw [← rpow_neg_one X, ← rpow_add hX_pos]
      congr 1; field_simp [hα0.ne']; ring
    have hpown : (n : ℝ) * msmScale n α = ((n : ℝ)⁻¹) ^ ((1 - α) / α) := by
      rw [msmScale_def]
      nth_rw 1 [← rpow_one (n : ℝ)]
      rw [← rpow_add hnR, inv_rpow hnR.le, ← rpow_neg hnR.le]
      congr 1; field_simp [hα0.ne']; ring
    have htu_abs_eq : |t_u| = |u| * Real.sqrt (k n) * (X * Real.Gamma (1 - α))⁻¹ := by
      dsimp [t_u]
      rw [hXz, abs_div, abs_mul, abs_of_pos hsqrt_pos, abs_of_pos (mul_pos hX_pos hG),
        div_eq_mul_inv]
    dsimp [windowRemRate]
    rw [hws_eq, hXk, htu_abs_eq]
    change (α / (1 - α)) * (X ^ (1 / α) * (((2 : ℝ) ^ (1 / α) / α) *
          (|u| * Real.sqrt (k n) * (X * Real.Gamma (1 - α))⁻¹))) *
          (n : ℝ) * msmScale n α =
        (α / (1 - α)) * ((2 : ℝ) ^ (1 / α) / α) * (Real.Gamma (1 - α))⁻¹ *
          (X / (n : ℝ)) ^ ((1 - α) / α) * |u| * Real.sqrt (k n)
    calc (α / (1 - α)) * (X ^ (1 / α) * (((2 : ℝ) ^ (1 / α) / α) *
          (|u| * Real.sqrt (k n) * (X * Real.Gamma (1 - α))⁻¹))) *
          (n : ℝ) * msmScale n α
        = (α / (1 - α)) * ((2 : ℝ) ^ (1 / α) / α) * (Real.Gamma (1 - α))⁻¹ *
            ((X ^ (1 / α) * X⁻¹) * ((n : ℝ) * msmScale n α)) *
            |u| * Real.sqrt (k n) := by
            rw [mul_inv]; ring
      _ = (α / (1 - α)) * ((2 : ℝ) ^ (1 / α) / α) * (Real.Gamma (1 - α))⁻¹ *
            (X / (n : ℝ)) ^ ((1 - α) / α) * |u| * Real.sqrt (k n) := by
            rw [hpowX, hpown, ← mul_rpow hX_pos.le (inv_nonneg.mpr hnR.le),
              show X * (n : ℝ)⁻¹ = X / (n : ℝ) by ring]
  have hrem_u :
      |(n : ℝ) * successProb n α (windowPhi n α (k n) u) - (k n : ℝ) - u * Real.sqrt (k n)| ≤
        windowRemRate n α (k n) * |u| * Real.sqrt (k n) := by
    calc _ ≤ (α / (1 - α)) * |windowPhi n α (k n) u - saddleWeight n α (k n)| *
          (n : ℝ) * msmScale n α := hrem_lip
      _ ≤ (α / (1 - α)) * (saddleWeight n α (k n) * (((2 : ℝ) ^ (1 / α) / α) * |t_u|)) *
          (n : ℝ) * msmScale n α := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hφ_sub_ws (div_nonneg hα0.le (by linarith))) hnR.le)
            (msmScale_nonneg n α)
      _ = windowRemRate n α (k n) * |u| * Real.sqrt (k n) := hscale_ws
  set p := successProb n α (windowPhi n α (k n) u)
  have hp_lt_one : p < 1 := successProb_lt_one hα0 hφ_nn
  set m := n - c_m
  have hnp_diff : |(n : ℝ) * p - (k n : ℝ)| ≤ (5 / 4 : ℝ) * (k n : ℝ) ^ windowExp := by
    have h1 : |(n : ℝ) * p - (k n : ℝ)| ≤
        |u * Real.sqrt (k n)| + |(n : ℝ) * p - (k n : ℝ) - u * Real.sqrt (k n)| := by
      have : (n : ℝ) * p - (k n : ℝ) =
          u * Real.sqrt (k n) + ((n : ℝ) * p - (k n : ℝ) - u * Real.sqrt (k n)) := by ring
      nth_rw 1 [this]
      exact abs_add_le _ _
    have h2 : |u * Real.sqrt (k n)| = |u| * Real.sqrt (k n) := by
      rw [abs_mul, abs_of_pos hsqrt_pos]
    have h3 : windowRemRate n α (k n) * |u| * Real.sqrt (k n) ≤
        (1 / 4 : ℝ) * (k n : ℝ) ^ windowExp := by
      calc windowRemRate n α (k n) * |u| * Real.sqrt (k n)
          ≤ (1 / 4 : ℝ) * (|u| * Real.sqrt (k n)) := by
            have := mul_le_mul_of_nonneg_right hε_lt.le (mul_nonneg (abs_nonneg u) hsqrt_pos.le)
            linarith
        _ ≤ (1 / 4 : ℝ) * (k n : ℝ) ^ windowExp := by linarith
    linarith
  have hth_gt_const : 4 * ((c_k : ℝ) + (c_m : ℝ) + 4) < (k n : ℝ) ^ windowExp := by
    have hle : Real.sqrt (k n) ≤ (k n : ℝ) ^ windowExp := by
      rw [Real.sqrt_eq_rpow]
      exact rpow_le_rpow_of_exponent_le (by exact_mod_cast hk_pos) (by rw [windowExp_def]; norm_num)
    linarith
  have hp_nn : 0 ≤ p := successProb_nonneg (n := n) hα0 hφ_nn
  clear_value p m
  have hnp_abs := abs_le.mp hnp_diff
  have hnp_lo : (7 / 8 : ℝ) * (k n : ℝ) ≤ (n : ℝ) * p := by linarith [hnp_abs.1, hk_th_lt]
  have hnp_hi : (n : ℝ) * p ≤ (9 / 8 : ℝ) * (k n : ℝ) := by linarith [hnp_abs.2, hk_th_lt]
  have hp_le_3kn : p ≤ 3 * ((k n : ℝ) / (n : ℝ)) := by
    have h1 : (n : ℝ) * p ≤ 3 * (k n : ℝ) := by linarith
    calc p = ((n : ℝ) * p) / (n : ℝ) := (mul_div_cancel_left₀ p hnR.ne').symm
      _ ≤ (3 * (k n : ℝ)) / (n : ℝ) := div_le_div_of_nonneg_right h1 hnR.le
      _ = 3 * ((k n : ℝ) / (n : ℝ)) := by ring
  have hcmp_le : (c_m : ℝ) * p ≤ (c_m : ℝ) :=
    mul_le_of_le_one_right (Nat.cast_nonneg _) hp_lt_one.le
  have hmp_lo : (3 / 4 : ℝ) * (k n : ℝ) ≤ (m : ℝ) * p := by
    have hm_eq : (m : ℝ) * p = (n : ℝ) * p - (c_m : ℝ) * p := by rw [hcast_m, sub_mul]
    linarith
  have hmp_hi : (m : ℝ) * p ≤ (5 / 4 : ℝ) * (k n : ℝ) := by
    have hm_eq : (m : ℝ) * p = (n : ℝ) * p - (c_m : ℝ) * p := by rw [hcast_m, sub_mul]
    have : 0 ≤ (c_m : ℝ) * p := mul_nonneg (Nat.cast_nonneg _) hp_nn
    linarith
  exact ⟨hrem_u, hmp_lo, hmp_hi, hp_le_3kn⟩

lemma tendsto_window_gauss_sandwich {α a : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ha : 0 < a)
    {k : ℕ → ℕ} (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / Real.sqrt n) atTop (𝓝 a))
    (c_m c_k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ u ∈ Ioo (-windowL (k n)) (windowL (k n)),
      Real.exp (-windowErrMax (k n)) * windowGaussApprox n α (k n) c_m c_k u ≤
        windowIntegrand n α (k n) c_m c_k u ∧
      windowIntegrand n α (k n) c_m c_k u ≤
        Real.exp (windowErrMax (k n)) * windowGaussApprox n α (k n) c_m c_k u := by
  have hG : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hk_nat := tendsto_nat_of_div_sqrt_tendsto ha hk
  have hk_top : Tendsto (fun n : ℕ ↦ (k n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hk_nat
  have hk_rpow_small : ∀ᶠ n : ℕ in atTop, (k n : ℝ) ^ (-(3 / 8 : ℝ)) < 1 / 16 :=
    (tendsto_order.mp ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 8)).comp hk_top)).2
      (1 / 16) (by norm_num)
  have hk_sqrt_gt : ∀ᶠ n : ℕ in atTop, 4 * ((c_k : ℝ) + (c_m : ℝ) + 4) < Real.sqrt (k n) :=
    (Real.tendsto_sqrt_atTop.comp hk_top).eventually (eventually_gt_atTop _)
  have hk_div_n_small : ∀ᶠ n : ℕ in atTop, (k n : ℝ) / (n : ℝ) < 1 / 16 :=
    (tendsto_order.mp (tendsto_div_n_zero_of_div_sqrt_tendsto hk)).2 (1 / 16) (by norm_num)
  have hcm_div_n_small : ∀ᶠ n : ℕ in atTop, (c_m : ℝ) / (n : ℝ) < 1 / 4 :=
    (tendsto_order.mp (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)).2
      (1 / 4) (by norm_num)
  filter_upwards [eventually_gt_atTop (c_m + 4),
    hk_nat.eventually (eventually_gt_atTop (c_k + 16)),
    hk_rpow_small, hk_sqrt_gt, hk_div_n_small, hcm_div_n_small,
    (tendsto_order.mp (tendsto_windowRemRate_zero hα0 hα1 ha hk)).2 (1 / 4) (by norm_num),
    tendsto_window_cov_and_jac hα0 hα1 ha hk c_m c_k,
    tendsto_window_rem_and_mean hα0 hα1 ha hk c_m c_k] with
    n hn_cm hk_ck hk_r38 hk_sqrt hk_dn hcm_dn hε_lt ⟨_, _, hjac_u⟩ hrm_u
  have hn_pos : 0 < n := by omega
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hk_pos : 0 < k n := by omega
  have hkR : (0 : ℝ) < k n := Nat.cast_pos.mpr hk_pos
  have hsqrt_pos : 0 < Real.sqrt (k n) := Real.sqrt_pos.mpr hkR
  have hL_sqrt : windowL (k n) * Real.sqrt (k n) = (k n : ℝ) ^ windowExp :=
    windowL_mul_sqrt hkR
  have hk_th_lt : (k n : ℝ) ^ windowExp < (k n : ℝ) / 16 :=
    rpow_windowExp_lt_div_sixteen hkR hk_r38
  have hm_gt_2k : 2 * (k n) + c_k < n - c_m := by
    have h1 : (k n : ℝ) < (1 / 16 : ℝ) * (n : ℝ) := (div_lt_iff₀ hnR).mp hk_dn
    have h2 : (c_m : ℝ) < (1 / 4 : ℝ) * (n : ℝ) := (div_lt_iff₀ hnR).mp hcm_dn
    have h3 : (c_k : ℝ) < (k n : ℝ) := by exact_mod_cast (by omega : c_k < k n)
    have hR : (2 * (k n : ℝ) + (c_k : ℝ)) < (n : ℝ) - (c_m : ℝ) := by linarith
    have hcast_sub : ((n - c_m : ℕ) : ℝ) = (n : ℝ) - (c_m : ℝ) := Nat.cast_sub (by omega)
    rw [← hcast_sub] at hR
    exact_mod_cast hR
  have hkm_lt : k n - c_k < n - c_m := by omega
  have hcast_m : ((n - c_m : ℕ) : ℝ) = (n : ℝ) - (c_m : ℝ) := Nat.cast_sub (by omega)
  have hcast_k : ((k n - c_k : ℕ) : ℝ) = (k n : ℝ) - (c_k : ℝ) :=
    Nat.cast_sub (by omega : c_k ≤ k n)
  have hth_gt_const : 4 * ((c_k : ℝ) + (c_m : ℝ) + 4) < (k n : ℝ) ^ windowExp := by
    have hle : Real.sqrt (k n) ≤ (k n : ℝ) ^ windowExp := by
      rw [Real.sqrt_eq_rpow]
      exact rpow_le_rpow_of_exponent_le (by exact_mod_cast hk_pos) (by rw [windowExp_def]; norm_num)
    linarith
  intro u hu
  obtain ⟨hφ_gt1, _, hF_eq⟩ := hjac_u u hu
  obtain ⟨hrem_u, hmp_lo, hmp_hi, hp_le_3kn⟩ := hrm_u u hu
  have hu_abs_lt : |u| < windowL (k n) := abs_lt.mpr hu
  have hu_sqrt_lt : |u| * Real.sqrt (k n) < (k n : ℝ) ^ windowExp := by
    calc |u| * Real.sqrt (k n) < windowL (k n) * Real.sqrt (k n) :=
          mul_lt_mul_of_pos_right hu_abs_lt hsqrt_pos
      _ = (k n : ℝ) ^ windowExp := hL_sqrt
  have hφ_nn : 0 ≤ windowPhi n α (k n) u := zero_le_one.trans hφ_gt1.le
  set p := successProb n α (windowPhi n α (k n) u)
  have hp_nn : 0 ≤ p := successProb_nonneg (n := n) hα0 hφ_nn
  have hp_lt_one : p < 1 := successProb_lt_one hα0 hφ_nn
  set m := n - c_m
  set k' := k n - c_k
  have hnp_diff : |(n : ℝ) * p - (k n : ℝ)| ≤ (5 / 4 : ℝ) * (k n : ℝ) ^ windowExp := by
    have h1 : |(n : ℝ) * p - (k n : ℝ)| ≤
        |u * Real.sqrt (k n)| + |(n : ℝ) * p - (k n : ℝ) - u * Real.sqrt (k n)| := by
      have : (n : ℝ) * p - (k n : ℝ) =
          u * Real.sqrt (k n) + ((n : ℝ) * p - (k n : ℝ) - u * Real.sqrt (k n)) := by ring
      nth_rw 1 [this]
      exact abs_add_le _ _
    have h2 : |u * Real.sqrt (k n)| = |u| * Real.sqrt (k n) := by
      rw [abs_mul, abs_of_pos hsqrt_pos]
    have h3 : windowRemRate n α (k n) * |u| * Real.sqrt (k n) ≤
        (1 / 4 : ℝ) * (k n : ℝ) ^ windowExp := by
      calc windowRemRate n α (k n) * |u| * Real.sqrt (k n)
          ≤ (1 / 4 : ℝ) * (|u| * Real.sqrt (k n)) := by
            have := mul_le_mul_of_nonneg_right hε_lt.le (mul_nonneg (abs_nonneg u) hsqrt_pos.le)
            linarith
        _ ≤ (1 / 4 : ℝ) * (k n : ℝ) ^ windowExp := by linarith
    linarith
  have hcmp_le : (c_m : ℝ) * p ≤ (c_m : ℝ) :=
    mul_le_of_le_one_right (Nat.cast_nonneg _) hp_lt_one.le
  have hp_val : p = successProb n α (windowPhi n α (k n) u) := rfl
  have hm_val : m = n - c_m := rfl
  have hk'_val : k' = k n - c_k := rfl
  clear_value p m k'
  have hp_pos : 0 < p := by
    by_contra hp0
    push Not at hp0
    have hp_eq0 : p = 0 := le_antisymm hp0 hp_nn
    rw [hp_eq0, mul_zero] at hmp_lo
    linarith
  have hp_lt_quarter : p < 1 / 4 := by linarith
  have hdev_bound : |(k' : ℝ) - (m : ℝ) * p| ≤ 2 * (k n : ℝ) ^ windowExp := by
    have hrew : (k' : ℝ) - (m : ℝ) * p =
        -((n : ℝ) * p - (k n : ℝ)) + ((c_m : ℝ) * p - (c_k : ℝ)) := by
      rw [hcast_k, hcast_m]; ring
    have h1 : |(c_m : ℝ) * p - (c_k : ℝ)| ≤ (c_m : ℝ) + (c_k : ℝ) := by
      rw [abs_le]
      refine ⟨by linarith [mul_nonneg (Nat.cast_nonneg c_m) hp_nn,
          (Nat.cast_nonneg c_k : (0 : ℝ) ≤ c_k)],
        by linarith [hcmp_le, (Nat.cast_nonneg c_k : (0 : ℝ) ≤ c_k)]⟩
    rw [hrew]
    calc |-((n : ℝ) * p - (k n : ℝ)) + ((c_m : ℝ) * p - (c_k : ℝ))|
        ≤ |-((n : ℝ) * p - (k n : ℝ))| + |(c_m : ℝ) * p - (c_k : ℝ)| := abs_add_le _ _
      _ = |(n : ℝ) * p - (k n : ℝ)| + |(c_m : ℝ) * p - (c_k : ℝ)| := by rw [abs_neg]
      _ ≤ 2 * (k n : ℝ) ^ windowExp := by linarith
  have hmq_lo : 2 * (k n : ℝ) ≤ (m : ℝ) * (1 - p) := by
    have hm_ge : 2 * (k n : ℝ) ≤ (m : ℝ) * (3 / 4 : ℝ) := by
      have h1 : 16 * (k n : ℝ) < (n : ℝ) := by
        have h1' : (k n : ℝ) < (1 / 16 : ℝ) * (n : ℝ) := (div_lt_iff₀ hnR).mp hk_dn
        linarith
      have h2 : (c_m : ℝ) < (1 / 4 : ℝ) * (n : ℝ) := (div_lt_iff₀ hnR).mp hcm_dn
      rw [hcast_m]; linarith
    have h1p_ge : (3 / 4 : ℝ) ≤ 1 - p := by linarith
    calc 2 * (k n : ℝ) ≤ (m : ℝ) * (3 / 4 : ℝ) := hm_ge
      _ ≤ (m : ℝ) * (1 - p) := mul_le_mul_of_nonneg_left h1p_ge (Nat.cast_nonneg m)
  have hdev1 : |(k' : ℝ) - (m : ℝ) * p| ≤ (m : ℝ) * p / 2 := by linarith
  have hdev2 : |(k' : ℝ) - (m : ℝ) * p| ≤ (m : ℝ) * (1 - p) / 2 := by linarith
  have hk'_pos : 0 < k' := by
    have hposR : (0 : ℝ) < (k' : ℝ) := by linarith only [hkR, hmp_lo, (abs_le.mp hdev1).1]
    exact_mod_cast hposR
  have hbclt := binomial_pmf_local_limit hk'_pos hkm_lt hp_pos hp_lt_one hdev1 hdev2
  set err_u :=
    1 / (12 * (m : ℝ)) + 1 / (12 * (k' : ℝ)) + 1 / (12 * ((m - k' : ℕ) : ℝ)) +
      |(k' : ℝ) - (m : ℝ) * p| / ((m : ℝ) * p) +
      |(k' : ℝ) - (m : ℝ) * p| / ((m : ℝ) * (1 - p)) +
      2 * |(k' : ℝ) - (m : ℝ) * p| ^ 3 / ((m : ℝ) * p) ^ 2 +
      2 * |(k' : ℝ) - (m : ℝ) * p| ^ 3 / ((m : ℝ) * (1 - p)) ^ 2
  have herr_le : err_u ≤ windowErrMax (k n) := by
    have hm_ge_k : (k n : ℝ) ≤ (m : ℝ) := by
      have hm_gtR : (k n : ℝ) < (m : ℝ) := by
        have : (2 * (k n : ℝ) + (c_k : ℝ)) < (m : ℝ) := by exact_mod_cast hm_gt_2k
        linarith only [this, hkR, (Nat.cast_nonneg c_k : (0 : ℝ) ≤ c_k)]
      exact hm_gtR.le
    have hk'_ge_half : (k n : ℝ) / 2 ≤ (k' : ℝ) := by
      rw [hcast_k]
      linarith only [hkR, hth_gt_const, hk_th_lt, (Nat.cast_nonneg c_m : (0 : ℝ) ≤ c_m)]
    have hmk'_ge_k : (k n : ℝ) ≤ ((m - k' : ℕ) : ℝ) := by
      rw [Nat.cast_sub hkm_lt.le]
      have h1 : (k' : ℝ) ≤ (k n : ℝ) := by
        rw [hcast_k]; linarith only [(Nat.cast_nonneg c_k : (0 : ℝ) ≤ c_k)]
      have h2 : 3 * (k n : ℝ) ≤ (m : ℝ) := by
        have h1' : 16 * (k n : ℝ) < (n : ℝ) := by
          have := (div_lt_iff₀ hnR).mp hk_dn
          linarith only [this, hnR]
        have h2' : (c_m : ℝ) < (1 / 4 : ℝ) * (n : ℝ) := (div_lt_iff₀ hnR).mp hcm_dn
        rw [hcast_m]; linarith only [h1', h2', hkR]
      linarith only [h1, h2]
    have ht1 : 1 / (12 * (m : ℝ)) + 1 / (12 * (k' : ℝ)) + 1 / (12 * ((m - k' : ℕ) : ℝ)) ≤
        1 / (k n : ℝ) := by
      have a1 : 1 / (12 * (m : ℝ)) ≤ 1 / (12 * (k n : ℝ)) :=
        div_le_div_of_nonneg_left zero_le_one (mul_pos (by norm_num) hkR)
          (mul_le_mul_of_nonneg_left hm_ge_k (by norm_num))
      have a2 : 1 / (12 * (k' : ℝ)) ≤ 1 / (6 * (k n : ℝ)) :=
        div_le_div_of_nonneg_left zero_le_one (mul_pos (by norm_num) hkR)
          (by linarith only [hk'_ge_half])
      have a3 : 1 / (12 * ((m - k' : ℕ) : ℝ)) ≤ 1 / (12 * (k n : ℝ)) :=
        div_le_div_of_nonneg_left zero_le_one (mul_pos (by norm_num) hkR)
          (mul_le_mul_of_nonneg_left hmk'_ge_k (by norm_num))
      have hsum : 1 / (12 * (k n : ℝ)) + 1 / (6 * (k n : ℝ)) + 1 / (12 * (k n : ℝ)) =
          (1 / 3 : ℝ) * (1 / (k n : ℝ)) := by field_simp [hkR.ne']; ring
      have hpos_inv : 0 < 1 / (k n : ℝ) := one_div_pos.mpr hkR
      linarith only [a1, a2, a3, hsum, hpos_inv]
    have ht2 : |(k' : ℝ) - (m : ℝ) * p| / ((m : ℝ) * p) +
        |(k' : ℝ) - (m : ℝ) * p| / ((m : ℝ) * (1 - p)) ≤
        8 * (k n : ℝ) ^ (-(3 / 8 : ℝ)) := by
      have b1 : |(k' : ℝ) - (m : ℝ) * p| / ((m : ℝ) * p) ≤
          (2 * (k n : ℝ) ^ windowExp) / ((3 / 4 : ℝ) * (k n : ℝ)) := by
        calc |(k' : ℝ) - (m : ℝ) * p| / ((m : ℝ) * p)
            ≤ (2 * (k n : ℝ) ^ windowExp) / ((m : ℝ) * p) :=
              div_le_div_of_nonneg_right hdev_bound (by linarith only [hkR, hmp_lo])
          _ ≤ (2 * (k n : ℝ) ^ windowExp) / ((3 / 4 : ℝ) * (k n : ℝ)) :=
              div_le_div_of_nonneg_left
                (mul_nonneg zero_le_two (rpow_nonneg hkR.le _))
                (mul_pos (by norm_num) hkR) hmp_lo
      have b2 : |(k' : ℝ) - (m : ℝ) * p| / ((m : ℝ) * (1 - p)) ≤
          (2 * (k n : ℝ) ^ windowExp) / (2 * (k n : ℝ)) := by
        calc |(k' : ℝ) - (m : ℝ) * p| / ((m : ℝ) * (1 - p))
            ≤ (2 * (k n : ℝ) ^ windowExp) / ((m : ℝ) * (1 - p)) :=
              div_le_div_of_nonneg_right hdev_bound (by linarith only [hkR, hmq_lo])
          _ ≤ (2 * (k n : ℝ) ^ windowExp) / (2 * (k n : ℝ)) :=
              div_le_div_of_nonneg_left
                (mul_nonneg zero_le_two (rpow_nonneg hkR.le _))
                (mul_pos zero_lt_two hkR) hmq_lo
      have b3 : (2 * (k n : ℝ) ^ windowExp) / ((3 / 4 : ℝ) * (k n : ℝ)) +
          (2 * (k n : ℝ) ^ windowExp) / (2 * (k n : ℝ)) =
          (11 / 3 : ℝ) * ((k n : ℝ) ^ windowExp / (k n : ℝ)) := by field_simp [hkR.ne']; ring
      rw [rpow_windowExp_div hkR] at b3
      have hpos_r : 0 < (k n : ℝ) ^ (-(3 / 8 : ℝ)) := rpow_pos_of_pos hkR _
      linarith only [b1, b2, b3, hpos_r]
    have ht3 : 2 * |(k' : ℝ) - (m : ℝ) * p| ^ 3 / ((m : ℝ) * p) ^ 2 +
        2 * |(k' : ℝ) - (m : ℝ) * p| ^ 3 / ((m : ℝ) * (1 - p)) ^ 2 ≤
        36 * (k n : ℝ) ^ (-(1 / 8 : ℝ)) := by
      have hcube : 2 * |(k' : ℝ) - (m : ℝ) * p| ^ 3 ≤ 16 * ((k n : ℝ) ^ windowExp) ^ 3 := by
        have h0 := pow_le_pow_left₀ (abs_nonneg _) hdev_bound 3
        calc 2 * |(k' : ℝ) - (m : ℝ) * p| ^ 3 ≤ 2 * (2 * (k n : ℝ) ^ windowExp) ^ 3 :=
              mul_le_mul_of_nonneg_left h0 zero_le_two
          _ = 16 * ((k n : ℝ) ^ windowExp) ^ 3 := by ring
      have hmp_sq : ((3 / 4 : ℝ) * (k n : ℝ)) ^ 2 ≤ ((m : ℝ) * p) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg (by norm_num) hkR.le) hmp_lo 2
      have hmq_sq : (2 * (k n : ℝ)) ^ 2 ≤ ((m : ℝ) * (1 - p)) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg zero_le_two hkR.le) hmq_lo 2
      have hnum_nn : 0 ≤ 16 * ((k n : ℝ) ^ windowExp) ^ 3 :=
        mul_nonneg (by norm_num) (pow_nonneg (rpow_nonneg hkR.le _) 3)
      have c1 : 2 * |(k' : ℝ) - (m : ℝ) * p| ^ 3 / ((m : ℝ) * p) ^ 2 ≤
          (16 * ((k n : ℝ) ^ windowExp) ^ 3) / (((3 / 4 : ℝ) * (k n : ℝ)) ^ 2) := by
        calc 2 * |(k' : ℝ) - (m : ℝ) * p| ^ 3 / ((m : ℝ) * p) ^ 2
            ≤ (16 * ((k n : ℝ) ^ windowExp) ^ 3) / ((m : ℝ) * p) ^ 2 :=
              div_le_div_of_nonneg_right hcube (sq_nonneg _)
          _ ≤ (16 * ((k n : ℝ) ^ windowExp) ^ 3) / (((3 / 4 : ℝ) * (k n : ℝ)) ^ 2) :=
              div_le_div_of_nonneg_left hnum_nn
                (sq_pos_of_pos (mul_pos (by norm_num) hkR)) hmp_sq
      have c2 : 2 * |(k' : ℝ) - (m : ℝ) * p| ^ 3 / ((m : ℝ) * (1 - p)) ^ 2 ≤
          (16 * ((k n : ℝ) ^ windowExp) ^ 3) / ((2 * (k n : ℝ)) ^ 2) := by
        calc 2 * |(k' : ℝ) - (m : ℝ) * p| ^ 3 / ((m : ℝ) * (1 - p)) ^ 2
            ≤ (16 * ((k n : ℝ) ^ windowExp) ^ 3) / ((m : ℝ) * (1 - p)) ^ 2 :=
              div_le_div_of_nonneg_right hcube (sq_nonneg _)
          _ ≤ (16 * ((k n : ℝ) ^ windowExp) ^ 3) / ((2 * (k n : ℝ)) ^ 2) :=
              div_le_div_of_nonneg_left hnum_nn
                (sq_pos_of_pos (mul_pos zero_lt_two hkR)) hmq_sq
      have hpow_3 : ((k n : ℝ) ^ windowExp) ^ 3 / (k n : ℝ) ^ 2 = (k n : ℝ) ^ (-(1 / 8 : ℝ)) := by
        rw [← rpow_natCast ((k n : ℝ) ^ windowExp) 3, ← rpow_mul hkR.le,
          ← rpow_natCast (k n : ℝ) 2, div_eq_mul_inv, ← rpow_neg hkR.le, ← rpow_add hkR,
          windowExp_def]
        congr 1; push_cast; norm_num
      have c3 : (16 * ((k n : ℝ) ^ windowExp) ^ 3) / (((3 / 4 : ℝ) * (k n : ℝ)) ^ 2) +
          (16 * ((k n : ℝ) ^ windowExp) ^ 3) / ((2 * (k n : ℝ)) ^ 2) =
          (292 / 9 : ℝ) * (((k n : ℝ) ^ windowExp) ^ 3 / (k n : ℝ) ^ 2) := by
        field_simp [hkR.ne']; ring
      rw [hpow_3] at c3
      have hpos_r : 0 < (k n : ℝ) ^ (-(1 / 8 : ℝ)) := rpow_pos_of_pos hkR _
      linarith only [c1, c2, c3, hpos_r]
    dsimp [err_u, windowErrMax]
    linarith only [ht1, ht2, ht3]
  set pref := (Real.Gamma (1 - α) /
      (windowCenterZ n α (k n) / (k n : ℝ) + u / Real.sqrt (k n)) ^ 2) * Real.sqrt (k n)
  have hpref_nn : 0 ≤ pref :=
    mul_nonneg (div_nonneg hG.le (sq_nonneg _)) (Real.sqrt_nonneg _)
  set gauss_u := (2 * π * (m : ℝ) * p * (1 - p)) ^ (-(1 / 2 : ℝ)) *
    Real.exp (-((k' : ℝ) - (m : ℝ) * p) ^ 2 / (2 * (m : ℝ) * p * (1 - p)))
  have hgauss_nn : 0 ≤ gauss_u :=
    mul_nonneg
      (rpow_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two Real.pi_pos.le)
        (Nat.cast_nonneg _)) hp_nn) (sub_nonneg.mpr hp_lt_one.le)) _)
      (Real.exp_pos _).le
  have hpmf_eq : shiftedBinomPmf n α (k n) c_m c_k (windowPhi n α (k n) u) =
      (Nat.choose m k' : ℝ) * p ^ k' * (1 - p) ^ (m - k') := by
    rw [hp_val, hm_val, hk'_val]
    dsimp [shiftedBinomPmf]
  have hlo : Real.exp (-windowErrMax (k n)) * (pref * gauss_u) ≤
      windowIntegrand n α (k n) c_m c_k u := by
    rw [hF_eq]
    calc Real.exp (-windowErrMax (k n)) * (pref * gauss_u)
        ≤ Real.exp (-err_u) * (pref * gauss_u) :=
          mul_le_mul_of_nonneg_right
            (Real.exp_le_exp.mpr (neg_le_neg herr_le)) (mul_nonneg hpref_nn hgauss_nn)
      _ = pref * (Real.exp (-err_u) * gauss_u) := by ring
      _ ≤ pref * shiftedBinomPmf n α (k n) c_m c_k (windowPhi n α (k n) u) := by
          rw [hpmf_eq]; exact mul_le_mul_of_nonneg_left hbclt.1 hpref_nn
  have hhi : windowIntegrand n α (k n) c_m c_k u ≤
      Real.exp (windowErrMax (k n)) * (pref * gauss_u) := by
    rw [hF_eq, hpmf_eq]
    calc pref * ((Nat.choose m k' : ℝ) * p ^ k' * (1 - p) ^ (m - k'))
        ≤ pref * (Real.exp err_u * gauss_u) := mul_le_mul_of_nonneg_left hbclt.2 hpref_nn
      _ = Real.exp err_u * (pref * gauss_u) := by ring
      _ ≤ Real.exp (windowErrMax (k n)) * (pref * gauss_u) :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr herr_le)
            (mul_nonneg hpref_nn hgauss_nn)
  have hrew_gauss : pref * gauss_u = windowGaussApprox n α (k n) c_m c_k u := by
    dsimp [pref, gauss_u, windowGaussApprox]
    rw [hp_val, hm_val, hk'_val]; ring
  rw [hrew_gauss] at hlo hhi
  exact ⟨hlo, hhi⟩

end Papers.arxiv_2603_13159

end
