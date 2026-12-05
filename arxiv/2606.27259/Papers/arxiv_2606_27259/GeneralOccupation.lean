module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chenqi Jiang, Miranda Holmes-Cerfon, "A
   modified Euler-Maruyama method to simulate a one-dimensional sticky diffusion",
   arXiv:2606.27259v1, https://arxiv.org/abs/2606.27259. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_27259.GeneralScheme
public import Papers.arxiv_2606_27259.SbmGlobal

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Boundary-Layer Jump Approximation and Occupation Estimate for General Sticky Diffusions

Formalizes Section 4.4.2, Lemma 4.4, Lemma 4.19, and their Appendix A.2 proofs from
`arXiv:2606.27259v1` under standard Lean axioms, proving the `O(√h)` jump-probability comparison
under `σ(0) = 1` and the uniform `O(1)` extended-layer occupation bound for general diffusions.

## Main declarations

* `lemma_lambda_approx` — `O(√h)` comparison between `diffusionLambda` and `sbmLambda` on
  `[0, √(3h)]` under `σ(0) = 1` (Lemma 4.19).
* `lemma_key_diffusion_general` — uniform `O(1)` bound on `∑_{k < N} E[X_k 1_{Ω_{br}}(X_k)]` over
  `0 < h < δ` with `N * h = T` and `x₀ ≥ 0` via a `C^2`-truncated barrier, auxiliary operator `P_0`
  coupling, three-region exterior estimates, and `σ(0)` rescaling (Lemma 4.4).

## Source correspondence & errata

* `main.tex`, Sections 4.2, 4.4.2, and Appendix A.2.
* Source discrepancies: None (using cutoff scale `R = r₀ / 5 > 0` avoids assuming `r₀ > 5`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Filter Topology

namespace Papers.arxiv_2606_27259

/-! ### Section 1: Jump-Probability Approximation (`lemma_lambda_approx`) -/

private theorem local_coeff_bounds_and_lip {b σ : ℝ → ℝ} (hreg : AssumpLocalCoeffReg b σ)
    (hσ0 : σ 0 = 1) :
    ∃ r₀ > 0, ∃ B_M ≥ 0, ∃ σ₁ > 0, ∃ σ₂ ≥ σ₁, ∃ Dσ ≥ 0,
      (∀ y ∈ Set.Icc 0 r₀, |b y| ≤ B_M ∧ σ y ∈ Set.Icc σ₁ σ₂ ∧ |σ y - 1| ≤ Dσ * y) := by
  obtain ⟨r₀, hr₀, hb_cd, hσ_cd, _, σ₁, hσ₁, hσ_ge⟩ := (assumpLocalCoeffReg_def b σ).mp hreg
  obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hb_cd.continuousOn
  obtain ⟨xσ₂, hxσ₂, hσ_max⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hr₀.le) hσ_cd.continuousOn
  have hc_d : ContinuousOn (derivWithin σ (Set.Icc 0 r₀)) (Set.Icc 0 r₀) := by
    rw [← iteratedDerivWithin_one]
    exact hσ_cd.continuousOn_iteratedDerivWithin (by norm_num) (uniqueDiffOn_Icc hr₀)
  obtain ⟨D₀, hD₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hc_d
  refine ⟨r₀, hr₀, max B₀ 0, le_max_right _ _, σ₁, hσ₁, σ xσ₂, hσ_ge xσ₂ hxσ₂, max D₀ 0,
    le_max_right _ _, fun y hy ↦ ⟨(hB₀ y hy).trans (le_max_left _ _), ⟨hσ_ge y hy, hσ_max hy⟩, ?_⟩⟩
  rcases eq_or_lt_of_le hy.1 with rfl | hy_pos
  · simp [hσ0]
  · obtain ⟨c, hc, hs⟩ := exists_hasDerivAt_eq_slope σ _ hy_pos
      (hσ_cd.continuousOn.mono (Set.Icc_subset_Icc_right hy.2)) fun z hz ↦
        ((hσ_cd.differentiableOn (by norm_num)) z ⟨hz.1.le, hz.2.le.trans hy.2⟩).hasDerivWithinAt
          |>.hasDerivAt (Filter.mem_of_superset (Ioo_mem_nhds hz.1 (hz.2.trans_le hy.2))
            Set.Ioo_subset_Icc_self)
    rw [sub_zero, hσ0] at hs; rw [((eq_div_iff hy_pos.ne').mp hs).symm, abs_mul, abs_of_pos hy_pos]
    exact mul_le_mul_of_nonneg_right
      ((hD₀ c ⟨hc.1.le, hc.2.le.trans hy.2⟩).trans (le_max_left _ _)) hy_pos.le

private theorem sigma_pow_sub_one_bounds {u σ₂ Dσ x : ℝ} (hu0 : 0 ≤ u) (hu2 : u ≤ σ₂)
    (hσ₂ : 1 ≤ σ₂) (hlip : |u - 1| ≤ Dσ * x) :
    let Cσ := (σ₂ ^ 3 + σ₂ ^ 2 + σ₂ + 1) * Dσ
    |u - 1| ≤ Cσ * x ∧ |u ^ 2 - 1| ≤ Cσ * x ∧ |u ^ 3 - 1| ≤ Cσ * x ∧ |u ^ 4 - 1| ≤ Cσ * x := by
  intro Cσ; have hDx : 0 ≤ Dσ * x := (abs_nonneg _).trans hlip
  have hσ₂_nn : 0 ≤ σ₂ := zero_le_one.trans hσ₂
  have hS {p : ℝ} (hp : 0 ≤ p) (hle : p ≤ σ₂ ^ 3 + σ₂ ^ 2 + σ₂ + 1) : |u - 1| * p ≤ Cσ * x :=
    (mul_le_mul hlip hle hp hDx).trans_eq (by dsimp [Cσ]; ring)
  have hu2_le := pow_le_pow_left₀ hu0 hu2 2; have hu3_le := pow_le_pow_left₀ hu0 hu2 3
  refine ⟨by simpa using hS zero_le_one (by linarith [pow_nonneg hσ₂_nn 3, sq_nonneg σ₂]),
    ?_, ?_, ?_⟩
  · rw [show u ^ 2 - 1 = (u - 1) * (u + 1) by ring, abs_mul, abs_of_nonneg (a := u + 1) (by
      positivity)]; exact hS (by positivity) (by linarith [hu2, pow_nonneg hσ₂_nn 3, sq_nonneg σ₂])
  · rw [show u ^ 3 - 1 = (u - 1) * (u ^ 2 + u + 1) by ring, abs_mul,
      abs_of_nonneg (a := u ^ 2 + u + 1) (by positivity)]
    exact hS (by positivity) (by linarith [hu2_le, hu2, pow_nonneg hσ₂_nn 3])
  · rw [show u ^ 4 - 1 = (u - 1) * (u ^ 3 + u ^ 2 + u + 1) by ring, abs_mul,
      abs_of_nonneg (a := u ^ 3 + u ^ 2 + u + 1) (by positivity)]
    exact hS (by positivity) (by linarith [hu3_le, hu2_le, hu2])

/-- In the normalized case `σ(0) = 1`, the general sticky-diffusion jump probability
`diffusionLambda b σ κ h x` approximates the SBM jump probability `sbmLambda κ h x` to order
`O(√h)` uniformly on `[0, √(3h)]`. -/
theorem lemma_lambda_approx {b σ : ℝ → ℝ} {κ : ℝ} (hκ : 0 < κ)
    (hreg : AssumpLocalCoeffReg b σ) (hσ0 : σ 0 = 1) :
    ∃ δ > 0, ∃ K > 0, ∀ {h : ℝ}, h ∈ Set.Ioo 0 δ →
      ∀ {x : ℝ}, x ∈ Set.Icc 0 (Real.sqrt (3 * h)) →
        |diffusionLambda b σ κ h x - sbmLambda κ h x| ≤ K * Real.sqrt h := by
  obtain ⟨r₀, hr₀, B_M, hBM, σ₁, hσ₁, σ₂, _, Dσ, hDσ, hbox⟩ := local_coeff_bounds_and_lip hreg hσ0
  have hσ₂_ge_1 : 1 ≤ σ₂ := by have := (hbox 0 ⟨le_rfl, hr₀.le⟩).2.1.2; linarith [hσ0]
  let Cσ : ℝ := (σ₂ ^ 3 + σ₂ ^ 2 + σ₂ + 1) * Dσ; have hCσ : 0 ≤ Cσ := by positivity
  let C_N : ℝ := 4 * Real.sqrt 3 * Cσ + 6 * κ * B_M + 6 * κ * Cσ
  let C_D : ℝ := 6 * κ * Cσ + 4 * Real.sqrt 3 * Cσ + 6 * κ * B_M
  let δ : ℝ := min 1 (min (r₀ ^ 2 / 3) (σ₁ ^ 2 / (12 * B_M ^ 2 + 1)))
  let K : ℝ := (C_N + C_D + 1) / (σ₁ ^ 3 * κ * Real.sqrt 3)
  refine ⟨δ, by positivity, K, by positivity, fun {h} hh {x} hx ↦ ?_⟩
  have hh_pos : 0 < h := hh.1; have hh1 : h ≤ 1 := hh.2.le.trans (min_le_left _ _)
  let r : ℝ := Real.sqrt (3 * h); have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr_sq : r ^ 2 = 3 * h := Real.sq_sqrt (by positivity)
  have hr_le_r0 : r ≤ r₀ :=
    (Real.sqrt_le_sqrt (by linarith [hh.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))]))
      |>.trans_eq (Real.sqrt_sq hr₀.le)
  have h2BM : 2 * B_M * r ≤ σ₁ := by
    have h12 : 12 * B_M ^ 2 * h ≤ σ₁ ^ 2 :=
      ((mul_le_mul_of_nonneg_right (by nlinarith only : 12 * B_M ^ 2 ≤ 12 * B_M ^ 2 + 1) hh_pos.le
        ).trans ((mul_le_mul_of_nonneg_left
          (hh.2.le.trans ((min_le_right _ _).trans (min_le_right _ _))) (by positivity)).trans_eq
          (by field_simp)))
    exact le_of_pow_le_pow_left₀ two_ne_zero hσ₁.le (by rw [mul_pow, hr_sq]; nlinarith only [h12])
  obtain ⟨hbx, hσx, hlip⟩ := hbox x ⟨hx.1, hx.2.trans hr_le_r0⟩
  obtain ⟨hp1, hp2, hp3, hp4⟩ := sigma_pow_sub_one_bounds (hσ₁.le.trans hσx.1) hσx.2 hσ₂_ge_1 hlip
  have hx2 : x ^ 2 ≤ 3 * h := (pow_le_pow_left₀ hx.1 hx.2 2).trans_eq hr_sq
  have hx_le_s3 : x ≤ Real.sqrt 3 := hx.2.trans (Real.sqrt_le_sqrt (by linarith only [hh1]))
  let Nσ := ((σ x) ^ 2 - 2 * κ * b x) * x ^ 2 + 2 * κ * (σ x) ^ 2 * x + (σ x) ^ 4 * h
  let Dσ_x := ((κ * σ x) / r + (σ x) ^ 2 - 2 * κ * b x) * x ^ 2 + (σ x) ^ 3 * κ * r + (σ x) ^ 4 * h
  let N0 := x ^ 2 + 2 * κ * x + h; let D0 := (κ / r + 1) * x ^ 2 + h + κ * r
  have hDσ_ge : σ₁ ^ 3 * κ * r ≤ Dσ_x := diffusionLambda_den_ge hκ hσ₁ hh_pos hbx hσx h2BM
  have hDσ_pos : 0 < Dσ_x := lt_of_lt_of_le (by positivity) hDσ_ge
  have hD0_pos : 0 < D0 := by dsimp [D0]; positivity
  have hbx_x2 : |2 * κ * b x * x ^ 2| ≤ 6 * κ * B_M * h := by
    rw [abs_mul, abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num, abs_of_pos hκ,
      abs_of_nonneg (sq_nonneg x)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hbx (by positivity)) hx2 (sq_nonneg x)
      (by positivity)).trans_eq (by ring)
  have hs2_x2 : |((σ x) ^ 2 - 1) * x ^ 2| ≤ 3 * Real.sqrt 3 * Cσ * h := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg x)]
    exact (mul_le_mul (hp2.trans (mul_le_mul_of_nonneg_left hx_le_s3 hCσ)) hx2 (sq_nonneg x)
      (by positivity)).trans_eq (by ring)
  have hs4_h : |((σ x) ^ 4 - 1) * h| ≤ Real.sqrt 3 * Cσ * h := by
    rw [abs_mul, abs_of_pos hh_pos]
    exact (mul_le_mul_of_nonneg_right
      (hp4.trans (mul_le_mul_of_nonneg_left hx_le_s3 hCσ)) hh_pos.le).trans_eq (by ring)
  have hN_diff : |Nσ - N0| ≤ C_N * h := by
    have t3 : |2 * κ * ((σ x) ^ 2 - 1) * x| ≤ 6 * κ * Cσ * h := by
      rw [abs_mul, abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num, abs_of_pos hκ,
        abs_of_nonneg hx.1, mul_assoc]
      exact (mul_le_mul_of_nonneg_left (((mul_le_mul_of_nonneg_right hp2 hx.1).trans_eq
        (by ring)).trans (mul_le_mul_of_nonneg_left hx2 hCσ)) (by positivity)).trans_eq (by ring)
    rw [show Nσ - N0 = ((σ x) ^ 2 - 1) * x ^ 2 - 2 * κ * b x * x ^ 2 +
      2 * κ * ((σ x) ^ 2 - 1) * x + ((σ x) ^ 4 - 1) * h by dsimp [Nσ, N0]; ring]
    exact (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add
      ((abs_sub _ _).trans (add_le_add hs2_x2 hbx_x2)) t3)) hs4_h).trans_eq (by dsimp [C_N]; ring))
  have hD_diff : |Dσ_x - D0| ≤ C_D * h := by
    have s1 : |(κ * (σ x - 1) / r) * x ^ 2| ≤ 3 * κ * Cσ * h := by
      rw [abs_mul, abs_div, abs_mul, abs_of_pos hκ, abs_of_pos hr, abs_of_nonneg (sq_nonneg x)]
      have hdiv : κ * |σ x - 1| / r ≤ κ * Cσ := (div_le_iff₀ hr).mpr (by
        have := mul_le_mul_of_nonneg_left (hp1.trans (mul_le_mul_of_nonneg_left hx.2 hCσ)) hκ.le
        dsimp [Cσ] at this ⊢; linarith only [this])
      exact (mul_le_mul hdiv hx2 (sq_nonneg x) (by positivity)).trans_eq (by ring)
    have s4 : |κ * ((σ x) ^ 3 - 1) * r| ≤ 3 * κ * Cσ * h := by
      rw [abs_mul, abs_mul, abs_of_pos hκ, abs_of_pos hr, mul_assoc]
      have h3r : |σ x ^ 3 - 1| * r ≤ Cσ * (3 * h) :=
        ((mul_le_mul_of_nonneg_right hp3 hr.le).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hx.2 hCσ) hr.le)).trans_eq (by rw [mul_assoc, ← sq, hr_sq])
      exact (mul_le_mul_of_nonneg_left h3r hκ.le).trans_eq (by ring)
    rw [show Dσ_x - D0 = (κ * (σ x - 1) / r) * x ^ 2 + ((σ x) ^ 2 - 1) * x ^ 2 -
      2 * κ * b x * x ^ 2 + κ * ((σ x) ^ 3 - 1) * r + ((σ x) ^ 4 - 1) * h by
        dsimp [Dσ_x, D0]; ring]
    exact (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add
      ((abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add s1 hs2_x2)) hbx_x2))
      s4)) hs4_h).trans_eq (by dsimp [C_D]; ring))
  rw [show diffusionLambda b σ κ h x - sbmLambda κ h x =
      (Nσ - N0) / Dσ_x + sbmLambda κ h x * ((D0 - Dσ_x) / Dσ_x) by
    rw [diffusionLambda_def, sbmLambda_def]
    change Nσ / Dσ_x - N0 / D0 = (Nσ - N0) / Dσ_x + (N0 / D0) * ((D0 - Dσ_x) / Dσ_x)
    field_simp [hDσ_pos.ne', hD0_pos.ne']; ring]
  have habs : |(Nσ - N0) / Dσ_x + sbmLambda κ h x * ((D0 - Dσ_x) / Dσ_x)| ≤
      (|Nσ - N0| + |Dσ_x - D0|) / Dσ_x := by
    have h1 := abs_add_le ((Nσ - N0) / Dσ_x) (sbmLambda κ h x * ((D0 - Dσ_x) / Dσ_x))
    rw [abs_div, abs_mul, abs_div, abs_of_pos hDσ_pos,
      abs_of_nonneg (sbmLambda_pos_of_nonneg hκ.le hh_pos hx.1).le, abs_sub_comm D0 Dσ_x] at h1
    linarith only [h1, mul_le_mul_of_nonneg_right (sbmLambda_le_one_of_nonneg hκ.le hh_pos hx.1)
      (by positivity : 0 ≤ |Dσ_x - D0| / Dσ_x), add_div |Nσ - N0| |Dσ_x - D0| Dσ_x]
  exact (habs.trans ((div_le_div_of_nonneg_right (by
    linarith only [hN_diff, hD_diff, hh_pos, show C_N * h + C_D * h + h = (C_N + C_D + 1) * h by
      ring] : |Nσ - N0| + |Dσ_x - D0| ≤ (C_N + C_D + 1) * h) hDσ_pos.le).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity) hDσ_ge))).trans_eq (by
      dsimp [K, r]; rw [Real.sqrt_mul (by norm_num)]
      field_simp [hσ₁.ne', hκ.ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne',
        (Real.sqrt_pos.mpr hh_pos).ne']; rw [Real.sq_sqrt hh_pos.le])

/-! ### Section 2: Explicit `C^2` Cutoff and Truncated Exponential Barrier -/

private theorem hasDerivAt_piecewise_three {a b : ℝ} (hab : a < b) {f₁ f₂ f₃ f₁' f₂' f₃' : ℝ → ℝ}
    (hd₁ : ∀ x, HasDerivAt f₁ (f₁' x) x) (hd₂ : ∀ x, HasDerivAt f₂ (f₂' x) x)
    (hd₃ : ∀ x, HasDerivAt f₃ (f₃' x) x) (ha : f₁ a = f₂ a) (ha' : f₁' a = f₂' a)
    (hb : f₂ b = f₃ b) (hb' : f₂' b = f₃' b) (x : ℝ) :
    HasDerivAt (fun y ↦ if y ≤ a then f₁ y else if y ≤ b then f₂ y else f₃ y)
      (if x ≤ a then f₁' x else if x ≤ b then f₂' x else f₃' x) x := by
  let g := fun y ↦ if y ≤ a then f₁ y else if y ≤ b then f₂ y else f₃ y
  rcases lt_trichotomy x a with hxa | rfl | hax
  · rw [ite_eq_left hxa.le]; exact (hd₁ x).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iio_mem_nhds hxa) fun y hy ↦ ite_eq_left (le_of_lt hy))
  · rw [ite_eq_left le_rfl]
    have hL : HasDerivWithinAt g (f₁' x) (Set.Iic x) x :=
      (hd₁ x).hasDerivWithinAt.congr (fun y hy ↦ ite_eq_left hy) (ite_eq_left le_rfl)
    have hR : HasDerivWithinAt g (f₁' x) (Set.Ici x) x := by
      rw [ha']; refine (hd₂ x).hasDerivWithinAt.congr_of_eventuallyEq
        (Filter.eventually_inf_principal.mpr (Filter.eventually_of_mem (Iio_mem_nhds hab)
          fun y (hy : y < b) (hxy : y ∈ Set.Ici x) ↦ ?_)) (by simp [g, ha])
      rcases eq_or_lt_of_le (Set.mem_Ici.mp hxy) with rfl | hlt
      · simp [g, ha]
      · simp [g, not_le.mpr hlt, hy.le]
    exact hasDerivWithinAt_univ.mp (by simpa [Set.Iic_union_Ici] using hL.union hR)
  · rw [ite_eq_right (not_le.mpr hax)]; rcases lt_trichotomy x b with hxb | rfl | hbx
    · rw [ite_eq_left hxb.le]; exact (hd₂ x).congr_of_eventuallyEq (Filter.eventually_of_mem
        (Ioo_mem_nhds hax hxb) fun y hy ↦ by simp [not_le.mpr hy.1, hy.2.le])
    · rw [ite_eq_left le_rfl]
      have hL : HasDerivWithinAt g (f₂' x) (Set.Iic x) x :=
        (hd₂ x).hasDerivWithinAt.congr_of_eventuallyEq (Filter.eventually_inf_principal.mpr
          (Filter.eventually_of_mem (Ioi_mem_nhds hax) fun y (hy : a < y) (hxy : y ∈ Set.Iic x) ↦ by
            simp [g, not_le.mpr hy, Set.mem_Iic.mp hxy])) (by simp [g, not_le.mpr hax])
      have hR : HasDerivWithinAt g (f₂' x) (Set.Ici x) x := by
        rw [hb']; refine (hd₃ x).hasDerivWithinAt.congr (fun y hy ↦ ?_)
          (by simp [g, not_le.mpr hax, hb])
        rcases eq_or_lt_of_le hy with rfl | hlt
        · simp [g, not_le.mpr hax, hb]
        · simp [g, not_le.mpr (hax.trans hlt), not_le.mpr hlt]
      exact hasDerivWithinAt_univ.mp (by simpa [Set.Iic_union_Ici] using hL.union hR)
    · rw [ite_eq_right (not_le.mpr hbx)]; exact (hd₃ x).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioi_mem_nhds hbx) fun y (hy : b < y) ↦ by
          simp [not_le.mpr (hab.trans hy), not_le.mpr hy])

private def cutoffPoly (t : ℝ) : ℝ := t - (5 / 2 : ℝ) * t ^ 4 + 3 * t ^ 5 - t ^ 6
private def cutoffPolyDeriv (t : ℝ) : ℝ := 1 - 10 * t ^ 3 + 15 * t ^ 4 - 6 * t ^ 5
private def cutoffPolyDeriv2 (t : ℝ) : ℝ := -30 * t ^ 2 + 60 * t ^ 3 - 30 * t ^ 4

private theorem hasDerivAt_cutoffPoly (t : ℝ) : HasDerivAt cutoffPoly (cutoffPolyDeriv t) t := by
  unfold cutoffPoly cutoffPolyDeriv
  exact ((((hasDerivAt_id' t).fun_sub ((hasDerivAt_pow 4 t).const_mul (5 / 2 : ℝ))).fun_add
    ((hasDerivAt_pow 5 t).const_mul 3)).fun_sub (hasDerivAt_pow 6 t)).congr_deriv (by ring)

private theorem hasDerivAt_cutoffPolyDeriv (t : ℝ) :
    HasDerivAt cutoffPolyDeriv (cutoffPolyDeriv2 t) t := by
  unfold cutoffPolyDeriv cutoffPolyDeriv2
  exact ((((hasDerivAt_const t 1).fun_sub ((hasDerivAt_pow 3 t).const_mul 10)).fun_add
    ((hasDerivAt_pow 4 t).const_mul 15)).fun_sub ((hasDerivAt_pow 5 t).const_mul 6)).congr_deriv
    (by ring)

private def cutoffEta (R x : ℝ) : ℝ :=
  if x ≤ R then x
  else if x ≤ 2 * R then R + R * cutoffPoly ((x - R) / R) else (3 / 2 : ℝ) * R
private def cutoffEtaDeriv (R x : ℝ) : ℝ :=
  if x ≤ R then 1 else if x ≤ 2 * R then cutoffPolyDeriv ((x - R) / R) else 0
private def cutoffEtaDeriv2 (R x : ℝ) : ℝ :=
  if x ≤ R then 0 else if x ≤ 2 * R then cutoffPolyDeriv2 ((x - R) / R) / R else 0

private theorem cutoffEta_of_le {R x : ℝ} (hx : x ≤ R) : cutoffEta R x = x := by
  unfold cutoffEta; rw [ite_eq_left hx]

private theorem cutoffEta_of_ge {R x : ℝ} (hR : 0 < R) (hx : 2 * R ≤ x) :
    cutoffEta R x = (3 / 2 : ℝ) * R := by
  unfold cutoffEta; rw [ite_eq_right (by linarith)]; rcases eq_or_lt_of_le hx with rfl | h_lt
  · rw [ite_eq_left le_rfl, show (2 * R - R) / R = 1 by field_simp [hR.ne']; ring]
    unfold cutoffPoly; ring
  · rw [ite_eq_right (not_le.mpr h_lt)]

private theorem hasDerivAt_cutoffEta {R : ℝ} (hR : 0 < R) (x : ℝ) :
    HasDerivAt (cutoffEta R) (cutoffEtaDeriv R x) x := by
  unfold cutoffEta cutoffEtaDeriv
  have h1 : (2 * R - R) / R = 1 := by field_simp [hR.ne']; ring
  refine hasDerivAt_piecewise_three (a := R) (b := 2 * R)
    (f₂ := fun y ↦ R + R * cutoffPoly ((y - R) / R)) (f₂' := fun y ↦ cutoffPolyDeriv ((y - R) / R))
    (by linarith) hasDerivAt_id' (fun y ↦ ?_) (fun y ↦ hasDerivAt_const y ((3 / 2 : ℝ) * R))
    (by simp [cutoffPoly]) (by simp [cutoffPolyDeriv])
    (by rw [h1]; unfold cutoffPoly; ring) (by rw [h1]; unfold cutoffPolyDeriv; norm_num) x
  have hc := (hasDerivAt_cutoffPoly ((y - R) / R)).comp y
    (((hasDerivAt_id' y).sub_const R).div_const R)
  rw [Function.comp_def] at hc
  exact ((hasDerivAt_const y R).fun_add (hc.const_mul R)).congr_deriv (by field_simp [hR.ne']; ring)

private theorem hasDerivAt_cutoffEtaDeriv {R : ℝ} (hR : 0 < R) (x : ℝ) :
    HasDerivAt (cutoffEtaDeriv R) (cutoffEtaDeriv2 R x) x := by
  unfold cutoffEtaDeriv cutoffEtaDeriv2
  have h1 : (2 * R - R) / R = 1 := by field_simp [hR.ne']; ring
  refine hasDerivAt_piecewise_three (a := R) (b := 2 * R)
    (f₂ := fun y ↦ cutoffPolyDeriv ((y - R) / R))
    (f₂' := fun y ↦ cutoffPolyDeriv2 ((y - R) / R) / R) (by linarith)
    (fun y ↦ hasDerivAt_const y 1) (fun y ↦ ?_) (fun y ↦ hasDerivAt_const y 0)
    (by simp [cutoffPolyDeriv]) (by simp [cutoffPolyDeriv2])
    (by rw [h1]; unfold cutoffPolyDeriv; norm_num) (by rw [h1]; unfold cutoffPolyDeriv2; norm_num) x
  have hc := (hasDerivAt_cutoffPolyDeriv ((y - R) / R)).comp y
    (((hasDerivAt_id' y).sub_const R).div_const R)
  rw [Function.comp_def] at hc; exact hc.congr_deriv (by ring)

private theorem cutoffEtaDeriv_mem_Icc {R : ℝ} (hR : 0 < R) (x : ℝ) :
    cutoffEtaDeriv R x ∈ Set.Icc 0 1 := by
  unfold cutoffEtaDeriv; split_ifs with h1 h2
  · exact ⟨zero_le_one, le_rfl⟩
  · let t := (x - R) / R
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hR.le
    have ht1 : t ≤ 1 := (div_le_one hR).mpr (by linarith)
    refine ⟨?_, ?_⟩
    · change 0 ≤ cutoffPolyDeriv t
      rw [show cutoffPolyDeriv t = (1 - t) ^ 3 * (1 + 3 * t + 6 * t ^ 2) by
        unfold cutoffPolyDeriv; ring]
      exact mul_nonneg (pow_nonneg (sub_nonneg.mpr ht1) 3) (by positivity)
    · have hnn : 0 ≤ 1 - cutoffPolyDeriv t := by
        rw [show 1 - cutoffPolyDeriv t = t ^ 3 * (6 * (t - 5 / 4) ^ 2 + 5 / 8) by
          unfold cutoffPolyDeriv; ring]
        exact mul_nonneg (pow_nonneg ht0 3) (by positivity)
      change cutoffPolyDeriv t ≤ 1; linarith
  · exact ⟨le_rfl, zero_le_one⟩

private theorem abs_cutoffEtaDeriv2_le {R : ℝ} (hR : 0 < R) (x : ℝ) :
    |cutoffEtaDeriv2 R x| ≤ 2 / R := by
  unfold cutoffEtaDeriv2; split_ifs with h1 h2
  · rw [abs_zero]; positivity
  · let t := (x - R) / R
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hR.le
    have ht1 : t ≤ 1 := (div_le_one hR).mpr (by linarith)
    have habs : |cutoffPolyDeriv2 t| ≤ 2 := by
      rw [show cutoffPolyDeriv2 t = -30 * (t * (1 - t)) ^ 2 by unfold cutoffPolyDeriv2; ring,
        abs_mul, show |(-30 : ℝ)| = 30 by norm_num, abs_of_nonneg (sq_nonneg _)]
      linarith [pow_le_pow_left₀ (mul_nonneg ht0 (sub_nonneg.mpr ht1))
        (by nlinarith [sq_nonneg (t - 1 / 2)] : t * (1 - t) ≤ 1 / 4) 2]
    rw [abs_div, abs_of_pos hR]; exact div_le_div_of_nonneg_right habs hR.le
  · rw [abs_zero]; positivity

private theorem monotone_cutoffEta {R : ℝ} (hR : 0 < R) : Monotone (cutoffEta R) :=
  monotone_of_deriv_nonneg (fun x ↦ (hasDerivAt_cutoffEta hR x).differentiableAt) fun x ↦ by
    rw [(hasDerivAt_cutoffEta hR x).deriv]; exact (cutoffEtaDeriv_mem_Icc hR x).1

private theorem abs_cutoffEta_sub_le {R : ℝ} (hR : 0 < R) (y z : ℝ) :
    |cutoffEta R y - cutoffEta R z| ≤ |y - z| := by
  simpa only [Real.norm_eq_abs, one_mul] using
    (convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x _ ↦ (hasDerivAt_cutoffEta hR x).hasDerivWithinAt) (C := 1) (fun x _ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (cutoffEtaDeriv_mem_Icc hR x).1]
        exact (cutoffEtaDeriv_mem_Icc hR x).2) (x := z) (y := y) trivial trivial)

private def truncBarrierW (R M s h x : ℝ) : ℝ := sbmBarrierW M s h (cutoffEta R x)
private def truncBarrierExp (R M s h x : ℝ) : ℝ := sbmBarrierExp M s h (cutoffEta R x)

private theorem continuous_truncBarrierExp {R : ℝ} (hR : 0 < R) (M s h : ℝ) :
    Continuous (truncBarrierExp R M s h) := (continuous_sbmBarrierExp M s h).comp
  (Differentiable.continuous fun x ↦ (hasDerivAt_cutoffEta hR x).differentiableAt)

private theorem truncBarrierExp_of_le {R M s h x : ℝ} (hx : x ≤ R) :
    truncBarrierExp R M s h x = sbmBarrierExp M s h x := by
  unfold truncBarrierExp; rw [cutoffEta_of_le hx]

private theorem truncBarrierExp_of_ge {R M s h x : ℝ} (hR : 0 < R) (hx : 2 * R ≤ x) :
    truncBarrierExp R M s h x = sbmBarrierExp M s h ((3 / 2 : ℝ) * R) := by
  unfold truncBarrierExp; rw [cutoffEta_of_ge hR hx]

private theorem truncBarrierExp_pos (R M s h x : ℝ) : 0 < truncBarrierExp R M s h x :=
  sbmBarrierExp_pos M s h (cutoffEta R x)

private theorem truncBarrierExp_le_exp (R M : ℝ) {s : ℝ} (hs : 0 ≤ s) (h x : ℝ) :
    truncBarrierExp R M s h x ≤ Real.exp M := sbmBarrierExp_le_exp M hs h (cutoffEta R x)

private theorem truncBarrierExp_ge_global {R : ℝ} (hR : 0 < R) (M : ℝ) {s : ℝ} (hs : 0 ≤ s)
    (h x : ℝ) : Real.exp (M - (3 / 2 : ℝ) * s * R) ≤ truncBarrierExp R M s h x := by
  have heta : cutoffEta R x ≤ (3 / 2 : ℝ) * R := (monotone_cutoffEta hR (le_max_left x
    (2 * R))).trans_eq (cutoffEta_of_ge hR (le_max_right x (2 * R)))
  unfold truncBarrierExp; rw [sbmBarrierExp_def]; apply Real.exp_le_exp.mpr
  rw [sbmBarrierW_eq_sub_max]
  nlinarith [mul_le_mul_of_nonneg_left (max_le (by linarith [heta, Real.sqrt_nonneg (3 * h)])
    (by positivity) : max (cutoffEta R x - Real.sqrt (3 * h) / 2) 0 ≤ (3 / 2 : ℝ) * R) hs]

private theorem abs_truncBarrierExp_sub_le {R : ℝ} (hR : 0 < R) (M : ℝ) {s : ℝ} (hs : 0 ≤ s)
    (h y z : ℝ) :
    |truncBarrierExp R M s h y - truncBarrierExp R M s h z| ≤ (s * Real.exp M) * |y - z| := by
  have hmax_lip (a b : ℝ) : |max a 0 - max b 0| ≤ |a - b| := by
    rw [abs_le]; constructor <;> rcases max_cases a 0 with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      rcases max_cases b 0 with ⟨h2, _⟩ | ⟨h2, _⟩ <;> rw [h1, h2] <;>
      linarith [neg_abs_le (a - b), le_abs_self (a - b), abs_nonneg (a - b)]
  have hw_lip : |truncBarrierW R M s h y - truncBarrierW R M s h z| ≤ s * |y - z| := by
    unfold truncBarrierW; rw [sbmBarrierW_eq_sub_max, sbmBarrierW_eq_sub_max,
      show M - s * max (cutoffEta R y - Real.sqrt (3 * h) / 2) 0 -
          (M - s * max (cutoffEta R z - Real.sqrt (3 * h) / 2) 0) =
        -s * (max (cutoffEta R y - Real.sqrt (3 * h) / 2) 0 -
          max (cutoffEta R z - Real.sqrt (3 * h) / 2) 0) by ring,
      abs_mul, abs_neg, abs_of_nonneg hs]
    exact mul_le_mul_of_nonneg_left ((hmax_lip _ _).trans
      (by rw [sub_sub_sub_cancel_right]; exact abs_cutoffEta_sub_le hR y z)) hs
  have hexp_lip {u v : ℝ} (hu : u ≤ M) (hv : v ≤ M) :
      |Real.exp u - Real.exp v| ≤ Real.exp M * |u - v| := by
    simpa only [Real.norm_eq_abs] using ((convex_Iic M).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun w _ ↦ (Real.hasDerivAt_exp w).hasDerivWithinAt) (fun w hw ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos w)]; exact Real.exp_le_exp.mpr hw)
      (x := _) (y := _) hv hu)
  unfold truncBarrierExp; rw [sbmBarrierExp_def, sbmBarrierExp_def]
  exact ((hexp_lip (sbmBarrierW_le M hs h _) (sbmBarrierW_le M hs h _)).trans
    (mul_le_mul_of_nonneg_left hw_lip (Real.exp_pos M).le)).trans_eq (by ring)

private def smoothBarrier (R M s h y : ℝ) : ℝ :=
  Real.exp (M - s * (cutoffEta R y - Real.sqrt (3 * h) / 2))
private def smoothBarrierDeriv (R M s h y : ℝ) : ℝ :=
  (-s * cutoffEtaDeriv R y) * smoothBarrier R M s h y
private def smoothBarrierDeriv2 (R M s h y : ℝ) : ℝ :=
  (-s * cutoffEtaDeriv2 R y + s ^ 2 * (cutoffEtaDeriv R y) ^ 2) * smoothBarrier R M s h y

private theorem truncBarrierExp_eq_smoothBarrier {R M s h y : ℝ} (hR : 0 < R)
    (hr : Real.sqrt (3 * h) < R / 2) (hy : R / 4 ≤ y) :
    truncBarrierExp R M s h y = smoothBarrier R M s h y := by
  have heta : R / 4 ≤ cutoffEta R y :=
    (cutoffEta_of_le (R := R) (by linarith)).symm.trans_le (monotone_cutoffEta hR hy)
  unfold truncBarrierExp smoothBarrier
  rw [sbmBarrierExp_def, sbmBarrierW_def, ite_eq_right (by linarith)]

private theorem hasDerivAt_smoothBarrier {R : ℝ} (hR : 0 < R) (M s h y : ℝ) :
    HasDerivAt (smoothBarrier R M s h) (smoothBarrierDeriv R M s h y) y := by
  have hin : HasDerivAt (fun z ↦ M - s * (cutoffEta R z - Real.sqrt (3 * h) / 2))
      (-s * cutoffEtaDeriv R y) y := ((hasDerivAt_const y M).fun_sub
    (((hasDerivAt_cutoffEta hR y).sub_const (Real.sqrt (3 * h) / 2)).const_mul s)).congr_deriv
      (by ring)
  exact hin.exp.congr_deriv (by unfold smoothBarrierDeriv smoothBarrier; ring)

private theorem hasDerivAt_smoothBarrierDeriv {R : ℝ} (hR : 0 < R) (M s h y : ℝ) :
    HasDerivAt (smoothBarrierDeriv R M s h) (smoothBarrierDeriv2 R M s h y) y :=
  (((hasDerivAt_cutoffEtaDeriv hR y).const_mul (-s)).fun_mul
    (hasDerivAt_smoothBarrier hR M s h y)).congr_deriv
    (by unfold smoothBarrierDeriv smoothBarrierDeriv2; ring)

private theorem truncBarrierExp_quadratic_upper {R : ℝ} (hR : 0 < R) (M : ℝ) {s : ℝ} (hs : 0 ≤ s)
    {h x y : ℝ} (hr : Real.sqrt (3 * h) < R / 2) (hx : R / 4 ≤ x) (hy : R / 4 ≤ y) :
    |smoothBarrierDeriv R M s h x| ≤ s * Real.exp M ∧
      truncBarrierExp R M s h y ≤ truncBarrierExp R M s h x +
        smoothBarrierDeriv R M s h x * (y - x) +
        ((2 * s / R + s ^ 2) * Real.exp M) * (y - x) ^ 2 := by
  let M₂ := (2 * s / R + s ^ 2) * Real.exp M
  have hsm_pos (z : ℝ) : 0 < smoothBarrier R M s h z := by unfold smoothBarrier; positivity
  have hsm_le (z : ℝ) (hz : R / 4 ≤ z) : smoothBarrier R M s h z ≤ Real.exp M := by
    rw [← truncBarrierExp_eq_smoothBarrier hR hr hz]; exact truncBarrierExp_le_exp R M hs h z
  have hd1_le : |smoothBarrierDeriv R M s h x| ≤ s * Real.exp M := by
    unfold smoothBarrierDeriv
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hs,
      abs_of_nonneg (cutoffEtaDeriv_mem_Icc hR x).1, abs_of_pos (hsm_pos x)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (cutoffEtaDeriv_mem_Icc hR x).2 hs)
      (hsm_le x hx) (hsm_pos x).le (by positivity)).trans_eq (by ring)
  refine ⟨hd1_le, ?_⟩
  have hd2_le (z : ℝ) (hz : R / 4 ≤ z) : |smoothBarrierDeriv2 R M s h z| ≤ M₂ := by
    unfold smoothBarrierDeriv2; rw [abs_mul, abs_of_pos (a := smoothBarrier R M s h z) (hsm_pos z)]
    have hc1 := cutoffEtaDeriv_mem_Icc hR z
    have htri := abs_add_le (-s * cutoffEtaDeriv2 R z) (s ^ 2 * (cutoffEtaDeriv R z) ^ 2)
    rw [abs_mul, abs_neg, abs_of_nonneg hs, abs_mul, abs_of_nonneg (a := s ^ 2) (sq_nonneg s),
      abs_of_nonneg (a := cutoffEtaDeriv R z ^ 2) (sq_nonneg _)] at htri
    have hm1 : s * |cutoffEtaDeriv2 R z| ≤ 2 * s / R :=
      (mul_le_mul_of_nonneg_left (abs_cutoffEtaDeriv2_le hR z) hs).trans_eq (by ring)
    have hsq : (cutoffEtaDeriv R z) ^ 2 ≤ 1 := by nlinarith [hc1.1, hc1.2]
    exact mul_le_mul (by nlinarith [htri, hm1, mul_le_mul_of_nonneg_left hsq (sq_nonneg s)])
      (hsm_le z hz) (hsm_pos z).le (by positivity)
  have hd1_lip (z : ℝ) (hz : R / 4 ≤ z) :
      |smoothBarrierDeriv R M s h z - smoothBarrierDeriv R M s h x| ≤ M₂ * |z - x| := by
    simpa only [Real.norm_eq_abs] using
      ((convex_Ici (R / 4)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun w _ ↦ (hasDerivAt_smoothBarrierDeriv hR M s h w).hasDerivWithinAt)
        (fun w hw ↦ by rw [Real.norm_eq_abs]; exact hd2_le w hw) (x := x) (y := z) hx hz)
  let ψ : ℝ → ℝ := fun z ↦ smoothBarrier R M s h z - smoothBarrier R M s h x -
    smoothBarrierDeriv R M s h x * (z - x)
  have hseg_sub : uIcc x y ⊆ Set.Ici (R / 4) := fun z hz ↦
    (Set.mem_uIcc.mp hz).elim (fun h1 ↦ hx.trans h1.1) (fun h2 ↦ hy.trans h2.1)
  have hψ_bnd : |ψ y - ψ x| ≤ (M₂ * |y - x|) * |y - x| := by
    simpa only [Real.norm_eq_abs] using
      ((convex_Icc (min x y) (max x y)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun z _ ↦ (((hasDerivAt_smoothBarrier hR M s h z).sub_const _).fun_sub
          (((hasDerivAt_id' z).sub_const x).const_mul _)).hasDerivWithinAt)
        (fun z hz ↦ by
          rw [Real.norm_eq_abs, mul_one]
          exact (hd1_lip z (hseg_sub hz)).trans (mul_le_mul_of_nonneg_left
            (abs_sub_le_of_uIcc_subset_uIcc (uIcc_subset_uIcc left_mem_uIcc hz)) (by positivity)))
        (x := x) (y := y) left_mem_uIcc right_mem_uIcc)
  rw [show ψ x = 0 by dsimp [ψ]; ring, sub_zero, mul_assoc, ← sq, sq_abs] at hψ_bnd
  rw [truncBarrierExp_eq_smoothBarrier hR hr hy, truncBarrierExp_eq_smoothBarrier hR hr hx]
  have hle := (le_abs_self (ψ y)).trans hψ_bnd; dsimp [ψ] at hle; linarith

/-! ### Section 3: Coupling `P` to `P_0` and One-Step Barrier Estimate (`σ(0) = 1`) -/

private def diffusionAuxP0 (b σ : ℝ → ℝ) (κ h : ℝ) (φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x ≤ Real.sqrt (3 * h) then
    diffusionLambda b σ κ h x * ∫ z, φ |x + z| ∂unifStep h + (1 - diffusionLambda b σ κ h x) * φ 0
  else ∫ z, φ |x + z| ∂unifStep h

private def diffusionGenF (K_B κ s h x : ℝ) : ℝ :=
  if x < 0 then 0 else if x ≤ Real.sqrt (3 * h) then sbmF κ s h x
  else if x ≤ Real.sqrt (3 * h) + K_B * h then sbmFMid 1 s h x else 0

private theorem one_sub_diffusionLambda_eq {b σ : ℝ → ℝ} {κ h x : ℝ} (hh : 0 < h)
    (hden : 0 < ((κ * σ x) / Real.sqrt (3 * h) + (σ x) ^ 2 - 2 * κ * b x) * x ^ 2 +
      (σ x) ^ 3 * κ * Real.sqrt (3 * h) + (σ x) ^ 4 * h) :
    1 - diffusionLambda b σ κ h x =
      (((κ * σ x) / Real.sqrt (3 * h)) * (x - σ x * Real.sqrt (3 * h)) ^ 2) /
        (((κ * σ x) / Real.sqrt (3 * h) + (σ x) ^ 2 - 2 * κ * b x) * x ^ 2 +
          (σ x) ^ 3 * κ * Real.sqrt (3 * h) + (σ x) ^ 4 * h) := by
  have hr : 0 < Real.sqrt (3 * h) := Real.sqrt_pos.mpr (by positivity)
  rw [diffusionLambda_def, one_sub_div hden.ne']; congr 1
  field_simp [hr.ne']; nlinarith only [Real.sq_sqrt (by positivity : 0 ≤ 3 * h)]

private theorem unifStep_integral_sub_le {h B : ℝ} (hh : 0 < h) {f₁ f₂ : ℝ → ℝ}
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (hpt : ∀ z ∈ Set.Icc (-Real.sqrt (3 * h)) (Real.sqrt (3 * h)), f₁ z - f₂ z ≤ B) :
    ∫ z, f₁ z ∂unifStep h - ∫ z, f₂ z ∂unifStep h ≤ B := by
  have _ := isProbabilityMeasure_unifStep hh
  have hi₁ := integrable_unifStep_of_continuousOn (h := h) _ hf₁.continuousOn
  have hi₂ := integrable_unifStep_of_continuousOn (h := h) _ hf₂.continuousOn
  rw [← integral_sub hi₁ hi₂]
  exact (integral_mono_ae (hi₁.sub hi₂) (integrable_const B)
    ((ae_mem_Icc_unifStep hh).mono hpt)).trans_eq (by simp [Measure.real])

private theorem unifStep_integral_affine_quad {h c₀ c₁ c₂ a d : ℝ} (hh : 0 < h) :
    ∫ z, (c₀ + c₁ * (a * z + d) + c₂ * (a * z + d) ^ 2) ∂unifStep h =
      c₀ + c₁ * d + c₂ * (a ^ 2 * h + d ^ 2) := by
  have _ := isProbabilityMeasure_unifStep hh
  have hi0 : Integrable (fun _ : ℝ ↦ c₀ + c₁ * d + c₂ * d ^ 2) (unifStep h) := integrable_const _
  have hi1 : Integrable (fun z : ℝ ↦ (c₁ * a + 2 * c₂ * a * d) * z) (unifStep h) :=
    integrable_unifStep_of_continuousOn (h := h) _ (by fun_prop)
  have hi2 : Integrable (fun z : ℝ ↦ (c₂ * a ^ 2) * z ^ 2) (unifStep h) :=
    integrable_unifStep_of_continuousOn (h := h) _ (by fun_prop)
  rw [show (fun z : ℝ ↦ c₀ + c₁ * (a * z + d) + c₂ * (a * z + d) ^ 2) =
        fun z ↦ (c₀ + c₁ * d + c₂ * d ^ 2) + (c₁ * a + 2 * c₂ * a * d) * z +
          (c₂ * a ^ 2) * z ^ 2 by ext z; ring,
    integral_add (f := fun z ↦ (c₀ + c₁ * d + c₂ * d ^ 2) + (c₁ * a + 2 * c₂ * a * d) * z)
      (hi0.add hi1) hi2,
    integral_add (f := fun _ ↦ c₀ + c₁ * d + c₂ * d ^ 2) hi0 hi1, integral_const,
    integral_const_mul, integral_const_mul, unifStep_moment_one hh, unifStep_moment_two hh]
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]; ring

private theorem abs_branch_diff_le (x a d z : ℝ) :
    abs (|x + a * z + d| - |x + z|) ≤ |a - 1| * |z| + |d| ∧
      abs (|(|x + a * z|) + d| - |x + z|) ≤ |a - 1| * |z| + |d| := by
  refine ⟨(abs_abs_sub_abs_le_abs_sub _ _).trans (by
      rw [show x + a * z + d - (x + z) = (a - 1) * z + d by ring]
      exact (abs_add_le _ _).trans_eq (by rw [abs_mul])), ?_⟩
  have hstep := abs_abs_sub_abs_le_abs_sub (|x + a * z| + d) |x + z|; rw [abs_abs] at hstep
  exact hstep.trans (by
    rw [show |x + a * z| + d - |x + z| = (|x + a * z| - |x + z|) + d by ring]
    exact (abs_add_le _ _).trans (add_le_add_left ((abs_abs_sub_abs_le_abs_sub _ _).trans_eq
      (by rw [show x + a * z - (x + z) = (a - 1) * z by ring, abs_mul])) _))

private theorem diffusionGenF_ge_and_le {K_B κ h x : ℝ} (hκ : 0 < κ) (hKB : 0 ≤ K_B)
    (hh : 0 < h) (hstrip : K_B * h ≤ Real.sqrt (3 * h) / 200) (hx : 0 ≤ x) :
    x * (Set.Icc 0 (Real.sqrt (3 * h) + K_B * h)).indicator 1 x ≤ diffusionGenF K_B κ 17 h x ∧
      0 ≤ diffusionGenF K_B κ 17 h x ∧ diffusionGenF K_B κ 17 h x ≤ 34 * Real.sqrt (3 * h) := by
  let r := Real.sqrt (3 * h); have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hmain : x * (Set.Icc 0 (r + K_B * h)).indicator 1 x ≤ diffusionGenF K_B κ 17 h x ∧
      diffusionGenF K_B κ 17 h x ≤ 34 * r := by
    unfold diffusionGenF; rw [ite_eq_right (not_lt.mpr hx)]
    by_cases h1 : x ≤ r
    · rw [ite_eq_left h1, Set.indicator_of_mem (⟨hx, h1.trans (le_add_of_nonneg_right
        (mul_nonneg hKB hh.le))⟩ : x ∈ Set.Icc 0 (r + K_B * h)), Pi.one_apply, mul_one]
      have hge := sbmF_ge_indicator (κ := κ) (s := 17) (h := h) (x := x) hκ.le hh (by norm_num) hx
      rw [Set.indicator_of_mem (⟨hx, h1⟩ : x ∈ Set.Icc 0 r), Pi.one_apply, mul_one] at hge
      exact ⟨hge, (sbmF_bounds (s := 17) hκ.le hh (by norm_num) hx).2.trans_eq (by ring)⟩
    · rw [ite_eq_right h1]; by_cases h2 : x ≤ r + K_B * h
      · rw [ite_eq_left h2, Set.indicator_of_mem (⟨hx, h2⟩ : x ∈ Set.Icc 0 (r + K_B * h)),
          Pi.one_apply, mul_one, show sbmFMid 1 17 h x = 17 * (3 * r - 2 * x) ^ 2 / (16 * r) by
            rw [sbmFMid_def]
            change (17 : ℝ) * 1 * r / 16 + 17 * 1 * x ^ 2 / (4 * r) + 17 * 1 * x / 4 +
              17 * r / 2 - 17 * x = _; field_simp [hr.ne']; ring]
        have h3r_lo : (99 / 100 : ℝ) * r ≤ 3 * r - 2 * x := by
          dsimp [r] at *; linarith [lt_of_not_ge h1, h2, hstrip]
        have hsq_lo := pow_le_pow_left₀ (by positivity) h3r_lo 2
        have hsq_hi : (3 * r - 2 * x) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀
          ((by positivity : (0 : ℝ) ≤ (99 / 100) * r).trans h3r_lo)
          (by linarith [lt_of_not_ge h1]) 2
        exact ⟨((by dsimp [r] at *; linarith [h2, hstrip] : x ≤ (201 / 200 : ℝ) * r).trans
            (by rw [le_div_iff₀ (by positivity)]; nlinarith [sq_pos_of_pos hr] :
              _ ≤ 17 * ((99 / 100 : ℝ) * r) ^ 2 / (16 * r))).trans
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_lo (by norm_num))
              (by positivity)),
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_hi (by norm_num))
            (by positivity)).trans (by rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg r])⟩
      · rw [ite_eq_right h2, Set.indicator_of_notMem (fun (hm : x ∈ Set.Icc 0 (r + K_B * h)) ↦
          h2 hm.2), mul_zero]; exact ⟨le_rfl, by positivity⟩
  exact ⟨hmain.1, (mul_nonneg hx (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)).trans hmain.1,
    hmain.2⟩

private theorem diffusionKernel_le_auxP0 {b σ : ℝ → ℝ} {κ R K_B B_M σ₁ σ₂ Dσ h x : ℝ}
    (hb : Measurable b) (hσ : Measurable σ) (hκ : 0 < κ) (hR : 0 < R) (hKB : 0 ≤ K_B)
    (hBM : 0 ≤ B_M) (hσ₁ : 0 < σ₁) (hDσ : 0 ≤ Dσ) (hh : 0 < h) (hh1 : h ≤ 1)
    (h2BM : 2 * B_M * Real.sqrt (3 * h) ≤ σ₁)
    (hx : x ∈ Set.Icc 0 (Real.sqrt (3 * h) + K_B * h))
    (hlam_in : x ∈ diffusionBoundaryLayer σ h → diffusionLambda b σ κ h x ∈ Set.Icc 0 1)
    (hbx : |b x| ≤ B_M) (hσx : σ x ∈ Set.Icc σ₁ σ₂) (hlip : |σ x - 1| ≤ Dσ * x) :
    let C_mis := Dσ * (Real.sqrt 3 + K_B) * Real.sqrt 3
    let C_br := (17 * Real.exp 17) * (C_mis + B_M)
    let C_1m := σ₂ * C_mis ^ 2 / (3 * σ₁ ^ 3)
    let c_φ := Real.exp (17 - (3 / 2 : ℝ) * 17 * R)
    ∫ y, truncBarrierExp R 17 17 h y ∂diffusionKernel b σ κ h hb hσ x ≤
      diffusionAuxP0 b σ κ h (truncBarrierExp R 17 17 h) x +
        ((C_br + C_1m * Real.exp 17) / c_φ) * h * truncBarrierExp R 17 17 h x := by
  intro C_mis C_br C_1m c_φ
  let φ := truncBarrierExp R 17 17 h; let r := Real.sqrt (3 * h)
  have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr_sq : r ^ 2 = 3 * h := Real.sq_sqrt (by positivity)
  have hσ₂_pos : 0 < σ₂ := hσ₁.trans_le (hσx.1.trans hσx.2)
  have hcφ_pos : 0 < c_φ := Real.exp_pos _
  have hcφ_le : c_φ ≤ φ x := truncBarrierExp_ge_global hR 17 (by norm_num) h x
  have hφ_cont : Continuous φ := continuous_truncBarrierExp hR 17 17 h
  have hsh : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
  have hh_le_sh : h ≤ Real.sqrt h := by nlinarith only [Real.sq_sqrt hh.le, hsh, hh1]
  have hr_eq : r = Real.sqrt 3 * Real.sqrt h := Real.sqrt_mul (by norm_num) h
  have hσ_sub_r : |σ x - 1| * r ≤ C_mis * h := by
    have hx_sh : x ≤ (Real.sqrt 3 + K_B) * Real.sqrt h := by
      have := hx.2; rw [show Real.sqrt (3 * h) = Real.sqrt 3 * Real.sqrt h from hr_eq] at this
      nlinarith only [this, hh_le_sh, hKB]
    calc |σ x - 1| * r ≤ (Dσ * x) * r := mul_le_mul_of_nonneg_right hlip hr.le
      _ ≤ (Dσ * ((Real.sqrt 3 + K_B) * Real.sqrt h)) * (Real.sqrt 3 * Real.sqrt h) := by
          rw [hr_eq]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx_sh hDσ) (by positivity)
      _ = C_mis * h := by
          dsimp [C_mis]; rw [show Dσ * ((Real.sqrt 3 + K_B) * Real.sqrt h) *
            (Real.sqrt 3 * Real.sqrt h) = Dσ * (Real.sqrt 3 + K_B) * Real.sqrt 3 *
            Real.sqrt h ^ 2 by ring, Real.sq_sqrt hh.le]
  have hpt_br : ∀ z ∈ Set.Icc (-r) r,
      φ |x + σ x * z + b x * h| - φ |x + z| ≤ C_br * h ∧
        φ |(|x + σ x * z|) + b x * h| - φ |x + z| ≤ C_br * h := fun z hz ↦ by
    obtain ⟨hd1, hd2⟩ := abs_branch_diff_le x (σ x) (b x * h) z
    have hbh : |b x * h| ≤ B_M * h := by
      rw [abs_mul, abs_of_pos hh]; exact mul_le_mul_of_nonneg_right hbx hh.le
    have hcomb : |σ x - 1| * |z| + |b x * h| ≤ (C_mis + B_M) * h := by
      have hm := (mul_le_mul_of_nonneg_left (abs_le.mpr hz) (abs_nonneg (σ x - 1))).trans hσ_sub_r
      linarith only [hm, hbh, show C_mis * h + B_M * h = (C_mis + B_M) * h by ring]
    have hlip_u {y : ℝ} (hy : abs (y - |x + z|) ≤ |σ x - 1| * |z| + |b x * h|) :
        φ y - φ |x + z| ≤ C_br * h :=
      (le_abs_self _).trans ((abs_truncBarrierExp_sub_le hR 17 (by norm_num) h _ _).trans
        ((mul_le_mul_of_nonneg_left (hy.trans hcomb) (by positivity)).trans_eq
          (by dsimp [C_br]; ring)))
    exact ⟨hlip_u hd1, hlip_u hd2⟩
  have hE_ext : ∫ z, φ |x + σ x * z + b x * h| ∂unifStep h - ∫ z, φ |x + z| ∂unifStep h ≤
      C_br * h := unifStep_integral_sub_le hh (hφ_cont.comp (by fun_prop))
    (hφ_cont.comp (by fun_prop)) fun z hz ↦ (hpt_br z hz).1
  have hE_in : ∫ z, φ |(|x + σ x * z|) + b x * h| ∂unifStep h - ∫ z, φ |x + z| ∂unifStep h ≤
      C_br * h := unifStep_integral_sub_le hh (hφ_cont.comp (by fun_prop))
    (hφ_cont.comp (by fun_prop)) fun z hz ↦ (hpt_br z hz).2
  have hCbr_nn : 0 ≤ C_br * h := by positivity
  have hC1m_nn : 0 ≤ C_1m * Real.exp 17 * h := by positivity
  have _ := isProbabilityMeasure_unifStep hh
  have hdiff_abs : |∫ z, φ |x + z| ∂unifStep h - φ 0| ≤ Real.exp 17 := by
    have hE0_nn : 0 ≤ ∫ z, φ |x + z| ∂unifStep h :=
      integral_nonneg fun z ↦ (truncBarrierExp_pos R 17 17 h |x + z|).le
    have hE0_le : ∫ z, φ |x + z| ∂unifStep h ≤ Real.exp 17 :=
      (integral_mono_ae (integrable_unifStep_of_continuousOn (h := h) _
          (hφ_cont.comp (by fun_prop)).continuousOn) (integrable_const (Real.exp 17))
        (ae_of_all _ fun z ↦ truncBarrierExp_le_exp R 17 (by norm_num) h |x + z|)).trans_eq
        (by simp [Measure.real])
    have hφ0_nn : 0 ≤ φ 0 := (truncBarrierExp_pos R 17 17 h 0).le
    have hφ0_le : φ 0 ≤ Real.exp 17 := truncBarrierExp_le_exp R 17 (by norm_num) h 0
    exact abs_le.mpr ⟨by linarith only [hφ0_le, hE0_nn], by linarith only [hφ0_nn, hE0_le]⟩
  have hmis_bnd (hxm : |x - σ x * r| ≤ |σ x - 1| * r) :
      |(1 - diffusionLambda b σ κ h x) * (∫ z, φ |x + z| ∂unifStep h - φ 0)| ≤
        C_1m * Real.exp 17 * h := by
    have hden_ge := diffusionLambda_den_ge (κ := κ) hκ hσ₁ hh hbx hσx h2BM
    have hden_pos : 0 < ((κ * σ x) / r + (σ x) ^ 2 - 2 * κ * b x) * x ^ 2 +
        (σ x) ^ 3 * κ * r + (σ x) ^ 4 * h := lt_of_lt_of_le (by positivity) hden_ge
    have hσ_pos : 0 < σ x := hσ₁.trans_le hσx.1
    have h1m0 : 0 ≤ 1 - diffusionLambda b σ κ h x := by
      rw [one_sub_diffusionLambda_eq hh hden_pos]; exact div_nonneg (by positivity) hden_pos.le
    have hsq_mis : (x - σ x * r) ^ 2 ≤ (C_mis * h) ^ 2 := by
      rw [← sq_abs (x - σ x * r)]; exact pow_le_pow_left₀ (abs_nonneg _) (hxm.trans hσ_sub_r) 2
    have h1m_le : 1 - diffusionLambda b σ κ h x ≤ C_1m * h := by
      rw [one_sub_diffusionLambda_eq hh hden_pos]
      have hnum_le := mul_le_mul (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hσx.2 hκ.le) hr.le) hsq_mis (sq_nonneg _) (by positivity)
      exact ((div_le_div_of_nonneg_right hnum_le hden_pos.le).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge)).trans_eq (by
          change ((κ * σ₂ / r) * (C_mis * h) ^ 2) / (σ₁ ^ 3 * κ * r) =
            (σ₂ * C_mis ^ 2 / (3 * σ₁ ^ 3)) * h
          field_simp [hr.ne', hσ₁.ne', hκ.ne']; rw [hr_sq]; ring)
    rw [abs_mul, abs_of_nonneg h1m0]
    exact (mul_le_mul h1m_le hdiff_abs (abs_nonneg _) (by positivity)).trans_eq (by ring)
  suffices hraw : ∫ y, φ y ∂diffusionKernel b σ κ h hb hσ x -
      diffusionAuxP0 b σ κ h φ x ≤ (C_br + C_1m * Real.exp 17) * h by
    have hmul : (C_br + C_1m * Real.exp 17) * h ≤ ((C_br + C_1m * Real.exp 17) / c_φ) * h * φ x :=
      ((mul_le_mul_of_nonneg_left ((one_le_div hcφ_pos).mpr hcφ_le)
        (by linarith only [hCbr_nn, hC1m_nn])).trans_eq' (mul_one _)).trans_eq
        (by field_simp [hcφ_pos.ne'])
    linarith only [hraw, hmul]
  have hCsum : C_br * h + C_1m * Real.exp 17 * h = (C_br + C_1m * Real.exp 17) * h := by ring
  unfold diffusionAuxP0; by_cases hbl : x ≤ σ x * r
  · have hlam := hlam_in ⟨hx.1, hbl⟩
    rw [integral_diffusionKernel_of_inLayer hb hσ hh ⟨hx.1, hbl⟩ hlam hφ_cont.continuousOn,
      ← integral_unifStep hh, smul_eq_mul, smul_eq_mul]
    have hm1 :=
      (mul_le_mul_of_nonneg_left hE_in hlam.1).trans (mul_le_of_le_one_left hCbr_nn hlam.2)
    by_cases hxr : x ≤ r
    · rw [ite_eq_left hxr]; linarith only [hm1, hC1m_nn, hCsum]
    · rw [ite_eq_right hxr]
      have hm2 : -(C_1m * Real.exp 17 * h) ≤
          (1 - diffusionLambda b σ κ h x) * (∫ z, φ |x + z| ∂unifStep h - φ 0) :=
        (abs_le.mp (hmis_bnd (by
          rw [abs_sub_comm, abs_of_nonneg (by linarith),
            abs_of_nonneg (by nlinarith [hr, lt_of_not_ge hxr])]; nlinarith [lt_of_not_ge hxr]))).1
      linarith only [hm1, hm2, hCsum]
  · rw [integral_diffusionKernel_of_gt hb hσ hh (lt_of_not_ge hbl) hφ_cont.continuousOn,
      ← integral_unifStep hh]
    by_cases hxr : x ≤ r
    · rw [ite_eq_left hxr]
      have hm2 : (1 - diffusionLambda b σ κ h x) * (∫ z, φ |x + z| ∂unifStep h - φ 0) ≤
          C_1m * Real.exp 17 * h :=
        (abs_le.mp (hmis_bnd (by
          rw [abs_of_nonneg (by linarith), show |σ x - 1| = |1 - σ x| from abs_sub_comm _ _,
            abs_of_nonneg (by nlinarith [hr, lt_of_not_ge hbl])]; nlinarith [hxr]))).2
      linarith only [hE_ext, hm2, hCsum]
    · rw [ite_eq_right hxr]; linarith only [hE_ext, hC1m_nn, hCsum]

private theorem auxP0_le_on_Bh {b σ : ℝ → ℝ} {κ R K_B K_lam h x : ℝ}
    (hκ : 0 < κ) (hR : 0 < R) (hKlam : 0 ≤ K_lam) (hh : 0 < h)
    (hsr : 17 * Real.sqrt (3 * h) ≤ 1) (hR_in : 2 * Real.sqrt (3 * h) + K_B * h ≤ R)
    (hstrip : K_B * h ≤ Real.sqrt (3 * h) / 200)
    (hx : x ∈ Set.Icc 0 (Real.sqrt (3 * h) + K_B * h))
    (hlam_app : x ≤ Real.sqrt (3 * h) →
      |diffusionLambda b σ κ h x - sbmLambda κ h x| ≤ K_lam * Real.sqrt h) :
    let c_φ := Real.exp (17 - (3 / 2 : ℝ) * 17 * R)
    let C₃ := 4 * 17 ^ 2 + (2 * Real.sqrt 3 * 17 * Real.exp 17 * K_lam) / c_φ
    diffusionAuxP0 b σ κ h (truncBarrierExp R 17 17 h) x ≤
      truncBarrierExp R 17 17 h x * (1 - diffusionGenF K_B κ 17 h x + C₃ * h) := by
  intro c_φ C₃
  let r := Real.sqrt (3 * h); have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hcφ_pos : 0 < c_φ := Real.exp_pos _
  have hcφ_le : c_φ ≤ truncBarrierExp R 17 17 h x :=
    truncBarrierExp_ge_global hR 17 (by norm_num) h x
  have hE_eq : ∫ z, truncBarrierExp R 17 17 h |x + z| ∂unifStep h =
      ∫ z, sbmBarrierExp 17 17 h |x + z| ∂unifStep h := by
    refine integral_congr_ae ((ae_mem_Icc_unifStep hh).mono fun z hz ↦ truncBarrierExp_of_le ?_)
    have hax : |x| ≤ r + K_B * h := by rw [abs_of_nonneg hx.1]; exact hx.2
    exact ((abs_add_le x z).trans (add_le_add hax (abs_le.mpr hz))).trans (by linarith [hR_in])
  have hφ0_eq : truncBarrierExp R 17 17 h 0 = sbmBarrierExp 17 17 h 0 := truncBarrierExp_of_le hR.le
  have hφx_eq : truncBarrierExp R 17 17 h x = sbmBarrierExp 17 17 h x :=
    truncBarrierExp_of_le (by linarith [hx.2, hR_in])
  unfold diffusionAuxP0 diffusionGenF; rw [ite_eq_right (not_lt.mpr hx.1)]
  by_cases hxr : x ≤ r
  · rw [ite_eq_left hxr, ite_eq_left hxr]
    have hφ_cont : Continuous (fun z ↦ truncBarrierExp R 17 17 h |x + z|) :=
      (continuous_truncBarrierExp hR 17 17 h).comp (by fun_prop)
    have _ := isProbabilityMeasure_unifStep hh
    have hdiff_E : |∫ z, truncBarrierExp R 17 17 h |x + z| ∂unifStep h -
        truncBarrierExp R 17 17 h 0| ≤ (2 * Real.sqrt 3 * 17 * Real.exp 17) * Real.sqrt h := by
      have hconst : ∫ _ : ℝ, truncBarrierExp R 17 17 h 0 ∂unifStep h =
          truncBarrierExp R 17 17 h 0 := by simp [Measure.real]
      have hpt (z : ℝ) (hz : z ∈ Set.Icc (-r) r) :
          |truncBarrierExp R 17 17 h |x + z| - truncBarrierExp R 17 17 h 0| ≤
            (17 * Real.exp 17) * (2 * r) := by
        refine (abs_truncBarrierExp_sub_le hR 17 (by norm_num) h |x + z| 0).trans ?_
        rw [sub_zero, abs_abs]
        exact mul_le_mul_of_nonneg_left ((abs_add_le x z).trans
          (by rw [abs_of_nonneg hx.1]; linarith only [hxr, abs_le.mpr hz])) (by positivity)
      rw [← show (17 * Real.exp 17) * (2 * r) =
          (2 * Real.sqrt 3 * 17 * Real.exp 17) * Real.sqrt h by
        dsimp [r]; rw [Real.sqrt_mul (by norm_num)]; ring, abs_le]
      have h1 := unifStep_integral_sub_le hh continuous_const hφ_cont
        (B := (17 * Real.exp 17) * (2 * r)) fun z hz ↦
          ((le_abs_self _).trans_eq (abs_sub_comm _ _)).trans (hpt z hz)
      have h2 := unifStep_integral_sub_le hh hφ_cont continuous_const
        (B := (17 * Real.exp 17) * (2 * r)) fun z hz ↦ (le_abs_self _).trans (hpt z hz)
      rw [hconst] at h1 h2; exact ⟨by linarith only [h1], h2⟩
    have hpert : (diffusionLambda b σ κ h x - sbmLambda κ h x) *
          (∫ z, truncBarrierExp R 17 17 h |x + z| ∂unifStep h - truncBarrierExp R 17 17 h 0) ≤
        ((2 * Real.sqrt 3 * 17 * Real.exp 17 * K_lam) / c_φ) * h *
          truncBarrierExp R 17 17 h x := by
      have hm := ((le_abs_self _).trans ((abs_mul _ _).le.trans
        (mul_le_mul (hlam_app hxr) hdiff_E (abs_nonneg _)
          ((abs_nonneg _).trans (hlam_app hxr))))).trans_eq (by
        calc (K_lam * Real.sqrt h) * ((2 * Real.sqrt 3 * 17 * Real.exp 17) * Real.sqrt h)
            = (2 * Real.sqrt 3 * 17 * Real.exp 17 * K_lam) * (Real.sqrt h ^ 2) := by ring
          _ = (2 * Real.sqrt 3 * 17 * Real.exp 17 * K_lam) * h := by rw [Real.sq_sqrt hh.le])
      exact (hm.trans ((mul_le_mul_of_nonneg_left ((one_le_div hcφ_pos).mpr hcφ_le)
        (by positivity)).trans_eq' (mul_one _))).trans_eq (by field_simp [hcφ_pos.ne'])
    have hsbm := sbmUnifRefl_barrierExp_le (κ := κ) (M := 17) (s := 17) hκ.le hh (by norm_num)
      hsr ⟨hx.1, hxr⟩
    rw [← hE_eq, ← hφ0_eq, ← hφx_eq] at hsbm
    linarith only [hsbm, hpert, show truncBarrierExp R 17 17 h x * (1 - sbmF κ 17 h x +
        4 * 17 ^ 2 * h) + ((2 * Real.sqrt 3 * 17 * Real.exp 17 * K_lam) / c_φ) * h *
        truncBarrierExp R 17 17 h x =
      truncBarrierExp R 17 17 h x * (1 - sbmF κ 17 h x + C₃ * h) by dsimp [C₃]; ring]
  · rw [ite_eq_right hxr, ite_eq_right hxr, ite_eq_left hx.2, hE_eq, hφx_eq]
    have hsbm := sbmUnifRefl_barrierExp_le_of_ge_half (M := 17) (s := 17) (lam := 1) (x := x)
      hh (by norm_num) hsr ⟨zero_le_one, le_rfl⟩
      ⟨by linarith only [lt_of_not_ge hxr, hr], by linarith only [hx.2, hstrip, hr]⟩
    rw [one_mul, sub_self, zero_mul, add_zero] at hsbm
    have hC3_ge : 4 * 17 ^ 2 * h ≤ C₃ * h := by
      dsimp [C₃]; linarith only [show 0 ≤ (2 * Real.sqrt 3 * 17 * Real.exp 17 * K_lam) / c_φ * h
        by positivity]
    exact hsbm.trans (mul_le_mul_of_nonneg_left (by linarith only [hC3_ge])
      (sbmBarrierExp_pos 17 17 h x).le)

private theorem abs_linear_step_le {a d B_M σ₂ r h z : ℝ} (hσ : 0 ≤ a) (ha : a ≤ σ₂)
    (hbx : |d| ≤ B_M) (hh : 0 < h) (hz : z ∈ Set.Icc (-r) r) :
    |a * z + d * h| ≤ σ₂ * r + B_M * h := by
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg hσ]; exact mul_le_mul ha (abs_le.mpr hz) (abs_nonneg _) (hσ.trans ha)
  · rw [abs_mul, abs_of_pos hh]; exact mul_le_mul_of_nonneg_right hbx hh.le

private theorem sq_mul_h_le {d B_M h : ℝ} (hd : |d| ≤ B_M) (hh : 0 ≤ h) (hh1 : h ≤ 1) :
    (d * h) ^ 2 ≤ B_M ^ 2 * h := by
  rw [mul_pow, ← sq_abs d]
  exact (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hd 2) (by nlinarith only [hh, hh1])
    (sq_nonneg h) (sq_nonneg B_M)).trans_eq (by ring)

private theorem diffusionKernel_le_exterior {b σ : ℝ → ℝ} {κ R K_B B_M σ₁ σ₂ L h x : ℝ}
    (hb : Measurable b) (hσ : Measurable σ) (hR : 0 < R) (hKB : 0 ≤ K_B) (hBM : 0 ≤ B_M)
    (hσ₁ : 0 < σ₁) (hL : 0 < L) (hh : 0 < h) (hh1 : h ≤ 1)
    (hr_R : Real.sqrt (3 * h) < R / 2)
    (hstep_R4 : σ₂ * Real.sqrt (3 * h) + B_M * h ≤ R / 4)
    (hstep_s : 17 * (σ₂ * Real.sqrt (3 * h) + B_M * h) ≤ 1)
    (hstep_far : L * (1 + 1 / (4 * R)) * (Real.sqrt (3 * h) + h) ≤ 1 / 2)
    (hx0 : 0 ≤ x) (hx_ext : Real.sqrt (3 * h) + K_B * h < x)
    (hgt : σ x * Real.sqrt (3 * h) < x)
    (hrefl : 0 < x - σ x * Real.sqrt (3 * h) + b x * h)
    (hbox : x ≤ 5 * R → |b x| ≤ B_M ∧ σ x ∈ Set.Icc σ₁ σ₂)
    (hgrowth : |b x| + |σ x| ≤ L * (1 + x)) :
    let c_φ := Real.exp (17 - (3 / 2 : ℝ) * 17 * R)
    let M₂ := (2 * 17 / R + 17 ^ 2) * Real.exp 17
    let C₄ := 17 * B_M + 17 ^ 2 * (σ₂ ^ 2 + B_M ^ 2)
    let C₅ := ((17 * Real.exp 17) * B_M + M₂ * (σ₂ ^ 2 + B_M ^ 2)) / c_φ
    ∫ y, truncBarrierExp R 17 17 h y ∂diffusionKernel b σ κ h hb hσ x ≤
      truncBarrierExp R 17 17 h x *
        (1 - diffusionGenF K_B κ 17 h x + max C₄ C₅ * h) := by
  intro c_φ M₂ C₄ C₅
  let r := Real.sqrt (3 * h); have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hF0 : diffusionGenF K_B κ 17 h x = 0 := by
    unfold diffusionGenF; rw [ite_eq_right (not_lt.mpr hx0),
      ite_eq_right (not_le.mpr (by linarith [hx_ext, mul_nonneg hKB hh.le] : r < x)),
      ite_eq_right (not_le.mpr hx_ext)]
  rw [hF0, sub_zero, integral_diffusionKernel_of_gt hb hσ hh hgt
      (continuous_truncBarrierExp hR 17 17 h).continuousOn, ← integral_unifStep hh]
  have _ := isProbabilityMeasure_unifStep hh
  have hint_lhs : Integrable (fun z ↦ truncBarrierExp R 17 17 h |x + σ x * z + b x * h|)
      (unifStep h) := integrable_unifStep_of_continuousOn (h := h) _
    ((continuous_truncBarrierExp hR 17 17 h).comp (by fun_prop)).continuousOn
  by_cases hx1 : x ≤ R / 2
  · obtain ⟨hbx, hσx⟩ := hbox (by linarith); have hσ_pos : 0 < σ x := hσ₁.trans_le hσx.1
    have hφx_eq : truncBarrierExp R 17 17 h x = sbmBarrierExp 17 17 h x :=
      truncBarrierExp_of_le (by linarith)
    have hwx_eq : sbmBarrierW 17 17 h x = 17 - 17 * (x - r / 2) := by
      rw [sbmBarrierW_def, ite_eq_right (by linarith [hx_ext, mul_nonneg hKB hh.le])]
    have hpt : ∀ z ∈ Set.Icc (-r) r, truncBarrierExp R 17 17 h |x + σ x * z + b x * h| ≤
        truncBarrierExp R 17 17 h x *
          (1 - 17 * (σ x * z + b x * h) + 17 ^ 2 * (σ x * z + b x * h) ^ 2) := fun z hz ↦ by
      let u := σ x * z + b x * h
      have hu_pos : 0 < x + u := by
        have h1 : -σ x * r ≤ σ x * z := by nlinarith [hz.1, hσ_pos]
        dsimp [u]; linarith only [hrefl, h1]
      have hu_abs : |u| ≤ σ₂ * r + B_M * h := abs_linear_step_le hσ_pos.le hσx.2 hbx hh hz
      rw [show x + σ x * z + b x * h = x + u by ring, abs_of_pos hu_pos,
        truncBarrierExp_of_le (by linarith [le_abs_self u, hu_abs, hstep_R4, hx1]), hφx_eq]
      have hw_le : sbmBarrierW 17 17 h (x + u) ≤ sbmBarrierW 17 17 h x - 17 * u :=
        (sbmBarrierW_le_linear 17 (by norm_num) h (x + u)).trans_eq (by rw [hwx_eq]; ring)
      have hexp1 : sbmBarrierExp 17 17 h (x + u) ≤
          sbmBarrierExp 17 17 h x * Real.exp (-17 * u) := by
        rw [sbmBarrierExp_def, sbmBarrierExp_def, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith only [hw_le])
      have hsu : |-17 * u| ≤ 1 := by
        rw [abs_mul, show |(-17 : ℝ)| = 17 by norm_num]
        exact (mul_le_mul_of_nonneg_left hu_abs (by norm_num)).trans hstep_s
      have hexp2 : Real.exp (-17 * u) ≤ 1 - 17 * u + 17 ^ 2 * u ^ 2 := by
        linarith [(abs_sub_le_iff.mp (Real.abs_exp_sub_one_sub_id_le hsu)).1,
          show (-17 * u) ^ 2 = 17 ^ 2 * u ^ 2 by ring]
      exact hexp1.trans (mul_le_mul_of_nonneg_left hexp2 (sbmBarrierExp_pos 17 17 h x).le)
    have hmono := (integral_mono_ae hint_lhs
      (integrable_unifStep_of_continuousOn (h := h) _ (by fun_prop))
      ((ae_mem_Icc_unifStep hh).mono hpt)).trans_eq (by
        have hrew : (fun z ↦ truncBarrierExp R 17 17 h x *
            (1 - 17 * (σ x * z + b x * h) + 17 ^ 2 * (σ x * z + b x * h) ^ 2)) =
            fun z ↦ truncBarrierExp R 17 17 h x +
              (-17 * truncBarrierExp R 17 17 h x) * (σ x * z + b x * h) +
              (17 ^ 2 * truncBarrierExp R 17 17 h x) * (σ x * z + b x * h) ^ 2 := by ext z; ring
        rw [hrew, unifStep_integral_affine_quad hh])
    have hbr_le :
        1 - 17 * (b x * h) + 17 ^ 2 * ((σ x) ^ 2 * h + (b x * h) ^ 2) ≤ 1 + max C₄ C₅ * h :=
      (by dsimp [C₄]; nlinarith only [(neg_le_abs _).trans hbx,
        pow_le_pow_left₀ hσ_pos.le hσx.2 2, sq_mul_h_le hbx hh.le hh1, hh.le] :
          _ ≤ 1 + C₄ * h).trans
        (add_le_add_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hh.le) 1)
    exact hmono.trans ((mul_le_mul_of_nonneg_left hbr_le
      (truncBarrierExp_pos R 17 17 h x).le).trans_eq' (by ring))
  · by_cases hx2 : x ≤ 4 * R
    · obtain ⟨hbx, hσx⟩ := hbox (by linarith); have hσ_pos : 0 < σ x := hσ₁.trans_le hσx.1
      have hcφ_pos : 0 < c_φ := Real.exp_pos _
      have hcφ_le : c_φ ≤ truncBarrierExp R 17 17 h x :=
        truncBarrierExp_ge_global hR 17 (by norm_num) h x
      have hx_R4 : R / 4 ≤ x := by linarith [lt_of_not_ge hx1]
      have hpt : ∀ z ∈ Set.Icc (-r) r, truncBarrierExp R 17 17 h |x + σ x * z + b x * h| ≤
          truncBarrierExp R 17 17 h x + smoothBarrierDeriv R 17 17 h x * (σ x * z + b x * h) +
            M₂ * (σ x * z + b x * h) ^ 2 := fun z hz ↦ by
        let u := σ x * z + b x * h
        have hu_abs : |u| ≤ R / 4 :=
          (abs_linear_step_le hσ_pos.le hσx.2 hbx hh hz).trans hstep_R4
        have hy_R4 : R / 4 ≤ x + u := by linarith [neg_abs_le u, hu_abs, lt_of_not_ge hx1]
        rw [show x + σ x * z + b x * h = x + u by ring, abs_of_pos (by linarith)]
        have hq := (truncBarrierExp_quadratic_upper hR 17 (s := 17) (by norm_num) hr_R hx_R4
          hy_R4).2; rw [add_sub_cancel_left] at hq; exact hq
      have hd1_le := (truncBarrierExp_quadratic_upper hR 17 (s := 17) (by norm_num) hr_R hx_R4
        hx_R4).1
      have hmono := (integral_mono_ae hint_lhs
        (integrable_unifStep_of_continuousOn (h := h) _ (by fun_prop))
        ((ae_mem_Icc_unifStep hh).mono hpt)).trans_eq (unifStep_integral_affine_quad hh)
      have h1 : smoothBarrierDeriv R 17 17 h x * (b x * h) ≤ (17 * Real.exp 17) * B_M * h :=
        (le_abs_self _).trans (by
          rw [abs_mul, abs_mul, abs_of_pos hh]
          exact (mul_le_mul hd1_le (mul_le_mul_of_nonneg_right hbx hh.le) (by positivity)
            (by positivity)).trans_eq (by ring))
      have h4 : M₂ * ((σ x) ^ 2 * h + (b x * h) ^ 2) ≤ M₂ * (σ₂ ^ 2 + B_M ^ 2) * h :=
        (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ hσ_pos.le hσx.2 2) hh.le) (sq_mul_h_le hbx hh.le hh1))
          (by positivity)).trans_eq (by ring)
      have hrem : smoothBarrierDeriv R 17 17 h x * (b x * h) +
          M₂ * ((σ x) ^ 2 * h + (b x * h) ^ 2) ≤ (C₅ * c_φ) * h := by
        linarith only [h1, h4, show (17 * Real.exp 17) * B_M * h + M₂ * (σ₂ ^ 2 + B_M ^ 2) * h =
          (C₅ * c_φ) * h by dsimp [C₅]; field_simp [hcφ_pos.ne']]
      have hC5_nn : 0 ≤ C₅ := by have : 0 ≤ σ₂ := hσ_pos.le.trans hσx.2; positivity
      have hc5_φ : (C₅ * c_φ) * h ≤ truncBarrierExp R 17 17 h x * (max C₄ C₅ * h) :=
        ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcφ_le hC5_nn) hh.le).trans_eq
          (by ring)).trans (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (le_max_right _ _) hh.le)
            (truncBarrierExp_pos R 17 17 h x).le)
      linarith only [hmono, hrem, hc5_φ]
    · have hx_far : 4 * R < x := lt_of_not_ge hx2
      have h1x : 1 + x ≤ (1 + 1 / (4 * R)) * x := by
        have h4R : 1 ≤ x / (4 * R) := (one_le_div (by positivity)).mpr hx_far.le
        linarith [show (1 + 1 / (4 * R)) * x = x + x / (4 * R) by ring]
      have heq_int : ∫ z, truncBarrierExp R 17 17 h |x + σ x * z + b x * h| ∂unifStep h =
          truncBarrierExp R 17 17 h x := by
        have hae : ∀ᵐ z ∂unifStep h,
            truncBarrierExp R 17 17 h |x + σ x * z + b x * h| = truncBarrierExp R 17 17 h x :=
          (ae_mem_Icc_unifStep hh).mono fun z hz ↦ by
            have h1 : |σ x * z + b x * h| ≤ (|b x| + |σ x|) * (r + h) := by
              have ha := (abs_add_le (σ x * z) (b x * h)).trans_eq
                (by rw [abs_mul, abs_mul, abs_of_pos hh])
              nlinarith [ha, abs_le.mpr hz, abs_nonneg (σ x), abs_nonneg (b x), hr.le, hh.le]
            have h2 : (|b x| + |σ x|) * (r + h) ≤ (L * (1 + 1 / (4 * R)) * (r + h)) * x :=
              (mul_le_mul_of_nonneg_right (hgrowth.trans (mul_le_mul_of_nonneg_left h1x hL.le))
                (by positivity)).trans_eq (by ring)
            have hu_le : |σ x * z + b x * h| ≤ x / 2 :=
              (h1.trans h2).trans ((mul_le_mul_of_nonneg_right hstep_far hx0).trans_eq (by ring))
            have hy_pos : 2 * R ≤ x + (σ x * z + b x * h) := by
              linarith [neg_abs_le (σ x * z + b x * h), hu_le, hx_far]
            have hy_2R : 2 * R ≤ |x + σ x * z + b x * h| := by
              rw [show x + σ x * z + b x * h = x + (σ x * z + b x * h) by ring,
                abs_of_nonneg (by linarith [hy_pos, hR])]; exact hy_pos
            rw [truncBarrierExp_of_ge hR hy_2R, truncBarrierExp_of_ge hR (by linarith)]
        rw [integral_congr_ae hae]; simp [Measure.real]
      rw [heq_int]
      have hC4_nn : 0 ≤ max C₄ C₅ * h :=
        mul_nonneg ((by positivity : 0 ≤ C₄).trans (le_max_left _ _)) hh.le
      exact le_mul_of_one_le_right (truncBarrierExp_pos R 17 17 h x).le (by linarith only [hC4_nn])

private theorem small_sqrt_lt_one {S h : ℝ} (hS : 0 < S) (hh : 0 < h)
    (hle : h < 1 / (S + 1) ^ 2) : S * Real.sqrt h < 1 := by
  have hlt : Real.sqrt h < 1 / (S + 1) := (Real.sqrt_lt_sqrt hh.le hle).trans_eq
    (by rw [one_div, Real.sqrt_inv, Real.sqrt_sq (by positivity), one_div])
  exact (mul_lt_mul_of_pos_left hlt hS).trans
    (by rw [mul_one_div]; exact (div_lt_one (by positivity)).mpr (by linarith))

private theorem truncBarrier_oneStep_le {b σ : ℝ → ℝ} {κ : ℝ} (hκ : 0 < κ)
    (hreg : AssumpLocalCoeffReg b σ) (hlin : AssumpLinearGrowth b σ)
    (hb : Measurable b) (hσ : Measurable σ) (hσ0 : σ 0 = 1) :
    ∃ R > 0, ∃ K_B ≥ 0, ∃ C₁ > 0, ∃ δ > 0,
      ∀ {h : ℝ}, h ∈ Set.Ioo 0 δ →
        Real.sqrt (3 * h) + K_B * h ≤ R ∧ K_B * h ≤ Real.sqrt (3 * h) / 200 ∧
        ∀ {x : ℝ}, 0 ≤ x →
          (x ∈ diffusionExtLayer b σ h → x ∈ Set.Icc 0 (Real.sqrt (3 * h) + K_B * h)) ∧
          ∫ y, truncBarrierExp R 17 17 h y ∂diffusionKernel b σ κ h hb hσ x ≤
            truncBarrierExp R 17 17 h x * (1 - diffusionGenF K_B κ 17 h x + C₁ * h) := by
  obtain ⟨δ_loc, hδ_loc, r₁, hr₁, K_B, hKB, _, _, _, _, _, _, _, _, _, _, hloc⟩ :=
    lemma_bound_on_drift_diffusion hreg hlin
  obtain ⟨δ_lam, hδ_lam, hlam_mem⟩ := lemma_bound_on_lambda_diffusion hκ hreg hlin
  obtain ⟨δ_app, hδ_app, K_lam, hKlam, hlam_app⟩ := lemma_lambda_approx hκ hreg hσ0
  obtain ⟨r₂, hr₂, B_M, hBM, σ₁, hσ₁, σ₂, hσ₁₂, Dσ, hDσ, hbox2⟩ :=
    local_coeff_bounds_and_lip hreg hσ0
  obtain ⟨L, hL, hgrowth⟩ := (assumpLinearGrowth_def b σ).mp hlin
  let R := min r₁ r₂ / 5; have hR : 0 < R := by positivity
  have h5R : 5 * R ≤ r₂ := by dsimp [R]; linarith [min_le_right r₁ r₂]
  have hσ₂_pos : 0 < σ₂ := hσ₁.trans_le hσ₁₂
  let c_φ := Real.exp (17 - (3 / 2 : ℝ) * 17 * R)
  let C_mis := Dσ * (Real.sqrt 3 + K_B) * Real.sqrt 3
  let C_br := (17 * Real.exp 17) * (C_mis + B_M); let C_1m := σ₂ * C_mis ^ 2 / (3 * σ₁ ^ 3)
  let C₂ := (C_br + C_1m * Real.exp 17) / c_φ
  let C₃ := 4 * 17 ^ 2 + (2 * Real.sqrt 3 * 17 * Real.exp 17 * K_lam) / c_φ
  let M₂ := (2 * 17 / R + 17 ^ 2) * Real.exp 17; let C₄ := 17 * B_M + 17 ^ 2 * (σ₂ ^ 2 + B_M ^ 2)
  let C₅ := ((17 * Real.exp 17) * B_M + M₂ * (σ₂ ^ 2 + B_M ^ 2)) / c_φ
  let C₁ := max (C₂ + C₃ + C₂ * C₃) (max C₄ C₅) + 1
  have hC₁ : 0 < C₁ := by
    have : 0 ≤ C₄ := by positivity
    dsimp [C₁]; linarith [le_max_left C₄ C₅, le_max_right (C₂ + C₃ + C₂ * C₃) (max C₄ C₅)]
  let t₁ := 2 * B_M * Real.sqrt 3 / σ₁; let t₂ := 17 * Real.sqrt 3
  let t₃ := (2 * Real.sqrt 3 + K_B) / R; let t₄ := 200 * K_B / Real.sqrt 3
  let t₅ := 4 * (σ₂ * Real.sqrt 3 + B_M) / R; let t₆ := 17 * (σ₂ * Real.sqrt 3 + B_M)
  let t₇ := 2 * L * (1 + 1 / (4 * R)) * (Real.sqrt 3 + 1); let t₈ := 4 * Real.sqrt 3 / R
  let S_max : ℝ := 1 + t₁ + t₂ + t₃ + t₄ + t₅ + t₆ + t₇ + t₈
  let δ := min (min δ_loc (min δ_lam δ_app)) (1 / (S_max + 1) ^ 2)
  refine ⟨R, hR, K_B, hKB, C₁, hC₁, δ, by positivity, fun {h} hh ↦ ?_⟩
  have hh_pos : 0 < h := hh.1; have hsh_pos : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh_pos
  have hS_sh := small_sqrt_lt_one (by positivity : 0 < S_max) hh_pos
    (hh.2.trans_le (min_le_right _ _))
  have hbound {A : ℝ} (hA : A ≤ S_max) : A * Real.sqrt h < 1 :=
    (mul_le_mul_of_nonneg_right hA hsh_pos.le).trans_lt hS_sh
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8⟩ :
      0 ≤ t₁ ∧ 0 ≤ t₂ ∧ 0 ≤ t₃ ∧ 0 ≤ t₄ ∧ 0 ≤ t₅ ∧ 0 ≤ t₆ ∧ 0 ≤ t₇ ∧ 0 ≤ t₈ := by
    dsimp [t₁, t₂, t₃, t₄, t₅, t₆, t₇, t₈]
    exact ⟨by positivity, by positivity, by positivity, by positivity, by positivity, by positivity,
      by positivity, by positivity⟩
  have hh1 : h ≤ 1 := by
    have h1 := (hbound (A := 1) (by dsimp [S_max]; linarith [n1, n2, n3, n4, n5, n6, n7, n8])).le
    rw [one_mul] at h1; nlinarith only [Real.sq_sqrt hh_pos.le, h1, hsh_pos.le]
  have hh_le_sh : h ≤ Real.sqrt h := by nlinarith only [Real.sq_sqrt hh_pos.le, hh1, hsh_pos.le]
  let r := Real.sqrt (3 * h)
  have hr_eq : r = Real.sqrt 3 * Real.sqrt h := Real.sqrt_mul (by norm_num) h
  have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hlin_r : σ₂ * r + B_M * h ≤ (σ₂ * Real.sqrt 3 + B_M) * Real.sqrt h := by
    rw [hr_eq]; nlinarith only [hh_le_sh, hBM]
  have h2BM : 2 * B_M * r ≤ σ₁ := by
    have hm := (hbound (A := t₁) (by dsimp [S_max]; linarith [n2, n3, n4, n5, n6, n7, n8])).le
    dsimp [t₁] at hm; rw [div_mul_eq_mul_div, div_le_one hσ₁] at hm; rw [hr_eq]; linarith only [hm]
  have hsr : 17 * r ≤ 1 := by
    have hm := (hbound (A := t₂) (by dsimp [S_max]; linarith [n1, n3, n4, n5, n6, n7, n8])).le
    dsimp [t₂] at hm; rw [hr_eq]; linarith only [hm]
  have hR_in : 2 * r + K_B * h ≤ R := by
    have hm := (hbound (A := t₃) (by dsimp [S_max]; linarith [n1, n2, n4, n5, n6, n7, n8])).le
    dsimp [t₃] at hm; rw [div_mul_eq_mul_div, div_le_one hR] at hm
    exact (by rw [hr_eq]; nlinarith only [hh_le_sh, hKB] :
      2 * r + K_B * h ≤ (2 * Real.sqrt 3 + K_B) * Real.sqrt h).trans hm
  have hstrip : K_B * h ≤ r / 200 := by
    have hm := (hbound (A := t₄) (by dsimp [S_max]; linarith [n1, n2, n3, n5, n6, n7, n8])).le
    dsimp [t₄] at hm; rw [div_mul_eq_mul_div, div_le_one (Real.sqrt_pos.mpr (by norm_num))] at hm
    have hm' := mul_le_mul_of_nonneg_right hm hsh_pos.le
    rw [mul_assoc, Real.mul_self_sqrt hh_pos.le, ← hr_eq] at hm'; linarith only [hm']
  have hstep_R4 : σ₂ * r + B_M * h ≤ R / 4 := by
    have hm := (hbound (A := t₅) (by dsimp [S_max]; linarith [n1, n2, n3, n4, n6, n7, n8])).le
    dsimp [t₅] at hm; rw [div_mul_eq_mul_div, div_le_one hR] at hm; linarith only [hlin_r, hm]
  have hstep_s : 17 * (σ₂ * r + B_M * h) ≤ 1 := by
    have hm := (hbound (A := t₆) (by dsimp [S_max]; linarith [n1, n2, n3, n4, n5, n7, n8])).le
    dsimp [t₆] at hm; nlinarith only [hlin_r, hm]
  have hstep_far : L * (1 + 1 / (4 * R)) * (r + h) ≤ 1 / 2 := by
    have hm := (hbound (A := t₇) (by dsimp [S_max]; linarith [n1, n2, n3, n4, n5, n6, n8])).le
    dsimp [t₇] at hm
    linarith only [mul_le_mul_of_nonneg_left (by rw [hr_eq]; linarith only [hh_le_sh] :
      r + h ≤ (Real.sqrt 3 + 1) * Real.sqrt h) (by positivity : 0 ≤ 2 * L * (1 + 1 / (4 * R))), hm]
  have hr_R : r < R / 2 := by
    have hm := hbound (A := t₈) (by dsimp [S_max]; linarith [n1, n2, n3, n4, n5, n6, n7])
    dsimp [t₈] at hm; rw [div_mul_eq_mul_div, div_lt_one hR] at hm
    rw [hr_eq]; linarith only [hm, hR]
  have hh_sub := hh.2.trans_le (min_le_left _ _)
  refine ⟨by linarith only [hR_in, hr], hstrip, fun {x} hx0 ↦ ⟨fun hx ↦ ⟨hx0, by
      simpa only [hσ0, one_mul] using (hloc ⟨hh_pos, hh_sub.trans_le (min_le_left _ _)⟩ hx0
        (hx.elim (fun h1 ↦ Or.inl h1.2) (fun h2 ↦ Or.inr h2.2.2))).2⟩, ?_⟩⟩
  by_cases hxB : x ≤ r + K_B * h
  · obtain ⟨hbx, hσx, hlip⟩ := hbox2 x ⟨hx0, by linarith only [hxB, hR_in, hr, hR, h5R]⟩
    have hp1 := diffusionKernel_le_auxP0 (κ := κ) (R := R) hb hσ hκ hR hKB hBM hσ₁ hDσ hh_pos hh1
      h2BM ⟨hx0, hxB⟩ (fun hbl ↦ hlam_mem ⟨hh_pos, hh_sub.trans_le ((min_le_right _ _).trans
        (min_le_left _ _))⟩ hbl) hbx hσx hlip
    have hp2 := auxP0_le_on_Bh (b := b) (σ := σ) (κ := κ) (R := R) (K_B := K_B) hκ hR hKlam.le
      hh_pos hsr hR_in hstrip ⟨hx0, hxB⟩ fun hxr ↦ hlam_app ⟨hh_pos, hh_sub.trans_le
        ((min_le_right _ _).trans (min_le_right _ _))⟩ ⟨hx0, hxr⟩
    have hc : C₂ + C₃ ≤ C₁ := by
      have : C₂ + C₃ + C₂ * C₃ ≤ C₁ := (le_max_left _ _).trans (by dsimp [C₁]; linarith)
      nlinarith only [this, show 0 ≤ C₂ by positivity, show 0 ≤ C₃ by positivity]
    refine (hp1.trans (add_le_add_left hp2 _)).trans ?_
    rw [show truncBarrierExp R 17 17 h x * (1 - diffusionGenF K_B κ 17 h x + C₃ * h) +
          C₂ * h * truncBarrierExp R 17 17 h x =
        truncBarrierExp R 17 17 h x * (1 - diffusionGenF K_B κ 17 h x + (C₂ + C₃) * h) by ring]
    exact mul_le_mul_of_nonneg_left (by linarith only [mul_le_mul_of_nonneg_right hc hh_pos.le])
      (truncBarrierExp_pos R 17 17 h x).le
  · have hx_gt : r + K_B * h < x := lt_of_not_ge hxB
    have hnot_loc : ¬ (x ≤ σ x * r ∨ x - σ x * r + b x * h ≤ 0) := fun hc ↦ by
      have := (hloc ⟨hh_pos, hh_sub.trans_le (min_le_left _ _)⟩ hx0 hc).2
      rw [hσ0, one_mul] at this; linarith only [this, hx_gt]
    push Not at hnot_loc
    have hext := diffusionKernel_le_exterior (κ := κ) hb hσ hR hKB hBM hσ₁ hL hh_pos hh1 hr_R
      hstep_R4 hstep_s hstep_far hx0 hx_gt hnot_loc.1 hnot_loc.2
      (fun hx5 ↦ ⟨(hbox2 x ⟨hx0, hx5.trans h5R⟩).1, (hbox2 x ⟨hx0, hx5.trans h5R⟩).2.1⟩)
      (hgrowth x hx0)
    have hc : max C₄ C₅ ≤ C₁ := (le_max_right _ _).trans (by dsimp [C₁]; linarith)
    exact hext.trans (mul_le_mul_of_nonneg_left
      (by dsimp [c_φ, M₂, C₄, C₅] at hc ⊢; linarith only [mul_le_mul_of_nonneg_right hc hh_pos.le])
      (truncBarrierExp_pos R 17 17 h x).le)

private def normSupersol (K_T T R h : ℝ) (i : ℕ) (x : ℝ) : ℝ :=
  Real.exp (K_T * (T - (i : ℝ) * h)) * truncBarrierExp R 17 17 h x

private theorem exists_normalized_supersolution {b σ : ℝ → ℝ} {κ T : ℝ}
    (hκ : 0 < κ) (hreg : AssumpLocalCoeffReg b σ) (hlin : AssumpLinearGrowth b σ)
    (hb : Measurable b) (hσ : Measurable σ) (hσ0 : σ 0 = 1) :
    ∃ δ > 0, ∃ R > 0, ∃ K_T > 0,
      ∀ {N : ℕ} {h : ℝ}, h ∈ Set.Ioo 0 δ → (N : ℝ) * h = T →
        ∀ i < N, ∀ x ∈ Set.Ici (0 : ℝ),
          ∫ y, normSupersol K_T T R h (i + 1) y ∂diffusionKernel b σ κ h hb hσ x -
              normSupersol K_T T R h i x ≤
            -x * (diffusionExtLayer b σ h).indicator 1 x := by
  obtain ⟨R, hR, K_B, hKB, C₁, hC₁, δ₁, hδ₁, hbar⟩ :=
    truncBarrier_oneStep_le hκ hreg hlin hb hσ hσ0
  let K_T : ℝ := C₁ + 1; have hKT : 0 < K_T := by positivity
  let A : ℝ := K_T * (34 * Real.sqrt 3) + K_T ^ 2 * (1 + C₁)
  let S_sup : ℝ := 1 + K_T + A + (Real.sqrt 3 / 2 + K_B)
  let δ : ℝ := min δ₁ (1 / (S_sup + 1) ^ 2)
  refine ⟨δ, by positivity, R, hR, K_T, hKT, fun {N h} hh hNh i hi x hx ↦ ?_⟩
  have hh_pos : 0 < h := hh.1; have hsh_pos : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh_pos
  have hS_sh := small_sqrt_lt_one (by positivity : 0 < S_sup) hh_pos
    (hh.2.trans_le (min_le_right _ _))
  have hbound {B : ℝ} (hB : B ≤ S_sup) : B * Real.sqrt h ≤ 1 :=
    ((mul_le_mul_of_nonneg_right hB hsh_pos.le).trans_lt hS_sh).le
  obtain ⟨hA_nn, hw_nn⟩ : 0 ≤ A ∧ 0 ≤ Real.sqrt 3 / 2 + K_B := ⟨by positivity, by positivity⟩
  have hh1 : h ≤ 1 := by
    have h1 := hbound (B := 1) (by dsimp [S_sup]; linarith [hKT, hA_nn, hw_nn])
    rw [one_mul] at h1; nlinarith only [Real.sq_sqrt hh_pos.le, h1, hsh_pos.le]
  have hh_le_sh : h ≤ Real.sqrt h := by nlinarith only [Real.sq_sqrt hh_pos.le, hh1, hsh_pos.le]
  have hKT_h : K_T * h ≤ 1 := (mul_le_mul_of_nonneg_left hh_le_sh hKT.le).trans
    (hbound (B := K_T) (by dsimp [S_sup]; linarith [hA_nn, hw_nn]))
  have hA_sh : A * Real.sqrt h ≤ 1 := hbound (B := A) (by dsimp [S_sup]; linarith [hKT, hw_nn])
  have hw_sh : Real.sqrt (3 * h) / 2 + K_B * h ≤ 1 := by
    have hm := hbound (B := Real.sqrt 3 / 2 + K_B) (by dsimp [S_sup]; linarith [hKT, hA_nn])
    rw [Real.sqrt_mul (by norm_num)]; nlinarith only [hm, hh_le_sh, hKB]
  have hexp_KT : Real.exp (-K_T * h) ≤ 1 - K_T * h + K_T ^ 2 * h ^ 2 := by
    have hb_exp := Real.abs_exp_sub_one_sub_id_le (x := -K_T * h)
      (by rw [abs_mul, abs_neg, abs_of_pos hKT, abs_of_pos hh_pos]; exact hKT_h)
    linarith [(abs_sub_le_iff.mp hb_exp).1, show (-K_T * h) ^ 2 = K_T ^ 2 * h ^ 2 by ring]
  obtain ⟨hR_B, hstrip, hstep_all⟩ := hbar ⟨hh_pos, hh.2.trans_le (min_le_left _ _)⟩
  obtain ⟨hExt_B, hbar_x⟩ := hstep_all (Set.mem_Ici.mp hx)
  obtain ⟨hf_ge, hf_nn, hf_ub⟩ :=
    diffusionGenF_ge_and_le (κ := κ) hκ hKB hh_pos hstrip (Set.mem_Ici.mp hx)
  have hf_sh : diffusionGenF K_B κ 17 h x ≤ (34 * Real.sqrt 3) * Real.sqrt h :=
    hf_ub.trans_eq (by rw [Real.sqrt_mul (by norm_num)]; ring)
  have hV_int_eq : ∫ y, normSupersol K_T T R h (i + 1) y ∂diffusionKernel b σ κ h hb hσ x =
      Real.exp (K_T * (T - (i : ℝ) * h)) * Real.exp (-K_T * h) *
        ∫ y, truncBarrierExp R 17 17 h y ∂diffusionKernel b σ κ h hb hσ x := by
    unfold normSupersol; rw [integral_const_mul, ← Real.exp_add]; congr 2; push_cast; ring
  have hprod1 : Real.exp (-K_T * h) *
        ∫ y, truncBarrierExp R 17 17 h y ∂diffusionKernel b σ κ h hb hσ x ≤
      truncBarrierExp R 17 17 h x *
        ((1 - K_T * h + K_T ^ 2 * h ^ 2) * (1 - diffusionGenF K_B κ 17 h x + C₁ * h)) :=
    (mul_le_mul hexp_KT hbar_x (integral_nonneg fun y ↦ (truncBarrierExp_pos R 17 17 h y).le)
      (by nlinarith only [hKT_h, sq_nonneg h])).trans_eq (by ring)
  have hexp_br : (1 - K_T * h + K_T ^ 2 * h ^ 2) *
      (1 - diffusionGenF K_B κ 17 h x + C₁ * h) - 1 ≤ -diffusionGenF K_B κ 17 h x := by
    have h_C2 : K_T ^ 2 * (1 - diffusionGenF K_B κ 17 h x + C₁ * h) * h ≤
        K_T ^ 2 * (1 + C₁) * Real.sqrt h :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (by linarith only [hf_nn, mul_le_of_le_one_right hC₁.le hh1]) (sq_nonneg K_T))
        hh_pos.le).trans (mul_le_mul_of_nonneg_left hh_le_sh (by positivity))
    have h_Kf : K_T * diffusionGenF K_B κ 17 h x ≤ K_T * (34 * Real.sqrt 3) * Real.sqrt h :=
      (mul_le_mul_of_nonneg_left hf_sh hKT.le).trans_eq (by ring)
    have hneg : -1 + K_T * diffusionGenF K_B κ 17 h x +
        K_T ^ 2 * (1 - diffusionGenF K_B κ 17 h x + C₁ * h) * h - K_T * C₁ * h ≤ 0 := by
      linarith only [h_C2, h_Kf, hA_sh, show 0 ≤ K_T * C₁ * h by positivity,
        show K_T * (34 * Real.sqrt 3) * Real.sqrt h + K_T ^ 2 * (1 + C₁) * Real.sqrt h =
          A * Real.sqrt h by dsimp [A]; ring]
    linarith only [show (1 - K_T * h + K_T ^ 2 * h ^ 2) * (1 - diffusionGenF K_B κ 17 h x +
        C₁ * h) - 1 = -diffusionGenF K_B κ 17 h x + h * (-1 + K_T * diffusionGenF K_B κ 17 h x +
        K_T ^ 2 * (1 - diffusionGenF K_B κ 17 h x + C₁ * h) * h - K_T * C₁ * h) by
      dsimp [K_T]; ring, mul_nonpos_of_nonneg_of_nonpos hh_pos.le hneg]
  have hV_nn : 0 ≤ normSupersol K_T T R h i x :=
    mul_nonneg (Real.exp_pos _).le (truncBarrierExp_pos R 17 17 h x).le
  have hstep_main : ∫ y, normSupersol K_T T R h (i + 1) y ∂diffusionKernel b σ κ h hb hσ x -
        normSupersol K_T T R h i x ≤ -normSupersol K_T T R h i x * diffusionGenF K_B κ 17 h x := by
    rw [hV_int_eq, mul_assoc]
    have hle := mul_le_mul_of_nonneg_left hprod1 (Real.exp_pos (K_T * (T - (i : ℝ) * h))).le
    have hle2 := mul_le_mul_of_nonneg_left hexp_br hV_nn
    unfold normSupersol at hle2 ⊢; linarith only [hle, hle2]
  refine hstep_main.trans ?_; by_cases hxExt : x ∈ diffusionExtLayer b σ h
  · have hxB : x ∈ Set.Icc 0 (Real.sqrt (3 * h) + K_B * h) := hExt_B hxExt
    rw [Set.indicator_of_mem hxExt, Pi.one_apply, mul_one]
    rw [Set.indicator_of_mem hxB, Pi.one_apply, mul_one] at hf_ge
    have ht_rem : 0 ≤ T - (i : ℝ) * h := by
      have hiN : (i : ℝ) ≤ N := Nat.cast_le.mpr hi.le; nlinarith only [hiN, hNh, hh_pos.le]
    have hwx_nn : 0 ≤ sbmBarrierW 17 17 h x := by
      rw [sbmBarrierW_eq_sub_max]
      have hm : max (x - Real.sqrt (3 * h) / 2) 0 ≤ 1 :=
        max_le (by linarith only [hxB.2, hw_sh]) zero_le_one
      linarith only [mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 17)]
    have hV_ge_1 : 1 ≤ normSupersol K_T T R h i x := by
      unfold normSupersol; rw [truncBarrierExp_of_le (hxB.2.trans hR_B), sbmBarrierExp_def]
      exact one_le_mul_of_one_le_of_one_le
        (Real.one_le_exp (mul_nonneg hKT.le ht_rem)) (Real.one_le_exp hwx_nn)
    linarith only [((mul_le_mul_of_nonneg_right hV_ge_1 hxB.1).trans_eq' (one_mul _)).trans
      (mul_le_mul_of_nonneg_left hf_ge hV_nn)]
  · rw [Set.indicator_of_notMem hxExt, mul_zero]; linarith only [mul_nonneg hV_nn hf_nn]

/-! ### Section 4: Boundary Rescaling (`σ(0) > 0` to `σ_hat(0) = 1`) and Main Theorem -/

private theorem measurableSet_diffusionExtLayer {b σ : ℝ → ℝ}
    (hb : Measurable b) (hσ : Measurable σ) (h : ℝ) :
    MeasurableSet (diffusionExtLayer b σ h) :=
  (measurableSet_Ici.inter (measurableSet_le measurable_id (hσ.mul measurable_const))).union
    (measurableSet_Ici.inter ((measurableSet_lt (hσ.mul measurable_const) measurable_id).inter
      (measurableSet_le ((measurable_id.sub (hσ.mul measurable_const)).add
        (hb.mul measurable_const)) measurable_const)))

private theorem rescaled_coeffs_assump {b σ : ℝ → ℝ} (hreg : AssumpLocalCoeffReg b σ)
    (hlin : AssumpLinearGrowth b σ) :
    let σ₀ := σ 0; let bHat := fun y ↦ b (σ₀ * y) / σ₀; let sigHat := fun y ↦ σ (σ₀ * y) / σ₀
    0 < σ₀ ∧ sigHat 0 = 1 ∧ AssumpLocalCoeffReg bHat sigHat ∧ AssumpLinearGrowth bHat sigHat := by
  intro σ₀ bHat sigHat
  obtain ⟨r₀, hr₀, hb_cd, hσ_cd, hσ₀, σstar, hσstar, hσ_ge⟩ := (assumpLocalCoeffReg_def b σ).mp hreg
  obtain ⟨L, hL, hgrowth⟩ := (assumpLinearGrowth_def b σ).mp hlin
  have hsigHat0 : sigHat 0 = 1 := by dsimp [sigHat, σ₀]; rw [mul_zero, div_self hσ₀.ne']
  have hmaps : Set.MapsTo (fun y : ℝ ↦ σ₀ * y) (Set.Icc 0 (r₀ / σ₀)) (Set.Icc 0 r₀) :=
    fun y hy ↦ ⟨mul_nonneg hσ₀.le hy.1,
      (mul_le_mul_of_nonneg_left hy.2 hσ₀.le).trans_eq (mul_div_cancel₀ r₀ hσ₀.ne')⟩
  have hmul_cd : ContDiffOn ℝ 2 (fun y : ℝ ↦ σ₀ * y) (Set.Icc 0 (r₀ / σ₀)) :=
    (by fun_prop : ContDiff ℝ 2 (fun y : ℝ ↦ σ₀ * y)).contDiffOn
  have hdiv_cd : ContDiff ℝ 2 (fun z : ℝ ↦ z / σ₀) := by fun_prop
  refine ⟨hσ₀, hsigHat0, (assumpLocalCoeffReg_def bHat sigHat).mpr ⟨r₀ / σ₀, by positivity,
      hdiv_cd.comp_contDiffOn (hb_cd.comp hmul_cd hmaps), hdiv_cd.comp_contDiffOn
      (hσ_cd.comp hmul_cd hmaps), by rw [hsigHat0]; exact zero_lt_one, σstar / σ₀, by positivity,
      fun y hy ↦ div_le_div_of_nonneg_right (hσ_ge _ (hmaps hy)) hσ₀.le⟩,
    (assumpLinearGrowth_def bHat sigHat).mpr ⟨max (L / σ₀) L, lt_of_lt_of_le (by positivity)
      (le_max_right _ _), fun y hy ↦ by
        dsimp [bHat, sigHat]; rw [abs_div, abs_div, abs_of_pos hσ₀, ← add_div]
        refine (div_le_div_of_nonneg_right (hgrowth (σ₀ * y) (mul_nonneg hσ₀.le hy))
          hσ₀.le).trans ?_
        rw [show L * (1 + σ₀ * y) / σ₀ = (L / σ₀) * 1 + L * y by
          rw [mul_add, mul_one, add_div, mul_div_assoc, mul_div_cancel_left₀ _ hσ₀.ne', mul_one]]
        nlinarith [le_max_left (L / σ₀) L, le_max_right (L / σ₀) L, hy]⟩⟩

private theorem rescaled_layer_and_kernel {b σ : ℝ → ℝ} {κ h : ℝ}
    (hb : Measurable b) (hσ : Measurable σ) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) :
    let bHat := fun y ↦ b (σ₀ * y) / σ₀; let sigHat := fun y ↦ σ (σ₀ * y) / σ₀
    let kapHat := κ / σ₀
    let hbHat : Measurable bHat := (hb.comp (measurable_const.mul measurable_id)).div_const σ₀
    let hsigHat : Measurable sigHat :=
      (hσ.comp (measurable_const.mul measurable_id)).div_const σ₀
    (∀ x : ℝ, (x ∈ diffusionExtLayer b σ h ↔ x / σ₀ ∈ diffusionExtLayer bHat sigHat h)) ∧
      (∀ x : ℝ, (diffusionKernel b σ κ h hb hσ x).map (fun y ↦ y / σ₀) =
        diffusionKernel bHat sigHat kapHat h hbHat hsigHat (x / σ₀)) := by
  intro bHat sigHat kapHat hbHat hsigHat
  have hbHat_val (w : ℝ) : bHat (w / σ₀) = b w / σ₀ := by
    dsimp [bHat]; rw [mul_div_cancel₀ _ hσ₀.ne']
  have hsigHat_val (w : ℝ) : sigHat (w / σ₀) = σ w / σ₀ := by
    dsimp [sigHat]; rw [mul_div_cancel₀ _ hσ₀.ne']
  have hlam_eq (w : ℝ) : diffusionLambda bHat sigHat kapHat h (w / σ₀) =
      diffusionLambda b σ κ h w := by
    rw [diffusionLambda_def, diffusionLambda_def, hbHat_val w, hsigHat_val w]; dsimp [kapHat]
    rw [show (((σ w / σ₀) ^ 2 - 2 * (κ / σ₀) * (b w / σ₀)) * (w / σ₀) ^ 2 +
          2 * (κ / σ₀) * (σ w / σ₀) ^ 2 * (w / σ₀) + (σ w / σ₀) ^ 4 * h) =
        (((σ w) ^ 2 - 2 * κ * b w) * w ^ 2 + 2 * κ * (σ w) ^ 2 * w + (σ w) ^ 4 * h) / σ₀ ^ 4 by
          field_simp [hσ₀.ne'],
      show ((((κ / σ₀) * (σ w / σ₀)) / Real.sqrt (3 * h) + (σ w / σ₀) ^ 2 -
          2 * (κ / σ₀) * (b w / σ₀)) * (w / σ₀) ^ 2 + (σ w / σ₀) ^ 3 * (κ / σ₀) *
          Real.sqrt (3 * h) + (σ w / σ₀) ^ 4 * h) =
        (((κ * σ w) / Real.sqrt (3 * h) + (σ w) ^ 2 - 2 * κ * b w) * w ^ 2 +
          (σ w) ^ 3 * κ * Real.sqrt (3 * h) + (σ w) ^ 4 * h) / σ₀ ^ 4 by field_simp [hσ₀.ne'],
      div_div_div_cancel_right₀ (pow_ne_zero 4 hσ₀.ne')]
  have hprob_eq (x : ℝ) : diffusionStepProb bHat sigHat kapHat h (x / σ₀) =
      diffusionStepProb b σ κ h x := by
    have hmax : max (x / σ₀) 0 = max x 0 / σ₀ := by
      by_cases hx : 0 ≤ x
      · rw [max_eq_left hx, max_eq_left (div_nonneg hx hσ₀.le)]
      · rw [max_eq_right (le_of_not_ge hx),
          max_eq_right (div_nonpos_of_nonpos_of_nonneg (le_of_not_ge hx) hσ₀.le), zero_div]
    rw [diffusionStepProb_def, diffusionStepProb_def, hmax, hlam_eq]
  have hgt_iff (x : ℝ) : sigHat (x / σ₀) * Real.sqrt (3 * h) < x / σ₀ ↔
      σ x * Real.sqrt (3 * h) < x := by
    rw [hsigHat_val x, div_mul_eq_mul_div, div_lt_div_iff_of_pos_right hσ₀]
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · simp only [mem_diffusionExtLayer, mem_diffusionBoundaryLayer, mem_diffusionReflectionLayer,
      hgt_iff x]
    have hnn : 0 ≤ x / σ₀ ↔ 0 ≤ x := ⟨fun h1 ↦ (mul_nonneg h1 hσ₀.le).trans_eq
      (div_mul_cancel₀ x hσ₀.ne'), fun h1 ↦ div_nonneg h1 hσ₀.le⟩
    have hle : x / σ₀ ≤ sigHat (x / σ₀) * Real.sqrt (3 * h) ↔ x ≤ σ x * Real.sqrt (3 * h) := by
      rw [hsigHat_val x, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hσ₀]
    have href : x / σ₀ - sigHat (x / σ₀) * Real.sqrt (3 * h) + bHat (x / σ₀) * h ≤ 0 ↔
        x - σ x * Real.sqrt (3 * h) + b x * h ≤ 0 := by
      rw [hsigHat_val x, hbHat_val x, show x / σ₀ - σ x / σ₀ * Real.sqrt (3 * h) + b x / σ₀ * h =
        (x - σ x * Real.sqrt (3 * h) + b x * h) / σ₀ by ring, div_nonpos_iff]
      exact ⟨fun h1 ↦ h1.elim (fun h2 ↦ absurd h2.2 (not_le.mpr hσ₀)) (fun h2 ↦ h2.1),
        fun h1 ↦ Or.inr ⟨h1, hσ₀.le⟩⟩
    rw [hnn, hle, href]
  · have hm_div : Measurable fun y : ℝ ↦ y / σ₀ := measurable_id.div_const σ₀
    have hdiv_abs (a : ℝ) : |a| / σ₀ = |a / σ₀| := by rw [abs_div, abs_of_pos hσ₀]
    have habs1 : (fun y ↦ y / σ₀) ∘ (fun z ↦ |x + σ x * z + b x * h|) =
        fun z ↦ |x / σ₀ + sigHat (x / σ₀) * z + bHat (x / σ₀) * h| := by
      ext z; dsimp only [Function.comp_apply]; rw [hbHat_val x, hsigHat_val x, hdiv_abs]
      congr 1; ring
    have habs2 : (fun y ↦ y / σ₀) ∘ (fun z ↦ |(|x + σ x * z|) + b x * h|) =
        fun z ↦ |(|x / σ₀ + sigHat (x / σ₀) * z|) + bHat (x / σ₀) * h| := by
      ext z; dsimp only [Function.comp_apply]
      rw [hbHat_val x, hsigHat_val x, hdiv_abs,
        show (|x + σ x * z| + b x * h) / σ₀ = |x + σ x * z| / σ₀ + b x / σ₀ * h by ring,
        hdiv_abs, show (x + σ x * z) / σ₀ = x / σ₀ + σ x / σ₀ * z by ring]
    by_cases hgt : σ x * Real.sqrt (3 * h) < x
    · rw [diffusionKernel_apply_of_gt hgt, diffusionKernel_apply_of_gt ((hgt_iff x).mpr hgt),
        Measure.map_map hm_div (by fun_prop), habs1]
    · have hgt' : ¬ (sigHat (x / σ₀) * Real.sqrt (3 * h) < x / σ₀) :=
        fun hc ↦ hgt ((hgt_iff x).mp hc)
      ext A hA
      rw [Measure.map_apply hm_div hA, diffusionKernel_apply, ite_eq_right hgt,
        diffusionKernel_apply, ite_eq_right hgt', add_apply, add_apply, smul_apply, smul_apply,
        smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hprob_eq x,
        ← Measure.map_apply hm_div hA, Measure.map_map hm_div (by fun_prop), habs2,
        Measure.dirac_apply' _ (hm_div hA), Measure.dirac_apply' _ hA]
      by_cases h0 : (0 : ℝ) ∈ A <;> simp [h0]

/-- Uniform expected occupation bound on the extended boundary layer `Ω_{br}` for Algorithm 2:
under local boundary `C^2` regularity and global linear growth of `(b, σ)`, there exist `δ > 0`
and `C > 0` independent of `x₀ ≥ 0`, `N`, and `h` such that for all `0 < h < δ` with `N * h = T`,
`∑_{k < N} E[X_k 1_{Ω_{br}}(X_k)] < C`. -/
theorem lemma_key_diffusion_general {b σ : ℝ → ℝ} {κ T : ℝ} (hκ : 0 < κ) (hT : 0 < T)
    (hreg : AssumpLocalCoeffReg b σ) (hlin : AssumpLinearGrowth b σ)
    (hb : Measurable b) (hσ : Measurable σ) :
    ∃ δ > 0, ∃ C > 0, ∀ {x₀ : ℝ}, 0 ≤ x₀ →
      ∀ {N : ℕ} {h : ℝ} (hh : 0 < h), h < δ → (N : ℝ) * h = T →
        ∑ k ∈ Finset.range N,
          ∫ ω, ω k * (diffusionExtLayer b σ h).indicator 1 (ω k)
            ∂diffusionChainLaw b σ κ h x₀ hb hσ hh < C := by
  let σ₀ := σ 0; let bHat := fun y ↦ b (σ₀ * y) / σ₀; let sigHat := fun y ↦ σ (σ₀ * y) / σ₀
  let kapHat := κ / σ₀
  obtain ⟨hσ₀, hsigHat0, hregHat, hlinHat⟩ := rescaled_coeffs_assump hreg hlin
  have hbHat : Measurable bHat := (hb.comp (measurable_const.mul measurable_id)).div_const σ₀
  have hsigHat : Measurable sigHat := (hσ.comp (measurable_const.mul measurable_id)).div_const σ₀
  obtain ⟨δ_ext, hδ_ext, r_ext, hr_ext, _, _, _, _, _, _, _, _, _, _, hExt_bdd, _⟩ :=
    diffusionExtLayer_bounds hreg hlin
  obtain ⟨δ_sup, hδ_sup, R, hR, K_T, hKT, hsup_norm⟩ :=
    exists_normalized_supersolution (T := T) (div_pos hκ hσ₀) hregHat hlinHat hbHat hsigHat hsigHat0
  let δ := min δ_ext δ_sup; let C := σ₀ * Real.exp (K_T * T + 17) + 1
  have hC : 0 < C := by have := hT; dsimp [C]; positivity
  refine ⟨δ, by positivity, C, hC, fun {x₀} hx₀ {N h} hh hlt hNh ↦ ?_⟩
  have hh_ext : h ∈ Set.Ioo 0 δ_ext := ⟨hh, hlt.trans_le (min_le_left _ _)⟩
  have hVHat_sub := hsup_norm ⟨hh, hlt.trans_le (min_le_right _ _)⟩ hNh
  obtain ⟨hlayer_iff, hker_map⟩ := rescaled_layer_and_kernel (κ := κ) (h := h) hb hσ hσ₀
  let K := diffusionKernel b σ κ h hb hσ; have _ := isMarkovKernel_diffusionKernel (κ := κ) hb hσ hh
  let g : ℕ → ℝ → ℝ := fun _ x ↦ x * (diffusionExtLayer b σ h).indicator 1 x
  have hg_meas_0 : Measurable (g 0) :=
    measurable_id.mul (measurable_const.indicator (measurableSet_diffusionExtLayer hb hσ h))
  have hg_bdd : ∀ x : ℝ, |g 0 x| ≤ r_ext := fun x ↦ by
    dsimp [g]; by_cases hx : x ∈ diffusionExtLayer b σ h
    · have hxr := (hExt_bdd hh_ext hx).1
      rw [Set.indicator_of_mem hx, Pi.one_apply, mul_one, abs_of_nonneg hxr.1]; exact hxr.2
    · rw [Set.indicator_of_notMem hx, mul_zero, abs_zero]; exact hr_ext.le
  have hg_int_all : ∀ k : ℕ, ∀ x : ℝ, Integrable (fun ω : ℕ → ℝ ↦ g 0 (ω k))
      (TauCeti.Probability.markovChainLaw (Measure.dirac x) K) := fun k x ↦ by
    let Q := TauCeti.Probability.markovChainLaw (Measure.dirac x) K
    have _ : IsProbabilityMeasure Q := inferInstance
    exact Integrable.mono' (integrable_const r_ext)
      (hg_meas_0.comp (measurable_pi_apply k)).aestronglyMeasurable (ae_of_all Q fun ω ↦ hg_bdd _)
  let V : ℕ → ℝ → ℝ := fun i x ↦ σ₀ * normSupersol K_T T R h i (x / σ₀)
  have hV_cont (i : ℕ) : Continuous (V i) := ((continuous_truncBarrierExp hR 17 17 h).const_mul
    _).comp (continuous_id.div_const σ₀) |>.const_mul σ₀
  have hV_sub : ∀ i < N, ∀ x ∈ Set.Ici (0 : ℝ), ∫ y, V (i + 1) y ∂K x - V i x ≤ -g i x := by
    intro i hi x hx
    have hint_eq : ∫ y, V (i + 1) y ∂K x = σ₀ * ∫ w, normSupersol K_T T R h (i + 1) w
        ∂diffusionKernel bHat sigHat kapHat h hbHat hsigHat (x / σ₀) := by
      have hm_n : AEStronglyMeasurable (normSupersol K_T T R h (i + 1))
          (diffusionKernel bHat sigHat kapHat h hbHat hsigHat (x / σ₀)) :=
        ((continuous_truncBarrierExp hR 17 17 h).const_mul _).aestronglyMeasurable
      dsimp [V, K]; rw [integral_const_mul, ← hker_map x,
        integral_map (by fun_prop : Measurable fun y : ℝ ↦ y / σ₀).aemeasurable
          (by rw [hker_map x]; exact hm_n)]
    have hstep := mul_le_mul_of_nonneg_left
      (hVHat_sub i hi (x / σ₀) (div_nonneg hx hσ₀.le)) hσ₀.le
    have hg_eq : σ₀ * (-(x / σ₀) * (diffusionExtLayer bHat sigHat h).indicator 1 (x / σ₀)) =
        -g i x := by
      have hind : (diffusionExtLayer bHat sigHat h).indicator (1 : ℝ → ℝ) (x / σ₀) =
          (diffusionExtLayer b σ h).indicator 1 x := by
        dsimp only [bHat, sigHat, σ₀]; by_cases hmem : x ∈ diffusionExtLayer b σ h
        · rw [Set.indicator_of_mem ((hlayer_iff x).mp hmem), Set.indicator_of_mem hmem,
            Pi.one_apply, Pi.one_apply]
        · rw [Set.indicator_of_notMem (fun hc ↦ hmem ((hlayer_iff x).mpr hc)),
            Set.indicator_of_notMem hmem]
      dsimp [g]; rw [hind, ← mul_assoc, mul_neg, mul_div_cancel₀ x hσ₀.ne', neg_mul]
    rw [hint_eq]; dsimp [V]; rw [← mul_sub]; exact hstep.trans_eq hg_eq
  have hsup := discrete_supersolution_le_on K (Set.Ici 0)
    (fun x _ ↦ diffusionKernel_ae_nonneg hb hσ hh x) g N (fun _ _ ↦ hg_meas_0)
    (fun _ _ x _ j _ ↦ hg_int_all j x) V (fun x _ ↦ mul_nonneg hσ₀.le
      (mul_nonneg (Real.exp_pos _).le (truncBarrierExp_pos R 17 17 h _).le))
    (fun i _ x hx ↦ integrable_diffusionKernel_of_continuousOn hb hσ hh hx
      (hV_cont (i + 1)).continuousOn) hV_sub 0 (Nat.zero_le N) x₀ hx₀
  calc ∑ k ∈ Finset.range N, ∫ ω, ω k * (diffusionExtLayer b σ h).indicator 1 (ω k)
        ∂diffusionChainLaw b σ κ h x₀ hb hσ hh
      = discreteTailSum K g N 0 x₀ := by
        rw [diffusionChainLaw_def, discreteTailSum_zero_eq]
        exact (integral_finsetSum _ fun k _ ↦ hg_int_all k x₀).symm
    _ ≤ V 0 x₀ := hsup
    _ ≤ σ₀ * Real.exp (K_T * T + 17) := by
        dsimp [V]; unfold normSupersol; rw [Nat.cast_zero, zero_mul, sub_zero, Real.exp_add]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (truncBarrierExp_le_exp R 17 (by norm_num) h _) (Real.exp_pos _).le) hσ₀.le
    _ < C := by dsimp [C]; linarith only

end Papers.arxiv_2606_27259

end
end
