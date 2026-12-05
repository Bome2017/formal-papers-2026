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

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Boundary-Layer Expansion, Moments, and Generator Cancellation for General Sticky Diffusions

Formalizes the boundary-layer sticky boundary expansion, first/second/third conditional moment
estimates, and generator cancellation identity of Section 4.4.1 and Appendix A.2 of
`arXiv:2606.27259v1` under standard Lean axioms.

## Main declarations

* `lemma_sticky_bc_at_x_diffusion`, `generalDiffusion_benchmark_satisfiable`.
* `lemma_1st_mom_diffusion`, `lemma_2nd_mom_order_negative_drifted_diffusion`.
* `lemma_1st_2nd_mom_combination_generator_diffusion`,
  `lemma_1st_mom_order_negative_drifted_diffusion`.
* `lemma_3rd_abs_mom_order_negative_drifted_diffusion`,
  `lemma_3rd_mom_order_negative_drifted_diffusion`.

## Source correspondence & errata

* `main.tex`, Section 4.4.1 & Appendix A.2
  (`lemma:sticky_bc@x_diffusion`, `lemma:1st_mom_diffusion`,
  `lemma:2nd_mom_order_negative_drifted_diffusion`,
  `lemma:1st_2nd_mom_combination_generator_diffusion`,
  `lemma:1st_mom_order_negative_drifted_diffusion`,
  `lemma:3rd_mom_order_negative_drifted_diffusion`).
* Source discrepancies: None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Filter Topology Nat

namespace Papers.arxiv_2606_27259

private theorem abs_le_max_of_mem_Icc {x a b : ℝ} (hx : x ∈ Set.Icc a b) :
    |x| ≤ max |a| |b| :=
  abs_le.mpr ⟨by linarith [neg_abs_le a, le_max_left |a| |b|, hx.1],
    by linarith [le_abs_self b, le_max_right |a| |b|, hx.2]⟩

private theorem boundaryLayer_mem_Icc {h x σ₂ r : ℝ}
    (hx0 : 0 ≤ x) (hx : x ≤ σ₂ * Real.sqrt (3 * h)) (hσ₂ : 0 < σ₂) (hr : 0 < r)
    (hh_pos : 0 < h) (hh : h < r ^ 2 / (3 * σ₂ ^ 2 + 1)) : x ∈ Set.Icc 0 r := by
  have h1 : σ₂ ^ 2 * (3 * h) ≤ r ^ 2 := by
    have h2 : (3 * σ₂ ^ 2 + 1) * h ≤ r ^ 2 :=
      (mul_le_mul_of_nonneg_left hh.le (by positivity)).trans_eq (by field_simp)
    nlinarith only [h2, hh_pos]
  exact ⟨hx0, hx.trans (by
    rw [← Real.sqrt_sq hr.le, ← Real.sqrt_sq hσ₂.le, ← Real.sqrt_mul (sq_nonneg _)]
    exact Real.sqrt_le_sqrt h1)⟩

private theorem two_bm_sqrt_le {B_M σ₁ h : ℝ} (_hB : 0 ≤ B_M) (hσ₁ : 0 < σ₁) (hh_pos : 0 < h)
    (hh : h < σ₁ ^ 2 / (12 * B_M ^ 2 + 1)) : 2 * B_M * Real.sqrt (3 * h) ≤ σ₁ := by
  have h12 : 12 * B_M ^ 2 * h ≤ σ₁ ^ 2 := (by nlinarith :
    12 * B_M ^ 2 * h ≤ (12 * B_M ^ 2 + 1) * h).trans
    ((mul_le_mul_of_nonneg_left hh.le (by positivity)).trans_eq (by field_simp))
  exact le_of_pow_le_pow_left₀ two_ne_zero hσ₁.le (by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; nlinarith only [h12, hh_pos])

private theorem inv_two_sqrt_integral_le {h C : ℝ} (hh : 0 < h) {f : ℝ → ℝ} (hf : Continuous f)
    (hpt : ∀ z ∈ Set.Icc (-Real.sqrt (3 * h)) (Real.sqrt (3 * h)), f z ≤ C) :
    (2 * Real.sqrt (3 * h))⁻¹ * ∫ z in (-Real.sqrt (3 * h))..Real.sqrt (3 * h), f z ≤ C := by
  have hr : 0 < Real.sqrt (3 * h) := Real.sqrt_pos.mpr (by positivity)
  have hm := intervalIntegral.integral_mono_on (a := -Real.sqrt (3 * h)) (b := Real.sqrt (3 * h))
    (by linarith) (hf.intervalIntegrable _ _)
    (intervalIntegrable_const : IntervalIntegrable _ volume _ _) hpt
  rw [intervalIntegral.integral_const, smul_eq_mul] at hm
  exact (mul_le_mul_of_nonneg_left hm (by positivity)).trans_eq (by field_simp [hr.ne']; ring)

private theorem contDiffOn_derivWithin_bound {f : ℝ → ℝ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hf : ContDiffOn ℝ 2 f (Set.Icc 0 r₀)) :
    ∃ D ≥ 0, ∀ y ∈ Set.Icc 0 r₀, |derivWithin f (Set.Icc 0 r₀) y| ≤ D := by
  have hc : ContinuousOn (derivWithin f (Set.Icc 0 r₀)) (Set.Icc 0 r₀) := by
    rw [← iteratedDerivWithin_one]
    exact hf.continuousOn_iteratedDerivWithin (by norm_num) (uniqueDiffOn_Icc hr₀)
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  exact ⟨max D 0, le_max_right _ _, fun y hy ↦ (hD y hy).trans (le_max_left _ _)⟩

/-! ### Section 1: Sticky boundary condition expansion near `x = 0` -/

private theorem continuousWithinAt_nonzero_lower {g : ℝ → ℝ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hg : ContinuousOn g (Set.Icc 0 r₀)) (hg0 : g 0 ≠ 0) :
    ∃ r₁ > 0, r₁ ≤ r₀ ∧ ∃ c₀ > 0, ∀ y ∈ Set.Icc 0 r₁, c₀ ≤ |g y| := by
  obtain ⟨ε, hε, hmem⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
    ((continuous_abs.continuousAt.comp_continuousWithinAt (hg 0 ⟨le_rfl, hr₀.le⟩)).eventually
      (lt_mem_nhds (half_lt_self (abs_pos.mpr hg0)))))
  refine ⟨min r₀ (ε / 2), by positivity, min_le_left _ _, |g 0| / 2, by positivity, fun y hy ↦
    (hmem (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hy.1]
      have := min_le_right r₀ (ε / 2)
      linarith [hy.2, half_lt_self hε]) ⟨hy.1, hy.2.trans (min_le_left _ _)⟩).le⟩

private theorem mvt_abs_sub_le {g : ℝ → ℝ} {r₁ D x : ℝ} (_hD : 0 ≤ D)
    (hg : ContinuousOn g (Set.Icc 0 r₁))
    (hd : ∀ y ∈ Set.Ioo 0 r₁, ∃ dg, HasDerivAt g dg y ∧ |dg| ≤ D)
    (hx : x ∈ Set.Icc 0 r₁) : |g x - g 0| ≤ D * x := by
  rcases eq_or_lt_of_le hx.1 with rfl | hx0; · simp
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g (deriv g) hx0
    (hg.mono (Set.Icc_subset_Icc_right hx.2)) fun y hy ↦ by
      obtain ⟨dg, hdg, _⟩ := hd y ⟨hy.1, hy.2.trans_le hx.2⟩; rwa [hdg.deriv]
  obtain ⟨dg, hdg, hdg_le⟩ := hd c ⟨hc.1, hc.2.trans_le hx.2⟩
  rw [show g x - g 0 = dg * x from by rw [← hdg.deriv, hslope, sub_zero, div_mul_cancel₀ _ hx0.ne'],
    abs_mul, abs_of_pos hx0]
  exact mul_le_mul_of_nonneg_right hdg_le hx0.le

private theorem abs_product_mvt {f g : ℝ → ℝ} {r₁ Mf Mg Df Dg x : ℝ}
    (hMf : 0 ≤ Mf) (hMg : 0 ≤ Mg) (hDf : 0 ≤ Df) (hDg : 0 ≤ Dg)
    (hf : ContinuousOn f (Set.Icc 0 r₁)) (hg : ContinuousOn g (Set.Icc 0 r₁))
    (hdf : ∀ y ∈ Set.Ioo 0 r₁, ∃ df, HasDerivAt f df y ∧ |f y| ≤ Mf ∧ |df| ≤ Df)
    (hdg : ∀ y ∈ Set.Ioo 0 r₁, ∃ dg, HasDerivAt g dg y ∧ |g y| ≤ Mg ∧ |dg| ≤ Dg)
    (hx : x ∈ Set.Icc 0 r₁) : |f x * g x - f 0 * g 0| ≤ (Df * Mg + Mf * Dg) * x :=
  mvt_abs_sub_le (by positivity) (hf.mul hg) (fun y hy ↦ by
    obtain ⟨df, h1, _, _⟩ := hdf y hy; obtain ⟨dg, h2, _, _⟩ := hdg y hy
    exact ⟨df * g y + f y * dg, h1.mul h2, (abs_add_le _ _).trans
      (by rw [abs_mul, abs_mul]; gcongr)⟩) hx

private theorem hasDerivAt_Icc_of_contDiffOn {f : ℝ → ℝ} {r₀ r₁ : ℝ} (hr₁ : r₁ ≤ r₀)
    (hf : ContDiffOn ℝ 2 f (Set.Icc 0 r₀)) :
    ∀ y ∈ Set.Ioo 0 r₁, HasDerivAt f (derivWithin f (Set.Icc 0 r₀) y) y := fun y hy ↦
  ((hf.differentiableOn (by norm_num)) y ⟨hy.1.le, hy.2.le.trans hr₁⟩).hasDerivWithinAt.hasDerivAt
    (Filter.mem_of_superset (Ioo_mem_nhds hy.1 (hy.2.trans_le hr₁)) Set.Ioo_subset_Icc_self)

private theorem hasDerivAt_Ici_iterated {f : ℝ → ℝ} (hf : ContDiffOn ℝ 3 f (Set.Ici 0)) :
    ∀ y : ℝ, 0 < y →
      HasDerivAt (derivWithin f (Set.Ici 0)) (iteratedDerivWithin 2 f (Set.Ici 0) y) y ∧
      HasDerivAt (iteratedDerivWithin 2 f (Set.Ici 0))
        (iteratedDerivWithin 3 f (Set.Ici 0) y) y := fun y hy ↦ by
  have h1 := hf.differentiableOn_iteratedDerivWithin (by norm_num : (1 : WithTop ℕ∞) < 3)
    (uniqueDiffOn_Ici 0) y hy.le
  rw [iteratedDerivWithin_one] at h1
  have h2 := hf.differentiableOn_iteratedDerivWithin (by norm_num : (2 : WithTop ℕ∞) < 3)
    (uniqueDiffOn_Ici 0) y hy.le
  have hnhds := Filter.mem_of_superset (Ioi_mem_nhds hy) Set.Ioi_subset_Ici_self
  refine ⟨?_, ?_⟩
  · rw [show iteratedDerivWithin 2 f (Set.Ici 0) y = derivWithin (derivWithin f (Set.Ici 0))
      (Set.Ici 0) y by simp only [iteratedDerivWithin_succ, iteratedDerivWithin_zero]]
    exact h1.hasDerivWithinAt.hasDerivAt hnhds
  · rw [show iteratedDerivWithin 3 f (Set.Ici 0) y =
      derivWithin (iteratedDerivWithin 2 f (Set.Ici 0)) (Set.Ici 0) y by
      simp only [iteratedDerivWithin_succ]]
    exact h2.hasDerivWithinAt.hasDerivAt hnhds

/-- Sticky boundary condition expansion near `x = 0` for `b 0 ≠ σ 0 ^ 2 / (2 * κ)`:
`∂_x u(t, x) = (x + M(x)) ∂_{xx} u(t, x) + O(h + x)` for `x ∈ diffusionBoundaryLayer σ h`. -/
theorem lemma_sticky_bc_at_x_diffusion {b σ : ℝ → ℝ} {κ T : ℝ} (hκ : 0 < κ) (_hT : 0 < T)
    (hreg : AssumpLocalCoeffReg b σ) (hlin : AssumpLinearGrowth b σ)
    (hnondeg : b 0 ≠ σ 0 ^ 2 / (2 * κ)) {u : ℝ → ℝ → ℝ}
    (hu_cd : ∀ t ∈ Set.Icc 0 T, ContDiffOn ℝ 3 (u t) (Set.Ici 0))
    (hu_bnd : ∀ j ∈ ({1, 2, 3} : Finset ℕ), ∃ M : ℝ, ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Ici 0,
      |iteratedDerivWithin j (u t) (Set.Ici 0) x| ≤ M)
    (hu_bc : ∀ t ∈ Set.Icc 0 T, stickyBC b σ κ (u t)) :
    ∃ δ > 0, ∃ C > 0, ∀ {h : ℝ}, h ∈ Set.Ioo 0 δ → ∀ {t : ℝ}, t ∈ Set.Icc 0 T →
      ∀ {x : ℝ}, x ∈ diffusionBoundaryLayer σ h →
        σ x ^ 2 - 2 * κ * b x ≠ 0 ∧
        |derivWithin (u t) (Set.Ici 0) x -
          (x + diffusionM b σ κ x) * iteratedDerivWithin 2 (u t) (Set.Ici 0) x| ≤ C * (h + x) := by
  obtain ⟨δ₀, _, r₀, hr₀, b₁, b₂, σ₁, σ₂, hσ₁, hσ₁₂, _, hbcd, hσcd, hbox, _, hBnd⟩ :=
    diffusionExtLayer_bounds hreg hlin
  have hσ₂ : 0 < σ₂ := hσ₁.trans_le hσ₁₂
  obtain ⟨Db, hDb, hb_deriv⟩ := contDiffOn_derivWithin_bound hr₀ hbcd
  obtain ⟨Dσ, _, hσ_deriv⟩ := contDiffOn_derivWithin_bound hr₀ hσcd
  obtain ⟨M₁, hM₁⟩ := hu_bnd 1 (by simp); obtain ⟨M₂, hM₂⟩ := hu_bnd 2 (by simp)
  obtain ⟨M₃, hM₃⟩ := hu_bnd 3 (by simp)
  let N₁ := max M₁ 0; let N₂ := max M₂ 0; let N₃ := max M₃ 0; let B_M := max |b₁| |b₂|
  have hN₁ : 0 ≤ N₁ := le_max_right _ _; have hN₂ : 0 ≤ N₂ := le_max_right _ _
  have hN₃ : 0 ≤ N₃ := le_max_right _ _
  have hB_M_nn : 0 ≤ B_M := le_max_iff.mpr (Or.inl (abs_nonneg _))
  have hg_cont : ContinuousOn (fun y ↦ σ y ^ 2 - 2 * κ * b y) (Set.Icc 0 r₀) :=
    (hσcd.continuousOn.pow 2).sub (hbcd.continuousOn.const_mul (2 * κ))
  obtain ⟨r₁, hr₁, hr₁_le, c₀, hc₀, hc₀_ge⟩ := continuousWithinAt_nonzero_lower hr₀ hg_cont
    (fun heq ↦ hnondeg (by field_simp [hκ.ne']; linarith))
  let D₁ := 2 * σ₂ * Dσ * N₁ + σ₂ ^ 2 * N₂; let D₂ := Db * N₁ + B_M * N₂
  let D₃ := 2 * σ₂ * Dσ * N₂ + σ₂ ^ 2 * N₃
  let C := (D₁ + 2 * κ * D₂ + κ * D₃ + (σ₂ ^ 2 + 2 * κ * B_M) * N₂) / c₀ + 1
  refine ⟨min δ₀ (r₁ ^ 2 / (3 * σ₂ ^ 2 + 1)), by positivity, C, by positivity,
    fun {h} hh {t} ht {x} hx ↦ ?_⟩
  have hh0 : h ∈ Set.Ioo 0 δ₀ := ⟨hh.1, hh.2.trans_le (min_le_left _ _)⟩
  have hx_r₁ : x ∈ Set.Icc 0 r₁ :=
    boundaryLayer_mem_Icc hx.1 (hBnd hh0 hx) hσ₂ hr₁ hh.1 (hh.2.trans_le (min_le_right _ _))
  have hden_ne : σ x ^ 2 - 2 * κ * b x ≠ 0 := fun heq ↦ by
    have := hc₀_ge x hx_r₁; rw [heq, abs_zero] at this; linarith
  refine ⟨hden_ne, ?_⟩
  have hf_cd := hu_cd t ht
  have hsub1 : Set.Icc (0 : ℝ) r₁ ⊆ Set.Icc 0 r₀ := Set.Icc_subset_Icc_right hr₁_le
  let f₁ := derivWithin (u t) (Set.Ici 0); let f₂ := iteratedDerivWithin 2 (u t) (Set.Ici 0)
  have hf_c : ∀ k ≤ 2, ContinuousOn (iteratedDerivWithin k (u t) (Set.Ici 0)) (Set.Icc 0 r₁) :=
    fun k hk ↦ (hf_cd.continuousOn_iteratedDerivWithin (by exact_mod_cast (by omega : k ≤ 3))
      (uniqueDiffOn_Ici 0)).mono Set.Icc_subset_Ici_self
  have hf₁_cont : ContinuousOn f₁ (Set.Icc 0 r₁) := by
    rw [show f₁ = iteratedDerivWithin 1 (u t) (Set.Ici 0) from iteratedDerivWithin_one.symm]
    exact hf_c 1 (by omega)
  have hσ2_bnd : ∀ y ∈ Set.Ioo 0 r₁, ∃ d, HasDerivAt (fun w ↦ σ w ^ 2) d y ∧
      |σ y ^ 2| ≤ σ₂ ^ 2 ∧ |d| ≤ 2 * σ₂ * Dσ := fun y hy ↦ by
    have hyr : y ∈ Set.Icc 0 r₀ := ⟨hy.1.le, hy.2.le.trans hr₁_le⟩
    have hσ_abs := abs_of_nonneg (hσ₁.le.trans (hbox y hyr).2.1) |>.trans_le (hbox y hyr).2.2
    refine ⟨2 * σ y ^ (2 - 1) * derivWithin σ (Set.Icc 0 r₀) y,
      (hasDerivAt_Icc_of_contDiffOn hr₁_le hσcd y hy).pow 2, by rw [abs_pow]; gcongr, ?_⟩
    simp only [Nat.add_one_sub_one, pow_one, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hσ_abs (by norm_num)) (hσ_deriv y hyr)
      (abs_nonneg _) (by positivity)
  have hf₁_bnd : ∀ y ∈ Set.Ioo 0 r₁, ∃ d, HasDerivAt f₁ d y ∧ |f₁ y| ≤ N₁ ∧ |d| ≤ N₂ := fun y hy ↦
    ⟨f₂ y, (hasDerivAt_Ici_iterated hf_cd y hy.1).1,
      (by simpa [f₁, iteratedDerivWithin_one] using hM₁ t ht y hy.1.le : |f₁ y| ≤ M₁).trans
        (le_max_left _ _), (hM₂ t ht y hy.1.le).trans (le_max_left _ _)⟩
  have hg₁_le := abs_product_mvt (sq_nonneg σ₂) hN₁ (by positivity) hN₂
    ((hσcd.continuousOn.mono hsub1).pow 2) hf₁_cont hσ2_bnd hf₁_bnd hx_r₁
  have hg₂_le := abs_product_mvt hB_M_nn hN₁ hDb hN₂ (hbcd.continuousOn.mono hsub1) hf₁_cont
    (fun y hy ↦ ⟨derivWithin b (Set.Icc 0 r₀) y, hasDerivAt_Icc_of_contDiffOn hr₁_le hbcd y hy,
      abs_le_max_of_mem_Icc (hbox y ⟨hy.1.le, hy.2.le.trans hr₁_le⟩).1,
      hb_deriv y ⟨hy.1.le, hy.2.le.trans hr₁_le⟩⟩) hf₁_bnd hx_r₁
  have hg₃_le := abs_product_mvt (sq_nonneg σ₂) hN₂ (by positivity) hN₃
    ((hσcd.continuousOn.mono hsub1).pow 2) (hf_c 2 (by omega)) hσ2_bnd (fun y hy ↦
      ⟨iteratedDerivWithin 3 (u t) (Set.Ici 0) y, (hasDerivAt_Ici_iterated hf_cd y hy.1).2,
        (hM₂ t ht y hy.1.le).trans (le_max_left _ _),
        (hM₃ t ht y hy.1.le).trans (le_max_left _ _)⟩) hx_r₁
  have hbc0 : σ 0 ^ 2 * f₁ 0 - 2 * κ * (b 0 * f₁ 0) - κ * (σ 0 ^ 2 * f₂ 0) = 0 := by
    have hbc := hu_bc t ht; rw [stickyBC_iff] at hbc
    rw [show derivWithin (fun y ↦ derivWithin (u t) (Set.Ici 0) y) (Set.Ici 0) 0 = f₂ 0 by
      dsimp only [f₂]; rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]] at hbc
    linarith [show (1 / 2 : ℝ) * σ 0 ^ 2 * f₁ 0 = κ * (b 0 * f₁ 0 + (1 / 2 : ℝ) * σ 0 ^ 2 * f₂ 0)
      from hbc]
  have hid : (σ x ^ 2 - 2 * κ * b x) * (f₁ x - (x + diffusionM b σ κ x) * f₂ x) =
      (σ x ^ 2 * f₁ x - σ 0 ^ 2 * f₁ 0) - 2 * κ * (b x * f₁ x - b 0 * f₁ 0) -
        κ * (σ x ^ 2 * f₂ x - σ 0 ^ 2 * f₂ 0) - x * (σ x ^ 2 - 2 * κ * b x) * f₂ x := by
    rw [diffusionM_def]; field_simp [hden_ne]; linear_combination hbc0
  have hx_bnd := hbox x ⟨hx_r₁.1, hx_r₁.2.trans hr₁_le⟩
  have hbx_abs := abs_le_max_of_mem_Icc hx_bnd.1
  have hσx_abs := abs_of_nonneg (hσ₁.le.trans hx_bnd.2.1) |>.trans_le hx_bnd.2.2
  have hf₂_x : |f₂ x| ≤ N₂ := (hM₂ t ht x hx.1).trans (le_max_left _ _)
  have hab : |σ x ^ 2 - 2 * κ * b x| ≤ σ₂ ^ 2 + 2 * κ * B_M := ((abs_sub _ _).trans_eq (by
    rw [abs_pow, abs_mul, abs_of_pos (by positivity : 0 < 2 * κ)])).trans (by gcongr)
  have h4 : |x * (σ x ^ 2 - 2 * κ * b x) * f₂ x| ≤ (σ₂ ^ 2 + 2 * κ * B_M) * N₂ * x := by
    rw [abs_mul, abs_mul, abs_of_nonneg hx.1]
    nlinarith only [mul_le_mul hab hf₂_x (abs_nonneg _) (by positivity), hx.1]
  have hnum_bnd : |σ x ^ 2 - 2 * κ * b x| * |f₁ x - (x + diffusionM b σ κ x) * f₂ x| ≤
      (D₁ + 2 * κ * D₂ + κ * D₃ + (σ₂ ^ 2 + 2 * κ * B_M) * N₂) * x := by
    rw [Pi.pow_apply, Pi.pow_apply] at hg₁_le hg₃_le; rw [← abs_mul, hid]
    have h1 : |σ x ^ 2 * f₁ x - σ 0 ^ 2 * f₁ 0 - 2 * κ * (b x * f₁ x - b 0 * f₁ 0)| ≤
        D₁ * x + 2 * κ * (D₂ * x) := (abs_sub _ _).trans (by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * κ)]; gcongr)
    have h2 : |κ * (σ x ^ 2 * f₂ x - σ 0 ^ 2 * f₂ 0)| ≤ κ * (D₃ * x) := by
      rw [abs_mul, abs_of_pos hκ]; gcongr
    exact ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add h1 h2)) h4)).trans_eq
      (by ring)
  have hc0_le : c₀ * |f₁ x - (x + diffusionM b σ κ x) * f₂ x| ≤ c₀ * (C * x) := by
    have hc : D₁ + 2 * κ * D₂ + κ * D₃ + (σ₂ ^ 2 + 2 * κ * B_M) * N₂ ≤ c₀ * C := by
      dsimp only [C]; field_simp [hc₀.ne']; linarith only [hc₀]
    nlinarith only [mul_le_mul_of_nonneg_right (hc₀_ge x hx_r₁)
      (abs_nonneg (f₁ x - (x + diffusionM b σ κ x) * f₂ x)), hnum_bnd, hc, hx.1]
  exact (le_of_mul_le_mul_left hc0_le hc₀).trans (mul_le_mul_of_nonneg_left
    (by linarith only [hh.1]) (by positivity))

/-- Joint satisfiability check on `b ≡ 2`, `σ ≡ 1`, `κ = 1`, `T = 1`, `u(t, x) = exp(-3x)`. -/
theorem generalDiffusion_benchmark_satisfiable :
    ∃ (b σ : ℝ → ℝ) (κ T : ℝ) (u : ℝ → ℝ → ℝ),
      0 < κ ∧ 0 < T ∧ Measurable b ∧ Measurable σ ∧
      AssumpLocalCoeffReg b σ ∧ AssumpLinearGrowth b σ ∧ b 0 ≠ σ 0 ^ 2 / (2 * κ) ∧
      (∀ t ∈ Set.Icc 0 T, ContDiffOn ℝ 3 (u t) (Set.Ici 0)) ∧
      (∀ j ∈ ({1, 2, 3} : Finset ℕ), ∃ M : ℝ, ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Ici 0,
        |iteratedDerivWithin j (u t) (Set.Ici 0) x| ≤ M) ∧
      (∀ t ∈ Set.Icc 0 T, stickyBC b σ κ (u t)) := by
  let b : ℝ → ℝ := fun _ ↦ 2; let σ : ℝ → ℝ := fun _ ↦ 1
  let u0 : ℝ → ℝ := fun x ↦ Real.exp (-3 * x)
  have hdw : ∀ (k : ℕ) (x : ℝ), x ∈ Set.Ici (0 : ℝ) →
      iteratedDerivWithin k u0 (Set.Ici 0) x = (-3 : ℝ) ^ k * u0 x := by
    intro k; induction k with
    | zero => intro x _; simp
    | succ k ih =>
      intro x hx; rw [iteratedDerivWithin_succ, derivWithin_congr ih (ih x hx)]
      have hd : HasDerivAt (fun y ↦ (-3 : ℝ) ^ k * u0 y) ((-3 : ℝ) ^ (k + 1) * u0 x) x := by
        have h1 := ((Real.hasDerivAt_exp (-3 * x)).comp x (HasDerivAt.const_mul (-3)
          (hasDerivAt_id x))).const_mul ((-3 : ℝ) ^ k)
        refine h1.congr_deriv ?_
        dsimp only [u0]; rw [pow_succ]; ring
      exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 x hx)
  refine ⟨b, σ, 1, 1, fun _ ↦ u0, zero_lt_one, zero_lt_one, measurable_const, measurable_const,
    ⟨1, zero_lt_one, contDiffOn_const, contDiffOn_const, zero_lt_one, 1, zero_lt_one,
      fun _ _ ↦ le_rfl⟩,
    ⟨3, by norm_num, fun x hx ↦ by norm_num [b, σ]; linarith⟩, by norm_num [b, σ],
    fun _ _ ↦ (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffOn,
    fun j hj ↦ ⟨27, fun _ _ x hx ↦ ?_⟩, fun _ _ ↦ ?_⟩
  · have hexp : |u0 x| ≤ 1 := by
      rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]; linarith [Set.mem_Ici.mp hx]
    have hle : |(-3 : ℝ) ^ j * u0 x| ≤ 27 := by
      rw [abs_mul, abs_pow, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      rcases (by simpa using hj : j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl <;>
        norm_num <;> nlinarith [hexp]
    simpa [hdw j x hx] using hle
  · rw [stickyBC_iff]
    have d1 := hdw 1 0 le_rfl; have d2 := hdw 2 0 le_rfl
    rw [iteratedDerivWithin_one] at d1
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_one] at d2
    change (1 / 2 : ℝ) * σ 0 ^ 2 * derivWithin u0 (Set.Ici 0) 0 = 1 * (b 0 * derivWithin u0
      (Set.Ici 0) 0 + (1 / 2 : ℝ) * σ 0 ^ 2 * derivWithin (fun y ↦ derivWithin u0 (Set.Ici 0) y)
      (Set.Ici 0) 0)
    rw [d1, d2]; norm_num [b, σ, u0]

/-! ### Section 2: Boundary-layer moments, generator cancellation, and bounds -/

private theorem diffusionMomSetup {b σ : ℝ → ℝ} {κ : ℝ} (hκ : 0 < κ)
    (hreg : AssumpLocalCoeffReg b σ) (hlin : AssumpLinearGrowth b σ) :
    ∃ δ > 0, ∃ b₁ b₂ σ₁ σ₂ S₁ : ℝ, δ ≤ 1 ∧ 0 < σ₁ ∧ σ₁ ≤ σ₂ ∧ 0 < S₁ ∧
      (∀ {h : ℝ}, h ∈ Set.Ioo 0 δ → ∀ {x : ℝ}, x ∈ diffusionExtLayer b σ h →
        b x ∈ Set.Icc b₁ b₂ ∧ σ x ∈ Set.Icc σ₁ σ₂ ∧ |b x| ≤ max |b₁| |b₂|) ∧
      (∀ {h : ℝ}, h ∈ Set.Ioo 0 δ → ∀ {x : ℝ}, x ∈ diffusionBoundaryLayer σ h →
        x ≤ σ₂ * Real.sqrt (3 * h) ∧ diffusionLambda b σ κ h x ∈ Set.Icc 0 1 ∧
        diffusionLambda b σ κ h x ≤ S₁ * (x / Real.sqrt h + Real.sqrt h) ∧
        |b x * h| < σ x * Real.sqrt (3 * h)) := by
  obtain ⟨δ₀, _, _, _, b₁, b₂, σ₁, σ₂, hσ₁, hσ₁₂, _, _, _, _, hExt, hBnd⟩ :=
    diffusionExtLayer_bounds hreg hlin
  obtain ⟨δ₁, _, hlam_unit⟩ := lemma_bound_on_lambda_diffusion hκ hreg hlin
  obtain ⟨S₁, hS₁, δ₂, _, hlam_ub⟩ := lemma_UB_lambda_diffusion hκ hreg hlin
  let B_M : ℝ := max |b₁| |b₂|
  refine ⟨min (min δ₀ δ₁) (min δ₂ (min 1 (σ₁ ^ 2 / (B_M ^ 2 + 1)))), by positivity, b₁, b₂,
    σ₁, σ₂, S₁, (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
    hσ₁, hσ₁₂, hS₁, fun {h} hh {x} hx ↦ ?_, fun {h} hh {x} hx ↦ ?_⟩
  · obtain ⟨_, hbx, hσx⟩ :=
      hExt ⟨hh.1, hh.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩ hx
    exact ⟨hbx, hσx, abs_le_max_of_mem_Icc hbx⟩
  · have hh_pos : 0 < h := hh.1
    have hh0 : h ∈ Set.Ioo 0 δ₀ :=
      ⟨hh_pos, hh.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩
    obtain ⟨_, hbx, hσx⟩ := hExt hh0 (Or.inl hx)
    have hr_pos : 0 < Real.sqrt (3 * h) := Real.sqrt_pos.mpr (by positivity)
    have hlt : (B_M ^ 2 + 1) * h < σ₁ ^ 2 :=
      (mul_lt_mul_of_pos_left (hh.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_right _ _)))) (by positivity)).trans_eq (by field_simp)
    have hsq : (B_M * h) ^ 2 < (σ₁ * Real.sqrt (3 * h)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      nlinarith only [hlt, sq_pos_of_pos hσ₁, hh_pos, sq_nonneg B_M, sq_nonneg h]
    have hbh_lt : |b x * h| < σ x * Real.sqrt (3 * h) := by
      rw [abs_mul, abs_of_pos hh_pos]
      exact ((mul_le_mul_of_nonneg_right (abs_le_max_of_mem_Icc hbx) hh_pos.le).trans_lt
        (lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq)).trans_le
        (mul_le_mul_of_nonneg_right hσx.1 hr_pos.le)
    exact ⟨hBnd hh0 hx,
      hlam_unit ⟨hh_pos, hh.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩ hx,
      (hlam_ub ⟨hh_pos, hh.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩ hx).2, hbh_lt⟩

private theorem nondegDenomSetup {b σ : ℝ → ℝ} {κ r₀ : ℝ} (hκ : 0 < κ) (hr₀ : 0 < r₀)
    (hreg : AssumpLocalCoeffReg b σ) (hbcd : ContDiffOn ℝ 2 b (Set.Icc 0 r₀))
    (hσcd : ContDiffOn ℝ 2 σ (Set.Icc 0 r₀)) (hnondeg : b 0 ≠ σ 0 ^ 2 / (2 * κ)) :
    ∃ r₁ > 0, r₁ ≤ r₀ ∧ ∃ c₀ > 0, ∃ r₂ > 0, r₂ ≤ r₁ ∧ ∃ m₀ > 0,
      (∀ y ∈ Set.Icc 0 r₁, c₀ ≤ |σ y ^ 2 - 2 * κ * b y|) ∧
      (∀ y ∈ Set.Icc 0 r₂, m₀ ≤ |diffusionM b σ κ y|) := by
  have hg0 : σ 0 ^ 2 - 2 * κ * b 0 ≠ 0 := fun h ↦ hnondeg (by field_simp [hκ.ne']; linarith)
  have hg_cont : ContinuousOn (fun y ↦ σ y ^ 2 - 2 * κ * b y) (Set.Icc 0 r₀) :=
    (hσcd.continuousOn.pow 2).sub (hbcd.continuousOn.const_mul (2 * κ))
  obtain ⟨r₁, hr₁, hr₁_le, c₀, hc₀, hc₀_ge⟩ := continuousWithinAt_nonzero_lower hr₀ hg_cont hg0
  have hM_cont : ContinuousOn (diffusionM b σ κ) (Set.Icc 0 r₁) := by
    rw [show diffusionM b σ κ = fun y ↦ κ * σ y ^ 2 / (σ y ^ 2 - 2 * κ * b y) from
      funext (diffusionM_def b σ κ)]
    exact ((hσcd.continuousOn.mono (Set.Icc_subset_Icc_right hr₁_le)).pow 2 |>.const_mul κ).div
      (hg_cont.mono (Set.Icc_subset_Icc_right hr₁_le)) fun y hy heq ↦ by
        have := hc₀_ge y hy; rw [heq, abs_zero] at this; linarith
  obtain ⟨_, _, _, _, hσ0, _⟩ := hreg
  have hM0 : diffusionM b σ κ 0 ≠ 0 := by
    rw [diffusionM_def]; exact div_ne_zero (mul_ne_zero hκ.ne' (pow_ne_zero 2 hσ0.ne')) hg0
  obtain ⟨r₂, hr₂, hr₂_le, m₀, hm₀, hm₀_ge⟩ := continuousWithinAt_nonzero_lower hr₁ hM_cont hM0
  exact ⟨r₁, hr₁, hr₁_le, c₀, hc₀, r₂, hr₂, hr₂_le, m₀, hm₀, hc₀_ge, hm₀_ge⟩

private theorem r_bnd_of_mem_Icc {bx h B_M σ₁ σx R : ℝ} (hσ₁ : 0 < σ₁) (hσx : σ₁ ≤ σx)
    (hbx : |bx| ≤ B_M) (hR : R ≤ 2 * (bx * h) ^ 2 / σx) : R ≤ 2 * B_M ^ 2 * h ^ 2 / σ₁ :=
  hR.trans (div_le_div₀ (by positivity) (by
    rw [mul_pow, ← sq_abs bx]
    nlinarith only [pow_le_pow_left₀ (abs_nonneg _) hbx 2, sq_nonneg h]) hσ₁ hσx)

private theorem integral_linear (c d a b : ℝ) :
    ∫ z in a..b, (c * z + d) = c * (b ^ 2 - a ^ 2) / 2 + d * (b - a) := by
  rw [intervalIntegral.integral_add ((by fun_prop : Continuous fun z : ℝ ↦ c * z).intervalIntegrable
      a b) (continuous_const.intervalIntegrable a b),
    intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const, smul_eq_mul]
  ring

private theorem integral_abs_abs_linear {x σ bh r : ℝ}
    (hx0 : 0 ≤ x) (hσ : 0 < σ) (hr : 0 < r) (hxr : x ≤ σ * r) (hbh : |bh| < σ * r) :
    ∃ R : ℝ, ∫ z in (-r)..r, |(|x + σ * z|) + bh| = x ^ 2 / σ + σ * r ^ 2 + 2 * bh * r + R ∧
      0 ≤ R ∧ R ≤ 2 * bh ^ 2 / σ := by
  let z₀ : ℝ := -x / σ
  have hz₀_ge : -r ≤ z₀ := by rw [le_div_iff₀ hσ]; linarith
  have hz₀_le : z₀ ≤ r := by linarith [div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx0) hσ.le]
  have hm1 : ∀ {a b : ℝ}, a ≤ b / σ → σ * a ≤ b := fun h ↦ by
    rw [mul_comm]; exact (le_div_iff₀ hσ).mp h
  have hm2 : ∀ {a b : ℝ}, b / σ ≤ a → b ≤ σ * a := fun h ↦ by
    rw [mul_comm]; exact (div_le_iff₀ hσ).mp h
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun z ↦ |(|x + σ * z|) + bh|) volume a b :=
    fun a b ↦ (by fun_prop : Continuous fun z ↦ |(|x + σ * z|) + bh|).intervalIntegrable a b
  have hlin : ∀ a b c d : ℝ, a ≤ b → (∀ z ∈ Set.Icc a b, |(|x + σ * z|) + bh| = c * z + d) →
      ∫ z in a..b, |(|x + σ * z|) + bh| = c * (b ^ 2 - a ^ 2) / 2 + d * (b - a) :=
    fun a b c d hab h ↦ (intervalIntegral.integral_congr fun z hz ↦
      h z (Set.uIcc_of_le hab ▸ hz)).trans (integral_linear c d a b)
  have hsp := (intervalIntegral.integral_add_adjacent_intervals (hint (-r) z₀) (hint z₀ r)).symm
  have hRp : 0 ≤ bh → ∫ z in z₀..r, |(|x + σ * z|) + bh| =
      x ^ 2 / (2 * σ) + x * r + σ * r ^ 2 / 2 + bh * r + bh * x / σ := fun hbp ↦ by
    rw [hlin z₀ r σ (x + bh) hz₀_le fun z hz ↦ by
      have hin : |x + σ * z| = x + σ * z := abs_of_nonneg (by linarith [hm2 hz.1])
      rw [hin, abs_of_nonneg (by linarith [hm2 hz.1, hbp])]; ring]
    dsimp only [z₀]; field_simp [hσ.ne']; ring
  have hRn : bh < 0 → ∫ z in z₀..r, |(|x + σ * z|) + bh| =
      x ^ 2 / (2 * σ) + x * r + σ * r ^ 2 / 2 + bh * r + bh * x / σ + bh ^ 2 / σ := fun _ ↦ by
    let z₁ : ℝ := -(x + bh) / σ
    have hz₁_ge : z₀ ≤ z₁ := by rw [div_le_div_iff_of_pos_right hσ]; linarith
    have hz₁_le : z₁ ≤ r := by rw [div_le_iff₀ hσ]; linarith [(abs_lt.mp hbh).1]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint z₀ z₁) (hint z₁ r),
      hlin z₀ z₁ (-σ) (-x - bh) hz₁_ge fun z hz ↦ by
        have hin : |x + σ * z| = x + σ * z := abs_of_nonneg (by linarith [hm2 hz.1])
        rw [hin, abs_of_nonpos (by linarith [hm1 hz.2])]; ring,
      hlin z₁ r σ (x + bh) hz₁_le fun z hz ↦ by
        have hin : |x + σ * z| = x + σ * z := abs_of_nonneg (by linarith [hm2 (hz₁_ge.trans hz.1)])
        rw [hin, abs_of_nonneg (by linarith [hm2 hz.1])]; ring]
    dsimp only [z₀, z₁]; field_simp [hσ.ne']; ring
  by_cases hbh_sign : 0 ≤ bh
  · refine ⟨0, ?_, le_rfl, by positivity⟩
    rw [hsp, hRp hbh_sign, hlin (-r) z₀ (-σ) (bh - x) hz₀_ge fun z hz ↦ by
      have hin : |x + σ * z| = -(x + σ * z) := abs_of_nonpos (by linarith [hm1 hz.2])
      rw [hin, abs_of_nonneg (by linarith [hm1 hz.2, hbh_sign])]; ring]
    dsimp only [z₀]; field_simp [hσ.ne']; ring
  · have hbh_neg : bh < 0 := lt_of_not_ge hbh_sign; let z₂ : ℝ := (bh - x) / σ
    have hz₂_le : z₂ ≤ z₀ := by rw [div_le_div_iff_of_pos_right hσ]; linarith
    by_cases hz₂_ge : -r ≤ z₂
    · refine ⟨2 * bh ^ 2 / σ, ?_, by positivity, le_rfl⟩
      rw [hsp, ← intervalIntegral.integral_add_adjacent_intervals (hint (-r) z₂) (hint z₂ z₀),
        hlin (-r) z₂ (-σ) (bh - x) hz₂_ge fun z hz ↦ by
          have hin : |x + σ * z| = -(x + σ * z) :=
            abs_of_nonpos (by linarith [hm1 (hz.2.trans hz₂_le)])
          rw [hin, abs_of_nonneg (by linarith [hm1 hz.2])]; ring,
        hlin z₂ z₀ σ (x - bh) hz₂_le fun z hz ↦ by
          have hin : |x + σ * z| = -(x + σ * z) := abs_of_nonpos (by linarith [hm1 hz.2])
          rw [hin, abs_of_nonpos (by linarith [hm2 hz.1])]; ring, hRn hbh_neg]
      dsimp only [z₀, z₂]; field_simp [hσ.ne']; ring
    · have hz₂_lt : z₂ < -r := lt_of_not_ge hz₂_ge; let diff : ℝ := x - σ * r - bh
      have hdiff_nn : 0 ≤ diff := by
        dsimp only [z₂, diff] at hz₂_lt ⊢; rw [div_lt_iff₀ hσ] at hz₂_lt; linarith
      have hdiff_sq : diff ^ 2 ≤ bh ^ 2 :=
        (pow_le_pow_left₀ hdiff_nn (by dsimp [diff]; linarith : diff ≤ -bh) 2).trans_eq (by ring)
      refine ⟨(2 * bh ^ 2 - diff ^ 2) / σ, ?_, div_nonneg (by nlinarith [sq_nonneg bh]) hσ.le,
        div_le_div_of_nonneg_right (by linarith [sq_nonneg diff]) hσ.le⟩
      rw [hsp, hlin (-r) z₀ σ (x - bh) hz₀_ge fun z hz ↦ by
        have hin : |x + σ * z| = -(x + σ * z) := abs_of_nonpos (by linarith [hm1 hz.2])
        rw [hin, abs_of_nonpos (by linarith [hm2 (hz₂_lt.le.trans hz.1)])]; ring, hRn hbh_neg]
      dsimp only [z₀, diff]; field_simp [hσ.ne']; ring

/-- Boundary-layer first-moment expansion for Algorithm 2 (`O(hx + h^2)` remainder). -/
theorem lemma_1st_mom_diffusion {b σ : ℝ → ℝ} {κ : ℝ} (hκ : 0 < κ)
    (hreg : AssumpLocalCoeffReg b σ) (hlin : AssumpLinearGrowth b σ)
    (hb : Measurable b) (hσ : Measurable σ) :
    ∃ δ > 0, ∃ C > 0, ∀ {h : ℝ}, h ∈ Set.Ioo 0 δ → ∀ {x : ℝ}, x ∈ diffusionBoundaryLayer σ h →
      |∫ y, (y - x) ∂diffusionKernel b σ κ h hb hσ x -
        (diffusionLambda b σ κ h x * x ^ 2 / (2 * Real.sqrt (3 * h) * σ x) +
          σ x * diffusionLambda b σ κ h x * Real.sqrt (3 * h) / 2 +
          diffusionLambda b σ κ h x * b x * h - x)| ≤ C * (h * x + h ^ 2) := by
  obtain ⟨δ, hδ, b₁, b₂, σ₁, _, S₁, _, hσ₁, _, hS₁, hExtM, hBndM⟩ := diffusionMomSetup hκ hreg hlin
  let B_M := max |b₁| |b₂|; let C := S₁ * B_M ^ 2 / (σ₁ * Real.sqrt 3) + 1
  refine ⟨δ, hδ, C, by positivity, fun {h} hh {x} hx ↦ ?_⟩
  have hh_pos : 0 < h := hh.1; obtain ⟨_, hσx, hbx_abs⟩ := hExtM hh (Or.inl hx)
  obtain ⟨_, hlam_unit, hlam_le, hbh_lt⟩ := hBndM hh hx
  have hσ_pos : 0 < σ x := hσ₁.trans_le hσx.1
  have hr_pos : 0 < Real.sqrt (3 * h) := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨R, hR_eq, hR0, hR_le⟩ := integral_abs_abs_linear hx.1 hσ_pos hr_pos hx.2 hbh_lt
  have hdiff_eq : ∫ y, (y - x) ∂diffusionKernel b σ κ h hb hσ x -
      (diffusionLambda b σ κ h x * x ^ 2 / (2 * Real.sqrt (3 * h) * σ x) +
        σ x * diffusionLambda b σ κ h x * Real.sqrt (3 * h) / 2 +
        diffusionLambda b σ κ h x * b x * h - x) =
      diffusionLambda b σ κ h x * R / (2 * Real.sqrt (3 * h)) := by
    have _ := isMarkovKernel_diffusionKernel (κ := κ) hb hσ hh_pos
    rw [integral_sub (integrable_diffusionKernel_of_continuousOn hb hσ hh_pos hx.1
        (by fun_prop : ContinuousOn (fun y : ℝ ↦ y) (Set.Ici 0))) (integrable_const x),
      integral_const, integral_diffusionKernel_of_inLayer hb hσ hh_pos hx hlam_unit
        (by fun_prop : ContinuousOn (fun y : ℝ ↦ y) (Set.Ici 0))]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_mul, smul_eq_mul, mul_zero,
      add_zero, hR_eq]
    have hsq : Real.sqrt (3 * h) ^ 2 = 3 * h := Real.sq_sqrt (by positivity)
    field_simp [hr_pos.ne', hσ_pos.ne']; ring
  rw [hdiff_eq, abs_of_nonneg (div_nonneg (mul_nonneg hlam_unit.1 hR0) (by positivity))]
  have hsqrt_h := Real.sqrt_pos.mpr hh_pos
  have hsqrt_3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  refine ((div_le_div_of_nonneg_right (mul_le_mul hlam_le
    (r_bnd_of_mem_Icc hσ₁ hσx.1 hbx_abs hR_le) hR0 (mul_nonneg hS₁.le (add_nonneg
      (div_nonneg hx.1 hsqrt_h.le) hsqrt_h.le))) (by positivity)).trans_eq (by
    rw [Real.sqrt_mul (by norm_num)]; field_simp [hσ₁.ne', hsqrt_h.ne', hsqrt_3.ne']
    rw [Real.sq_sqrt hh_pos.le]; ring)).trans (mul_le_mul_of_nonneg_right
      (by dsimp only [C]; linarith : S₁ * B_M ^ 2 / (σ₁ * Real.sqrt 3) ≤ C)
      (add_nonneg (mul_nonneg hh_pos.le hx.1) (sq_nonneg h)))

/-- Boundary-layer second-moment expansion for Algorithm 2 (`O(hx + h^2)` remainder). -/
theorem lemma_2nd_mom_order_negative_drifted_diffusion {b σ : ℝ → ℝ} {κ : ℝ} (hκ : 0 < κ)
    (hreg : AssumpLocalCoeffReg b σ) (hlin : AssumpLinearGrowth b σ)
    (hb : Measurable b) (hσ : Measurable σ) :
    ∃ δ > 0, ∃ C > 0, ∀ {h : ℝ}, h ∈ Set.Ioo 0 δ → ∀ {x : ℝ}, x ∈ diffusionBoundaryLayer σ h →
      |∫ y, (y - x) ^ 2 ∂diffusionKernel b σ κ h hb hσ x -
        (-(diffusionLambda b σ κ h x / (σ x * Real.sqrt (3 * h))) * x ^ 3 +
          (1 + diffusionLambda b σ κ h x) * x ^ 2 -
          diffusionLambda b σ κ h x * σ x * Real.sqrt (3 * h) * x +
          diffusionLambda b σ κ h x * σ x ^ 2 * h)| ≤ C * (h * x + h ^ 2) := by
  obtain ⟨δ, hδ, b₁, b₂, σ₁, σ₂, S₁, hδ1, hσ₁, hσ₁₂, _, hExtM, hBndM⟩ :=
    diffusionMomSetup hκ hreg hlin
  let B_M := max |b₁| |b₂|; have hσ₂ : 0 < σ₂ := hσ₁.trans_le hσ₁₂
  let C := 4 * B_M * σ₂ * S₁ * Real.sqrt 3 + B_M ^ 2 + 2 * B_M +
    2 * B_M ^ 2 / (σ₁ * Real.sqrt 3) + 1
  refine ⟨δ, hδ, C, by positivity, fun {h} hh {x} hx ↦ ?_⟩
  have hh_pos : 0 < h := hh.1; have hh_le1 : h ≤ 1 := hh.2.le.trans hδ1
  obtain ⟨_, hσx, hbx_abs⟩ := hExtM hh (Or.inl hx)
  obtain ⟨hx_le, hlam_unit, hlam_le, hbh_lt⟩ := hBndM hh hx
  have hσ_pos : 0 < σ x := hσ₁.trans_le hσx.1
  have hr_pos : 0 < Real.sqrt (3 * h) := Real.sqrt_pos.mpr (by positivity)
  have hsqrt_h := Real.sqrt_pos.mpr hh_pos
  have hsqrt_3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  obtain ⟨R, hR_eq, hR0, hR_le⟩ := integral_abs_abs_linear hx.1 hσ_pos hr_pos hx.2 hbh_lt
  let lam := diffusionLambda b σ κ h x; let r := Real.sqrt (3 * h)
  have hker := integral_diffusionKernel_of_inLayer hb hσ hh_pos hx hlam_unit
    (by fun_prop : ContinuousOn (fun y : ℝ ↦ (y - x) ^ 2) (Set.Ici 0))
  simp only [smul_eq_mul, zero_sub, neg_sq] at hker
  let I_tail := (2 * r)⁻¹ * ∫ z in (-r)..r, (2 * b x * h * |x + σ x * z| + (b x * h) ^ 2)
  have hr2 : r ^ 2 = 3 * h := Real.sq_sqrt (by positivity)
  have hr3 : r ^ 3 = 3 * h * r := by rw [show r ^ 3 = r ^ 2 * r by ring, hr2]
  have h_decomp : (2 * r)⁻¹ * ∫ z in (-r)..r, (|(|x + σ x * z|) + b x * h| - x) ^ 2 =
      (σ x ^ 2 * h + 2 * x ^ 2) - 2 * x * ((2 * r)⁻¹ *
        ∫ z in (-r)..r, |(|x + σ x * z|) + b x * h|) + I_tail := by
    have hI : ∀ g : ℝ → ℝ, Continuous g → IntervalIntegrable g volume (-r) r :=
      fun _ hg ↦ hg.intervalIntegrable _ _
    have h_quad : (2 * r)⁻¹ * ∫ z in (-r)..r, (σ x ^ 2 * z ^ 2 + 2 * x * σ x * z + 2 * x ^ 2) =
        σ x ^ 2 * h + 2 * x ^ 2 := by
      rw [intervalIntegral.integral_add ((hI _ (by fun_prop)).add (hI _ (by fun_prop)))
          (hI _ (by fun_prop)), intervalIntegral.integral_add (hI _ (by fun_prop))
          (hI _ (by fun_prop)), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, integral_pow, integral_id,
        intervalIntegral.integral_const, smul_eq_mul]
      dsimp only [r] at hr_pos hr3 ⊢
      field_simp [hr_pos.ne']
      rw [show ((-Real.sqrt (3 * h)) ^ 3 : ℝ) = -(Real.sqrt (3 * h) ^ 3) by ring, hr3]; ring
    rw [show (fun z ↦ (|(|x + σ x * z|) + b x * h| - x) ^ 2) = fun z ↦
        (σ x ^ 2 * z ^ 2 + 2 * x * σ x * z + 2 * x ^ 2) - 2 * x * |(|x + σ x * z|) + b x * h| +
          (2 * b x * h * |x + σ x * z| + (b x * h) ^ 2) from funext fun z ↦ by
        nlinarith only [sq_abs (|x + σ x * z| + b x * h), sq_abs (x + σ x * z)],
      intervalIntegral.integral_add ((hI _ (by fun_prop)).sub (hI _ (by fun_prop)))
        (hI _ (by fun_prop)), intervalIntegral.integral_sub (hI _ (by fun_prop))
        (hI _ (by fun_prop)), intervalIntegral.integral_const_mul, ← h_quad]
    dsimp only [I_tail]; ring
  have h_eq : ∫ y, (y - x) ^ 2 ∂diffusionKernel b σ κ h hb hσ x - (-(lam / (σ x * r)) * x ^ 3 +
      (1 + lam) * x ^ 2 - lam * σ x * r * x + lam * σ x ^ 2 * h) =
      lam * I_tail - 2 * lam * x * b x * h - lam * x * R / r := by
    dsimp only [lam, r] at hker h_decomp hR_eq hr2 ⊢
    rw [hker, h_decomp, hR_eq]
    field_simp [hr_pos.ne', hσ_pos.ne']
    simp only [show h * 3 = 3 * h from mul_comm h 3, Real.sq_sqrt (by positivity : 0 ≤ 3 * h)]
    ring
  have hItail_bnd : |I_tail| ≤ 4 * B_M * σ₂ * h * r + B_M ^ 2 * h ^ 2 := by
    dsimp only [I_tail]; rw [abs_mul, abs_of_pos (inv_pos.mpr (by positivity))]
    refine (mul_le_mul_of_nonneg_left (intervalIntegral.abs_integral_le_integral_abs
      (by linarith)) (by positivity)).trans (inv_two_sqrt_integral_le hh_pos (by fun_prop)
      fun z hz ↦ ?_)
    have h_xz : |x + σ x * z| ≤ 2 * σ₂ * r := ((abs_add_le _ _).trans_eq (by
      rw [abs_of_nonneg hx.1, abs_mul])).trans ((add_le_add hx_le (mul_le_mul
      (abs_of_nonneg hσ_pos.le |>.trans_le hσx.2) (abs_le.mpr hz) (abs_nonneg _) hσ₂.le)).trans_eq
      (by ring))
    have hb_sq : (b x * h) ^ 2 ≤ B_M ^ 2 * h ^ 2 := by
      rw [mul_pow, ← sq_abs (b x)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hbx_abs 2) (sq_nonneg h)
    have h_m := mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbx_abs
      zero_le_two) hh_pos.le) h_xz (abs_nonneg _) (by positivity)
    exact ((abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_mul, abs_of_pos
      (by norm_num : (0 : ℝ) < 2), abs_of_pos hh_pos, abs_abs, abs_sq])).trans
      (by linarith only [h_m, hb_sq])
  have hlam1 : lam ≤ 1 := hlam_unit.2
  have ht1 : |lam * I_tail| ≤ (4 * B_M * σ₂ * S₁ * Real.sqrt 3 + B_M ^ 2) * (h * x + h ^ 2) := by
    rw [abs_mul, abs_of_nonneg hlam_unit.1]
    have h1 : lam * (4 * B_M * σ₂ * h * r) ≤ 4 * B_M * σ₂ * S₁ * Real.sqrt 3 * (h * x + h ^ 2) :=
      calc lam * (4 * B_M * σ₂ * h * r)
          ≤ (S₁ * (x / Real.sqrt h + Real.sqrt h)) * (4 * B_M * σ₂ * h * r) :=
            mul_le_mul_of_nonneg_right hlam_le (by positivity)
        _ = 4 * B_M * σ₂ * S₁ * Real.sqrt 3 *
              ((x / Real.sqrt h + Real.sqrt h) * Real.sqrt h * h) := by
            dsimp only [r]; rw [Real.sqrt_mul (by norm_num)]; ring
        _ = 4 * B_M * σ₂ * S₁ * Real.sqrt 3 * (h * x + h ^ 2) := by
            field_simp [hsqrt_h.ne']; rw [Real.sq_sqrt hh_pos.le]
    have hm := mul_le_mul_of_nonneg_left hItail_bnd hlam_unit.1; rw [mul_add] at hm
    have hBh : lam * (B_M ^ 2 * h ^ 2) ≤ B_M ^ 2 * (h * x + h ^ 2) := by
      nlinarith only [hlam1, mul_nonneg (sq_nonneg B_M) (sq_nonneg h),
        mul_nonneg (sq_nonneg B_M) (mul_nonneg hh_pos.le hx.1)]
    nlinarith only [hm, h1, hBh]
  have hBM_nn : 0 ≤ B_M := (abs_nonneg b₁).trans (le_max_left _ _)
  have ht2 : |2 * lam * x * b x * h| ≤ 2 * B_M * (h * x + h ^ 2) := by
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_nonneg hlam_unit.1, abs_of_nonneg hx.1, abs_of_pos hh_pos]
    have hlb : diffusionLambda b σ κ h x * |b x| ≤ B_M :=
      (mul_le_mul_of_nonneg_left hbx_abs hlam_unit.1).trans
        (by nlinarith only [hlam_unit.2, hBM_nn] : diffusionLambda b σ κ h x * B_M ≤ B_M)
    calc 2 * diffusionLambda b σ κ h x * x * |b x| * h
        = 2 * (diffusionLambda b σ κ h x * |b x|) * (h * x) := by ring
      _ ≤ 2 * B_M * (h * x) := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hlb zero_le_two) (mul_nonneg hh_pos.le hx.1)
      _ ≤ 2 * B_M * (h * x + h ^ 2) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg h)) (by positivity)
  have ht3 : |lam * x * R / r| ≤ (2 * B_M ^ 2 / (σ₁ * Real.sqrt 3)) * (h * x + h ^ 2) := by
    rw [abs_of_nonneg (div_nonneg (mul_nonneg (mul_nonneg hlam_unit.1 hx.1) hR0) hr_pos.le)]
    have hsq_le1 : h / Real.sqrt h ≤ 1 := by
      rw [div_le_one hsqrt_h]
      calc h = Real.sqrt h * Real.sqrt h := (Real.mul_self_sqrt hh_pos.le).symm
        _ ≤ Real.sqrt h * 1 := mul_le_mul_of_nonneg_left (Real.sqrt_le_one.mpr hh_le1) hsqrt_h.le
        _ = Real.sqrt h := mul_one _
    have hhx_nn : 0 ≤ h * x := mul_nonneg hh_pos.le hx.1
    calc lam * x * R / r
        ≤ (1 * x) * (2 * B_M ^ 2 * h ^ 2 / σ₁) / r :=
          div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right hlam1 hx.1)
            (r_bnd_of_mem_Icc hσ₁ hσx.1 hbx_abs hR_le) hR0 (mul_nonneg zero_le_one hx.1))
            hr_pos.le
      _ = (2 * B_M ^ 2 / (σ₁ * Real.sqrt 3)) * ((h * x) * (h / Real.sqrt h)) := by
          dsimp only [r]; rw [Real.sqrt_mul (by norm_num)]
          field_simp [hσ₁.ne', hsqrt_h.ne', hsqrt_3.ne']
      _ ≤ (2 * B_M ^ 2 / (σ₁ * Real.sqrt 3)) * ((h * x) * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq_le1 hhx_nn) (by positivity)
      _ ≤ (2 * B_M ^ 2 / (σ₁ * Real.sqrt 3)) * (h * x + h ^ 2) :=
          mul_le_mul_of_nonneg_left (by rw [mul_one]; exact le_add_of_nonneg_right (sq_nonneg h))
            (by positivity)
  have htri : |lam * I_tail - 2 * lam * x * b x * h - lam * x * R / r| ≤
      |lam * I_tail| + |2 * lam * x * b x * h| + |lam * x * R / r| :=
    (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
  change |∫ y, (y - x) ^ 2 ∂diffusionKernel b σ κ h hb hσ x -
    (-(lam / (σ x * r)) * x ^ 3 + (1 + lam) * x ^ 2 -
      lam * σ x * r * x + lam * σ x ^ 2 * h)| ≤ _
  rw [h_eq]; exact htri.trans ((by linarith only [ht1, ht2, ht3] : _ ≤
    (4 * B_M * σ₂ * S₁ * Real.sqrt 3 + B_M ^ 2 + 2 * B_M + 2 * B_M ^ 2 / (σ₁ * Real.sqrt 3)) *
      (h * x + h ^ 2)).trans (mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith only [])
        (add_nonneg (mul_nonneg hh_pos.le hx.1) (sq_nonneg h))))

/-- Boundary-layer generator cancellation identity for `b 0 ≠ σ 0 ^ 2 / (2 * κ)`. -/
theorem lemma_1st_2nd_mom_combination_generator_diffusion {b σ : ℝ → ℝ} {κ : ℝ} (hκ : 0 < κ)
    (hreg : AssumpLocalCoeffReg b σ) (hlin : AssumpLinearGrowth b σ)
    (hb : Measurable b) (hσ : Measurable σ) (hnondeg : b 0 ≠ σ 0 ^ 2 / (2 * κ)) :
    ∃ δ > 0, ∃ K₃ > 0, ∀ {h : ℝ}, h ∈ Set.Ioo 0 δ → ∀ {x : ℝ}, x ∈ diffusionBoundaryLayer σ h →
      σ x ^ 2 - 2 * κ * b x ≠ 0 ∧
      |2 * ((∫ y, (y - x) ∂diffusionKernel b σ κ h hb hσ x) - h * b x) *
          (x + diffusionM b σ κ x) +
        ∫ y, (y - x) ^ 2 ∂diffusionKernel b σ κ h hb hσ x - σ x ^ 2 * h| ≤
        K₃ * (h * x + h ^ 2) := by
  obtain ⟨δ₀, _, r₀, hr₀, b₁, b₂, σ₁, σ₂, hσ₁, hσ₁₂, _, hbcd, hσcd, _, hExt, hBnd⟩ :=
    diffusionExtLayer_bounds hreg hlin
  have hσ₂ : 0 < σ₂ := hσ₁.trans_le hσ₁₂
  obtain ⟨δ₁, _, hlam_unit⟩ := lemma_bound_on_lambda_diffusion hκ hreg hlin
  obtain ⟨δ₂, _, C₁, hC₁, hE1⟩ := lemma_1st_mom_diffusion hκ hreg hlin hb hσ
  obtain ⟨δ₃, _, C₂, _, hE2⟩ := lemma_2nd_mom_order_negative_drifted_diffusion hκ hreg hlin hb hσ
  obtain ⟨r₁, hr₁, _, c₀, hc₀, _, _, _, _, _, hc₀_ge, _⟩ :=
    nondegDenomSetup hκ hr₀ hreg hbcd hσcd hnondeg
  let B_M := max |b₁| |b₂|; have hB_M_nn : 0 ≤ B_M := le_max_iff.mpr (Or.inl (abs_nonneg _))
  let M_ub := κ * σ₂ ^ 2 / c₀; let K₃ := 2 * B_M + 2 * (r₁ + M_ub) * C₁ + C₂ + 1
  refine ⟨min (min δ₀ δ₁) (min δ₂ (min δ₃ (min (r₁ ^ 2 / (3 * σ₂ ^ 2 + 1))
    (σ₁ ^ 2 / (12 * B_M ^ 2 + 1))))), by positivity, K₃, by positivity, fun {h} hh {x} hx ↦ ?_⟩
  have hh_pos : 0 < h := hh.1
  have hh0 : h ∈ Set.Ioo 0 δ₀ := ⟨hh_pos, hh.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩
  obtain ⟨_, hbx, hσx⟩ := hExt hh0 (Or.inl hx); have hbx_abs := abs_le_max_of_mem_Icc hbx
  have hx_r₁ : x ∈ Set.Icc 0 r₁ := boundaryLayer_mem_Icc hx.1 (hBnd hh0 hx) hσ₂ hr₁ hh_pos
    (hh.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))))
  have hd_ne : σ x ^ 2 - 2 * κ * b x ≠ 0 := fun heq ↦ by
    have := hc₀_ge x hx_r₁; rw [heq, abs_zero] at this; linarith
  refine ⟨hd_ne, ?_⟩
  have hσ_pos : 0 < σ x := hσ₁.trans_le hσx.1
  have hr_pos : 0 < Real.sqrt (3 * h) := Real.sqrt_pos.mpr (by positivity)
  have hden_pos : 0 < ((κ * σ x) / Real.sqrt (3 * h) + (σ x) ^ 2 - 2 * κ * b x) * x ^ 2 +
      (σ x) ^ 3 * κ * Real.sqrt (3 * h) + (σ x) ^ 4 * h :=
    lt_of_lt_of_le (by positivity) (diffusionLambda_den_ge hκ hσ₁ hh_pos hbx_abs hσx
      (two_bm_sqrt_le hB_M_nn hσ₁ hh_pos (hh.2.trans_le ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))))
  let lam := diffusionLambda b σ κ h x; let r := Real.sqrt (3 * h)
  let A_h := lam * x ^ 2 / (2 * r * σ x) + σ x * lam * r / 2 + lam * b x * h - x
  let B_h := -(lam / (σ x * r)) * x ^ 3 + (1 + lam) * x ^ 2 - lam * σ x * r * x + lam * σ x ^ 2 * h
  let E₁ := ∫ y, (y - x) ∂diffusionKernel b σ κ h hb hσ x
  let E₂ := ∫ y, (y - x) ^ 2 ∂diffusionKernel b σ κ h hb hσ x
  have hlam_mul : lam * (((κ * σ x) / r + (σ x) ^ 2 - 2 * κ * b x) * x ^ 2 +
      (σ x) ^ 3 * κ * r + (σ x) ^ 4 * h) =
      ((σ x) ^ 2 - 2 * κ * b x) * x ^ 2 + 2 * κ * (σ x) ^ 2 * x + (σ x) ^ 4 * h := by
    dsimp only [lam, r]; rw [diffusionLambda_def]; exact div_mul_cancel₀ _ hden_pos.ne'
  have h_alg : 2 * (A_h - h * b x) * (x + diffusionM b σ κ x) + B_h - σ x ^ 2 * h =
      2 * x * (lam - 1) * b x * h := by
    have key : (σ x ^ 2 - 2 * κ * b x) *
        (2 * (A_h - h * b x) * (x + diffusionM b σ κ x) + B_h - σ x ^ 2 * h -
          2 * x * (lam - 1) * b x * h) =
        lam * (((κ * σ x) / r + (σ x) ^ 2 - 2 * κ * b x) * x ^ 2 +
          (σ x) ^ 3 * κ * r + (σ x) ^ 4 * h) -
        (((σ x) ^ 2 - 2 * κ * b x) * x ^ 2 + 2 * κ * (σ x) ^ 2 * x + (σ x) ^ 4 * h) := by
      have hr_ne : r ≠ 0 := hr_pos.ne'
      dsimp only [A_h, B_h]; rw [diffusionM_def]
      field_simp [hd_ne, hσ_pos.ne', hr_ne]; ring
    rw [hlam_mul, sub_self] at key
    linarith [(mul_eq_zero.mp key).resolve_left hd_ne]
  have hM_abs : |x + diffusionM b σ κ x| ≤ r₁ + M_ub := (abs_add_le _ _).trans (add_le_add
    ((abs_of_nonneg hx.1).symm ▸ hx_r₁.2) (by
      rw [diffusionM_def, abs_div, abs_mul, abs_of_pos hκ, abs_of_nonneg (sq_nonneg (σ x))]
      exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hσ_pos.le hσx.2 2) hκ.le) hc₀ (hc₀_ge x hx_r₁)))
  have hlu := hlam_unit ⟨hh_pos, hh.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩ hx
  have hlam_sub : |lam - 1| ≤ 1 := abs_le.mpr ⟨by linarith only [hlu.1], by linarith only [hlu.2]⟩
  have hnn : 0 ≤ h * x + h ^ 2 := add_nonneg (mul_nonneg hh_pos.le hx.1) (sq_nonneg h)
  have ht1 : |2 * (E₁ - A_h) * (x + diffusionM b σ κ x)| ≤
      2 * (r₁ + M_ub) * C₁ * (h * x + h ^ 2) := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (hE1 ⟨hh_pos, hh.2.trans_le
      ((min_le_right _ _).trans (min_le_left _ _))⟩ hx) zero_le_two) hM_abs (abs_nonneg _)
      (mul_nonneg zero_le_two (mul_nonneg hC₁.le hnn))).trans_eq (by ring)
  have ht3 : |2 * x * (lam - 1) * b x * h| ≤ 2 * B_M * (h * x + h ^ 2) := by
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_nonneg hx.1, abs_of_pos hh_pos]
    have hlb : |lam - 1| * |b x| ≤ B_M :=
      (mul_le_mul hlam_sub hbx_abs (abs_nonneg _) zero_le_one).trans_eq (one_mul B_M)
    calc 2 * x * |lam - 1| * |b x| * h = 2 * (|lam - 1| * |b x|) * (h * x) := by ring
      _ ≤ 2 * B_M * (h * x) := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hlb zero_le_two) (mul_nonneg hh_pos.le hx.1)
      _ ≤ 2 * B_M * (h * x + h ^ 2) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg h)) (by positivity)
  have hh3 : h ∈ Set.Ioo 0 δ₃ :=
    ⟨hh_pos, hh.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))⟩
  have ht2 : |E₂ - B_h| ≤ C₂ * (h * x + h ^ 2) := hE2 hh3 hx
  have htri : |2 * (E₁ - A_h) * (x + diffusionM b σ κ x) + (E₂ - B_h) +
      2 * x * (lam - 1) * b x * h| ≤
      |2 * (E₁ - A_h) * (x + diffusionM b σ κ x)| + |E₂ - B_h| +
        |2 * x * (lam - 1) * b x * h| :=
    (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  change |2 * (E₁ - h * b x) * (x + diffusionM b σ κ x) + E₂ - σ x ^ 2 * h| ≤ _
  rw [show 2 * (E₁ - h * b x) * (x + diffusionM b σ κ x) + E₂ - σ x ^ 2 * h =
    2 * (E₁ - A_h) * (x + diffusionM b σ κ x) + (E₂ - B_h) + 2 * x * (lam - 1) * b x * h by
    linarith only [h_alg]]
  exact htri.trans ((by linarith only [ht1, ht2, ht3] : _ ≤
    (2 * (r₁ + M_ub) * C₁ + C₂ + 2 * B_M) * (h * x + h ^ 2)).trans
    (mul_le_mul_of_nonneg_right (by dsimp only [K₃]; linarith only []) hnn))

/-- Boundary-layer `O(h + h x + h^2)` bound on `𝔼_x[ΔX_k]` when `b 0 ≠ σ 0 ^ 2 / (2 * κ)`. -/
theorem lemma_1st_mom_order_negative_drifted_diffusion {b σ : ℝ → ℝ} {κ : ℝ} (hκ : 0 < κ)
    (hreg : AssumpLocalCoeffReg b σ) (hlin : AssumpLinearGrowth b σ)
    (hb : Measurable b) (hσ : Measurable σ) (hnondeg : b 0 ≠ σ 0 ^ 2 / (2 * κ)) :
    ∃ δ > 0, ∃ C > 0, ∀ {h : ℝ}, h ∈ Set.Ioo 0 δ → ∀ {x : ℝ}, x ∈ diffusionBoundaryLayer σ h →
      |∫ y, (y - x) ∂diffusionKernel b σ κ h hb hσ x| ≤ C * (h + h * x + h ^ 2) := by
  obtain ⟨δ₀, _, r₀, hr₀, b₁, b₂, σ₁, σ₂, hσ₁, hσ₁₂, _, hbcd, hσcd, _, hExt, hBnd⟩ :=
    diffusionExtLayer_bounds hreg hlin
  have hσ₂ : 0 < σ₂ := hσ₁.trans_le hσ₁₂
  obtain ⟨δ₁, _, K₃, hK₃, hComb⟩ :=
    lemma_1st_2nd_mom_combination_generator_diffusion hκ hreg hlin hb hσ hnondeg
  obtain ⟨_, _, _, _, _, r₂, hr₂, _, m₀, hm₀, _, hm₀_ge⟩ :=
    nondegDenomSetup hκ hr₀ hreg hbcd hσcd hnondeg
  let B_M := max |b₁| |b₂|; have hB_M_nn : 0 ≤ B_M := le_max_iff.mpr (Or.inl (abs_nonneg _))
  let r_lim := min r₂ (m₀ / 2); have hr_lim : 0 < r_lim := lt_min hr₂ (by positivity)
  let C := B_M + (K₃ + 7 * σ₂ ^ 2 + 2 * B_M ^ 2) / m₀ + 1
  refine ⟨min (min δ₀ δ₁) (r_lim ^ 2 / (3 * σ₂ ^ 2 + 1)), by positivity, C, by positivity,
    fun {h} hh {x} hx ↦ ?_⟩
  have hh_pos : 0 < h := hh.1
  have hh0 : h ∈ Set.Ioo 0 δ₀ := ⟨hh_pos, hh.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩
  obtain ⟨_, hbx, hσx⟩ := hExt hh0 (Or.inl hx); have hbx_abs := abs_le_max_of_mem_Icc hbx
  have hσ_abs : |σ x| ≤ σ₂ := abs_of_nonneg (hσ₁.le.trans hσx.1) |>.trans_le hσx.2
  have hx_lim : x ≤ r_lim := (boundaryLayer_mem_Icc hx.1 (hBnd hh0 hx) hσ₂ hr_lim hh_pos
    (hh.2.trans_le (min_le_right _ _))).2
  have hMx_ge : m₀ / 2 ≤ |x + diffusionM b σ κ x| := by
    have htri := abs_add_le (x + diffusionM b σ κ x) (-x)
    rw [show x + diffusionM b σ κ x + -x = diffusionM b σ κ x by ring, abs_neg,
      abs_of_nonneg hx.1] at htri
    linarith only [hm₀_ge x ⟨hx.1, hx_lim.trans (min_le_left _ _)⟩, hx_lim.trans (min_le_right _ _),
      htri]
  have hE₂_bnd : ∫ y, (y - x) ^ 2 ∂diffusionKernel b σ κ h hb hσ x ≤
      6 * σ₂ ^ 2 * h + 2 * B_M ^ 2 * h ^ 2 := by
    have _ := isMarkovKernel_diffusionKernel (κ := κ) hb hσ hh_pos
    have h_abs : ∀ y ∈ Set.Icc 0 (x + |σ x| * Real.sqrt (3 * h) + |b x| * h),
        (y - x) ^ 2 ≤ (σ₂ * Real.sqrt (3 * h) + B_M * h) ^ 2 := fun y hy ↦
      (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr
        ⟨by linarith only [hy.1, hBnd hh0 hx, mul_nonneg hB_M_nn hh_pos.le,
            mul_nonneg hσ₂.le (Real.sqrt_nonneg (3 * h))],
          (by linarith only [hy.2] : y - x ≤ |σ x| * Real.sqrt (3 * h) + |b x| * h).trans
            (add_le_add (mul_le_mul_of_nonneg_right hσ_abs (Real.sqrt_nonneg _))
              (mul_le_mul_of_nonneg_right hbx_abs hh_pos.le))⟩) 2)
    have h_int := integral_mono_ae (integrable_diffusionKernel_of_continuousOn hb hσ hh_pos hx.1
      (by fun_prop : ContinuousOn (fun y : ℝ ↦ (y - x) ^ 2) (Set.Ici 0)))
      (integrable_const (μ := diffusionKernel b σ κ h hb hσ x) _)
      ((diffusionKernel_ae_mem_Icc hb hσ hh_pos hx.1).mono h_abs)
    rw [integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul]
      at h_int
    nlinarith only [h_int, sq_nonneg (σ₂ * Real.sqrt (3 * h) - B_M * h),
      Real.sq_sqrt (by positivity : 0 ≤ 3 * h)]
  let E₁ := ∫ y, (y - x) ∂diffusionKernel b σ κ h hb hσ x
  let E₂ := ∫ y, (y - x) ^ 2 ∂diffusionKernel b σ κ h hb hσ x
  have h_prod : m₀ * |E₁ - h * b x| ≤
      K₃ * (h * x + h ^ 2) + 7 * σ₂ ^ 2 * h + 2 * B_M ^ 2 * h ^ 2 := by
    have h2m : m₀ * |E₁ - h * b x| ≤ |2 * (E₁ - h * b x) * (x + diffusionM b σ κ x)| := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      nlinarith only [hMx_ge, abs_nonneg (E₁ - h * b x)]
    have hσ2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hσ₁.le.trans hσx.1) hσx.2 2) hh_pos.le
    have hsub := abs_sub (2 * (E₁ - h * b x) * (x + diffusionM b σ κ x) + E₂ - σ x ^ 2 * h)
      (E₂ - σ x ^ 2 * h)
    rw [show (2 * (E₁ - h * b x) * (x + diffusionM b σ κ x) + E₂ - σ x ^ 2 * h) -
      (E₂ - σ x ^ 2 * h) = 2 * (E₁ - h * b x) * (x + diffusionM b σ κ x) by ring] at hsub
    have hE2_s : |E₂ - σ x ^ 2 * h| ≤ E₂ + σ x ^ 2 * h := (abs_sub _ _).trans_eq (by
      rw [abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _),
        abs_of_nonneg (mul_nonneg (sq_nonneg _) hh_pos.le)])
    have hh1 : h ∈ Set.Ioo 0 δ₁ :=
      ⟨hh_pos, hh.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩
    linarith only [h2m, (hComb hh1 hx).2, hsub, hE2_s, hE₂_bnd, hσ2]
  have hS : h * x + h ^ 2 ≤ h + h * x + h ^ 2 := by linarith [hh_pos]
  have hS1 : h ≤ h + h * x + h ^ 2 := by nlinarith [hh_pos, hx.1]
  have hS2 : h ^ 2 ≤ h + h * x + h ^ 2 := by nlinarith [hh_pos, hx.1]
  have hE1_sub : |E₁ - h * b x| ≤ ((K₃ + 7 * σ₂ ^ 2 + 2 * B_M ^ 2) / m₀) * (h + h * x + h ^ 2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hm₀]
    calc |E₁ - h * b x| * m₀ = m₀ * |E₁ - h * b x| := mul_comm _ _
      _ ≤ K₃ * (h * x + h ^ 2) + 7 * σ₂ ^ 2 * h + 2 * B_M ^ 2 * h ^ 2 := h_prod
      _ ≤ K₃ * (h + h * x + h ^ 2) + 7 * σ₂ ^ 2 * (h + h * x + h ^ 2) +
            2 * B_M ^ 2 * (h + h * x + h ^ 2) := by gcongr
      _ = (K₃ + 7 * σ₂ ^ 2 + 2 * B_M ^ 2) * (h + h * x + h ^ 2) := by ring
  have hbh_bnd : |h * b x| ≤ B_M * (h + h * x + h ^ 2) := by
    rw [abs_mul, abs_of_pos hh_pos]
    calc h * |b x| = |b x| * h := mul_comm _ _
      _ ≤ B_M * h := mul_le_mul_of_nonneg_right hbx_abs hh_pos.le
      _ ≤ B_M * (h + h * x + h ^ 2) := mul_le_mul_of_nonneg_left hS1 hB_M_nn
  have htri : |E₁| ≤ |E₁ - h * b x| + |h * b x| := by
    simpa [sub_add_cancel] using abs_add_le (E₁ - h * b x) (h * b x)
  have hnn : 0 ≤ h + h * x + h ^ 2 :=
    add_nonneg (add_nonneg hh_pos.le (mul_nonneg hh_pos.le hx.1)) (sq_nonneg h)
  calc |E₁| ≤ |E₁ - h * b x| + |h * b x| := htri
    _ ≤ (B_M + (K₃ + 7 * σ₂ ^ 2 + 2 * B_M ^ 2) / m₀) * (h + h * x + h ^ 2) := by
        linarith only [hE1_sub, hbh_bnd]
    _ ≤ C * (h + h * x + h ^ 2) :=
        mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith only []) hnn

/-- Absolute third-moment bound `𝔼_x[|ΔX_k|^3] ≤ K₄ (h x + h^2)` on `diffusionExtLayer b σ h`. -/
theorem lemma_3rd_abs_mom_order_negative_drifted_diffusion {b σ : ℝ → ℝ} {κ : ℝ} (hκ : 0 < κ)
    (hreg : AssumpLocalCoeffReg b σ) (hlin : AssumpLinearGrowth b σ)
    (hb : Measurable b) (hσ : Measurable σ) :
    ∃ δ > 0, ∃ K₄ > 0, ∀ {h : ℝ}, h ∈ Set.Ioo 0 δ → ∀ {x : ℝ}, x ∈ diffusionExtLayer b σ h →
      ∫ y, |y - x| ^ 3 ∂diffusionKernel b σ κ h hb hσ x ≤ K₄ * (h * x + h ^ 2) := by
  obtain ⟨δ, hδ, b₁, b₂, σ₁, σ₂, S₁, hδ1, hσ₁, hσ₁₂, hS₁, hExtM, hBndM⟩ :=
    diffusionMomSetup hκ hreg hlin
  let B_M := max |b₁| |b₂|; have hB_M_nn : 0 ≤ B_M := le_max_iff.mpr (Or.inl (abs_nonneg _))
  have hσ₂_pos : 0 < σ₂ := hσ₁.trans_le hσ₁₂
  let K₄ := max (S₁ * (σ₂ * Real.sqrt 3 + B_M) ^ 3 + 3 * σ₂ ^ 2) (3 * (σ₂ + B_M) ^ 3 / σ₁) + 1
  refine ⟨δ, hδ, K₄, by positivity, fun {h} hh {x} hx ↦ ?_⟩
  have hh_pos : 0 < h := hh.1; have hh_le1 : h ≤ 1 := hh.2.le.trans hδ1
  obtain ⟨_, hσx, hbx_abs⟩ := hExtM hh hx; have hσ_pos : 0 < σ x := hσ₁.trans_le hσx.1
  have hr_pos : 0 < Real.sqrt (3 * h) := Real.sqrt_pos.mpr (by positivity)
  have hsqrt_h : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh_pos
  have h_le_r : h ≤ Real.sqrt (3 * h) :=
    Real.le_sqrt_of_sq_le (by nlinarith only [hh_pos.le, hh_le1])
  rcases hx with hx_b | hx_r
  · obtain ⟨hx_le, hlam_unit, hlam_le, _⟩ := hBndM hh hx_b
    have hc_pos : ContinuousOn (fun y : ℝ ↦ (max (y - x) 0) ^ 3) (Set.Ici 0) := by fun_prop
    have hc_neg : ContinuousOn (fun y : ℝ ↦ (max (x - y) 0) ^ 3) (Set.Ici 0) := by fun_prop
    rw [show (fun y : ℝ ↦ |y - x| ^ 3) = fun y ↦ (max (y - x) 0) ^ 3 + (max (x - y) 0) ^ 3 from
      funext fun y ↦ by
        rcases le_total x y with h | h <;> simp [abs_of_nonneg, abs_of_nonpos, sub_nonneg, *],
      integral_add (integrable_diffusionKernel_of_continuousOn hb hσ hh_pos hx_b.1 hc_pos)
        (integrable_diffusionKernel_of_continuousOn hb hσ hh_pos hx_b.1 hc_neg)]
    have hint_bnd : (2 * Real.sqrt (3 * h))⁻¹ * ∫ z in (-Real.sqrt (3 * h))..Real.sqrt (3 * h),
          (max (|(|x + σ x * z|) + b x * h| - x) 0) ^ 3 ≤
        (σ₂ * Real.sqrt 3 + B_M) ^ 3 * (h * Real.sqrt h) :=
      inv_two_sqrt_integral_le hh_pos (by fun_prop) fun z hz ↦ by
        have h0 : |(|x + σ x * z|) + b x * h| ≤ |x + σ x * z| + |b x * h| := by
          simpa only [abs_abs] using abs_add_le |x + σ x * z| (b x * h)
        have h1 := (abs_add_le x (σ x * z)).trans_eq (by rw [abs_mul, abs_of_nonneg hx_b.1])
        have h3 := mul_le_mul (abs_of_nonneg hσ_pos.le |>.trans_le hσx.2) (abs_le.mpr hz)
          (abs_nonneg _) hσ₂_pos.le
        have h4 : |b x * h| ≤ B_M * h := by
          rw [abs_mul, abs_of_pos hh_pos]; exact mul_le_mul_of_nonneg_right hbx_abs hh_pos.le
        have h_xz : |(|x + σ x * z|) + b x * h| ≤ x + σ₂ * Real.sqrt (3 * h) + B_M * h := by
          linarith only [h0, h1, h3, h4]
        have hh_rt := Real.le_sqrt_of_sq_le (by nlinarith only [hh_pos.le, hh_le1] : h ^ 2 ≤ h)
        rw [Real.sqrt_mul (by norm_num)] at h_xz
        have h_m := max_le (by nlinarith only [h_xz, hh_rt, hσ₂_pos, hB_M_nn] :
          |(|x + σ x * z|) + b x * h| - x ≤ (σ₂ * Real.sqrt 3 + B_M) * Real.sqrt h) (by positivity)
        calc (max (|(|x + σ x * z|) + b x * h| - x) 0) ^ 3
            ≤ ((σ₂ * Real.sqrt 3 + B_M) * Real.sqrt h) ^ 3 :=
              pow_le_pow_left₀ (le_max_right _ _) h_m 3
          _ = (σ₂ * Real.sqrt 3 + B_M) ^ 3 * (Real.sqrt h ^ 2 * Real.sqrt h) := by ring
          _ = (σ₂ * Real.sqrt 3 + B_M) ^ 3 * (h * Real.sqrt h) := by rw [Real.sq_sqrt hh_pos.le]
    have hint_nn : 0 ≤ (2 * Real.sqrt (3 * h))⁻¹ * ∫ z in (-Real.sqrt (3 * h))..Real.sqrt (3 * h),
        (max (|(|x + σ x * z|) + b x * h| - x) 0) ^ 3 := mul_nonneg (by positivity)
      (intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ by positivity)
    have hpos_part : ∫ y, (max (y - x) 0) ^ 3 ∂diffusionKernel b σ κ h hb hσ x ≤
        S₁ * (σ₂ * Real.sqrt 3 + B_M) ^ 3 * (h * x + h ^ 2) := by
      rw [integral_diffusionKernel_of_inLayer hb hσ hh_pos hx_b hlam_unit hc_pos, smul_eq_mul,
        smul_eq_mul, smul_eq_mul, max_eq_right (sub_nonpos.mpr hx_b.1), zero_pow (by norm_num),
        mul_zero, add_zero]
      calc diffusionLambda b σ κ h x *
              ((2 * Real.sqrt (3 * h))⁻¹ * ∫ z in (-Real.sqrt (3 * h))..Real.sqrt (3 * h),
                (max (|(|x + σ x * z|) + b x * h| - x) 0) ^ 3)
          ≤ (S₁ * (x / Real.sqrt h + Real.sqrt h)) *
              ((σ₂ * Real.sqrt 3 + B_M) ^ 3 * (h * Real.sqrt h)) :=
            mul_le_mul hlam_le hint_bnd hint_nn
              (mul_nonneg hS₁.le (add_nonneg (div_nonneg hx_b.1 hsqrt_h.le) hsqrt_h.le))
        _ = S₁ * (σ₂ * Real.sqrt 3 + B_M) ^ 3 *
              ((x / Real.sqrt h + Real.sqrt h) * Real.sqrt h * h) := by ring
        _ = S₁ * (σ₂ * Real.sqrt 3 + B_M) ^ 3 * (h * x + h ^ 2) := by
            field_simp [hsqrt_h.ne']; rw [Real.sq_sqrt hh_pos.le]
    have hneg_part : ∫ y, (max (x - y) 0) ^ 3 ∂diffusionKernel b σ κ h hb hσ x ≤
        3 * σ₂ ^ 2 * (h * x + h ^ 2) := by
      have _ := isMarkovKernel_diffusionKernel (κ := κ) hb hσ hh_pos
      have hm := integral_mono_ae (integrable_diffusionKernel_of_continuousOn hb hσ hh_pos hx_b.1
        hc_neg) (integrable_const (μ := diffusionKernel b σ κ h hb hσ x) _)
        ((diffusionKernel_ae_nonneg hb hσ hh_pos x).mono fun y hy ↦
          pow_le_pow_left₀ (le_max_right _ _) (max_le (by linarith) hx_b.1) 3)
      rw [integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul]
        at hm
      have hx2 : x ^ 2 ≤ 3 * σ₂ ^ 2 * h := (pow_le_pow_left₀ hx_b.1 hx_le 2).trans_eq
        (by rw [mul_pow, Real.sq_sqrt (by positivity)]; ring)
      nlinarith only [hm, hx2, sq_nonneg h, hx_b.1]
    have hK : S₁ * (σ₂ * Real.sqrt 3 + B_M) ^ 3 + 3 * σ₂ ^ 2 ≤ K₄ := by
      dsimp only [K₄]; linarith [le_max_left (S₁ * (σ₂ * Real.sqrt 3 + B_M) ^ 3 + 3 * σ₂ ^ 2)
        (3 * (σ₂ + B_M) ^ 3 / σ₁)]
    nlinarith only [hpos_part, hneg_part, hK,
      add_nonneg (mul_nonneg hh_pos.le hx_b.1) (sq_nonneg h)]
  · have hgt : σ x * Real.sqrt (3 * h) < x := hx_r.2.1
    rw [integral_diffusionKernel_of_gt hb hσ hh_pos hgt
      (by fun_prop : ContinuousOn (fun y : ℝ ↦ |y - x| ^ 3) (Set.Ici 0)), smul_eq_mul]
    have hm : (2 * Real.sqrt (3 * h))⁻¹ * ∫ z in (-Real.sqrt (3 * h))..Real.sqrt (3 * h),
        |(|x + σ x * z + b x * h|) - x| ^ 3 ≤ (3 * (σ₂ + B_M) ^ 3 / σ₁) * (h * x) :=
      inv_two_sqrt_integral_le hh_pos (by fun_prop) fun z hz ↦ by
        have ha := abs_abs_sub_abs_le_abs_sub (x + σ x * z + b x * h) x
        rw [abs_of_nonneg hx_r.1, show x + σ x * z + b x * h - x = σ x * z + b x * h by ring] at ha
        have h1 := ha.trans ((abs_add_le _ _).trans_eq (by
          rw [abs_mul, abs_mul, abs_of_pos hh_pos]))
        have h2 := add_le_add (mul_le_mul (abs_of_nonneg hσ_pos.le |>.trans_le hσx.2)
          (abs_le.mpr hz) (abs_nonneg _) hσ₂_pos.le) (mul_le_mul hbx_abs h_le_r hh_pos.le hB_M_nn)
        have hr_x : Real.sqrt (3 * h) ≤ x / σ₁ := by
          rw [le_div_iff₀ hσ₁, mul_comm]
          exact (mul_le_mul_of_nonneg_right hσx.1 hr_pos.le).trans hgt.le
        calc |(|x + σ x * z + b x * h|) - x| ^ 3
            ≤ ((σ₂ + B_M) * Real.sqrt (3 * h)) ^ 3 :=
              pow_le_pow_left₀ (abs_nonneg _) (by linarith only [h1, h2]) 3
          _ = (σ₂ + B_M) ^ 3 * (Real.sqrt (3 * h) ^ 2 * Real.sqrt (3 * h)) := by ring
          _ = (σ₂ + B_M) ^ 3 * (3 * h * Real.sqrt (3 * h)) := by rw [Real.sq_sqrt (by positivity)]
          _ ≤ (σ₂ + B_M) ^ 3 * (3 * h * (x / σ₁)) := by gcongr
          _ = (3 * (σ₂ + B_M) ^ 3 / σ₁) * (h * x) := by ring
    have hK_ge : 3 * (σ₂ + B_M) ^ 3 / σ₁ ≤ K₄ := by
      dsimp only [K₄]; linarith [le_max_right (S₁ * (σ₂ * Real.sqrt 3 + B_M) ^ 3 + 3 * σ₂ ^ 2)
        (3 * (σ₂ + B_M) ^ 3 / σ₁)]
    nlinarith only [hm, hK_ge, add_nonneg (mul_nonneg hh_pos.le hx_r.1) (sq_nonneg h),
      sq_nonneg h, (by positivity : 0 ≤ 3 * (σ₂ + B_M) ^ 3 / σ₁)]

/-- Third-moment bound `|𝔼_x[(ΔX_k)^3]| ≤ K₄ (h x + h^2)` on `diffusionExtLayer b σ h`. -/
theorem lemma_3rd_mom_order_negative_drifted_diffusion {b σ : ℝ → ℝ} {κ : ℝ} (hκ : 0 < κ)
    (hreg : AssumpLocalCoeffReg b σ) (hlin : AssumpLinearGrowth b σ)
    (hb : Measurable b) (hσ : Measurable σ) :
    ∃ δ > 0, ∃ K₄ > 0, ∀ {h : ℝ}, h ∈ Set.Ioo 0 δ → ∀ {x : ℝ}, x ∈ diffusionExtLayer b σ h →
      |∫ y, (y - x) ^ 3 ∂diffusionKernel b σ κ h hb hσ x| ≤ K₄ * (h * x + h ^ 2) := by
  obtain ⟨δ, hδ, K₄, hK₄, h_abs⟩ :=
    lemma_3rd_abs_mom_order_negative_drifted_diffusion hκ hreg hlin hb hσ
  exact ⟨δ, hδ, K₄, hK₄, fun {h} hh {x} hx ↦
    (abs_integral_le_integral_abs).trans (by simpa only [abs_pow] using h_abs hh hx)⟩

end Papers.arxiv_2606_27259

end
