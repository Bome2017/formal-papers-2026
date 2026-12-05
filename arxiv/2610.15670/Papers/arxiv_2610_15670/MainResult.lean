module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacopo Borsotti, "The entry-exit function
   and nilpotent corrections in multidimensional slow-fast systems", arXiv:2610.15670,
   https://arxiv.org/abs/2610.15670. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Monotone.Defs
public import Mathlib.Topology.NhdsWithin
public import Papers.arxiv_2610_15670.Defs
public import Papers.arxiv_2610_15670.UniformC1
public import Papers.arxiv_2610_15670.Asymptotics

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Single-branch nilpotent entry-exit theorem and `ε |log ε|` asymptotic correction

Main entry-exit results for a single-branch multidimensional slow-fast system with a nilpotent
fast linearization, formalized under standard Lean axioms.

## Main declarations

* `SingleNilpotentSystem.exitPoint`: canonical unperturbed exit point `y_E ∈ (0, Y)` solving
  `Φ(y_E, 0; y₀) = 0`, with positivity and sign properties of `Φ(y, 0; y₀)` around `y_E`.
* `SingleNilpotentSystem.exists_strictMonoOn_logNormRatio`,
  `SingleNilpotentSystem.existsUnique_trueExitPoint_on_Icc`,
  `SingleNilpotentSystem.existsUnique_trueExitPoint_ode`,
  `SingleNilpotentSystem.trueExitPoint`,
  `SingleNilpotentSystem.existsUnique_trueExitPoint_nhd`:
  strict monotonicity of the log-norm ratio away from `y₀`, unique existence of the true exit
  point `y_E^ε` both on `[y₁, Y]` and in an `O(ε log (1 / ε))`-neighborhood of `y_E`, and exact
  connection to the slow-fast ODE solution `(x, y)` on `[0, T]`.
* `SingleNilpotentSystem.isBigO_trueExitPoint_sub_exitPoint`,
  `SingleNilpotentSystem.trueExitPoint_asymptotic`,
  `SingleNilpotentSystem.tendsto_trueExitPoint`,
  `SingleNilpotentSystem.isBigO_trueExitPoint_sub_exitPoint_of_nilpotentOrder_eq_zero`,
  `SingleNilpotentSystem.not_isBigO_trueExitPoint_sub_exitPoint_id_of_nilpotentOrder_pos`:
  the asymptotic expansion `y_E^ε = y_E - d (g(y_E, 0) / λ(y_E, 0)) ε log (1 / ε) + O(ε)` and
  the `O(ε)` vs. non-`O(ε)` error dichotomy according to `nilpotentOrder sys.N sys.x₀`.
* `remark_dim_one`, `remark_ne_zero_dichotomy`,
  `exists_multiple_transient_crossings_near_y₀`:
  reduction to the planar `O(ε)` case when `n = 1`, initial-condition dichotomy whenever
  `N ≠ 0`, and explicit demonstration of multiple transient norm crossings in an
  `O(ε)`-neighborhood of `y₀` for a concrete non-degenerate two-dimensional system.

## Source correspondence

Corresponds to Sections 1 and 2 of Jacopo Borsotti,
*The entry-exit function and nilpotent corrections in multidimensional slow-fast systems*,
`arXiv:2610.15670`:
* `SingleNilpotentSystem.exitPoint` corresponds to `\eqref{eq:exit-point}`.
* `SingleNilpotentSystem.exists_strictMonoOn_logNormRatio`,
  `SingleNilpotentSystem.existsUnique_trueExitPoint_on_Icc`, and
  `SingleNilpotentSystem.existsUnique_trueExitPoint_nhd` formalize the unique root of
  `\eqref{eq:equality}` and `\eqref{eq:F}`.
* `SingleNilpotentSystem.trueExitPoint_asymptotic` formalizes `\eqref{eq:real_exit}`.
* `remark_dim_one` and `remark_ne_zero_dichotomy` formalize the first remark of Section 2.
* `exists_multiple_transient_crossings_near_y₀` formalizes the final remark of Section 2 on
  multiple transient crossings `‖x(y)‖ = ‖x₀‖` near `y₀`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2610_15670

namespace SingleNilpotentSystem

/-! ## Canonical unperturbed exit point `y_E` -/

section ExitPoint

/-- The canonical unperturbed exit point `y_E ∈ (sys.y₀, sys.Y)` satisfying
`phiInt sys.lam sys.g sys.y₀ y_E 0 = 0`. -/
noncomputable def exitPoint {n : ℕ} (sys : SingleNilpotentSystem n) : ℝ :=
  Classical.choose sys.existsUnique_exitPoint

/-- The canonical unperturbed exit point lies in `(sys.y₀, sys.Y)`. -/
theorem exitPoint_mem_Ioo {n : ℕ} (sys : SingleNilpotentSystem n) :
    sys.exitPoint ∈ Ioo sys.y₀ sys.Y :=
  (Classical.choose_spec sys.existsUnique_exitPoint).1.1

/-- The spectral balance integral at `ε = 0` vanishes at `sys.exitPoint`. -/
theorem phiInt_exitPoint_eq_zero {n : ℕ} (sys : SingleNilpotentSystem n) :
    phiInt sys.lam sys.g sys.y₀ sys.exitPoint 0 = 0 :=
  (Classical.choose_spec sys.existsUnique_exitPoint).1.2

/-- The canonical unperturbed exit point lies in `(0, sys.Y)`. -/
theorem exitPoint_mem_zero_Ioo {n : ℕ} (sys : SingleNilpotentSystem n) :
    sys.exitPoint ∈ Ioo 0 sys.Y :=
  (sys.exitPoint_mem_Ioo_zero sys.exitPoint_mem_Ioo sys.phiInt_exitPoint_eq_zero).1

/-- Strict positivity `0 < sys.exitPoint`. -/
theorem zero_lt_exitPoint {n : ℕ} (sys : SingleNilpotentSystem n) : 0 < sys.exitPoint :=
  sys.exitPoint_mem_zero_Ioo.1

/-- Upper bound `sys.exitPoint < sys.Y`. -/
theorem exitPoint_lt_Y {n : ℕ} (sys : SingleNilpotentSystem n) : sys.exitPoint < sys.Y :=
  sys.exitPoint_mem_zero_Ioo.2

/-- Uniqueness characterization: any zero of `phiInt sys.lam sys.g sys.y₀ · 0` in
`(sys.y₀, sys.Y)` equals `sys.exitPoint`. -/
theorem exitPoint_eq {n : ℕ} (sys : SingleNilpotentSystem n) {y_E : ℝ}
    (hy_E : y_E ∈ Ioo sys.y₀ sys.Y) (hzero : phiInt sys.lam sys.g sys.y₀ y_E 0 = 0) :
    y_E = sys.exitPoint :=
  (Classical.choose_spec sys.existsUnique_exitPoint).2 y_E ⟨hy_E, hzero⟩

/-- Strict positivity of `sys.lam sys.exitPoint 0`. -/
theorem lam_exitPoint_pos {n : ℕ} (sys : SingleNilpotentSystem n) :
    0 < sys.lam sys.exitPoint 0 :=
  (sys.exitPoint_mem_Ioo_zero sys.exitPoint_mem_Ioo sys.phiInt_exitPoint_eq_zero).2

/-- Strict positivity of `sys.g sys.exitPoint 0`. -/
theorem g_exitPoint_pos {n : ℕ} (sys : SingleNilpotentSystem n) :
    0 < sys.g sys.exitPoint 0 :=
  sys.g_pos sys.exitPoint (Ioo_subset_Icc_self sys.exitPoint_mem_Ioo)

/-- On `(sys.y₀, sys.exitPoint)`, the unperturbed balance integral `phiInt` is strictly
negative. -/
theorem phiInt_neg_of_lt_exitPoint {n : ℕ} (sys : SingleNilpotentSystem n) {y : ℝ}
    (hy : y ∈ Ioo sys.y₀ sys.exitPoint) :
    phiInt sys.lam sys.g sys.y₀ y 0 < 0 := by
  have hsign : ∀ s ∈ Icc sys.y₀ sys.Y, Real.sign (sys.lam s 0) = Real.sign (s - 0) :=
    fun s hs ↦ by simpa only [sub_zero] using sys.sign_lam s hs
  rcases le_or_gt y 0 with hy0 | hy0
  · exact phiInt_neg_of_sign sys.continuousOn_lam_zero sys.continuousOn_g_zero sys.g_pos hsign
      ⟨hy.1, le_min hy0 (hy0.trans sys.zero_lt_Y.le)⟩
  · have hmono := phiInt_strictMonoOn_of_sign sys.y₀_lt_zero sys.continuousOn_lam_zero
      sys.continuousOn_g_zero sys.g_pos hsign
    have hy_mem : y ∈ Icc 0 sys.Y := ⟨hy0.le, hy.2.le.trans sys.exitPoint_lt_Y.le⟩
    have hE_mem : sys.exitPoint ∈ Icc 0 sys.Y := ⟨sys.zero_lt_exitPoint.le, sys.exitPoint_lt_Y.le⟩
    simpa only [sys.phiInt_exitPoint_eq_zero] using hmono hy_mem hE_mem hy.2

/-- On `(sys.exitPoint, sys.Y]`, the unperturbed balance integral `phiInt` is strictly
positive. -/
theorem phiInt_pos_of_exitPoint_lt {n : ℕ} (sys : SingleNilpotentSystem n) {y : ℝ}
    (hy : y ∈ Ioc sys.exitPoint sys.Y) :
    0 < phiInt sys.lam sys.g sys.y₀ y 0 := by
  have hsign : ∀ s ∈ Icc sys.y₀ sys.Y, Real.sign (sys.lam s 0) = Real.sign (s - 0) :=
    fun s hs ↦ by simpa only [sub_zero] using sys.sign_lam s hs
  have hmono := phiInt_strictMonoOn_of_sign sys.y₀_lt_zero sys.continuousOn_lam_zero
    sys.continuousOn_g_zero sys.g_pos hsign
  have hE_mem : sys.exitPoint ∈ Icc 0 sys.Y := ⟨sys.zero_lt_exitPoint.le, sys.exitPoint_lt_Y.le⟩
  have hy_mem : y ∈ Icc 0 sys.Y := ⟨sys.zero_lt_exitPoint.le.trans hy.1.le, hy.2⟩
  simpa only [sys.phiInt_exitPoint_eq_zero] using hmono hE_mem hy_mem hy.1

end ExitPoint

/-! ## Strict monotonicity and unique existence of `y_E^ε` -/

section TrueExitPoint

private theorem pos_of_sign_eq_one {x : ℝ} (h : Real.sign x = 1) : 0 < x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.sign_of_neg hx] at h
    norm_num at h
  · rw [Real.sign_zero] at h
    norm_num at h
  · exact hx

/-- For any `y₁ ∈ (0, sys.Y]`, for all sufficiently small `ε > 0`, both `logNormRatio` and the
profile norm `‖nilpotentFastProfile ...‖` are continuous and strictly increasing on
`[y₁, sys.Y]`. -/
theorem exists_strictMonoOn_logNormRatio {n : ℕ} (sys : SingleNilpotentSystem n)
    {y₁ : ℝ} (hy₁ : y₁ ∈ Ioc 0 sys.Y) :
    ∃ ε₁ > 0, ∀ ε ∈ Ioc 0 ε₁,
      ContinuousOn (fun y ↦ logNormRatio sys.lam sys.g sys.N sys.y₀ y ε sys.x₀)
        (Icc y₁ sys.Y) ∧
      StrictMonoOn (fun y ↦ logNormRatio sys.lam sys.g sys.N sys.y₀ y ε sys.x₀)
        (Icc y₁ sys.Y) ∧
      StrictMonoOn (fun y ↦ ‖nilpotentFastProfile sys.lam sys.g sys.N sys.y₀ y ε sys.x₀‖)
        (Icc y₁ sys.Y) := by
  have hsub_y₁ : Icc y₁ sys.Y ×ˢ {(0 : ℝ)} ⊆ sys.U := by
    intro p hp
    refine sys.Icc_prod_zero_subset_U ⟨?_, hp.2⟩
    exact ⟨sys.y₀_lt_zero.le.trans (hy₁.1.le.trans hp.1.1), hp.1.2⟩
  have hlam_pos : ∀ y ∈ Icc y₁ sys.Y, 0 < sys.lam y 0 := by
    intro y hy
    have hy_big : y ∈ Icc sys.y₀ sys.Y :=
      ⟨sys.y₀_lt_zero.le.trans (hy₁.1.le.trans hy.1), hy.2⟩
    have hsign : Real.sign (sys.lam y 0) = 1 :=
      (sys.sign_lam y hy_big).trans (Real.sign_of_pos (hy₁.1.trans_le hy.1))
    exact pos_of_sign_eq_one hsign
  obtain ⟨δ, hδ, ε_lam, hε_lam, m_lam, hm_lam, _, hm_lam_bound⟩ :=
    exists_pos_lower_bound_on_Icc_prod hy₁.2 sys.isOpen_U hsub_y₁
      sys.contDiffOn_lam.continuousOn hlam_pos
  have hy₁_big : y₁ ∈ Ioc sys.y₀ sys.Y := ⟨sys.y₀_lt_zero.trans hy₁.1, hy₁.2⟩
  obtain ⟨ε₀, hε₀, m_g, hm_g, M_g, hM_g, C_d, hC_d, _, hg_bounds, _, _, hderiv⟩ :=
    exists_logNormRatio_deriv_bound_on_Icc sys.y₀_lt_Y hy₁_big sys.isOpen_U
      sys.Icc_prod_zero_subset_U sys.contDiffOn_lam sys.contDiffOn_g sys.g_pos
      sys.isNilpotent_N sys.x₀_ne_zero
  let ε₁ : ℝ := min ε₀ (min ε_lam (m_lam / (2 * M_g * (C_d + 1))))
  have hden_pos : 0 < 2 * M_g * (C_d + 1) :=
    mul_pos (mul_pos zero_lt_two hM_g) (by linarith)
  have hε₁_pos : 0 < ε₁ := lt_min hε₀ (lt_min hε_lam (div_pos hm_lam hden_pos))
  refine ⟨ε₁, hε₁_pos, fun ε hε ↦ ?_⟩
  have hε_eps0 : ε ∈ Ioc 0 ε₀ := ⟨hε.1, hε.2.trans (min_le_left _ _)⟩
  have hε_mem0 : ε ∈ Icc (-ε₀) ε₀ := ⟨by linarith [hε.1, hε₀], hε_eps0.2⟩
  have hε_lam_mem : ε ∈ Icc (-ε_lam) ε_lam :=
    ⟨by linarith [hε.1, hε_lam], hε.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hε_small : ε ≤ m_lam / (2 * M_g * (C_d + 1)) :=
    hε.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hsub_Icc : Icc y₁ sys.Y ⊆ Icc sys.y₀ sys.Y :=
    Icc_subset_Icc_left (sys.y₀_lt_zero.le.trans hy₁.1.le)
  have hd_on : ∀ y ∈ Icc y₁ sys.Y,
      HasDerivWithinAt (fun u ↦ logNormRatio sys.lam sys.g sys.N sys.y₀ u ε sys.x₀)
        (sys.lam y ε / (ε * sys.g y ε) +
          nilpotentDerivRemainder sys.g sys.N sys.y₀ y ε sys.x₀)
        (Icc y₁ sys.Y) y :=
    fun y hy ↦ (hderiv y hy ε hε_eps0).2.mono hsub_Icc
  have hcont : ContinuousOn (fun y ↦ logNormRatio sys.lam sys.g sys.N sys.y₀ y ε sys.x₀)
      (Icc y₁ sys.Y) :=
    fun y hy ↦ (hd_on y hy).continuousWithinAt
  have hd_pos : ∀ y ∈ Icc y₁ sys.Y,
      0 < sys.lam y ε / (ε * sys.g y ε) +
        nilpotentDerivRemainder sys.g sys.N sys.y₀ y ε sys.x₀ := by
    intro y hy
    have hy_pad : y ∈ Icc (y₁ - δ) (sys.Y + δ) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hlam_ge : m_lam ≤ sys.lam y ε := hm_lam_bound y hy_pad ε hε_lam_mem
    have hg_bd := hg_bounds y (hsub_Icc hy) ε hε_mem0
    have hg_pos_y : 0 < sys.g y ε := hm_g.trans_le hg_bd.1
    have hrem_bd := abs_le.mp (hderiv y hy ε hε_eps0).1
    have hεM_pos : 0 < ε * M_g := mul_pos hε.1 hM_g
    have hεg_pos : 0 < ε * sys.g y ε := mul_pos hε.1 hg_pos_y
    have h1 : 2 * (C_d + 1) ≤ m_lam / (ε * M_g) := by
      rw [le_div_iff₀ hεM_pos]
      have hmul : ε * (2 * M_g * (C_d + 1)) ≤ m_lam := (le_div_iff₀ hden_pos).mp hε_small
      linarith
    have h2 : m_lam / (ε * M_g) ≤ sys.lam y ε / (ε * sys.g y ε) :=
      div_le_div₀ (hm_lam.le.trans hlam_ge) hlam_ge hεg_pos
        (mul_le_mul_of_nonneg_left hg_bd.2 hε.1.le)
    linarith [h1, h2, hrem_bd.1, hC_d]
  have hmono_log : StrictMonoOn (fun y ↦ logNormRatio sys.lam sys.g sys.N sys.y₀ y ε sys.x₀)
      (Icc y₁ sys.Y) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc y₁ sys.Y) hcont
      (fun y hy ↦ (hd_on y (interior_subset hy)).mono interior_subset)
      (fun y hy ↦ hd_pos y (interior_subset hy))
  refine ⟨hcont, hmono_log, fun a ha b hb hab ↦ ?_⟩
  have hlog_lt := hmono_log ha hb hab
  dsimp only at hlog_lt
  rw [logNormRatio_def, logNormRatio_def] at hlog_lt
  have ha_pos : 0 < ‖nilpotentFastProfile sys.lam sys.g sys.N sys.y₀ a ε sys.x₀‖ / ‖sys.x₀‖ :=
    div_pos (norm_pos_iff.mpr (nilpotentFastProfile_ne_zero _ _ _ _ _ _ sys.x₀_ne_zero))
      (norm_pos_iff.mpr sys.x₀_ne_zero)
  have hb_pos : 0 < ‖nilpotentFastProfile sys.lam sys.g sys.N sys.y₀ b ε sys.x₀‖ / ‖sys.x₀‖ :=
    div_pos (norm_pos_iff.mpr (nilpotentFastProfile_ne_zero _ _ _ _ _ _ sys.x₀_ne_zero))
      (norm_pos_iff.mpr sys.x₀_ne_zero)
  have hdiv_lt : ‖nilpotentFastProfile sys.lam sys.g sys.N sys.y₀ a ε sys.x₀‖ / ‖sys.x₀‖ <
      ‖nilpotentFastProfile sys.lam sys.g sys.N sys.y₀ b ε sys.x₀‖ / ‖sys.x₀‖ :=
    (Real.log_lt_log_iff ha_pos hb_pos).mp hlog_lt
  exact (div_lt_div_iff_of_pos_right (norm_pos_iff.mpr sys.x₀_ne_zero)).mp hdiv_lt

private theorem eventually_logNormRatio_endpoint_signs {n : ℕ} (sys : SingleNilpotentSystem n)
    {y₁ : ℝ} (hy₁ : y₁ ∈ Ioo 0 sys.exitPoint) :
    ∀ᶠ ε in 𝓝[>] 0,
      logNormRatio sys.lam sys.g sys.N sys.y₀ y₁ ε sys.x₀ < 0 ∧
      0 < logNormRatio sys.lam sys.g sys.N sys.y₀ sys.Y ε sys.x₀ := by
  have hy₁_Ioc : y₁ ∈ Ioc sys.y₀ sys.Y :=
    ⟨sys.y₀_lt_zero.trans hy₁.1, hy₁.2.le.trans sys.exitPoint_lt_Y.le⟩
  obtain ⟨ε_r, hε_r, C, hC, hrem⟩ :=
    exists_logNormRatio_phiZero_remainder_bound_on_Icc sys.y₀_lt_Y hy₁_Ioc sys.isOpen_U
      sys.Icc_prod_zero_subset_U sys.contDiffOn_lam sys.contDiffOn_g sys.g_pos
      sys.isNilpotent_N sys.x₀_ne_zero
  let d : ℝ := (nilpotentOrder sys.N sys.x₀ : ℝ)
  let A₁ : ℝ := phiInt sys.lam sys.g sys.y₀ y₁ 0
  let A_Y : ℝ := phiInt sys.lam sys.g sys.y₀ sys.Y 0
  have hA₁_neg : A₁ < 0 :=
    sys.phiInt_neg_of_lt_exitPoint ⟨sys.y₀_lt_zero.trans hy₁.1, hy₁.2⟩
  have hAY_pos : 0 < A_Y := sys.phiInt_pos_Y
  have herr_tend : Tendsto (fun ε : ℝ ↦ d * (ε * Real.log (1 / ε)) + C * ε) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun ε : ℝ ↦ d * (ε * Real.log (1 / ε))) (𝓝[>] 0) (𝓝 (d * 0)) :=
      tendsto_const_nhds.mul tendsto_eps_mul_log_inv_nhdsGT_zero
    have h2 : Tendsto (fun ε : ℝ ↦ C * ε) (𝓝[>] 0) (𝓝 (C * 0)) :=
      (tendsto_const_nhds.mul tendsto_id).mono_left nhdsWithin_le_nhds
    simpa only [mul_zero, add_zero] using h1.add h2
  have herr_diff_tend :
      Tendsto (fun ε : ℝ ↦ d * (ε * Real.log (1 / ε)) - C * ε) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun ε : ℝ ↦ d * (ε * Real.log (1 / ε))) (𝓝[>] 0) (𝓝 (d * 0)) :=
      tendsto_const_nhds.mul tendsto_eps_mul_log_inv_nhdsGT_zero
    have h2 : Tendsto (fun ε : ℝ ↦ C * ε) (𝓝[>] 0) (𝓝 (C * 0)) :=
      (tendsto_const_nhds.mul tendsto_id).mono_left nhdsWithin_le_nhds
    simpa only [mul_zero, sub_zero] using h1.sub h2
  have hlt1 : ∀ᶠ ε in 𝓝[>] 0, d * (ε * Real.log (1 / ε)) + C * ε < -A₁ / 2 :=
    herr_tend.eventually (Iio_mem_nhds (by linarith))
  have hgt2 : ∀ᶠ ε in 𝓝[>] 0, -A_Y / 2 < d * (ε * Real.log (1 / ε)) - C * ε :=
    herr_diff_tend.eventually (Ioi_mem_nhds (by linarith))
  have hIoc : ∀ᶠ ε in 𝓝[>] 0, ε ∈ Ioc 0 ε_r := Ioc_mem_nhdsGT hε_r
  filter_upwards [hIoc, hlt1, hgt2] with ε hε h1 h2
  have hε_pos : 0 < ε := hε.1
  have hb₁ := abs_le.mp (hrem y₁ ⟨le_rfl, hy₁.2.le.trans sys.exitPoint_lt_Y.le⟩ ε hε)
  have hbY := abs_le.mp (hrem sys.Y ⟨hy₁.2.le.trans sys.exitPoint_lt_Y.le, le_rfl⟩ ε hε)
  constructor
  · have hnum : A₁ + d * (ε * Real.log (1 / ε)) + C * ε < 0 := by linarith
    have hdiv : A₁ / ε + d * Real.log (1 / ε) + C < 0 := by
      have heq : A₁ / ε + d * Real.log (1 / ε) + C =
          (A₁ + d * (ε * Real.log (1 / ε)) + C * ε) / ε := by
        field_simp [hε_pos.ne']
      rw [heq]
      exact div_neg_of_neg_of_pos hnum hε_pos
    linarith [hb₁.2]
  · have hnum : 0 < A_Y + d * (ε * Real.log (1 / ε)) - C * ε := by linarith
    have hdiv : 0 < A_Y / ε + d * Real.log (1 / ε) - C := by
      have heq : A_Y / ε + d * Real.log (1 / ε) - C =
          (A_Y + d * (ε * Real.log (1 / ε)) - C * ε) / ε := by
        field_simp [hε_pos.ne']
      rw [heq]
      exact div_pos hnum hε_pos
    linarith [hbY.1]

/-- For any `y₁ ∈ (0, sys.exitPoint)` and all sufficiently small `ε > 0`, there exists a unique
`y_ε ∈ [y₁, sys.Y]` satisfying
`‖nilpotentFastProfile sys.lam sys.g sys.N sys.y₀ y_ε ε sys.x₀‖ = ‖sys.x₀‖`,
and this root actually lies in `(y₁, sys.Y)` and solves `logNormRatio ... = 0`. -/
theorem existsUnique_trueExitPoint_on_Icc {n : ℕ} (sys : SingleNilpotentSystem n)
    {y₁ : ℝ} (hy₁ : y₁ ∈ Ioo 0 sys.exitPoint) :
    ∃ ε₁ > 0, ∀ ε ∈ Ioc 0 ε₁,
      (∃! y_ε ∈ Icc y₁ sys.Y,
        ‖nilpotentFastProfile sys.lam sys.g sys.N sys.y₀ y_ε ε sys.x₀‖ = ‖sys.x₀‖) ∧
      ∀ y_ε ∈ Icc y₁ sys.Y,
        ‖nilpotentFastProfile sys.lam sys.g sys.N sys.y₀ y_ε ε sys.x₀‖ = ‖sys.x₀‖ →
        y_ε ∈ Ioo y₁ sys.Y ∧ logNormRatio sys.lam sys.g sys.N sys.y₀ y_ε ε sys.x₀ = 0 := by
  have hy₁_Ioc : y₁ ∈ Ioc 0 sys.Y := ⟨hy₁.1, hy₁.2.le.trans sys.exitPoint_lt_Y.le⟩
  obtain ⟨ε_m, hε_m, hmono⟩ := sys.exists_strictMonoOn_logNormRatio hy₁_Ioc
  obtain ⟨δ, hδ_pos, hδ_signs⟩ :=
    Metric.mem_nhdsWithin_iff.mp (sys.eventually_logNormRatio_endpoint_signs hy₁)
  let ε₁ : ℝ := min ε_m (δ / 2)
  have hε₁_pos : 0 < ε₁ := lt_min hε_m (half_pos hδ_pos)
  refine ⟨ε₁, hε₁_pos, fun ε hε ↦ ?_⟩
  have hε_m_mem : ε ∈ Ioc 0 ε_m := ⟨hε.1, hε.2.trans (min_le_left _ _)⟩
  obtain ⟨hcont, hstrict, _⟩ := hmono ε hε_m_mem
  have hε_ball : ε ∈ Metric.ball (0 : ℝ) δ ∩ Ioi 0 := by
    refine ⟨Metric.mem_ball.mpr ?_, hε.1⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos hε.1]
    exact lt_of_le_of_lt (hε.2.trans (min_le_right _ _)) (half_lt_self hδ_pos)
  obtain ⟨hneg_y₁, hpos_Y⟩ := hδ_signs hε_ball
  have hy₁Y : y₁ < sys.Y := hy₁.2.trans sys.exitPoint_lt_Y
  obtain ⟨y_ε, hy_Ioo, hy_zero⟩ :=
    existsUnique_zero_Ioo_of_continuousOn_strictMonoOn hy₁Y hcont hstrict hneg_y₁ hpos_Y
  have hy_Icc : y_ε ∈ Icc y₁ sys.Y := Ioo_subset_Icc_self hy_Ioo.1
  have hy_norm : ‖nilpotentFastProfile sys.lam sys.g sys.N sys.y₀ y_ε ε sys.x₀‖ = ‖sys.x₀‖ :=
    (logNormRatio_eq_zero_iff_norm_eq sys.lam sys.g sys.N sys.y₀ y_ε ε sys.x₀_ne_zero).mp
      hy_Ioo.2
  have huniq : ∀ y' ∈ Icc y₁ sys.Y,
      ‖nilpotentFastProfile sys.lam sys.g sys.N sys.y₀ y' ε sys.x₀‖ = ‖sys.x₀‖ →
      y' = y_ε := by
    intro y' hy' hnorm'
    have hlog' :=
      (logNormRatio_eq_zero_iff_norm_eq sys.lam sys.g sys.N sys.y₀ y' ε sys.x₀_ne_zero).mpr hnorm'
    exact hstrict.injOn hy' hy_Icc (hlog'.trans hy_Ioo.2.symm)
  refine ⟨⟨y_ε, ⟨hy_Icc, hy_norm⟩, fun y' ⟨hy', hnorm'⟩ ↦ huniq y' hy' hnorm'⟩, ?_⟩
  intro y' hy' hnorm'
  have heq := huniq y' hy' hnorm'
  subst heq
  exact ⟨hy_Ioo.1, hy_Ioo.2⟩

/-- ODE exit-time realization: for any `y₁ ∈ (0, sys.exitPoint)` and sufficiently small `ε > 0`,
the unique slow-fast ODE solution `(x, y)` on `[0, T]` with `T = psiInt sys.g sys.y₀ sys.Y ε / ε`
attains `‖x t_E‖ = ‖sys.x₀‖` at a unique time `t_E ∈ [0, T]` with `y t_E ∈ [y₁, sys.Y]`. -/
theorem existsUnique_trueExitPoint_ode {n : ℕ} (sys : SingleNilpotentSystem n)
    {y₁ : ℝ} (hy₁ : y₁ ∈ Ioo 0 sys.exitPoint) :
    ∃ ε₁ > 0, ∀ ε ∈ Ioc 0 ε₁,
      let T := psiInt sys.g sys.y₀ sys.Y ε / ε
      ∃ x : ℝ → EuclideanSpace ℝ (Fin n), ∃ y : ℝ → ℝ,
        IsSlowFastNilpotentODESol sys.lam sys.g sys.N ε T sys.x₀ sys.y₀ x y ∧
        (∀ t ∈ Icc 0 T, x t = nilpotentFastProfile sys.lam sys.g sys.N sys.y₀ (y t) ε sys.x₀) ∧
        (∀ x' y', IsSlowFastNilpotentODESol sys.lam sys.g sys.N ε T sys.x₀ sys.y₀ x' y' →
          (∀ t ∈ Icc 0 T, y' t ∈ Icc sys.y₀ sys.Y) →
          EqOn x' x (Icc 0 T) ∧ EqOn y' y (Icc 0 T)) ∧
        (∃! t_E ∈ Icc 0 T, y t_E ∈ Icc y₁ sys.Y ∧ ‖x t_E‖ = ‖sys.x₀‖) := by
  obtain ⟨ε₀, hε₀, m_g, hm_g, _, _, _, _, _, _, _, hg_bounds, hlam_cont, hg_cont, _, _⟩ :=
    exists_phiInt_psiInt_eps_bounds sys.y₀_lt_Y sys.isOpen_U sys.Icc_prod_zero_subset_U
      sys.contDiffOn_lam sys.contDiffOn_g sys.g_pos
  obtain ⟨ε_r, hε_r, hroot⟩ := sys.existsUnique_trueExitPoint_on_Icc hy₁
  refine ⟨min ε₀ ε_r, lt_min hε₀ hε_r, fun ε hε ↦ ?_⟩
  have hε_eps0 : ε ∈ Icc (-ε₀) ε₀ := ⟨by linarith [hε.1, hε₀], hε.2.trans (min_le_left _ _)⟩
  have hε_r_mem : ε ∈ Ioc 0 ε_r := ⟨hε.1, hε.2.trans (min_le_right _ _)⟩
  have hg_pos_ε : ∀ s ∈ Icc sys.y₀ sys.Y, 0 < sys.g s ε :=
    fun s hs ↦ hm_g.trans_le (hg_bounds s hs ε hε_eps0).1
  obtain ⟨x, y, hsol, _, _, hy_inj, hy_image, hx_prof, huniq_ode⟩ :=
    existsUnique_isSlowFastNilpotentODESol sys.lam sys.g sys.N sys.x₀ hε.1 sys.y₀_lt_Y
      (hlam_cont ε hε_eps0) (hg_cont ε hε_eps0) hg_pos_ε
  obtain ⟨⟨y_ε, ⟨hy_Icc, hy_norm⟩, hy_uniq⟩, _⟩ := hroot ε hε_r_mem
  have hy_big : y_ε ∈ Icc sys.y₀ sys.Y :=
    ⟨sys.y₀_lt_zero.le.trans (hy₁.1.le.trans hy_Icc.1), hy_Icc.2⟩
  rw [← hy_image] at hy_big
  obtain ⟨t_E, ht_E_mem, ht_E_eq⟩ := hy_big
  refine ⟨x, y, hsol, hx_prof, huniq_ode, ?_⟩
  refine ⟨t_E, ⟨ht_E_mem, ?_, ?_⟩, ?_⟩
  · rwa [ht_E_eq]
  · rw [hx_prof t_E ht_E_mem, ht_E_eq, hy_norm]
  · rintro t' ⟨ht'_mem, hy'_mem, hx'_norm⟩
    have hx'_prof :
        ‖nilpotentFastProfile sys.lam sys.g sys.N sys.y₀ (y t') ε sys.x₀‖ = ‖sys.x₀‖ := by
      rwa [← hx_prof t' ht'_mem]
    have hy'_eq : y t' = y_ε := hy_uniq (y t') ⟨hy'_mem, hx'_prof⟩
    exact hy_inj ht'_mem ht_E_mem (hy'_eq.trans ht_E_eq.symm)

/-- The canonical true exit point `y_E^ε` selected in `(sys.exitPoint / 2, sys.Y)` as the unique
solution to `‖nilpotentFastProfile sys.lam sys.g sys.N sys.y₀ y ε sys.x₀‖ = ‖sys.x₀‖` for small
`ε > 0`. -/
noncomputable def trueExitPoint {n : ℕ} (sys : SingleNilpotentSystem n) (ε : ℝ) : ℝ :=
  Classical.epsilon fun y ↦ y ∈ Ioo (sys.exitPoint / 2) sys.Y ∧
    ‖nilpotentFastProfile sys.lam sys.g sys.N sys.y₀ y ε sys.x₀‖ = ‖sys.x₀‖

/-- Specification of `SingleNilpotentSystem.trueExitPoint` whenever a root exists in
`(sys.exitPoint / 2, sys.Y)`. -/
theorem trueExitPoint_spec {n : ℕ} (sys : SingleNilpotentSystem n) {ε : ℝ}
    (hex : ∃ y, y ∈ Ioo (sys.exitPoint / 2) sys.Y ∧
      ‖nilpotentFastProfile sys.lam sys.g sys.N sys.y₀ y ε sys.x₀‖ = ‖sys.x₀‖) :
    sys.trueExitPoint ε ∈ Ioo (sys.exitPoint / 2) sys.Y ∧
      ‖nilpotentFastProfile sys.lam sys.g sys.N sys.y₀ (sys.trueExitPoint ε) ε sys.x₀‖ =
        ‖sys.x₀‖ :=
  Classical.epsilon_spec hex

private theorem half_exitPoint_mem_Ioo {n : ℕ} (sys : SingleNilpotentSystem n) :
    sys.exitPoint / 2 ∈ Ioo 0 sys.exitPoint :=
  ⟨half_pos sys.zero_lt_exitPoint, half_lt_self sys.zero_lt_exitPoint⟩

private theorem eventually_trueExitPoint_spec {n : ℕ} (sys : SingleNilpotentSystem n) :
    ∀ᶠ ε in 𝓝[>] 0,
      sys.trueExitPoint ε ∈ Ioo (sys.exitPoint / 2) sys.Y ∧
      ‖nilpotentFastProfile sys.lam sys.g sys.N sys.y₀ (sys.trueExitPoint ε) ε sys.x₀‖ =
        ‖sys.x₀‖ := by
  obtain ⟨ε₁, hε₁, hroot⟩ := sys.existsUnique_trueExitPoint_on_Icc sys.half_exitPoint_mem_Ioo
  filter_upwards [Ioc_mem_nhdsGT hε₁] with ε hε
  obtain ⟨⟨y_ε, ⟨hy_Icc, hy_norm⟩, _⟩, hIoo⟩ := hroot ε hε
  exact sys.trueExitPoint_spec ⟨y_ε, (hIoo y_ε hy_Icc hy_norm).1, hy_norm⟩

/-- Eventually as `ε → 0⁺`, `sys.trueExitPoint ε ∈ (sys.exitPoint / 2, sys.Y)`. -/
theorem trueExitPoint_mem_Ioo {n : ℕ} (sys : SingleNilpotentSystem n) :
    ∀ᶠ ε in 𝓝[>] 0, sys.trueExitPoint ε ∈ Ioo (sys.exitPoint / 2) sys.Y :=
  sys.eventually_trueExitPoint_spec.mono fun _ h ↦ h.1

/-- Eventually as `ε → 0⁺`,
`‖nilpotentFastProfile sys.lam sys.g sys.N sys.y₀ (sys.trueExitPoint ε) ε sys.x₀‖ = ‖sys.x₀‖`. -/
theorem norm_nilpotentFastProfile_trueExitPoint {n : ℕ} (sys : SingleNilpotentSystem n) :
    ∀ᶠ ε in 𝓝[>] 0,
      ‖nilpotentFastProfile sys.lam sys.g sys.N sys.y₀ (sys.trueExitPoint ε) ε sys.x₀‖ =
        ‖sys.x₀‖ :=
  sys.eventually_trueExitPoint_spec.mono fun _ h ↦ h.2

/-- Eventually as `ε → 0⁺`,
`logNormRatio sys.lam sys.g sys.N sys.y₀ (sys.trueExitPoint ε) ε sys.x₀ = 0`. -/
theorem logNormRatio_trueExitPoint {n : ℕ} (sys : SingleNilpotentSystem n) :
    ∀ᶠ ε in 𝓝[>] 0,
      logNormRatio sys.lam sys.g sys.N sys.y₀ (sys.trueExitPoint ε) ε sys.x₀ = 0 := by
  filter_upwards [sys.norm_nilpotentFastProfile_trueExitPoint] with ε h
  exact (logNormRatio_eq_zero_iff_norm_eq sys.lam sys.g sys.N sys.y₀
    (sys.trueExitPoint ε) ε sys.x₀_ne_zero).mpr h

/-- For any `y₁ ∈ (0, sys.exitPoint)` and sufficiently small `ε > 0`, `sys.trueExitPoint ε` lies
in `(y₁, sys.Y)` and equals the unique root of `‖nilpotentFastProfile ...‖ = ‖sys.x₀‖` on
`[y₁, sys.Y]`. -/
theorem trueExitPoint_eq_on_Icc {n : ℕ} (sys : SingleNilpotentSystem n)
    {y₁ : ℝ} (hy₁ : y₁ ∈ Ioo 0 sys.exitPoint) :
    ∀ᶠ ε in 𝓝[>] 0,
      sys.trueExitPoint ε ∈ Ioo y₁ sys.Y ∧
      ∀ y ∈ Icc y₁ sys.Y,
        ‖nilpotentFastProfile sys.lam sys.g sys.N sys.y₀ y ε sys.x₀‖ = ‖sys.x₀‖ →
        y = sys.trueExitPoint ε := by
  let y₂ : ℝ := min y₁ (sys.exitPoint / 2)
  have hy₂ : y₂ ∈ Ioo 0 sys.exitPoint :=
    ⟨lt_min hy₁.1 (half_pos sys.zero_lt_exitPoint),
      (min_le_left _ _).trans_lt hy₁.2⟩
  obtain ⟨ε₁, hε₁, hroot₁⟩ := sys.existsUnique_trueExitPoint_on_Icc hy₁
  obtain ⟨ε₂, hε₂, hroot₂⟩ := sys.existsUnique_trueExitPoint_on_Icc hy₂
  filter_upwards [Ioc_mem_nhdsGT hε₁, Ioc_mem_nhdsGT hε₂,
    sys.trueExitPoint_mem_Ioo, sys.norm_nilpotentFastProfile_trueExitPoint] with
    ε hε1 hε2 hmem hnorm
  obtain ⟨⟨y', ⟨hy'_Icc, hy'_norm⟩, hy'_uniq⟩, hy'_Ioo⟩ := hroot₁ ε hε1
  obtain ⟨⟨_, _, hy₂_uniq⟩, _⟩ := hroot₂ ε hε2
  have hy'_in_y₂ : y' ∈ Icc y₂ sys.Y := ⟨(min_le_left _ _).trans hy'_Icc.1, hy'_Icc.2⟩
  have htrue_in_y₂ : sys.trueExitPoint ε ∈ Icc y₂ sys.Y :=
    ⟨(min_le_right _ _).trans hmem.1.le, hmem.2.le⟩
  have hmatch : sys.trueExitPoint ε = y' :=
    (hy₂_uniq (sys.trueExitPoint ε) ⟨htrue_in_y₂, hnorm⟩).trans
      (hy₂_uniq y' ⟨hy'_in_y₂, hy'_norm⟩).symm
  rw [hmatch]
  exact ⟨(hy'_Ioo y' hy'_Icc hy'_norm).1, fun y hy hynorm ↦ hy'_uniq y ⟨hy, hynorm⟩⟩

private theorem exists_phiInt_linear_bounds_near_exitPoint {n : ℕ}
    (sys : SingleNilpotentSystem n) :
    ∃ m_phi > 0,
      (∀ y ∈ Icc sys.exitPoint sys.Y,
        m_phi * (y - sys.exitPoint) ≤ phiInt sys.lam sys.g sys.y₀ y 0) ∧
      (∀ y ∈ Icc (sys.exitPoint / 2) sys.exitPoint,
        phiInt sys.lam sys.g sys.y₀ y 0 ≤ m_phi * (y - sys.exitPoint)) := by
  let y₁ : ℝ := sys.exitPoint / 2
  have hy₁ : y₁ ∈ Ioo 0 sys.exitPoint := sys.half_exitPoint_mem_Ioo
  have hsub_y₁ : Icc y₁ sys.Y ⊆ Icc sys.y₀ sys.Y :=
    Icc_subset_Icc_left (sys.y₀_lt_zero.le.trans hy₁.1.le)
  have hlam_pos : ∀ s ∈ Icc y₁ sys.Y, 0 < sys.lam s 0 := by
    intro s hs
    have hsign : Real.sign (sys.lam s 0) = 1 :=
      (sys.sign_lam s (hsub_y₁ hs)).trans (Real.sign_of_pos (hy₁.1.trans_le hs.1))
    exact pos_of_sign_eq_one hsign
  have hcont_lam : ContinuousOn (fun s ↦ sys.lam s 0) (Icc y₁ sys.Y) :=
    sys.continuousOn_lam_zero.mono hsub_y₁
  have hne : (Icc y₁ sys.Y).Nonempty := ⟨sys.exitPoint, hy₁.2.le, sys.exitPoint_lt_Y.le⟩
  obtain ⟨s_min, hs_min_mem, hs_min⟩ := isCompact_Icc.exists_isMinOn hne hcont_lam
  let m_lam : ℝ := sys.lam s_min 0
  have hm_lam_pos : 0 < m_lam := hlam_pos s_min hs_min_mem
  have hcont_g : ContinuousOn (fun s ↦ sys.g s 0) (Icc y₁ sys.Y) :=
    sys.continuousOn_g_zero.mono hsub_y₁
  obtain ⟨s_max, hs_max_mem, hs_max⟩ := isCompact_Icc.exists_isMaxOn hne hcont_g
  let M_g : ℝ := sys.g s_max 0
  have hM_g_pos : 0 < M_g := sys.g_pos s_max (hsub_y₁ hs_max_mem)
  let m_phi : ℝ := m_lam / M_g
  have hm_phi_pos : 0 < m_phi := div_pos hm_lam_pos hM_g_pos
  have hratio_ge : ∀ s ∈ Icc y₁ sys.Y, m_phi ≤ sys.lam s 0 / sys.g s 0 := by
    intro s hs
    exact div_le_div₀ (hm_lam_pos.le.trans (hs_min hs)) (hs_min hs)
      (sys.g_pos s (hsub_y₁ hs)) (hs_max hs)
  have hg₀ : ∀ s ∈ Icc sys.y₀ sys.Y, sys.g s 0 ≠ 0 :=
    fun s hs ↦ (sys.g_pos s hs).ne'
  have hy₀_mem : sys.y₀ ∈ Icc sys.y₀ sys.Y := left_mem_Icc.mpr sys.y₀_lt_Y.le
  have hE_mem : sys.exitPoint ∈ Icc sys.y₀ sys.Y := Ioo_subset_Icc_self sys.exitPoint_mem_Ioo
  have hcont_ratio : ContinuousOn (fun s ↦ sys.lam s 0 / sys.g s 0) (Icc sys.y₀ sys.Y) :=
    sys.continuousOn_lam_zero.div sys.continuousOn_g_zero hg₀
  refine ⟨m_phi, hm_phi_pos, ?_, ?_⟩
  · intro y hy
    have hy_mem : y ∈ Icc sys.y₀ sys.Y := hsub_y₁ ⟨hy₁.2.le.trans hy.1, hy.2⟩
    have hadd := phiInt_add hy₀_mem hE_mem hy_mem sys.continuousOn_lam_zero sys.continuousOn_g_zero
      hg₀
    rw [sys.phiInt_exitPoint_eq_zero, zero_add] at hadd
    rw [← hadd, phiInt_def]
    have hi : IntervalIntegrable (fun s ↦ sys.lam s 0 / sys.g s 0) volume sys.exitPoint y :=
      (hcont_ratio.mono (Icc_subset_Icc hE_mem.1 hy_mem.2)).intervalIntegrable_of_Icc hy.1
    have hmono := intervalIntegral.integral_mono_on hy.1
      (intervalIntegrable_const (c := m_phi)) hi fun s hs ↦
      hratio_ge s ⟨hy₁.2.le.trans hs.1, hs.2.trans hy.2⟩
    simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hmono
  · intro y hy
    have hy_mem : y ∈ Icc sys.y₀ sys.Y := hsub_y₁ ⟨hy.1, hy.2.trans sys.exitPoint_lt_Y.le⟩
    have hadd := phiInt_add hy₀_mem hy_mem hE_mem sys.continuousOn_lam_zero sys.continuousOn_g_zero
      hg₀
    rw [sys.phiInt_exitPoint_eq_zero] at hadd
    have hi : IntervalIntegrable (fun s ↦ sys.lam s 0 / sys.g s 0) volume y sys.exitPoint :=
      (hcont_ratio.mono (Icc_subset_Icc hy_mem.1 hE_mem.2)).intervalIntegrable_of_Icc hy.2
    have hmono := intervalIntegral.integral_mono_on hy.2
      (intervalIntegrable_const (c := m_phi)) hi fun s hs ↦
      hratio_ge s ⟨hy.1.trans hs.1, hs.2.trans sys.exitPoint_lt_Y.le⟩
    have hge : m_phi * (sys.exitPoint - y) ≤ phiInt sys.lam sys.g y sys.exitPoint 0 := by
      rw [phiInt_def]
      simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hmono
    linarith

private theorem exists_trueExitPoint_nhd_bound {n : ℕ} (sys : SingleNilpotentSystem n) :
    ∃ C > 0, ∀ᶠ ε in 𝓝[>] 0,
      ∃ y_ε ∈ Icc (sys.exitPoint - C * (ε * Real.log (1 / ε)))
          (sys.exitPoint + C * (ε * Real.log (1 / ε))),
        y_ε = sys.trueExitPoint ε ∧
        ‖nilpotentFastProfile sys.lam sys.g sys.N sys.y₀ y_ε ε sys.x₀‖ = ‖sys.x₀‖ ∧
        ∀ y' ∈ Icc (sys.exitPoint - C * (ε * Real.log (1 / ε)))
            (sys.exitPoint + C * (ε * Real.log (1 / ε))),
          ‖nilpotentFastProfile sys.lam sys.g sys.N sys.y₀ y' ε sys.x₀‖ = ‖sys.x₀‖ →
          y' = y_ε := by
  let y₁ : ℝ := sys.exitPoint / 2
  have hy₁ : y₁ ∈ Ioo 0 sys.exitPoint := sys.half_exitPoint_mem_Ioo
  have hy₁_Ioc0 : y₁ ∈ Ioc 0 sys.Y := ⟨hy₁.1, hy₁.2.le.trans sys.exitPoint_lt_Y.le⟩
  have hy₁_Iocy0 : y₁ ∈ Ioc sys.y₀ sys.Y := ⟨sys.y₀_lt_zero.trans hy₁.1, hy₁_Ioc0.2⟩
  obtain ⟨m_phi, hm_phi, hphi_ge, hphi_le⟩ := sys.exists_phiInt_linear_bounds_near_exitPoint
  obtain ⟨ε_m, hε_m, hmono⟩ := sys.exists_strictMonoOn_logNormRatio hy₁_Ioc0
  obtain ⟨ε_r, hε_r, K, hK, hrem⟩ :=
    exists_logNormRatio_phiZero_remainder_bound_on_Icc sys.y₀_lt_Y hy₁_Iocy0 sys.isOpen_U
      sys.Icc_prod_zero_subset_U sys.contDiffOn_lam sys.contDiffOn_g sys.g_pos
      sys.isNilpotent_N sys.x₀_ne_zero
  let d : ℝ := (nilpotentOrder sys.N sys.x₀ : ℝ)
  let C : ℝ := (d + K + 1) / m_phi
  have hC_pos : 0 < C := div_pos (by linarith [show 0 ≤ d from Nat.cast_nonneg _, hK]) hm_phi
  have hmC : m_phi * C = d + K + 1 := mul_div_cancel₀ _ hm_phi.ne'
  let margin : ℝ := min (sys.exitPoint - y₁) (sys.Y - sys.exitPoint)
  have hmargin_pos : 0 < margin := lt_min (sub_pos.mpr hy₁.2) (sub_pos.mpr sys.exitPoint_lt_Y)
  have hC_tend : Tendsto (fun ε : ℝ ↦ C * (ε * Real.log (1 / ε))) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul tendsto_eps_mul_log_inv_nhdsGT_zero
  have hsmall_margin : ∀ᶠ ε in 𝓝[>] 0, C * (ε * Real.log (1 / ε)) ≤ margin :=
    hC_tend.eventually (Iic_mem_nhds hmargin_pos)
  have hle_exp : ∀ᶠ ε in 𝓝[>] 0, ε ∈ Ioc 0 (Real.exp (-1)) :=
    Ioc_mem_nhdsGT (Real.exp_pos _)
  refine ⟨C, hC_pos, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT hε_m, Ioc_mem_nhdsGT hε_r, hle_exp, hsmall_margin,
    sys.trueExitPoint_eq_on_Icc hy₁] with ε hεm hεr hεexp hmarg ⟨htrue_Ioo, htrue_uniq⟩
  have hε_pos : 0 < ε := hεm.1
  have hlog_ge : 1 ≤ Real.log (1 / ε) := by
    have hinv_ge : Real.exp 1 ≤ 1 / ε := by
      rw [le_div_iff₀ hε_pos]
      calc
        Real.exp 1 * ε ≤ Real.exp 1 * Real.exp (-1) :=
          mul_le_mul_of_nonneg_left hεexp.2 (Real.exp_pos 1).le
        _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc
      (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (1 / ε) := Real.log_le_log (Real.exp_pos 1) hinv_ge
  let δ : ℝ := C * (ε * Real.log (1 / ε))
  have hδ_pos : 0 < δ := mul_pos hC_pos (mul_pos hε_pos (by linarith))
  have hmarg₁ : δ ≤ sys.exitPoint - y₁ := hmarg.trans (min_le_left _ _)
  have hmarg₂ : δ ≤ sys.Y - sys.exitPoint := hmarg.trans (min_le_right _ _)
  let y_lo : ℝ := sys.exitPoint - δ
  let y_hi : ℝ := sys.exitPoint + δ
  have hy_lo_ge : y₁ ≤ y_lo := by linarith
  have hy_hi_le : y_hi ≤ sys.Y := by linarith
  have hy_lo_mem : y_lo ∈ Icc y₁ sys.Y := ⟨hy_lo_ge, by linarith [sys.exitPoint_lt_Y]⟩
  have hy_hi_mem : y_hi ∈ Icc y₁ sys.Y := ⟨by linarith [hy₁.2], hy_hi_le⟩
  have hsub_nhd : Icc y_lo y_hi ⊆ Icc y₁ sys.Y := Icc_subset_Icc hy_lo_ge hy_hi_le
  obtain ⟨hcont, hstrict, _⟩ := hmono ε hεm
  have hrem_lo := abs_le.mp (hrem y_lo hy_lo_mem ε hεr)
  have hrem_hi := abs_le.mp (hrem y_hi hy_hi_mem ε hεr)
  have hphi_lo : phiInt sys.lam sys.g sys.y₀ y_lo 0 ≤ -m_phi * δ := by
    have h := hphi_le y_lo ⟨hy_lo_ge, by linarith⟩
    linarith
  have hphi_hi : m_phi * δ ≤ phiInt sys.lam sys.g sys.y₀ y_hi 0 := by
    have h := hphi_ge y_hi ⟨by linarith, hy_hi_le⟩
    linarith
  have hf_lo : logNormRatio sys.lam sys.g sys.N sys.y₀ y_lo ε sys.x₀ < 0 := by
    have hdiv : phiInt sys.lam sys.g sys.y₀ y_lo 0 / ε ≤ -(d + K + 1) * Real.log (1 / ε) := by
      have h1 : phiInt sys.lam sys.g sys.y₀ y_lo 0 / ε ≤ (-m_phi * δ) / ε :=
        div_le_div_of_nonneg_right hphi_lo hε_pos.le
      have h2 : (-m_phi * δ) / ε = -(d + K + 1) * Real.log (1 / ε) := by
        dsimp only [δ]
        rw [show -m_phi * (C * (ε * Real.log (1 / ε))) =
            -(m_phi * C) * ε * Real.log (1 / ε) by ring, hmC]
        field_simp [hε_pos.ne']
      exact h1.trans_eq h2
    have h3 : -(d + K + 1) * Real.log (1 / ε) + d * Real.log (1 / ε) + K =
        -(K + 1) * Real.log (1 / ε) + K := by ring
    have h4 : -(K + 1) * Real.log (1 / ε) + K ≤ -(K + 1) * 1 + K := by
      nlinarith [hK, hlog_ge]
    linarith [hrem_lo.2, hdiv, h3, h4]
  have hf_hi : 0 < logNormRatio sys.lam sys.g sys.N sys.y₀ y_hi ε sys.x₀ := by
    have hdiv : (d + K + 1) * Real.log (1 / ε) ≤ phiInt sys.lam sys.g sys.y₀ y_hi 0 / ε := by
      have h1 : (m_phi * δ) / ε ≤ phiInt sys.lam sys.g sys.y₀ y_hi 0 / ε :=
        div_le_div_of_nonneg_right hphi_hi hε_pos.le
      have h2 : (m_phi * δ) / ε = (d + K + 1) * Real.log (1 / ε) := by
        dsimp only [δ]
        rw [show m_phi * (C * (ε * Real.log (1 / ε))) =
            (m_phi * C) * ε * Real.log (1 / ε) by ring, hmC]
        field_simp [hε_pos.ne']
      exact h2.symm.trans_le h1
    have h3 : (d + K + 1) * Real.log (1 / ε) + d * Real.log (1 / ε) - K ≥
        (2 * d + K + 1) * 1 - K := by
      nlinarith [show 0 ≤ d from Nat.cast_nonneg _, hK, hlog_ge]
    linarith [hrem_hi.1, hdiv, h3, show 0 ≤ d from Nat.cast_nonneg _]
  obtain ⟨y_ε, ⟨hy_ε_mem, hy_ε_log⟩, _⟩ :=
    existsUnique_zero_of_continuousOn_strictMonoOn (by linarith : y_lo < y_hi)
      (hcont.mono hsub_nhd) (hstrict.mono hsub_nhd) hf_lo hf_hi
  have hy_ε_norm :
      ‖nilpotentFastProfile sys.lam sys.g sys.N sys.y₀ y_ε ε sys.x₀‖ = ‖sys.x₀‖ :=
    (logNormRatio_eq_zero_iff_norm_eq sys.lam sys.g sys.N sys.y₀ y_ε ε sys.x₀_ne_zero).mp hy_ε_log
  have hy_ε_eq : y_ε = sys.trueExitPoint ε :=
    htrue_uniq y_ε (hsub_nhd hy_ε_mem) hy_ε_norm
  refine ⟨y_ε, hy_ε_mem, hy_ε_eq, hy_ε_norm, fun y' hy'_mem hy'_norm ↦ ?_⟩
  exact (htrue_uniq y' (hsub_nhd hy'_mem) hy'_norm).trans hy_ε_eq.symm

/-- Neighborhood uniqueness: there exists `C > 0` such that eventually as `ε → 0⁺`, there exists
a unique zero of `‖nilpotentFastProfile ...‖ = ‖sys.x₀‖` inside the
`O(ε log (1 / ε))`-neighborhood `[y_E - C ε log (1 / ε), y_E + C ε log (1 / ε)]`. -/
theorem existsUnique_trueExitPoint_nhd {n : ℕ} (sys : SingleNilpotentSystem n) :
    ∃ C > 0, ∀ᶠ ε in 𝓝[>] 0,
      ∃! y_ε ∈ Icc (sys.exitPoint - C * (ε * Real.log (1 / ε)))
          (sys.exitPoint + C * (ε * Real.log (1 / ε))),
        ‖nilpotentFastProfile sys.lam sys.g sys.N sys.y₀ y_ε ε sys.x₀‖ = ‖sys.x₀‖ := by
  obtain ⟨C, hC, hbound⟩ := sys.exists_trueExitPoint_nhd_bound
  refine ⟨C, hC, hbound.mono fun ε ⟨y_ε, hy_mem, _, hy_norm, hy_uniq⟩ ↦ ?_⟩
  exact ⟨y_ε, ⟨hy_mem, hy_norm⟩, fun y' ⟨hy'_mem, hy'_norm⟩ ↦ hy_uniq y' hy'_mem hy'_norm⟩

end TrueExitPoint

/-! ## Asymptotic expansion and `O(ε)` vs. `ε |log ε|` dichotomy -/

section Asymptotics

/-- Coarse `O(ε log (1 / ε))` error bound for `sys.trueExitPoint ε - sys.exitPoint`. -/
theorem isBigO_trueExitPoint_sub_exitPoint {n : ℕ} (sys : SingleNilpotentSystem n) :
    (fun ε ↦ sys.trueExitPoint ε - sys.exitPoint) =O[𝓝[>] 0]
      (fun ε ↦ ε * Real.log (1 / ε)) := by
  obtain ⟨C, hC, hbound⟩ := sys.exists_trueExitPoint_nhd_bound
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, ?_⟩
  have hle_exp : ∀ᶠ ε in 𝓝[>] 0, ε ∈ Ioc 0 (Real.exp (-1)) :=
    Ioc_mem_nhdsGT (Real.exp_pos _)
  filter_upwards [hbound, hle_exp] with ε ⟨y_ε, hy_mem, hy_eq, _⟩ hεexp
  have hlog_pos : 0 < Real.log (1 / ε) := by
    have hinv_gt : 1 < 1 / ε := by
      have h1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      exact one_lt_one_div hεexp.1 (hεexp.2.trans_lt h1)
    exact Real.log_pos hinv_gt
  have hprod_nn : 0 ≤ ε * Real.log (1 / ε) := mul_nonneg hεexp.1.le hlog_pos.le
  rw [← hy_eq, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hprod_nn, abs_le]
  constructor <;> linarith [hy_mem.1, hy_mem.2]

private theorem exists_phiInt_lipschitz_ratio {n : ℕ} (sys : SingleNilpotentSystem n) :
    ∃ L ≥ 0, ∀ s ∈ Icc sys.y₀ sys.Y,
      |sys.lam s 0 / sys.g s 0 - sys.lam sys.exitPoint 0 / sys.g sys.exitPoint 0| ≤
        L * |s - sys.exitPoint| := by
  obtain ⟨ε₀, hε₀, m_g, hm_g, _, _, _, _, _, _, hrect, hg_bounds, _, _, _, _⟩ :=
    exists_phiInt_psiInt_eps_bounds sys.y₀_lt_Y sys.isOpen_U sys.Icc_prod_zero_subset_U
      sys.contDiffOn_lam sys.contDiffOn_g sys.g_pos
  let K : Set (ℝ × ℝ) := Icc sys.y₀ sys.Y ×ˢ Icc (-ε₀) ε₀
  have hg_ne : ∀ p ∈ K, sys.g p.1 p.2 ≠ 0 :=
    fun p hp ↦ (hm_g.trans_le (hg_bounds p.1 hp.1 p.2 hp.2).1).ne'
  have hdiv_c1 : ContDiffOn ℝ 1 (Function.uncurry fun s ε ↦ sys.lam s ε / sys.g s ε) K :=
    contDiffOn_uncurry_div sys.contDiffOn_lam sys.contDiffOn_g hrect hg_ne
  obtain ⟨_, _, L_y, hL_y, _, _, _, hlip_y, _⟩ :=
    exists_lipschitz_uncurry_on_Icc_prod sys.y₀_lt_Y.le hε₀ Subset.rfl hdiv_c1
  have h0_mem : (0 : ℝ) ∈ Icc (-ε₀) ε₀ := ⟨by linarith, hε₀.le⟩
  have hE_mem : sys.exitPoint ∈ Icc sys.y₀ sys.Y := Ioo_subset_Icc_self sys.exitPoint_mem_Ioo
  exact ⟨L_y, hL_y, fun s hs ↦ hlip_y s hs sys.exitPoint hE_mem 0 h0_mem⟩

/-- Main asymptotic expansion:
`sys.trueExitPoint ε = y_E - d * (g(y_E, 0) / λ(y_E, 0)) * ε * log (1 / ε) + O(ε)` as `ε → 0⁺`. -/
theorem trueExitPoint_asymptotic {n : ℕ} (sys : SingleNilpotentSystem n) :
    (fun ε ↦ sys.trueExitPoint ε -
      (sys.exitPoint - (nilpotentOrder sys.N sys.x₀ : ℝ) *
        (sys.g sys.exitPoint 0 / sys.lam sys.exitPoint 0) * ε * Real.log (1 / ε))) =O[𝓝[>] 0]
      id := by
  let a : ℝ := sys.lam sys.exitPoint 0 / sys.g sys.exitPoint 0
  let c : ℝ := (nilpotentOrder sys.N sys.x₀ : ℝ)
  have ha_pos : 0 < a := div_pos sys.lam_exitPoint_pos sys.g_exitPoint_pos
  have hca : c / a = c * (sys.g sys.exitPoint 0 / sys.lam sys.exitPoint 0) := by
    dsimp only [a]
    rw [div_div_eq_mul_div, mul_div_assoc]
  let y₁ : ℝ := sys.exitPoint / 2
  have hy₁ : y₁ ∈ Ioo 0 sys.exitPoint := sys.half_exitPoint_mem_Ioo
  have hy₁_Ioc : y₁ ∈ Ioc sys.y₀ sys.Y :=
    ⟨sys.y₀_lt_zero.trans hy₁.1, hy₁.2.le.trans sys.exitPoint_lt_Y.le⟩
  obtain ⟨L, hL, hlip⟩ := sys.exists_phiInt_lipschitz_ratio
  obtain ⟨ε_r, hε_r, K, hK, hrem_bound⟩ :=
    exists_logNormRatio_phiZero_remainder_bound_on_Icc sys.y₀_lt_Y hy₁_Ioc sys.isOpen_U
      sys.Icc_prod_zero_subset_U sys.contDiffOn_lam sys.contDiffOn_g sys.g_pos
      sys.isNilpotent_N sys.x₀_ne_zero
  let R₁ : ℝ → ℝ := fun ε ↦
    (phiInt sys.lam sys.g sys.exitPoint (sys.trueExitPoint ε) 0 -
      a * (sys.trueExitPoint ε - sys.exitPoint)) / ε
  let R₂ : ℝ → ℝ := fun ε ↦
    (phiInt sys.lam sys.g sys.y₀ (sys.trueExitPoint ε) ε -
      phiInt sys.lam sys.g sys.y₀ (sys.trueExitPoint ε) 0) / ε +
      nilpotentLogTerm sys.g sys.N sys.y₀ (sys.trueExitPoint ε) ε sys.x₀
  let R : ℝ → ℝ := fun ε ↦ R₁ ε + R₂ ε
  have hg₀ : ∀ s ∈ Icc sys.y₀ sys.Y, sys.g s 0 ≠ 0 :=
    fun s hs ↦ (sys.g_pos s hs).ne'
  have hy₀_mem : sys.y₀ ∈ Icc sys.y₀ sys.Y := left_mem_Icc.mpr sys.y₀_lt_Y.le
  have hE_mem : sys.exitPoint ∈ Icc sys.y₀ sys.Y := Ioo_subset_Icc_self sys.exitPoint_mem_Ioo
  have hcont_ratio : ContinuousOn (fun s ↦ sys.lam s 0 / sys.g s 0) (Icc sys.y₀ sys.Y) :=
    sys.continuousOn_lam_zero.div sys.continuousOn_g_zero hg₀
  have hR₁_bigO : R₁ =O[𝓝[>] 0] (fun _ ↦ (1 : ℝ)) := by
    have hsq : (fun ε ↦ (sys.trueExitPoint ε - sys.exitPoint) ^ 2 / ε) =O[𝓝[>] 0]
        (fun _ ↦ (1 : ℝ)) :=
      (isLittleO_sq_div_eps_of_isBigO_eps_mul_log_inv
        sys.isBigO_trueExitPoint_sub_exitPoint).isBigO
    have hR₁_le : (fun ε ↦ R₁ ε) =O[𝓝[>] 0]
        (fun ε ↦ (sys.trueExitPoint ε - sys.exitPoint) ^ 2 / ε) := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨L / 2, ?_⟩
      filter_upwards [sys.trueExitPoint_mem_Ioo, self_mem_nhdsWithin] with ε hmem (hε : 0 < ε)
      have hy_mem : sys.trueExitPoint ε ∈ Icc sys.y₀ sys.Y :=
        ⟨sys.y₀_lt_zero.le.trans (hy₁.1.le.trans hmem.1.le), hmem.2.le⟩
      have htaylor := exists_integral_taylor_order_two hE_mem hcont_ratio hlip hy_mem
      have hsq_nn : 0 ≤ (sys.trueExitPoint ε - sys.exitPoint) ^ 2 / ε :=
        div_nonneg (sq_nonneg _) hε.le
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hsq_nn]
      dsimp only [R₁]
      rw [phiInt_def, abs_div, abs_of_pos hε, div_le_iff₀ hε]
      calc
        |(∫ s in sys.exitPoint..sys.trueExitPoint ε, sys.lam s 0 / sys.g s 0) -
            a * (sys.trueExitPoint ε - sys.exitPoint)|
            ≤ (L / 2) * (sys.trueExitPoint ε - sys.exitPoint) ^ 2 := htaylor
        _ = (L / 2) * ((sys.trueExitPoint ε - sys.exitPoint) ^ 2 / ε) * ε := by
            field_simp [hε.ne']
    exact hR₁_le.trans hsq
  have hR₂_bigO : R₂ =O[𝓝[>] 0] (fun _ ↦ (1 : ℝ)) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨K, ?_⟩
    filter_upwards [Ioc_mem_nhdsGT hε_r, sys.trueExitPoint_mem_Ioo] with ε hε hmem
    have hy_Icc : sys.trueExitPoint ε ∈ Icc y₁ sys.Y := ⟨hmem.1.le, hmem.2.le⟩
    have hrem := hrem_bound (sys.trueExitPoint ε) hy_Icc ε hε
    have heq : R₂ ε = logNormRatio sys.lam sys.g sys.N sys.y₀ (sys.trueExitPoint ε) ε sys.x₀ -
        (phiInt sys.lam sys.g sys.y₀ (sys.trueExitPoint ε) 0 / ε +
          c * Real.log (1 / ε)) := by
      rw [logNormRatio_eq_phiZero_add hε.1 sys.x₀_ne_zero]
      dsimp only [R₂, c]
      ring
    rw [← heq] at hrem
    simpa [Real.norm_eq_abs] using hrem
  have heq_bal : ∀ᶠ ε in 𝓝[>] 0,
      a * (sys.trueExitPoint ε - sys.exitPoint) / ε + c * Real.log (1 / ε) + R ε = 0 := by
    filter_upwards [self_mem_nhdsWithin, sys.trueExitPoint_mem_Ioo,
      sys.logNormRatio_trueExitPoint] with ε (hε : 0 < ε) hmem hlog0
    have hy_mem : sys.trueExitPoint ε ∈ Icc sys.y₀ sys.Y :=
      ⟨sys.y₀_lt_zero.le.trans (hy₁.1.le.trans hmem.1.le), hmem.2.le⟩
    have hadd := phiInt_add hy₀_mem hE_mem hy_mem sys.continuousOn_lam_zero
      sys.continuousOn_g_zero hg₀
    rw [sys.phiInt_exitPoint_eq_zero, zero_add] at hadd
    have hdecomp := logNormRatio_eq_phiZero_add (lam := sys.lam) (g := sys.g) (N := sys.N)
      (y₀ := sys.y₀) (y := sys.trueExitPoint ε) hε sys.x₀_ne_zero
    rw [hlog0] at hdecomp
    dsimp only [R, R₁, R₂]
    calc
      a * (sys.trueExitPoint ε - sys.exitPoint) / ε + c * Real.log (1 / ε) +
          ((phiInt sys.lam sys.g sys.exitPoint (sys.trueExitPoint ε) 0 -
              a * (sys.trueExitPoint ε - sys.exitPoint)) / ε +
            ((phiInt sys.lam sys.g sys.y₀ (sys.trueExitPoint ε) ε -
                phiInt sys.lam sys.g sys.y₀ (sys.trueExitPoint ε) 0) / ε +
              nilpotentLogTerm sys.g sys.N sys.y₀ (sys.trueExitPoint ε) ε sys.x₀))
          = phiInt sys.lam sys.g sys.exitPoint (sys.trueExitPoint ε) 0 / ε +
              c * Real.log (1 / ε) +
              ((phiInt sys.lam sys.g sys.y₀ (sys.trueExitPoint ε) ε -
                  phiInt sys.lam sys.g sys.y₀ (sys.trueExitPoint ε) 0) / ε +
                nilpotentLogTerm sys.g sys.N sys.y₀ (sys.trueExitPoint ε) ε sys.x₀) := by ring
      _ = phiInt sys.lam sys.g sys.y₀ (sys.trueExitPoint ε) 0 / ε +
              c * Real.log (1 / ε) +
              ((phiInt sys.lam sys.g sys.y₀ (sys.trueExitPoint ε) ε -
                  phiInt sys.lam sys.g sys.y₀ (sys.trueExitPoint ε) 0) / ε +
                nilpotentLogTerm sys.g sys.N sys.y₀ (sys.trueExitPoint ε) ε sys.x₀) := by
            rw [hadd]
      _ = 0 := hdecomp.symm
  have hmain := isBigO_sub_of_linear_plus_err ha_pos.ne' heq_bal (hR₁_bigO.add hR₂_bigO)
  simpa only [hca, mul_assoc] using hmain

/-- Convergence `sys.trueExitPoint ε → sys.exitPoint` as `ε → 0⁺`. -/
theorem tendsto_trueExitPoint {n : ℕ} (sys : SingleNilpotentSystem n) :
    Tendsto sys.trueExitPoint (𝓝[>] 0) (𝓝 sys.exitPoint) := by
  have hzero : Tendsto (fun ε ↦ sys.trueExitPoint ε - sys.exitPoint) (𝓝[>] 0) (𝓝 0) :=
    sys.isBigO_trueExitPoint_sub_exitPoint.trans_tendsto tendsto_eps_mul_log_inv_nhdsGT_zero
  simpa only [sub_add_cancel, zero_add] using hzero.add (tendsto_const_nhds (x := sys.exitPoint))

/-- When `nilpotentOrder sys.N sys.x₀ = 0`, the classical `O(ε)` error bound is recovered. -/
theorem isBigO_trueExitPoint_sub_exitPoint_of_nilpotentOrder_eq_zero {n : ℕ}
    (sys : SingleNilpotentSystem n) (hd : nilpotentOrder sys.N sys.x₀ = 0) :
    (fun ε ↦ sys.trueExitPoint ε - sys.exitPoint) =O[𝓝[>] 0] id := by
  simpa only [hd, Nat.cast_zero, zero_mul, sub_zero] using sys.trueExitPoint_asymptotic

/-- When `0 < nilpotentOrder sys.N sys.x₀`, the `ε log (1 / ε)` shift genuinely exceeds `O(ε)`:
`sys.trueExitPoint ε - sys.exitPoint` is not `O(ε)` as `ε → 0⁺`. -/
theorem not_isBigO_trueExitPoint_sub_exitPoint_id_of_nilpotentOrder_pos {n : ℕ}
    (sys : SingleNilpotentSystem n) (hd : 0 < nilpotentOrder sys.N sys.x₀) :
    ¬ ((fun ε ↦ sys.trueExitPoint ε - sys.exitPoint) =O[𝓝[>] 0] id) := by
  intro hO
  let k : ℝ := (nilpotentOrder sys.N sys.x₀ : ℝ) *
    (sys.g sys.exitPoint 0 / sys.lam sys.exitPoint 0)
  have hk_pos : 0 < k :=
    mul_pos (Nat.cast_pos.mpr hd) (div_pos sys.g_exitPoint_pos sys.lam_exitPoint_pos)
  have hasymp : (fun ε ↦ (sys.trueExitPoint ε - sys.exitPoint) +
      k * (ε * Real.log (1 / ε))) =O[𝓝[>] 0] id := by
    refine sys.trueExitPoint_asymptotic.congr_left fun ε ↦ ?_
    dsimp only [k]
    ring
  have hk_prod : (fun ε ↦ k * (ε * Real.log (1 / ε))) =O[𝓝[>] 0] id := by
    simpa only [add_sub_cancel_left] using hasymp.sub hO
  have hprod : (fun ε ↦ ε * Real.log (1 / ε)) =O[𝓝[>] 0] id := by
    have hscaled := hk_prod.const_mul_left k⁻¹
    refine hscaled.congr_left fun ε ↦ ?_
    simp [hk_pos.ne']
  have hid_little : id =o[𝓝[>] (0 : ℝ)] id := isLittleO_id_eps_mul_log_inv.trans_isBigO hprod
  have hle : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖ε‖ ≤ (1 / 2 : ℝ) * ‖ε‖ :=
    (Asymptotics.isLittleO_iff.mp hid_little) (by norm_num)
  have hcomb : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ‖ε‖ ≤ (1 / 2 : ℝ) * ‖ε‖ :=
    eventually_mem_nhdsWithin.and hle
  obtain ⟨ε, hε_pos, hε_le⟩ := hcomb.exists
  rw [Real.norm_eq_abs, abs_of_pos hε_pos] at hε_le
  linarith

end Asymptotics

end SingleNilpotentSystem

/-! ## Remarks on dimension one, `N ≠ 0` dichotomy, and transient crossings near `y₀` -/

section Remarks

/-- In dimension `n = 1`, any `SingleNilpotentSystem 1` has `N = 0` and `nilpotentOrder N x₀ = 0`,
recovering the classical `O(ε)` entry-exit error bound. -/
theorem remark_dim_one (sys : SingleNilpotentSystem 1) :
    sys.N = 0 ∧ nilpotentOrder sys.N sys.x₀ = 0 ∧
      (fun ε ↦ sys.trueExitPoint ε - sys.exitPoint) =O[𝓝[>] 0] id := by
  have hN : sys.N = 0 := eq_zero_of_isNilpotent_fin_one rfl sys.isNilpotent_N
  have hd : nilpotentOrder sys.N sys.x₀ = 0 :=
    nilpotentOrder_eq_zero_of_fin_one rfl sys.isNilpotent_N sys.x₀
  exact ⟨hN, hd, sys.isBigO_trueExitPoint_sub_exitPoint_of_nilpotentOrder_eq_zero hd⟩

/-- Whenever `sys.N ≠ 0`, there exist both a nonzero initial state `x₁` giving
`nilpotentOrder = 0` (hence `O(ε)` error) and a nonzero initial state `x₂` giving
`0 < nilpotentOrder` (hence an `ε log (1 / ε)` shift exceeding `O(ε)`). -/
theorem remark_ne_zero_dichotomy {n : ℕ} (sys : SingleNilpotentSystem n) (hN : sys.N ≠ 0) :
    (∃ x₁ : EuclideanSpace ℝ (Fin n), ∃ hx₁ : x₁ ≠ 0,
      let sys₁ : SingleNilpotentSystem n := { sys with x₀ := x₁, x₀_ne_zero := hx₁ }
      nilpotentOrder sys.N x₁ = 0 ∧
        (fun ε ↦ sys₁.trueExitPoint ε - sys₁.exitPoint) =O[𝓝[>] 0] id) ∧
    (∃ x₂ : EuclideanSpace ℝ (Fin n), ∃ hx₂ : x₂ ≠ 0,
      let sys₂ : SingleNilpotentSystem n := { sys with x₀ := x₂, x₀_ne_zero := hx₂ }
      0 < nilpotentOrder sys.N x₂ ∧
        ¬ ((fun ε ↦ sys₂.trueExitPoint ε - sys₂.exitPoint) =O[𝓝[>] 0] id)) := by
  obtain ⟨x₁, hx₁, hd₁⟩ :=
    exists_nilpotentOrder_eq_zero_of_isNilpotent sys.dim_pos sys.isNilpotent_N
  obtain ⟨x₂, hx₂, hd₂⟩ := exists_nilpotentOrder_pos_of_ne_zero sys.isNilpotent_N hN
  refine ⟨⟨x₁, hx₁, hd₁, ?_⟩, ⟨x₂, hx₂, hd₂, ?_⟩⟩
  · let sys₁ : SingleNilpotentSystem n := { sys with x₀ := x₁, x₀_ne_zero := hx₁ }
    exact sys₁.isBigO_trueExitPoint_sub_exitPoint_of_nilpotentOrder_eq_zero hd₁
  · let sys₂ : SingleNilpotentSystem n := { sys with x₀ := x₂, x₀_ne_zero := hx₂ }
    exact sys₂.not_isBigO_trueExitPoint_sub_exitPoint_id_of_nilpotentOrder_pos hd₂

private noncomputable def transientN : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then (1 : ℝ) else 0

private noncomputable def transientX₀ : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i ↦ if i = 0 then (-1 : ℝ) else 1

private theorem transientN_sq : transientN ^ 2 = 0 := by
  ext i k
  rw [sq, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases k <;> simp [transientN]

private theorem transientX₀_ne_zero : transientX₀ ≠ 0 := by
  intro h
  have h0 : transientX₀ 0 = 0 := by rw [h]; rfl
  simp [transientX₀] at h0

private theorem transientPhiInt (y ε : ℝ) :
    phiInt (fun s _ ↦ s) (fun _ _ ↦ (1 : ℝ)) (-1 / 10) y ε = (y ^ 2 - 1 / 100) / 2 := by
  rw [phiInt_def]
  simp only [div_one]
  have hprim : ∀ s ∈ uIcc (-1 / 10 : ℝ) y, HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) s s := by
    intro s _
    convert ((hasDerivAt_pow 2 s).div_const 2) using 1
    ring
  have hint : ∫ s in (-1 / 10 : ℝ)..y, s = y ^ 2 / 2 - (-1 / 10 : ℝ) ^ 2 / 2 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hprim (continuous_id.intervalIntegrable _ _)
  rw [hint]
  ring

private theorem transientPsiInt (y ε : ℝ) :
    psiInt (fun _ _ ↦ (1 : ℝ)) (-1 / 10) y ε = y + 1 / 10 := by
  rw [psiInt_def]
  simp only [inv_one, intervalIntegral.integral_const, smul_eq_mul, mul_one]
  ring

/-- Concrete non-degenerate two-dimensional `SingleNilpotentSystem 2` exhibiting multiple
transient norm crossings `‖x(y)‖ = ‖x₀‖` inside an `O(ε)`-neighborhood of `y₀`. -/
noncomputable def transientCrossingSystem : SingleNilpotentSystem 2 where
  lam y _ := y
  g _ _ := 1
  N := transientN
  y₀ := -1 / 10
  Y := 1
  x₀ := transientX₀
  U := univ
  isOpen_U := isOpen_univ
  Icc_prod_zero_subset_U := subset_univ _
  contDiffOn_lam := contDiff_fst.contDiffOn
  contDiffOn_g := contDiff_const.contDiffOn
  y₀_lt_zero := by norm_num
  zero_lt_Y := by norm_num
  g_pos _ _ := by norm_num
  sign_lam _ _ := rfl
  isNilpotent_N := ⟨2, transientN_sq⟩
  x₀_ne_zero := transientX₀_ne_zero
  phiInt_pos_Y := by
    rw [transientPhiInt]
    norm_num

private theorem transientN_apply_x₀ (i : Fin 2) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) transientN transientX₀ i = if i = 0 then 1 else 0 := by
  rw [Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_two]
  fin_cases i <;> simp [transientN, transientX₀]

private theorem norm_sq_transientX₀ : ‖transientX₀‖ ^ 2 = 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [transientX₀]
  norm_num

private theorem norm_sq_nilpotentExpAction_transient (t : ℝ) :
    ‖nilpotentExpAction transientN t transientX₀‖ ^ 2 = (t - 1) ^ 2 + 1 := by
  have hnil : IsNilpotent (t • transientN) := ⟨2, by rw [smul_pow, transientN_sq, smul_zero]⟩
  have hexp : NormedSpace.exp (t • transientN) = 1 + t • transientN := by
    rw [hnil.normedSpace_exp_eq_exp,
      IsNilpotent.exp_eq_sum (by rw [smul_pow, transientN_sq, smul_zero])]
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp [Nat.factorial]
  have hact : nilpotentExpAction transientN t transientX₀ =
      transientX₀ + t • Matrix.toEuclideanCLM (𝕜 := ℝ) transientN transientX₀ := by
    rw [nilpotentExpAction_def, hexp, map_add, map_one, map_smul]
    rfl
  rw [hact, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  have h0 : (transientX₀ + t • Matrix.toEuclideanCLM (𝕜 := ℝ) transientN transientX₀) 0 =
      t - 1 := by
    rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, transientN_apply_x₀]
    simp [transientX₀]
    ring
  have h1 : (transientX₀ + t • Matrix.toEuclideanCLM (𝕜 := ℝ) transientN transientX₀) 1 = 1 := by
    rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, transientN_apply_x₀]
    simp [transientX₀]
  rw [h0, h1]
  simp only [Real.norm_eq_abs, sq_abs]
  ring

private theorem norm_sq_nilpotentFastProfile_transient (y ε : ℝ) :
    ‖nilpotentFastProfile transientCrossingSystem.lam transientCrossingSystem.g
        transientCrossingSystem.N transientCrossingSystem.y₀ y ε
        transientCrossingSystem.x₀‖ ^ 2 =
      Real.exp ((y ^ 2 - 1 / 100) / ε) * (((y + 1 / 10) / ε - 1) ^ 2 + 1) := by
  have hlam : transientCrossingSystem.lam = fun s _ ↦ s := rfl
  have hg : transientCrossingSystem.g = fun _ _ ↦ (1 : ℝ) := rfl
  have hN : transientCrossingSystem.N = transientN := rfl
  have hy₀ : transientCrossingSystem.y₀ = -1 / 10 := rfl
  have hx₀ : transientCrossingSystem.x₀ = transientX₀ := rfl
  rw [nilpotentFastProfile_def, hlam, hg, hN, hy₀, hx₀, transientPhiInt, transientPsiInt,
    norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow,
    norm_sq_nilpotentExpAction_transient, sq, ← Real.exp_add]
  congr 2
  ring

/-- Section 2 final remark (transient crossings near `y₀`): on the non-degenerate system
`transientCrossingSystem` (where `N ≠ 0` and `nilpotentOrder N x₀ = 1`), for all sufficiently
small `ε > 0`, there exist at least three distinct points `y_a < y_b < y_c` in `[y₀, y₀ + 50 ε]`
satisfying `‖x(y)‖ = ‖x₀‖` (namely `y₀`, one in `(y₀ + ε, y₀ + 4 ε)`, and one in
`(y₀ + 4 ε, y₀ + 50 ε)`), in addition to the true exit point `trueExitPoint ε > 0`. -/
theorem exists_multiple_transient_crossings_near_y₀ :
    let sys := transientCrossingSystem
    sys.N ≠ 0 ∧ 0 < nilpotentOrder sys.N sys.x₀ ∧
    ∀ᶠ ε in 𝓝[>] 0,
      ∃ y_a ∈ Icc sys.y₀ (sys.y₀ + 50 * ε),
        ∃ y_b ∈ Ioo (sys.y₀ + ε) (sys.y₀ + 4 * ε),
        ∃ y_c ∈ Ioo (sys.y₀ + 4 * ε) (sys.y₀ + 50 * ε),
        y_a < y_b ∧ y_b < y_c ∧
        y_b ∈ Icc sys.y₀ (sys.y₀ + 50 * ε) ∧
        y_c ∈ Icc sys.y₀ (sys.y₀ + 50 * ε) ∧
        ‖nilpotentFastProfile sys.lam sys.g sys.N sys.y₀ y_a ε sys.x₀‖ = ‖sys.x₀‖ ∧
        ‖nilpotentFastProfile sys.lam sys.g sys.N sys.y₀ y_b ε sys.x₀‖ = ‖sys.x₀‖ ∧
        ‖nilpotentFastProfile sys.lam sys.g sys.N sys.y₀ y_c ε sys.x₀‖ = ‖sys.x₀‖ ∧
        0 < sys.trueExitPoint ε := by
  let sys := transientCrossingSystem
  have hN_ne : sys.N ≠ 0 := by
    intro h
    have h01 : sys.N 0 1 = 0 := by rw [h]; rfl
    simp [sys, transientCrossingSystem, transientN] at h01
  have hd_pos : 0 < nilpotentOrder sys.N sys.x₀ := by
    have hm_pos : 0 < nilpotencyClass sys.N := pos_nilpotencyClass_iff.mpr sys.isNilpotent_N
    have hm_ne : nilpotencyClass sys.N ≠ 1 := fun h1 ↦ hN_ne (eq_zero_of_nilpotencyClass_eq_one h1)
    have hmem : (1 : ℕ) ∈ Finset.range (nilpotencyClass sys.N) :=
      Finset.mem_range.mpr (by omega)
    have hle := Finset.le_sup (f := fun k ↦
      if Matrix.toEuclideanCLM (𝕜 := ℝ) (sys.N ^ k) sys.x₀ ≠ 0 then k else 0) hmem
    rw [← nilpotentOrder_def, pow_one] at hle
    have hne : Matrix.toEuclideanCLM (𝕜 := ℝ) sys.N sys.x₀ ≠ 0 := by
      intro h0
      have hval : Matrix.toEuclideanCLM (𝕜 := ℝ) transientN transientX₀ 0 = 0 := by
        change Matrix.toEuclideanCLM (𝕜 := ℝ) sys.N sys.x₀ 0 = 0
        rw [h0]
        rfl
      rw [transientN_apply_x₀] at hval
      norm_num at hval
    rwa [ite_eq_left hne] at hle
  refine ⟨hN_ne, hd_pos, ?_⟩
  have hexit_pos : ∀ᶠ ε in 𝓝[>] 0, 0 < sys.trueExitPoint ε := by
    filter_upwards [sys.trueExitPoint_mem_Ioo] with ε hmem
    exact (half_pos sys.zero_lt_exitPoint).trans hmem.1
  filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2000), hexit_pos] with
    ε hε htrue_pos
  have hε_pos : 0 < ε := hε.1
  have hε_le : ε ≤ 1 / 2000 := hε.2
  let F : ℝ → ℝ := fun y ↦
    ‖nilpotentFastProfile sys.lam sys.g sys.N sys.y₀ y ε sys.x₀‖ ^ 2 - ‖sys.x₀‖ ^ 2
  have hF_eq : ∀ y : ℝ,
      F y = Real.exp ((y ^ 2 - 1 / 100) / ε) * (((y + 1 / 10) / ε - 1) ^ 2 + 1) - 2 := by
    intro y
    dsimp only [F, sys]
    rw [norm_sq_nilpotentFastProfile_transient,
      show transientCrossingSystem.x₀ = transientX₀ by rfl, norm_sq_transientX₀]
  have hF_cont : Continuous F := by
    have heq : F = fun y ↦
        Real.exp ((y ^ 2 - 1 / 100) / ε) * (((y + 1 / 10) / ε - 1) ^ 2 + 1) - 2 :=
      funext hF_eq
    rw [heq]
    fun_prop
  have hF_val_1 : F (sys.y₀ + ε) < 0 := by
    rw [hF_eq]
    have hy₀ : sys.y₀ = -1 / 10 := rfl
    rw [hy₀]
    have harg1 : ((-1 / 10 + ε) ^ 2 - 1 / 100) / ε = -1 / 5 + ε := by
      field_simp [hε_pos.ne']
      ring
    have harg2 : ((-1 / 10 + ε + 1 / 10) / ε - 1) ^ 2 + 1 = 1 := by
      field_simp [hε_pos.ne']
      ring
    rw [harg1, harg2, mul_one]
    have hexp_lt : Real.exp (-1 / 5 + ε) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  have hF_val_4 : 0 < F (sys.y₀ + 4 * ε) := by
    rw [hF_eq]
    have hy₀ : sys.y₀ = -1 / 10 := rfl
    rw [hy₀]
    have harg1 : ((-1 / 10 + 4 * ε) ^ 2 - 1 / 100) / ε = -4 / 5 + 16 * ε := by
      field_simp [hε_pos.ne']
      ring
    have harg2 : ((-1 / 10 + 4 * ε + 1 / 10) / ε - 1) ^ 2 + 1 = 10 := by
      field_simp [hε_pos.ne']
      ring
    rw [harg1, harg2]
    have hexp_gt : (1 / 5 : ℝ) < Real.exp (-4 / 5) := by
      simpa only [show (1 / 5 : ℝ) = -4 / 5 + 1 by norm_num] using
        Real.add_one_lt_exp (show (-4 / 5 : ℝ) ≠ 0 by norm_num)
    have hexp_mono : Real.exp (-4 / 5) < Real.exp (-4 / 5 + 16 * ε) :=
      Real.exp_strictMono (by linarith)
    nlinarith [hexp_gt, hexp_mono]
  have hF_val_50 : F (sys.y₀ + 50 * ε) < 0 := by
    rw [hF_eq]
    have hy₀ : sys.y₀ = -1 / 10 := rfl
    rw [hy₀]
    have harg1 : ((-1 / 10 + 50 * ε) ^ 2 - 1 / 100) / ε = -10 + 2500 * ε := by
      field_simp [hε_pos.ne']
      ring
    have harg2 : ((-1 / 10 + 50 * ε + 1 / 10) / ε - 1) ^ 2 + 1 = 2402 := by
      field_simp [hε_pos.ne']
      ring
    rw [harg1, harg2]
    have hexp1 : (5 / 2 : ℝ) ≤ Real.exp 1 := by
      have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num) 3
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hsum
      simpa [Nat.factorial] using by linarith
    have hexp8 : (5 / 2 : ℝ) ^ 8 ≤ Real.exp 8 := by
      calc
        (5 / 2 : ℝ) ^ 8 ≤ (Real.exp 1) ^ 8 := pow_le_pow_left₀ (by norm_num) hexp1 8
        _ = Real.exp ((8 : ℕ) * 1) := (Real.exp_nat_mul 1 8).symm
        _ = Real.exp 8 := by norm_num
    have hexp_neg8 : Real.exp (-8) ≤ (2 / 5 : ℝ) ^ 8 := by
      rw [Real.exp_neg]
      calc
        (Real.exp 8)⁻¹ ≤ ((5 / 2 : ℝ) ^ 8)⁻¹ := inv_anti₀ (by positivity) hexp8
        _ = (2 / 5 : ℝ) ^ 8 := by norm_num
    have hexp_bd : Real.exp (-10 + 2500 * ε) ≤ Real.exp (-8) :=
      Real.exp_le_exp.mpr (by linarith)
    have hnum : (2 / 5 : ℝ) ^ 8 * 2402 < 2 := by norm_num
    linarith [hexp_bd, hexp_neg8, hnum]
  obtain ⟨y_b, hy_b_mem, hy_b_eq⟩ :=
    intermediate_value_Icc (by linarith : sys.y₀ + ε ≤ sys.y₀ + 4 * ε)
      hF_cont.continuousOn ⟨hF_val_1.le, hF_val_4.le⟩
  have hy_b_Ioo : y_b ∈ Ioo (sys.y₀ + ε) (sys.y₀ + 4 * ε) := by
    refine ⟨lt_of_le_of_ne hy_b_mem.1 fun h ↦ ?_, lt_of_le_of_ne hy_b_mem.2 fun h ↦ ?_⟩
    · rw [← h] at hy_b_eq
      linarith
    · rw [h] at hy_b_eq
      linarith
  obtain ⟨y_c, hy_c_mem, hy_c_eq⟩ :=
    intermediate_value_Icc' (by linarith : sys.y₀ + 4 * ε ≤ sys.y₀ + 50 * ε)
      hF_cont.continuousOn ⟨hF_val_50.le, hF_val_4.le⟩
  have hy_c_Ioo : y_c ∈ Ioo (sys.y₀ + 4 * ε) (sys.y₀ + 50 * ε) := by
    refine ⟨lt_of_le_of_ne hy_c_mem.1 fun h ↦ ?_, lt_of_le_of_ne hy_c_mem.2 fun h ↦ ?_⟩
    · rw [← h] at hy_c_eq
      linarith
    · rw [h] at hy_c_eq
      linarith
  have hnorm_of_F : ∀ y, F y = 0 →
      ‖nilpotentFastProfile sys.lam sys.g sys.N sys.y₀ y ε sys.x₀‖ = ‖sys.x₀‖ := by
    intro y hyF
    have hsq : ‖nilpotentFastProfile sys.lam sys.g sys.N sys.y₀ y ε sys.x₀‖ ^ 2 = ‖sys.x₀‖ ^ 2 :=
      sub_eq_zero.mp hyF
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  refine ⟨sys.y₀, ⟨le_rfl, by linarith⟩, y_b, hy_b_Ioo, y_c, hy_c_Ioo,
    by linarith [hy_b_Ioo.1], hy_b_Ioo.2.trans hy_c_Ioo.1,
    ⟨by linarith [hy_b_Ioo.1], by linarith [hy_b_Ioo.2]⟩,
    ⟨by linarith [hy_c_Ioo.1], hy_c_Ioo.2.le⟩,
    ?_, hnorm_of_F y_b hy_b_eq, hnorm_of_F y_c hy_c_eq, htrue_pos⟩
  rw [nilpotentFastProfile_self]

end Remarks

end Papers.arxiv_2610_15670
