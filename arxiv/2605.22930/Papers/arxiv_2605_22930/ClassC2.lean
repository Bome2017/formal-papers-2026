module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shalini Rana, Naveen Kumar Jain, "Sharp
   Bohr-Type inequalities for certain classes of close-to-convex functions", arXiv:2605.22930,
   https://arxiv.org/abs/2605.22930. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_22930.ClassC1Radii

import PaperLib.Analysis.UnivalentFunctions.Nunokawa
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Coefficient, Growth, Distortion, Extremal, and Bohr-Type Bounds for $\mathcal{C}_2$

Formalizes Section 3 of `arXiv:2605.22930`:
- Inclusion `IsClassC2.isClassC1` and univalence `IsClassC2.isSchlicht`.
- Lemma 3.1 (`classC2_bounds`): sharp Taylor coefficient (`|a_n| ≤ 1`), growth
  (`r / (1 + r) ≤ |f(z)| ≤ r / (1 - r)`), and distortion
  (`(1 + r)⁻² ≤ |f'(z)| ≤ (1 - r)⁻²`) estimates on `Metric.ball (0 : ℂ) 1`.
- Extremal function $f_2(z) = \frac{z}{1 - z}$ (`extremalC2`, `isClassC2_extremalC2`,
  `taylorCoeffZero_extremalC2`, `boundaryDistAtZero_extremalC2`).
- Theorem 3.2 (`\label{th1}`, `bohr_radius_classC2`): sharp functional Bohr radius $r_{21}$
  solving $1 - 6r + r^2 + 2r^3 = 0$.
- Theorem 3.3 (`bohr_power_radius_classC2`): sharp $p$-power Bohr radius $r^*_p$ solving
  $1 - 3r - r^p - 2r^{2p} + 3r^{1+p} + 2r^{1+2p} = 0$.
- Theorem 3.4 (`rogosinski_radius_classC2`): sharp Bohr–Rogosinski radius $r^*_{1,N}$ solving
  $3r + 2r^N - 1 = 0$.
- Theorem 3.5 (`bohr_rogosinski_sq_radius_classC2`): sharp quadratic Bohr–Rogosinski radius
  $r^*_{2,N}$ solving $1 - 2r - r^2 - 2r^N + 2r^{1+N} = 0$.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped Interval Real

namespace Papers.arxiv_2605_22930

/-! ### Inclusion $\mathcal{C}_2 \subseteq \mathcal{C}_1$ and Lemma 3.1 -/

section ClassC2Bounds

/-- **Marx–Strohhäcker starlikeness of order `1 / 2`:** every normalized convex analytic
function `g₁ ∈ Complex.IsConvexAnalytic` satisfies `(1 / 2 : ℝ) < (z * deriv g₁ z / g₁ z).re`
for all `z ∈ Metric.ball (0 : ℂ) 1` with `z ≠ 0`. -/
theorem re_mul_deriv_div_gt_half_of_isConvexAnalytic {g₁ : ℂ → ℂ}
    (hg₁ : Complex.IsConvexAnalytic g₁) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → (1 / 2 : ℝ) < (z * deriv g₁ z / g₁ z).re := by
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hg₁_diff : DifferentiableOn ℂ g₁ (Metric.ball 0 1) :=
    hg₁.isNormalizedAnalytic.differentiableOn
  have hds_diff : DifferentiableOn ℂ (dslope g₁ 0) (Metric.ball 0 1) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds h0_mem)).mpr hg₁_diff
  let ω : ℂ → ℂ := fun w ↦ 1 - dslope g₁ 0 w / deriv g₁ w
  have hω_diff : DifferentiableOn ℂ ω (Metric.ball 0 1) :=
    (differentiableOn_const 1).sub
      (hds_diff.div (hg₁_diff.deriv isOpen_ball) (fun _ hw ↦ hg₁.deriv_ne_zero hw))
  have hω0 : ω 0 = 0 := by
    simp [ω, dslope_same, hg₁.isNormalizedAnalytic.deriv_zero]
  have hω_ne_one : ∀ w ∈ Metric.ball (0 : ℂ) 1, ω w ≠ 1 := by
    intro w hw h1
    have hdiv0 : dslope g₁ 0 w / deriv g₁ w = 0 := by
      dsimp [ω] at h1
      linear_combination -h1
    have hds0 : dslope g₁ 0 w = 0 :=
      (div_eq_zero_iff.mp hdiv0).resolve_right (hg₁.deriv_ne_zero hw)
    exact hg₁.isSchlicht.dslope_ne_zero hw hds0
  have hω_lt_one : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖ω w‖ < 1 := by
    by_contra hnot
    push Not at hnot
    obtain ⟨w₁, hw₁_ball, hw₁_ge⟩ := hnot
    let S : Set ℝ := {r : ℝ | 0 ≤ r ∧ r < 1 ∧ ∃ w ∈ Metric.closedBall (0 : ℂ) r, 1 ≤ ‖ω w‖}
    have hS_ne : S.Nonempty :=
      ⟨‖w₁‖, norm_nonneg w₁, mem_ball_zero_iff.mp hw₁_ball, w₁,
        mem_closedBall_zero_iff.mpr le_rfl, hw₁_ge⟩
    have hS_bdd : BddBelow S := ⟨0, fun _ hr ↦ hr.1⟩
    set r₀ : ℝ := sInf S
    have hr₀_nn : 0 ≤ r₀ := le_csInf hS_ne fun _ hr ↦ hr.1
    have hr₀_lt : r₀ < 1 :=
      (csInf_le hS_bdd ⟨norm_nonneg w₁, mem_ball_zero_iff.mp hw₁_ball, w₁,
        mem_closedBall_zero_iff.mpr le_rfl, hw₁_ge⟩).trans_lt (mem_ball_zero_iff.mp hw₁_ball)
    have hr₀_pos : 0 < r₀ := by
      by_contra hle0
      have hr₀_eq : r₀ = 0 := le_antisymm (not_lt.mp hle0) hr₀_nn
      have hcont0 : ContinuousAt (fun u : ℂ ↦ ‖ω u‖) 0 :=
        (hω_diff.differentiableAt (isOpen_ball.mem_nhds h0_mem)).continuousAt.norm
      obtain ⟨δ, hδ_pos, hδ_sub⟩ :=
        Metric.continuousAt_iff.mp hcont0 (1 / 2) (by norm_num)
      have hle_min : min (1 / 2) (δ / 2) ≤ r₀ := by
        refine le_csInf hS_ne fun r hr ↦ ?_
        by_contra hr_lt
        have hr_lt' : r < min (1 / 2) (δ / 2) := lt_of_not_ge hr_lt
        obtain ⟨w, hw_cb, hw_le⟩ := hr.2.2
        have hw_dist : dist w 0 < δ := by
          rw [Complex.dist_eq, sub_zero]
          exact (mem_closedBall_zero_iff.mp hw_cb).trans_lt
            (hr_lt'.trans_le ((min_le_right _ _).trans (by linarith)))
        have hdist_norm := hδ_sub hw_dist
        rw [hω0, norm_zero, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hdist_norm
        linarith
      have hmin_pos : 0 < min (1 / 2) (δ / 2) := lt_min (by norm_num) (by linarith)
      linarith
    have hcomp : IsCompact (Metric.closedBall (0 : ℂ) r₀) := isCompact_closedBall 0 r₀
    have hcont_cb : ContinuousOn (fun w : ℂ ↦ ‖ω w‖) (Metric.closedBall (0 : ℂ) r₀) :=
      (hω_diff.continuousOn.mono (closedBall_subset_ball hr₀_lt)).norm
    obtain ⟨z₀, hz₀_cb, hz₀_max⟩ :=
      hcomp.exists_isMaxOn (Metric.nonempty_closedBall.mpr hr₀_pos.le) hcont_cb
    have hz₀_ge : 1 ≤ ‖ω z₀‖ := by
      by_contra hlt1
      push Not at hlt1
      let V : Set ℂ := Metric.ball (0 : ℂ) 1 ∩ {w : ℂ | ‖ω w‖ < 1}
      have hV_open : IsOpen V :=
        (hω_diff.continuousOn.norm).isOpen_inter_preimage isOpen_ball isOpen_Iio
      obtain ⟨δ, hδ_pos, hthick⟩ :=
        hcomp.exists_thickening_subset_open hV_open
          (fun w hw ↦ ⟨closedBall_subset_ball hr₀_lt hw, (hz₀_max hw).trans_lt hlt1⟩)
      let r₂ : ℝ := min ((r₀ + 1) / 2) (r₀ + δ / 2)
      have hr₀_lt_r₂ : r₀ < r₂ := lt_min (by linarith) (by linarith)
      have hr₂_le : r₂ ≤ r₀ := by
        refine le_csInf hS_ne fun r hr ↦ ?_
        by_contra hr_lt
        have hr_lt' : r < r₂ := lt_of_not_ge hr_lt
        obtain ⟨w, hw_cb, hw_le⟩ := hr.2.2
        have hw_thick : w ∈ Metric.thickening δ (Metric.closedBall (0 : ℂ) r₀) := by
          by_cases hwr₀ : ‖w‖ ≤ r₀
          · exact Metric.self_subset_thickening hδ_pos (Metric.closedBall (0 : ℂ) r₀)
              (mem_closedBall_zero_iff.mpr hwr₀)
          · push Not at hwr₀
            have hw_pos : 0 < ‖w‖ := hr₀_pos.trans hwr₀
            let u : ℂ := ((r₀ / ‖w‖ : ℝ) : ℂ) * w
            refine mem_thickening_iff.mpr ⟨u, ?_, ?_⟩
            · rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real,
                Real.norm_of_nonneg (div_nonneg hr₀_pos.le hw_pos.le),
                div_mul_cancel₀ _ hw_pos.ne']
            · rw [Complex.dist_eq]
              have hsub : w - u = ((1 - r₀ / ‖w‖ : ℝ) : ℂ) * w := by dsimp [u]; push_cast; ring
              have h1r : 0 ≤ 1 - r₀ / ‖w‖ := sub_nonneg.mpr ((div_le_one hw_pos).mpr hwr₀.le)
              rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg h1r, sub_mul, one_mul,
                div_mul_cancel₀ _ hw_pos.ne']
              have hw_lt_r2 : ‖w‖ < r₂ := (mem_closedBall_zero_iff.mp hw_cb).trans_lt hr_lt'
              linarith [(min_le_right ((r₀ + 1) / 2) (r₀ + δ / 2))]
        exact (hthick hw_thick).2.not_ge hw_le
      linarith
    have hz₀_norm : ‖z₀‖ = r₀ := by
      refine le_antisymm (mem_closedBall_zero_iff.mp hz₀_cb) ?_
      by_contra hlt_r₀
      push Not at hlt_r₀
      have hmem : ‖z₀‖ ∈ S :=
        ⟨norm_nonneg z₀, hlt_r₀.trans hr₀_lt, z₀, mem_closedBall_zero_iff.mpr le_rfl, hz₀_ge⟩
      exact (csInf_le hS_bdd hmem).not_gt hlt_r₀
    have hz₀_ball : z₀ ∈ Metric.ball (0 : ℂ) 1 :=
      mem_ball_zero_iff.mpr (hz₀_norm.trans_lt hr₀_lt)
    have hz₀_ne : z₀ ≠ 0 := norm_pos_iff.mp (hz₀_norm ▸ hr₀_pos)
    have hωz₀_ne : ω z₀ ≠ 0 := fun h0 ↦ by
      rw [h0, norm_zero] at hz₀_ge
      linarith
    obtain ⟨k, hk_ge, hk_eq⟩ := Complex.jacks_lemma_of_order hr₀_pos hr₀_lt le_rfl hω_diff
      (fun j hj ↦ by interval_cases j; simpa using hω0) hz₀_norm hz₀_max hωz₀_ne
    have hω_sub : 1 - ω z₀ = dslope g₁ 0 z₀ / deriv g₁ z₀ := by
      dsimp [ω]; ring
    have hds_ne : dslope g₁ 0 z₀ ≠ 0 := hg₁.isSchlicht.dslope_ne_zero hz₀_ball
    have hdg_ne : deriv g₁ z₀ ≠ 0 := hg₁.deriv_ne_zero hz₀_ball
    have hderiv_ω : deriv ω z₀ =
        -(deriv (dslope g₁ 0) z₀ * deriv g₁ z₀ - dslope g₁ 0 z₀ * deriv (deriv g₁) z₀) /
          deriv g₁ z₀ ^ 2 := by
      have h1 := ((hds_diff.differentiableAt (isOpen_ball.mem_nhds hz₀_ball)).hasDerivAt.div
        ((hg₁_diff.deriv isOpen_ball).differentiableAt
          (isOpen_ball.mem_nhds hz₀_ball)).hasDerivAt hdg_ne)
      have h2 := ((hasDerivAt_const z₀ (1 : ℂ)).sub h1).deriv
      exact h2.trans (by ring)
    have hds_rel : dslope g₁ 0 z₀ + z₀ * deriv (dslope g₁ 0) z₀ = deriv g₁ z₀ := by
      have hev : ((fun w ↦ w) * dslope g₁ 0) =ᶠ[𝓝 z₀] g₁ :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds hz₀_ball) fun w _ ↦
          (hg₁.isNormalizedAnalytic.eq_mul_dslope w).symm
      have h1 := ((hasDerivAt_id' z₀).mul
        ((hds_diff.differentiableAt (isOpen_ball.mem_nhds hz₀_ball)).hasDerivAt)).deriv
      rw [hev.deriv_eq] at h1
      linear_combination -h1
    have hzw_eq : z₀ * deriv ω z₀ = (k : ℂ) * ω z₀ :=
      (div_eq_iff hωz₀_ne).mp hk_eq
    have hconv_id :
        1 + z₀ * deriv (deriv g₁) z₀ / deriv g₁ z₀ = (1 + (k : ℂ) * ω z₀) / (1 - ω z₀) := by
      have h1 : (k : ℂ) * ω z₀ * deriv g₁ z₀ ^ 2 =
          -z₀ * (deriv (dslope g₁ 0) z₀ * deriv g₁ z₀ -
            dslope g₁ 0 z₀ * deriv (deriv g₁) z₀) := by
        rw [← hzw_eq, hderiv_ω]
        field_simp [hdg_ne]
      have h2 : z₀ * deriv (dslope g₁ 0) z₀ = deriv g₁ z₀ - dslope g₁ 0 z₀ := by
        linear_combination hds_rel
      have h6 : (k : ℂ) * ω z₀ * deriv g₁ z₀ ^ 2 =
          -(deriv g₁ z₀ - dslope g₁ 0 z₀) * deriv g₁ z₀ +
            dslope g₁ 0 z₀ * (z₀ * deriv (deriv g₁) z₀) := by
        calc (k : ℂ) * ω z₀ * deriv g₁ z₀ ^ 2
            = -(z₀ * deriv (dslope g₁ 0) z₀) * deriv g₁ z₀ +
                dslope g₁ 0 z₀ * (z₀ * deriv (deriv g₁) z₀) := by
              linear_combination h1
          _ = -(deriv g₁ z₀ - dslope g₁ 0 z₀) * deriv g₁ z₀ +
                dslope g₁ 0 z₀ * (z₀ * deriv (deriv g₁) z₀) := by rw [h2]
      rw [hω_sub]
      field_simp [hdg_ne, hds_ne]
      linear_combination -h6
    have hz₀_le_one : ‖ω z₀‖ ≤ 1 := by
      by_contra hgt1
      push Not at hgt1
      have hlim : Tendsto (fun t : ℝ ↦ ‖ω ((t : ℂ) * z₀)‖) (𝓝[<] (1 : ℝ)) (𝓝 ‖ω z₀‖) := by
        have ht : Tendsto (fun t : ℝ ↦ (t : ℂ) * z₀) (𝓝[<] (1 : ℝ)) (𝓝 z₀) := by
          simpa using ((Complex.continuous_ofReal.tendsto 1).mul_const z₀).mono_left
            nhdsWithin_le_nhds
        have hcont_at : ContinuousAt (fun u : ℂ ↦ ‖ω u‖) z₀ :=
          (hω_diff.differentiableAt (isOpen_ball.mem_nhds hz₀_ball)).continuousAt.norm
        exact hcont_at.tendsto.comp ht
      obtain ⟨t, ht_ioo, ht_gt⟩ :=
        (Filter.Eventually.and (Ioo_mem_nhdsLT zero_lt_one)
          (hlim.eventually (Ioi_mem_nhds hgt1))).exists
      let u : ℂ := (t : ℂ) * z₀
      have hu_norm : ‖u‖ = t * r₀ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_ioo.1.le, hz₀_norm]
      have hu_lt : ‖u‖ < r₀ := by
        rw [hu_norm]; nlinarith
      have hmem : ‖u‖ ∈ S :=
        ⟨norm_nonneg u, hu_lt.trans hr₀_lt, u, mem_closedBall_zero_iff.mpr le_rfl, ht_gt.le⟩
      exact (csInf_le hS_bdd hmem).not_gt hu_lt
    have hconv_pos := (Complex.isConvexAnalytic_iff.mp hg₁).2.2 z₀ hz₀_ball
    rw [hconv_id, Complex.div_re, ← add_div] at hconv_pos
    have hnum_le : ((1 + (k : ℂ) * ω z₀).re * (1 - ω z₀).re +
        (1 + (k : ℂ) * ω z₀).im * (1 - ω z₀).im) ≤ 0 := by
      simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, Complex.add_im, Complex.one_im, Complex.mul_im,
        zero_add, Complex.sub_re, Complex.sub_im, zero_sub]
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk_ge
      have hnsq_eq : (ω z₀).re * (ω z₀).re + (ω z₀).im * (ω z₀).im = 1 := by
        rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
        nlinarith [le_antisymm hz₀_le_one hz₀_ge]
      have hre_le : (ω z₀).re ≤ 1 := by
        nlinarith [mul_self_nonneg ((ω z₀).re - 1), mul_self_nonneg (ω z₀).im]
      nlinarith [mul_self_nonneg (ω z₀).im]
    exact not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg hnum_le (Complex.normSq_nonneg _)) hconv_pos
  intro z hz hz0
  have hωz := hω_lt_one z hz
  have hds_eq : dslope g₁ 0 z = g₁ z / z := hg₁.isNormalizedAnalytic.dslope_eq_div hz0
  have hinv_norm : ‖(z * deriv g₁ z / g₁ z)⁻¹ - 1‖ < 1 := by
    have heq : (z * deriv g₁ z / g₁ z)⁻¹ - 1 = -ω z := by
      dsimp [ω]
      rw [hds_eq]
      field_simp [hz0, hg₁.deriv_ne_zero hz]
      ring
    rwa [heq, norm_neg]
  simpa using (Complex.norm_sub_one_lt_one_iff_re_inv_gt_half.mp hinv_norm).2

private lemma re_mul_deriv_div_pos_of_isConvexUnivalentAtZero {g : ℂ → ℂ}
    (hg : IsConvexUnivalentAtZero g) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → 0 < (z * deriv g z / g z).re := by
  intro z hz hz0
  have hgt := re_mul_deriv_div_gt_half_of_isConvexAnalytic hg.2.2.2 z hz hz0
  have hdG : deriv (fun w ↦ g w / deriv g 0) z = deriv g z / deriv g 0 := by
    have h1 := ((hg.1.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.div_const
      (deriv g 0)).deriv
    simp only [div_eq_mul_inv] at h1 ⊢
    exact h1
  have hq : z * deriv (fun w ↦ g w / deriv g 0) z / (g z / deriv g 0) = z * deriv g z / g z := by
    rw [hdG]
    field_simp [hg.deriv_zero_ne_zero]
  rw [hq] at hgt
  linarith

/-- Every function in $\mathcal{C}_2$ belongs to $\mathcal{C}_1$
(via `re_quot_pos_of_re_id_deriv_quot_pos`). -/
theorem IsClassC2.isClassC1 {f : ℂ → ℂ} (hf : IsClassC2 f) : IsClassC1 f := by
  obtain ⟨hfA, g, hg, hre⟩ := hf
  let F : ℂ → ℂ := fun w ↦ w * deriv f w
  have hF_diff : DifferentiableOn ℂ F (Metric.ball 0 1) :=
    differentiableOn_id.mul (hfA.differentiableOn.deriv isOpen_ball)
  have hF0 : F 0 = 0 := by simp [F]
  have hF'0 : deriv F 0 = 1 := by
    have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
    have h := ((hasDerivAt_id' (0 : ℂ)).mul
      ((hfA.differentiableOn.deriv isOpen_ball).differentiableAt
        (isOpen_ball.mem_nhds h0)).hasDerivAt).deriv
    convert h using 1
    simp [hfA.deriv_zero]
  have hdslope_pos : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (dslope F 0 z / dslope g 0 z).re :=
    fun z hz ↦ re_quot_pos_of_re_id_deriv_quot_pos hF_diff hF0 hF'0 hg.1 hg.2.1
      hg.2.2.1 (fun _ hw ↦ hg.deriv_ne_zero hw) (fun _ hw ↦ hg.dslope_ne_zero hw)
      (re_mul_deriv_div_pos_of_isConvexUnivalentAtZero hg) hre hz
  refine ⟨hfA, g, hg, fun z hz ↦ ?_⟩
  have hdsF : dslope F 0 z = deriv f z := by
    by_cases hz0 : z = 0
    · subst hz0; simp [dslope_same, hF'0, hfA.deriv_zero]
    · rw [dslope_of_ne _ hz0, slope_def_field, hF0, sub_zero, sub_zero]
      dsimp [F]
      exact mul_div_cancel_left₀ _ hz0
  have h := hdslope_pos z hz
  rwa [hdsF] at h

/-- Every function in $\mathcal{C}_2$ is univalent (`Complex.IsSchlicht`)
on `Metric.ball (0 : ℂ) 1`. -/
theorem IsClassC2.isSchlicht {f : ℂ → ℂ} (hf : IsClassC2 f) : Complex.IsSchlicht f :=
  hf.isClassC1.isSchlicht

private lemma sum_two_mul_succ_range (m : ℕ) :
    ∑ k ∈ Finset.range m, (2 : ℝ) * ((k + 1 : ℕ) : ℝ) = (m : ℝ) * ((m : ℝ) + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma hasSum_nat_succ_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * r ^ m) (1 / (1 - r) ^ 2) := by
  have h1r : 1 - r ≠ 0 := sub_ne_zero.mpr hr1.ne'
  have hgeom := hasSum_geometric_of_lt_one hr0 hr1
  have hgeom_sum := summable_geometric_of_lt_one hr0 hr1
  have hprod_sum : Summable (fun x : ℕ × ℕ ↦ r ^ x.1 * r ^ x.2) :=
    Summable.mul_of_nonneg hgeom_sum hgeom_sum
      (fun _ ↦ pow_nonneg hr0 _) (fun _ ↦ pow_nonneg hr0 _)
  have htsum_eq : (1 - r)⁻¹ * (1 - r)⁻¹ =
      ∑' m, ∑ k ∈ Finset.range (m + 1), r ^ k * r ^ (m - k) := by
    rw [← hgeom.tsum_eq]
    exact hgeom.summable.tsum_mul_tsum_eq_tsum_sum_range hgeom.summable hprod_sum
  have hhas : HasSum (fun m : ℕ ↦ ∑ k ∈ Finset.range (m + 1), r ^ k * r ^ (m - k))
      ((1 - r)⁻¹ * (1 - r)⁻¹) := by
    rw [htsum_eq]
    exact (summable_sum_mul_range_of_summable_mul hprod_sum).hasSum
  convert hhas.congr_fun (fun m ↦ ?_) using 1
  · field_simp [h1r]
  · have hterm : ∀ k ∈ Finset.range (m + 1), r ^ k * r ^ (m - k) = r ^ m := fun k hk ↦ by
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [← pow_add, Nat.add_sub_of_le hkm]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- **Lemma 3.1 (Silverman 1972):** if `f ∈ IsClassC2`, then `‖Complex.taylorCoeffZero f n‖ ≤ 1`
for all `n ≥ 1`, and for all `z ∈ Metric.ball (0 : ℂ) 1`,
`‖z‖ / (1 + ‖z‖) ≤ ‖f z‖ ≤ ‖z‖ / (1 - ‖z‖)` and
`1 / (1 + ‖z‖) ^ 2 ≤ ‖deriv f z‖ ≤ 1 / (1 - ‖z‖) ^ 2`. -/
theorem classC2_bounds {f : ℂ → ℂ} (hf : IsClassC2 f) :
    (∀ {n : ℕ}, 1 ≤ n → ‖Complex.taylorCoeffZero f n‖ ≤ 1) ∧
    (∀ {z : ℂ}, z ∈ Metric.ball (0 : ℂ) 1 →
      (‖z‖ / (1 + ‖z‖) ≤ ‖f z‖ ∧ ‖f z‖ ≤ ‖z‖ / (1 - ‖z‖)) ∧
      (1 / (1 + ‖z‖) ^ 2 ≤ ‖deriv f z‖ ∧ ‖deriv f z‖ ≤ 1 / (1 - ‖z‖) ^ 2)) := by
  obtain ⟨hfA, g, hg, hre⟩ := hf
  let F : ℂ → ℂ := fun w ↦ w * deriv f w
  have hF_diff : DifferentiableOn ℂ F (Metric.ball 0 1) :=
    differentiableOn_id.mul (hfA.differentiableOn.deriv isOpen_ball)
  have hF0 : F 0 = 0 := by simp [F]
  have hF'0 : deriv F 0 = 1 := by
    have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
    have h := ((hasDerivAt_id' (0 : ℂ)).mul
      ((hfA.differentiableOn.deriv isOpen_ball).differentiableAt
        (isOpen_ball.mem_nhds h0)).hasDerivAt).deriv
    convert h using 1
    simp [hfA.deriv_zero]
  let p : ℂ → ℂ := fun w ↦ deriv F w / deriv g w
  have hp_diff : DifferentiableOn ℂ p (Metric.ball 0 1) :=
    (hF_diff.deriv isOpen_ball).div (hg.1.deriv isOpen_ball) (fun _ hw ↦ hg.deriv_ne_zero hw)
  obtain ⟨hh_diff, hh0, hh_coeff, hh_bounds⟩ := caratheodory_unnorm_bounds hp_diff hre
  let h : ℂ → ℂ := fun w ↦ (p 0)⁻¹ * p w
  let g₁ : ℂ → ℂ := fun w ↦ g w / deriv g 0
  have hg₁ : Complex.IsConvexAnalytic g₁ := hg.2.2.2
  have hb₁ : deriv g 0 ≠ 0 := hg.deriv_zero_ne_zero
  have hp0 : p 0 = (deriv g 0)⁻¹ := by simp [p, hF'0]
  have hp0_inv : (p 0)⁻¹ = deriv g 0 := by rw [hp0, inv_inv]
  have hderiv_g₁ : ∀ w ∈ Metric.ball (0 : ℂ) 1, deriv g₁ w = deriv g w / deriv g 0 := fun w hw ↦
    ((hg.1.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt.div_const (deriv g 0)).deriv
  have hdF_eq : ∀ w ∈ Metric.ball (0 : ℂ) 1, deriv F w = deriv g₁ w * h w := by
    intro w hw
    dsimp [h]
    rw [hp0_inv, hderiv_g₁ w hw]
    dsimp [p]
    field_simp [hb₁, hg.deriv_ne_zero hw]
  have hcoeff : ∀ {n : ℕ}, 1 ≤ n → ‖Complex.taylorCoeffZero f n‖ ≤ 1 := by
    intro n hn
    have heqOn : Set.EqOn (deriv F) (fun w ↦ deriv g₁ w * h w) (Metric.ball (0 : ℂ) 1) :=
      fun w hw ↦ hdF_eq w hw
    have hcoeff_eq :
        Complex.taylorCoeffZero (deriv F) (n - 1) =
          Complex.taylorCoeffZero (fun w ↦ deriv g₁ w * h w) (n - 1) := by
      rw [Complex.taylorCoeffZero_def, Complex.taylorCoeffZero_def]
      congr 1
      exact (heqOn.eventuallyEq_of_mem (ball_mem_nhds (0 : ℂ) one_pos)).iteratedDeriv_eq (n - 1)
    have hn_ne0 : n ≠ 0 := by omega
    rw [taylorCoeffZero_deriv hF_diff (n - 1), Nat.sub_add_cancel hn] at hcoeff_eq
    have hFn : Complex.taylorCoeffZero F n =
        (n : ℂ) * Complex.taylorCoeffZero f n := by
      dsimp [F]
      rw [taylorCoeffZero_id_mul (hfA.differentiableOn.deriv isOpen_ball) n]
      simp only [hn_ne0, ↓reduceIte, taylorCoeffZero_deriv hfA.differentiableOn (n - 1),
        Nat.sub_add_cancel hn]
    rw [hFn,
      taylorCoeffZero_mul (hg₁.isNormalizedAnalytic.differentiableOn.deriv isOpen_ball)
        hh_diff (n - 1)] at hcoeff_eq
    have hnorm_lhs : ‖(n : ℂ) * ((n : ℂ) * Complex.taylorCoeffZero f n)‖ =
        (n : ℝ) ^ 2 * ‖Complex.taylorCoeffZero f n‖ := by
      rw [norm_mul, norm_mul, Complex.norm_natCast]
      ring
    have hnorm_rhs :
        ‖∑ k ∈ Finset.range (n - 1 + 1),
          Complex.taylorCoeffZero (deriv g₁) k * Complex.taylorCoeffZero h (n - 1 - k)‖ ≤
          (n : ℝ) ^ 2 := by
      rw [Finset.sum_range_succ]
      refine (norm_add_le _ _).trans ?_
      have h_init :
          ‖∑ k ∈ Finset.range (n - 1),
            Complex.taylorCoeffZero (deriv g₁) k * Complex.taylorCoeffZero h (n - 1 - k)‖ ≤
            ((n : ℝ) - 1) * (n : ℝ) := by
        refine (norm_sum_le _ _).trans ?_
        calc ∑ k ∈ Finset.range (n - 1),
              ‖Complex.taylorCoeffZero (deriv g₁) k * Complex.taylorCoeffZero h (n - 1 - k)‖
            ≤ ∑ k ∈ Finset.range (n - 1), (2 : ℝ) * ((k + 1 : ℕ) : ℝ) := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              rw [Finset.mem_range] at hk
              rw [norm_mul, taylorCoeffZero_deriv hg₁.isNormalizedAnalytic.differentiableOn k,
                norm_mul, Complex.norm_natCast]
              have hgk := norm_taylorCoeffZero_le_one_of_isConvexAnalytic hg₁
                (by omega : 1 ≤ k + 1)
              have hhk := hh_coeff (n - 1 - k) (by omega)
              calc ((k + 1 : ℕ) : ℝ) * ‖Complex.taylorCoeffZero g₁ (k + 1)‖ *
                    ‖Complex.taylorCoeffZero h (n - 1 - k)‖
                  ≤ ((k + 1 : ℕ) : ℝ) * 1 * 2 := by
                    refine mul_le_mul (mul_le_mul_of_nonneg_left hgk (by positivity)) hhk
                      (norm_nonneg _) (by positivity)
                _ = 2 * ((k + 1 : ℕ) : ℝ) := by ring
          _ = (((n - 1 : ℕ) : ℝ)) * ((((n - 1 : ℕ) : ℝ)) + 1) := sum_two_mul_succ_range (n - 1)
          _ = ((n : ℝ) - 1) * (n : ℝ) := by
              rw [Nat.cast_sub hn, Nat.cast_one]
              ring
      have h_last :
          ‖Complex.taylorCoeffZero (deriv g₁) (n - 1) *
            Complex.taylorCoeffZero h (n - 1 - (n - 1))‖ ≤ (n : ℝ) := by
        rw [Nat.sub_self, Complex.taylorCoeffZero_zero]
        have hh0' : h 0 = 1 := hh0
        rw [hh0', mul_one,
          taylorCoeffZero_deriv hg₁.isNormalizedAnalytic.differentiableOn (n - 1),
          Nat.sub_add_cancel hn, norm_mul, Complex.norm_natCast]
        have hgn := norm_taylorCoeffZero_le_one_of_isConvexAnalytic hg₁ hn
        calc (n : ℝ) * ‖Complex.taylorCoeffZero g₁ n‖ ≤ (n : ℝ) * 1 :=
              mul_le_mul_of_nonneg_left hgn (by positivity)
          _ = (n : ℝ) := mul_one _
      nlinarith
    have hnsq_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    have hfinal : (n : ℝ) ^ 2 * ‖Complex.taylorCoeffZero f n‖ ≤ (n : ℝ) ^ 2 := by
      rw [← hnorm_lhs, hcoeff_eq]
      exact hnorm_rhs
    exact (mul_le_iff_le_one_right hnsq_pos).mp hfinal
  refine ⟨hcoeff, fun {z} hz ↦ ?_⟩
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1z_pos : 0 < 1 - ‖z‖ := sub_pos.mpr hz_lt
  have h1pz_pos : 0 < 1 + ‖z‖ := by linarith [norm_nonneg z]
  have hdF_bounds : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      (1 - ‖w‖) / (1 + ‖w‖) ^ 3 ≤ ‖deriv F w‖ ∧
        ‖deriv F w‖ ≤ (1 + ‖w‖) / (1 - ‖w‖) ^ 3 := by
    intro w hw
    have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    have h1w_pos : 0 < 1 - ‖w‖ := sub_pos.mpr hw_lt
    have h1pw_pos : 0 < 1 + ‖w‖ := by linarith [norm_nonneg w]
    have hg₁_d := norm_deriv_bounds_of_isConvexAnalytic hg₁ hw
    have hh_w := hh_bounds w hw
    rw [hdF_eq w hw, norm_mul]
    refine ⟨?_, ?_⟩
    · calc (1 - ‖w‖) / (1 + ‖w‖) ^ 3
          = (1 / (1 + ‖w‖) ^ 2) * ((1 - ‖w‖) / (1 + ‖w‖)) := by
            field_simp [h1pw_pos.ne']
        _ ≤ ‖deriv g₁ w‖ * ‖h w‖ :=
            mul_le_mul hg₁_d.1 hh_w.1 (by positivity) (by positivity)
    · calc ‖deriv g₁ w‖ * ‖h w‖
          ≤ (1 / (1 - ‖w‖) ^ 2) * ((1 + ‖w‖) / (1 - ‖w‖)) :=
            mul_le_mul hg₁_d.2 hh_w.2 (norm_nonneg _) (by positivity)
        _ = (1 + ‖w‖) / (1 - ‖w‖) ^ 3 := by
            field_simp [h1w_pos.ne']
  have hF_inj : Set.InjOn F (Metric.ball 0 1) := by
    have hF_norm : Complex.IsNormalizedAnalytic F :=
      Complex.isNormalizedAnalytic_iff.mpr ⟨hF_diff, hF0, hF'0⟩
    have hg_inj : Set.InjOn g (Metric.ball 0 1) := by
      intro x hx y hy hxy
      apply hg₁.isSchlicht.injOn hx hy
      dsimp [g₁]
      rw [hxy]
    have hg_conv : Convex ℝ (g '' Metric.ball 0 1) := by
      have himg : g '' Metric.ball 0 1 =
          (LinearMap.mulLeft ℝ (deriv g 0)) '' (g₁ '' Metric.ball 0 1) := by
        ext u
        simp only [Set.mem_image, LinearMap.mulLeft_apply, g₁]
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact ⟨g x / deriv g 0, ⟨x, hx, rfl⟩, mul_div_cancel₀ (g x) hb₁⟩
        · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
          exact ⟨x, hx, (mul_div_cancel₀ (g x) hb₁).symm⟩
      rw [himg]
      exact hg₁.convex_image_ball.linear_image (LinearMap.mulLeft ℝ (deriv g 0))
    exact (Complex.isSchlicht_of_convex_image_of_re_deriv_div_pos hF_norm hg.1 hg_inj
      hg_conv (fun _ hw ↦ hg.deriv_ne_zero hw) hre).injOn
  have hdist : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      1 / (1 + ‖w‖) ^ 2 ≤ ‖deriv f w‖ ∧ ‖deriv f w‖ ≤ 1 / (1 - ‖w‖) ^ 2 := by
    intro w hw
    by_cases hw0 : w = 0
    · subst hw0; simp [hfA.deriv_zero]
    · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
      have h1w_pos : 0 < 1 - ‖w‖ := sub_pos.mpr hw_lt
      have h1pw_pos : 0 < 1 + ‖w‖ := by linarith
      refine ⟨?_, ?_⟩
      · have hM1_deriv : ∀ t ∈ Set.Ico (0 : ℝ) 1,
            HasDerivAt (fun s : ℝ ↦ s / (1 + s) ^ 2) ((1 - t) / (1 + t) ^ 3) t := by
          intro t ht
          have h1t : 1 + t ≠ 0 := by linarith [ht.1]
          have hd := (hasDerivAt_id' t).div (((hasDerivAt_id' t).const_add 1).pow 2)
            (pow_ne_zero 2 h1t)
          refine hd.congr_deriv ?_
          simp only [Pi.pow_apply]
          field_simp [h1t]
          ring
        have hlow := lower_growth_of_deriv_lower_bound
          (m := fun t ↦ (1 - t) / (1 + t) ^ 3) (M := fun t ↦ t / (1 + t) ^ 2)
          hF_diff hF0 hF_inj
          (fun t ht ↦ div_pos (sub_pos.mpr ht.2) (pow_pos (by linarith [ht.1]) 3))
          (by norm_num) hM1_deriv (fun u hu ↦ (hdF_bounds u hu).1) hw
        have hFw : ‖F w‖ = ‖w‖ * ‖deriv f w‖ := norm_mul w (deriv f w)
        rw [hFw, div_eq_mul_one_div] at hlow
        exact le_of_mul_le_mul_left hlow hw_pos
      · have hsum_F := Complex.hasSum_taylorCoeffZero_mul_pow hF_diff hw
        have hsum_F' := (hasSum_nat_add_iff' 1).mpr hsum_F
        simp only [Finset.sum_range_one, pow_zero, mul_one, Complex.taylorCoeffZero_zero, hF0,
          sub_zero] at hsum_F'
        have hmaj : HasSum (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * ‖w‖ ^ (m + 1))
            (‖w‖ * (1 / (1 - ‖w‖) ^ 2)) := by
          refine ((hasSum_nat_succ_mul_pow (norm_nonneg w) hw_lt).mul_left ‖w‖).congr_fun
            fun m ↦ ?_
          rw [pow_succ']
          ring
        have hFw_le : ‖F w‖ ≤ ‖w‖ * (1 / (1 - ‖w‖) ^ 2) := by
          refine le_of_tendsto_of_tendsto hsum_F'.norm hmaj
            (Eventually.of_forall fun s ↦ (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_))
          rw [norm_mul, norm_pow]
          have hcm : ‖Complex.taylorCoeffZero F (m + 1)‖ ≤ ((m + 1 : ℕ) : ℝ) := by
            dsimp [F]
            rw [taylorCoeffZero_id_mul (hfA.differentiableOn.deriv isOpen_ball) (m + 1)]
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
              add_tsub_cancel_right, taylorCoeffZero_deriv hfA.differentiableOn m, norm_mul,
              Complex.norm_natCast]
            calc ((m + 1 : ℕ) : ℝ) * ‖Complex.taylorCoeffZero f (m + 1)‖
                ≤ ((m + 1 : ℕ) : ℝ) * 1 :=
                  mul_le_mul_of_nonneg_left (hcoeff (by omega)) (by positivity)
              _ = ((m + 1 : ℕ) : ℝ) := mul_one _
          exact mul_le_mul_of_nonneg_right hcm (pow_nonneg (norm_nonneg w) _)
        have hFw : ‖F w‖ = ‖w‖ * ‖deriv f w‖ := norm_mul w (deriv f w)
        rw [hFw] at hFw_le
        exact le_of_mul_le_mul_left hFw_le hw_pos
  have hf_inj : Set.InjOn f (Metric.ball 0 1) := (IsClassC2.isSchlicht ⟨hfA, g, hg, hre⟩).injOn
  have hM2_deriv : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ s / (1 + s)) (1 / (1 + t) ^ 2) t := by
    intro t ht
    have h1t : 1 + t ≠ 0 := by linarith [ht.1]
    have hd := (hasDerivAt_id' t).div ((hasDerivAt_id' t).const_add 1) h1t
    refine hd.congr_deriv ?_
    field_simp [h1t]
    ring
  refine ⟨⟨lower_growth_of_deriv_lower_bound
      (m := fun t ↦ 1 / (1 + t) ^ 2) (M := fun t ↦ t / (1 + t))
      hfA.differentiableOn hfA.map_zero hf_inj
      (fun t ht ↦ div_pos one_pos (sq_pos_of_pos (by linarith [ht.1])))
      (by norm_num) hM2_deriv (fun w hw ↦ (hdist w hw).1) hz, ?_⟩, hdist z hz⟩
  · have hsum_f := Complex.hasSum_taylorCoeffZero_mul_pow hfA.differentiableOn hz
    have hsum_f' := (hasSum_nat_add_iff' 1).mpr hsum_f
    simp only [Finset.sum_range_one, pow_zero, mul_one, Complex.taylorCoeffZero_zero, hfA.map_zero,
      sub_zero] at hsum_f'
    have hgeom : HasSum (fun m : ℕ ↦ ‖z‖ ^ (m + 1)) (‖z‖ / (1 - ‖z‖)) := by
      refine ((hasSum_geometric_of_lt_one (norm_nonneg z) hz_lt).mul_left ‖z‖).congr_fun fun m ↦ ?_
      rw [pow_succ']
    refine le_of_tendsto_of_tendsto hsum_f'.norm hgeom
      (Eventually.of_forall fun s ↦ (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_))
    rw [norm_mul, norm_pow]
    calc ‖Complex.taylorCoeffZero f (m + 1)‖ * ‖z‖ ^ (m + 1)
        ≤ 1 * ‖z‖ ^ (m + 1) :=
          mul_le_mul_of_nonneg_right (hcoeff (by omega)) (pow_nonneg (norm_nonneg z) _)
      _ = ‖z‖ ^ (m + 1) := one_mul _

end ClassC2Bounds

/-! ### Extremal function $f_2(z) = \frac{z}{1 - z}$ -/

section ExtremalC2

/-- Extremal function $f_2(z) = \frac{z}{1 - z} = \sum_{n=1}^{\infty} z^n$ for $\mathcal{C}_2$. -/
noncomputable def extremalC2 (z : ℂ) : ℂ :=
  z / (1 - z)

/-- Unfolding lemma for `extremalC2`. -/
theorem extremalC2_apply (z : ℂ) : extremalC2 z = z / (1 - z) := rfl

@[simp] theorem extremalC2_zero : extremalC2 0 = 0 := by simp [extremalC2]

/-- Derivative of `extremalC2` on `Metric.ball (0 : ℂ) 1`:
`deriv extremalC2 z = 1 / (1 - z) ^ 2`. -/
theorem deriv_extremalC2 {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    deriv extremalC2 z = 1 / (1 - z) ^ 2 := by
  have h1z : 1 - z ≠ 0 := (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp hz)).ne_zero
  have hd := (hasDerivAt_id' z).div ((hasDerivAt_id' z).const_sub 1) h1z
  refine hd.deriv.trans ?_
  field_simp [h1z]
  ring

/-- `extremalC2` belongs to `IsClassC2` (witnessed by `g = extremalC2` itself). -/
theorem isClassC2_extremalC2 : IsClassC2 extremalC2 := by
  have h1z_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 - z ≠ 0 := fun _ hz ↦
    (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp hz)).ne_zero
  have hf_diff : DifferentiableOn ℂ extremalC2 (Metric.ball 0 1) :=
    differentiableOn_id.div ((differentiableOn_const 1).sub differentiableOn_id) h1z_ne
  have hfA : Complex.IsNormalizedAnalytic extremalC2 :=
    Complex.isNormalizedAnalytic_iff.mpr
      ⟨hf_diff, by simp [extremalC2], by rw [deriv_extremalC2 (mem_ball_self one_pos)]; norm_num⟩
  have hf''_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      deriv (deriv extremalC2) z = 2 / (1 - z) ^ 3 := fun z hz ↦ by
    have h1 : HasDerivAt (fun w : ℂ ↦ 1 / (1 - w) ^ 2) (2 / (1 - z) ^ 3) z := by
      have hpow : HasDerivAt (fun w : ℂ ↦ (1 - w) ^ 2) (-2 * (1 - z)) z := by
        refine (((hasDerivAt_id' z).const_sub 1).pow 2).congr_deriv ?_
        ring
      have hdiv := (hasDerivAt_const z (1 : ℂ)).div hpow (pow_ne_zero 2 (h1z_ne z hz))
      refine hdiv.congr_deriv ?_
      field_simp [h1z_ne z hz]
      ring
    have hev : deriv extremalC2 =ᶠ[𝓝 z] fun w : ℂ ↦ 1 / (1 - w) ^ 2 :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦ deriv_extremalC2 hw
    exact (h1.congr_of_eventuallyEq hev).deriv
  have hre_pos : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < ((1 + z) / (1 - z)).re := by
    intro z hz
    rw [Complex.div_re, Complex.normSq_eq_norm_sq, ← add_div]
    have hnum : 0 < (1 + z).re * (1 - z).re + (1 + z).im * (1 - z).im := by
      simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add,
        Complex.sub_re, Complex.sub_im, zero_sub]
      have hnsq : z.re * z.re + z.im * z.im = ‖z‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      nlinarith [norm_nonneg z]
    exact div_pos hnum (sq_pos_of_pos (norm_pos_iff.mpr (h1z_ne z hz)))
  have hf_conv : Complex.IsConvexAnalytic extremalC2 := by
    refine Complex.isConvexAnalytic_iff.mpr
      ⟨hfA, fun z hz ↦ by
        rw [deriv_extremalC2 hz]; exact div_ne_zero one_ne_zero (pow_ne_zero 2 (h1z_ne z hz)),
      fun z hz ↦ ?_⟩
    rw [deriv_extremalC2 hz, hf''_eq z hz]
    have h_alg : 1 + z * (2 / (1 - z) ^ 3) / (1 / (1 - z) ^ 2) = (1 + z) / (1 - z) := by
      field_simp [h1z_ne z hz]
      ring
    rw [h_alg]
    exact hre_pos z hz
  refine ⟨hfA, extremalC2, isConvexUnivalentAtZero_of_isConvexAnalytic hf_conv, fun z hz ↦ ?_⟩
  have hd_prod : deriv (fun w : ℂ ↦ w * deriv extremalC2 w) z = (1 + z) / (1 - z) ^ 3 := by
    have hev : (fun w : ℂ ↦ w * deriv extremalC2 w) =ᶠ[𝓝 z] fun w : ℂ ↦ w / (1 - w) ^ 2 :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦ by
        dsimp only
        rw [deriv_extremalC2 hw, mul_one_div]
    have h1 : HasDerivAt (fun w : ℂ ↦ w / (1 - w) ^ 2) ((1 + z) / (1 - z) ^ 3) z := by
      have hpow : HasDerivAt (fun w : ℂ ↦ (1 - w) ^ 2) (-2 * (1 - z)) z := by
        refine (((hasDerivAt_id' z).const_sub 1).pow 2).congr_deriv ?_
        ring
      have hdiv := (hasDerivAt_id' z).div hpow (pow_ne_zero 2 (h1z_ne z hz))
      refine hdiv.congr_deriv ?_
      field_simp [h1z_ne z hz]
      ring
    exact (h1.congr_of_eventuallyEq hev).deriv
  rw [hd_prod, deriv_extremalC2 hz]
  have h_alg : ((1 + z) / (1 - z) ^ 3) / (1 / (1 - z) ^ 2) = (1 + z) / (1 - z) := by
    field_simp [h1z_ne z hz]
  rw [h_alg]
  exact hre_pos z hz

/-- Taylor coefficients of `extremalC2`: `0` at `0` and `1` for `n ≥ 1`. -/
theorem taylorCoeffZero_extremalC2 (n : ℕ) :
    Complex.taylorCoeffZero extremalC2 n = if n = 0 then 0 else 1 := by
  have hsum : ∀ (z : ℂ), z ∈ Metric.ball (0 : ℂ) 1 →
      HasSum (fun m : ℕ ↦ (if m = 0 then (0 : ℂ) else 1) * z ^ m) (extremalC2 z) := by
    intro z hz
    refine (hasSum_nat_add_iff' 1).mp ?_
    simp only [Finset.sum_range_one, ↓reduceIte, zero_mul, sub_zero, Nat.add_eq_zero_iff,
      one_ne_zero, and_false, one_mul]
    have h1z : 1 - z ≠ 0 := (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp hz)).ne_zero
    have hgeom := hasSum_geometric_of_norm_lt_one (mem_ball_zero_iff.mp hz)
    refine (hgeom.mul_left z).congr_fun fun m ↦ ?_
    rw [pow_succ']
  exact Complex.taylorCoeffZero_eq_of_hasSum_on_ball hsum n

/-- Exact Euclidean boundary distance for `extremalC2`: `boundaryDistAtZero extremalC2 = 1 / 2`. -/
theorem boundaryDistAtZero_extremalC2 :
    boundaryDistAtZero extremalC2 = 1 / 2 := by
  have hf := isClassC2_extremalC2
  have hlb : 1 / 2 ≤ boundaryDistAtZero extremalC2 := by
    refine le_boundaryDistAtZero_of_radial_lower_bound (m := fun r ↦ r / (1 + r)) hf.isSchlicht
      (fun z hz ↦ ((classC2_bounds hf).2 hz).1.1) ?_
    have h1 : Tendsto (fun t : ℝ ↦ t / (1 + t)) (𝓝[<] (1 : ℝ)) (𝓝 (1 / (1 + 1))) :=
      (tendsto_id.div (tendsto_const_nhds.add tendsto_id) (by norm_num)).mono_left
        nhdsWithin_le_nhds
    convert h1 using 1
    norm_num
  refine boundaryDistAtZero_eq_of_radial_tendsto hf.isSchlicht hlb
    (u := -1) (w₀ := -(1 / 2 : ℂ)) (by simp) (by norm_num) ?_
  have hlim : Tendsto (fun t : ℝ ↦ ((t : ℂ) * (-1)) / (1 - (t : ℂ) * (-1)))
      (𝓝[<] (1 : ℝ)) (𝓝 (((1 : ℂ) * (-1)) / (1 - (1 : ℂ) * (-1)))) := by
    have ht_c : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[<] (1 : ℝ)) (𝓝 (1 : ℂ)) :=
      (Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds
    exact (ht_c.mul tendsto_const_nhds).div
      (tendsto_const_nhds.sub (ht_c.mul tendsto_const_nhds)) (by norm_num)
  convert hlim using 1
  · ext t
    dsimp [extremalC2]
  · norm_num

end ExtremalC2

/-! ### Theorems 3.2, 3.3, 3.4, and 3.5: Sharp Bohr-type radii for $\mathcal{C}_2$ -/

section ClassC2Radii

/-- Lower bound `1 / 2 ≤ boundaryDistAtZero f` for every `f ∈ IsClassC2`
(equation `\eqref{eq9}`). -/
theorem one_half_le_boundaryDistAtZero_of_isClassC2 {f : ℂ → ℂ} (hf : IsClassC2 f) :
    1 / 2 ≤ boundaryDistAtZero f := by
  refine le_boundaryDistAtZero_of_radial_lower_bound (m := fun r ↦ r / (1 + r)) hf.isSchlicht
    (fun z hz ↦ ((classC2_bounds hf).2 hz).1.1) ?_
  have h1 : Tendsto (fun t : ℝ ↦ t / (1 + t)) (𝓝[<] (1 : ℝ)) (𝓝 (1 / (1 + 1))) :=
    (tendsto_id.div (tendsto_const_nhds.add tendsto_id) (by norm_num)).mono_left
      nhdsWithin_le_nhds
  convert h1 using 1
  norm_num

/-- Exact evaluation of `extremalC2` at `(r : ℂ)` for `0 ≤ r < 1`. -/
lemma extremalC2_pos_eval {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 ∧
      ‖extremalC2 (r : ℂ)‖ = r / (1 - r) ∧
      ‖deriv extremalC2 (r : ℂ)‖ * r = r / (1 - r) ^ 2 ∧
      ∀ n : ℕ, 1 ≤ n → ‖Complex.taylorCoeffZero extremalC2 n * (r : ℂ) ^ n‖ = r ^ n := by
  have hz_ball : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr0]; exact hr1
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr1
  have h1rc : 1 - (r : ℂ) = (((1 - r : ℝ)) : ℂ) := by push_cast; ring
  refine ⟨hz_ball, ?_, ?_, fun n hn ↦ ?_⟩
  · dsimp [extremalC2]
    rw [h1rc, norm_div, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hr0, Real.norm_of_nonneg h1r_pos.le]
  · rw [deriv_extremalC2 hz_ball, h1rc, norm_div, norm_one, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg h1r_pos.le]
    ring
  · rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0,
      taylorCoeffZero_extremalC2 n]
    simp only [show n ≠ 0 by omega, ↓reduceIte, norm_one, one_mul]

/-- **Theorem 3.2:** there exists a unique root `r₂₁ ∈ (0, 1)` of
`1 - 6 * r + r ^ 2 + 2 * r ^ 3 = 0`, and for every `f ∈ IsClassC2` and
`z ∈ Metric.closedBall (0 : ℂ) r₂₁`,
`‖f z‖ + ‖deriv f z‖ * ‖z‖ + ∑' n : ℕ, ‖Complex.taylorCoeffZero f (n + 2) * z ^ (n + 2)‖ ≤`
`boundaryDistAtZero f`.
The radius `r₂₁` is sharp (attained by `extremalC2` at `r₂₁` and exceeded for every
`r ∈ (r₂₁, 1)`). -/
theorem bohr_radius_classC2 :
    ∃! r₂₁ ∈ Set.Ioo (0 : ℝ) 1,
      1 - 6 * r₂₁ + r₂₁ ^ 2 + 2 * r₂₁ ^ 3 = 0 ∧
      (∀ (f : ℂ → ℂ), IsClassC2 f → ∀ z ∈ Metric.closedBall (0 : ℂ) r₂₁,
        ‖f z‖ + ‖deriv f z‖ * ‖z‖ +
          ∑' n : ℕ, ‖Complex.taylorCoeffZero f (n + 2) * z ^ (n + 2)‖ ≤
            boundaryDistAtZero f) ∧
      (‖extremalC2 (r₂₁ : ℂ)‖ + ‖deriv extremalC2 (r₂₁ : ℂ)‖ * r₂₁ +
        ∑' n : ℕ, ‖Complex.taylorCoeffZero extremalC2 (n + 2) * (r₂₁ : ℂ) ^ (n + 2)‖ =
          boundaryDistAtZero extremalC2) ∧
      (∀ (r : ℝ), r ∈ Set.Ioo r₂₁ 1 →
        boundaryDistAtZero extremalC2 <
          ‖extremalC2 (r : ℂ)‖ + ‖deriv extremalC2 (r : ℂ)‖ * r +
            ∑' n : ℕ, ‖Complex.taylorCoeffZero extremalC2 (n + 2) * (r : ℂ) ^ (n + 2)‖) := by
  let M : ℝ → ℝ := fun r ↦ r * (2 - r ^ 2) / (1 - r) ^ 2
  let Q : ℝ → ℝ := fun r ↦ M r - 1 / 2
  have hM_cont : ContinuousOn M (Set.Ico 0 1) :=
    (continuousOn_id.mul (continuousOn_const.sub (continuousOn_id.pow 2))).div
      ((continuousOn_const.sub continuousOn_id).pow 2)
      (fun r hr ↦ pow_ne_zero 2 (sub_ne_zero.mpr hr.2.ne'))
  have hM_mono : StrictMonoOn M (Set.Ico 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ico 0 1) hM_cont fun r hr ↦ ?_
    rw [interior_Ico] at hr
    have h1r : 1 - r ≠ 0 := sub_ne_zero.mpr hr.2.ne'
    have h1r_pos : 0 < 1 - r := sub_pos.mpr hr.2
    have hd1 : HasDerivAt (fun s : ℝ ↦ s * (2 - s ^ 2)) (2 - 3 * r ^ 2) r := by
      have h := (hasDerivAt_id' r).mul ((hasDerivAt_const r (2 : ℝ)).sub ((hasDerivAt_id' r).pow 2))
      refine h.congr_deriv ?_
      simp only [Pi.sub_apply, Pi.pow_apply]
      ring
    have hd2 : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ 2) (-2 * (1 - r)) r := by
      refine (((hasDerivAt_id' r).const_sub (1 : ℝ)).pow 2).congr_deriv ?_
      ring
    have hd_div : HasDerivAt M
        (((2 - 3 * r ^ 2) * (1 - r) ^ 2 - r * (2 - r ^ 2) * (-2 * (1 - r))) /
          ((1 - r) ^ 2) ^ 2) r :=
      hd1.div hd2 (pow_ne_zero 2 h1r)
    rw [hd_div.deriv]
    have h_alg :
        ((2 - 3 * r ^ 2) * (1 - r) ^ 2 - r * (2 - r ^ 2) * (-2 * (1 - r))) /
          ((1 - r) ^ 2) ^ 2 = (2 + 2 * r - 3 * r ^ 2 + r ^ 3) / (1 - r) ^ 3 := by
      field_simp [h1r]
      ring
    rw [h_alg]
    have hnum : 0 < 2 + 2 * r - 3 * r ^ 2 + r ^ 3 := by
      have h1 : 0 < 2 * (1 - r ^ 2) + r * (2 - r) + r ^ 3 := by
        nlinarith [hr.1, hr.2, sq_nonneg r, pow_pos hr.1 3]
      linarith
    exact div_pos hnum (pow_pos h1r_pos 3)
  have hQ_cont : ContinuousOn Q (Set.Ico 0 1) := hM_cont.sub continuousOn_const
  have hQ_mono : StrictMonoOn Q (Set.Ico 0 1) := fun r₁ hr₁ r₂ hr₂ hlt ↦ by
    dsimp [Q]; linarith [hM_mono hr₁ hr₂ hlt]
  have hQ0 : Q 0 < 0 := by dsimp [Q, M]; norm_num
  have hQ_half : 0 < Q (1 / 2) := by dsimp [Q, M]; norm_num
  obtain ⟨⟨r₂₁, ⟨hr₂₁_ioo, hQr₂₁⟩, hr₂₁_uniq⟩, hQr_le⟩ :=
    existsUnique_root_Ioo_of_strictMonoOn (by norm_num) (by norm_num) hQ_cont hQ_mono hQ0 hQ_half
  have hpoly_iff : ∀ r : ℝ, 0 < r → r < 1 →
      (1 - 6 * r + r ^ 2 + 2 * r ^ 3 = 0 ↔ Q r = 0) := by
    intro r _ hr1
    have h1r : 1 - r ≠ 0 := sub_ne_zero.mpr hr1.ne'
    have h_id : Q r = -(1 - 6 * r + r ^ 2 + 2 * r ^ 3) / (2 * (1 - r) ^ 2) := by
      dsimp [Q, M]; field_simp [h1r]; ring
    rw [h_id, div_eq_zero_iff]
    constructor
    · intro h; left; linarith
    · rintro (h | h)
      · linarith
      · exfalso; exact mul_ne_zero two_ne_zero (pow_ne_zero 2 h1r) h
  have h_sum_M : ∀ r : ℝ, 0 ≤ r → r < 1 →
      r / (1 - r) + r / (1 - r) ^ 2 + (∑' n : ℕ, r ^ (n + 2)) = M r := by
    intro r hr0 hr1
    have h1r : 1 - r ≠ 0 := sub_ne_zero.mpr hr1.ne'
    have htail : (∑' n : ℕ, r ^ (n + 2)) = r ^ 2 / (1 - r) := by
      have h1 : (fun n : ℕ ↦ r ^ (n + 2)) = fun n : ℕ ↦ r ^ 2 * r ^ n :=
        funext fun n ↦ by rw [pow_add, mul_comm]
      rw [h1, tsum_mul_left, (hasSum_geometric_of_lt_one hr0 hr1).tsum_eq, div_eq_mul_inv]
    rw [htail]
    dsimp [M]
    field_simp [h1r]
    ring
  refine ⟨r₂₁, ⟨hr₂₁_ioo, (hpoly_iff r₂₁ hr₂₁_ioo.1 hr₂₁_ioo.2).mpr hQr₂₁, ?_, ?_, ?_⟩,
    fun r₂ ⟨hr₂_ioo, hpoly₂, _⟩ ↦
      hr₂₁_uniq r₂ ⟨hr₂_ioo, (hpoly_iff r₂ hr₂_ioo.1 hr₂_ioo.2).mp hpoly₂⟩⟩
  · intro f hf z hz_cb
    have hz_norm : ‖z‖ ≤ r₂₁ := mem_closedBall_zero_iff.mp hz_cb
    have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 :=
      mem_ball_zero_iff.mpr (hz_norm.trans_lt hr₂₁_ioo.2)
    have hgd := (classC2_bounds hf).2 hz_ball
    have htail : (∑' n : ℕ, ‖Complex.taylorCoeffZero f (n + 2) * z ^ (n + 2)‖) ≤
        ∑' n : ℕ, r₂₁ ^ (n + 2) := by
      have hs1 : Summable (fun n : ℕ ↦ r₂₁ ^ (n + 2)) := by
        simpa [pow_add] using
          (summable_geometric_of_lt_one hr₂₁_ioo.1.le hr₂₁_ioo.2).mul_right (r₂₁ ^ 2)
      have hterm : ∀ n : ℕ,
          ‖Complex.taylorCoeffZero f (n + 2) * z ^ (n + 2)‖ ≤ r₂₁ ^ (n + 2) := fun n ↦ by
        rw [norm_mul, norm_pow]
        calc ‖Complex.taylorCoeffZero f (n + 2)‖ * ‖z‖ ^ (n + 2)
            ≤ 1 * ‖z‖ ^ (n + 2) :=
              mul_le_mul_of_nonneg_right ((classC2_bounds hf).1 (by omega))
                (pow_nonneg (norm_nonneg z) _)
          _ = ‖z‖ ^ (n + 2) := one_mul _
          _ ≤ r₂₁ ^ (n + 2) := pow_le_pow_left₀ (norm_nonneg z) hz_norm _
      exact (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hs1).tsum_le_tsum hterm hs1
    have h1r_pos : 0 < 1 - r₂₁ := sub_pos.mpr hr₂₁_ioo.2
    have h1z_pos : 0 < 1 - ‖z‖ := sub_pos.mpr (mem_ball_zero_iff.mp hz_ball)
    have hf_le : ‖f z‖ ≤ r₂₁ / (1 - r₂₁) :=
      hgd.1.2.trans (div_le_div₀ hr₂₁_ioo.1.le hz_norm h1r_pos (by linarith))
    have hdf_le : ‖deriv f z‖ * ‖z‖ ≤ r₂₁ / (1 - r₂₁) ^ 2 := by
      calc ‖deriv f z‖ * ‖z‖
          ≤ (1 / (1 - ‖z‖) ^ 2) * ‖z‖ :=
            mul_le_mul_of_nonneg_right hgd.2.2 (norm_nonneg z)
        _ ≤ (1 / (1 - r₂₁) ^ 2) * r₂₁ :=
            mul_le_mul (div_le_div₀ zero_le_one le_rfl (sq_pos_of_pos h1r_pos)
              (pow_le_pow_left₀ h1r_pos.le (by linarith) 2)) hz_norm (norm_nonneg z) (by positivity)
        _ = r₂₁ / (1 - r₂₁) ^ 2 := by ring
    have hsm := h_sum_M r₂₁ hr₂₁_ioo.1.le hr₂₁_ioo.2
    have hbd := one_half_le_boundaryDistAtZero_of_isClassC2 hf
    dsimp [Q] at hQr₂₁
    linarith
  · obtain ⟨_, hf_eq, hdf_eq, hcoeff_eq⟩ := extremalC2_pos_eval hr₂₁_ioo.1.le hr₂₁_ioo.2
    have htsum_eq :
        (∑' n : ℕ, ‖Complex.taylorCoeffZero extremalC2 (n + 2) * (r₂₁ : ℂ) ^ (n + 2)‖) =
          ∑' n : ℕ, r₂₁ ^ (n + 2) :=
      tsum_congr fun n ↦ hcoeff_eq (n + 2) (by omega)
    rw [hf_eq, hdf_eq, htsum_eq, boundaryDistAtZero_extremalC2,
      h_sum_M r₂₁ hr₂₁_ioo.1.le hr₂₁_ioo.2]
    dsimp [Q] at hQr₂₁
    linarith
  · intro r hr
    have hr_ioo : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨hr₂₁_ioo.1.trans hr.1, hr.2⟩
    obtain ⟨_, hf_eq, hdf_eq, hcoeff_eq⟩ := extremalC2_pos_eval hr_ioo.1.le hr_ioo.2
    have htsum_eq :
        (∑' n : ℕ, ‖Complex.taylorCoeffZero extremalC2 (n + 2) * (r : ℂ) ^ (n + 2)‖) =
          ∑' n : ℕ, r ^ (n + 2) :=
      tsum_congr fun n ↦ hcoeff_eq (n + 2) (by omega)
    rw [hf_eq, hdf_eq, htsum_eq, boundaryDistAtZero_extremalC2,
      h_sum_M r hr_ioo.1.le hr_ioo.2]
    have hQr_pos : 0 < Q r := by
      rw [← hQr₂₁]; exact hQ_mono ⟨hr₂₁_ioo.1.le, hr₂₁_ioo.2⟩ ⟨hr_ioo.1.le, hr_ioo.2⟩ hr.1
    dsimp [Q] at hQr_pos
    linarith

/-- **Theorem 3.3:** for every real `p ≥ 1`, there exists a unique root
`r^*_p ∈ (0, 1)` of
`1 - 3 * r - r ^ p - 2 * r ^ (2 * p) + 3 * r ^ (1 + p) + 2 * r ^ (1 + 2 * p) = 0`,
and for every `f ∈ IsClassC2` and `z ∈ Metric.closedBall (0 : ℂ) r^*_p`,
`‖z‖ + ∑' n : ℕ, ‖Complex.taylorCoeffZero f (n + 2) * z ^ (n + 2)‖ +`
`∑' n : ℕ, ‖Complex.taylorCoeffZero f (n + 2)‖ ^ p * ‖z‖ ^ (p * (n + 2)) ≤ boundaryDistAtZero f`.
The radius `r^*_p` is sharp (attained by `extremalC2` at `r^*_p` and exceeded for every
`r ∈ (r^*_p, 1)`). -/
theorem bohr_power_radius_classC2 {p : ℝ} (hp : 1 ≤ p) :
    ∃! r_p ∈ Set.Ioo (0 : ℝ) 1,
      1 - 3 * r_p - r_p ^ p - 2 * r_p ^ (2 * p) +
        3 * r_p ^ (1 + p) + 2 * r_p ^ (1 + 2 * p) = 0 ∧
      (∀ (f : ℂ → ℂ), IsClassC2 f → ∀ z ∈ Metric.closedBall (0 : ℂ) r_p,
        ‖z‖ + ∑' n : ℕ, ‖Complex.taylorCoeffZero f (n + 2) * z ^ (n + 2)‖ +
          ∑' n : ℕ, ‖Complex.taylorCoeffZero f (n + 2)‖ ^ p *
            ‖z‖ ^ (p * ((n + 2 : ℕ) : ℝ)) ≤ boundaryDistAtZero f) ∧
      (r_p + ∑' n : ℕ, ‖Complex.taylorCoeffZero extremalC2 (n + 2) * (r_p : ℂ) ^ (n + 2)‖ +
        ∑' n : ℕ, ‖Complex.taylorCoeffZero extremalC2 (n + 2)‖ ^ p *
          r_p ^ (p * ((n + 2 : ℕ) : ℝ)) = boundaryDistAtZero extremalC2) ∧
      (∀ (r : ℝ), r ∈ Set.Ioo r_p 1 →
        boundaryDistAtZero extremalC2 <
          r + ∑' n : ℕ, ‖Complex.taylorCoeffZero extremalC2 (n + 2) * (r : ℂ) ^ (n + 2)‖ +
            ∑' n : ℕ, ‖Complex.taylorCoeffZero extremalC2 (n + 2)‖ ^ p *
              r ^ (p * ((n + 2 : ℕ) : ℝ))) := by
  let S₁ : ℝ → ℝ := fun r ↦ ∑' n : ℕ, r ^ ((n + 1 : ℕ) : ℝ)
  let S₂ : ℝ → ℝ := fun r ↦ ∑' n : ℕ, r ^ (p * ((n + 2 : ℕ) : ℝ))
  let H : ℝ → ℝ := fun r ↦ S₁ r + S₂ r - 1 / 2
  have hS₁_props := series_rpow_continuousOn_strictMonoOn
    (c := fun _ : ℕ ↦ (1 : ℝ)) (e := fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ))
    (fun _ ↦ zero_lt_one) (fun _ ↦ by positivity)
    (fun b hb0 hb1 ↦ by
      simpa only [Real.rpow_natCast, one_mul, pow_succ'] using
        (summable_geometric_of_lt_one hb0 hb1).mul_left b)
  have hS₂_props := series_rpow_continuousOn_strictMonoOn
    (c := fun _ : ℕ ↦ (1 : ℝ)) (e := fun n : ℕ ↦ p * ((n + 2 : ℕ) : ℝ))
    (fun _ ↦ zero_lt_one) (fun _ ↦ by positivity)
    (fun b hb0 hb1 ↦ by
      have hbp : b ^ p < 1 := Real.rpow_lt_one hb0 hb1 (by linarith)
      have heq : (fun n : ℕ ↦ (1 : ℝ) * b ^ (p * ((n + 2 : ℕ) : ℝ))) =
          fun n : ℕ ↦ (b ^ p) ^ 2 * (b ^ p) ^ n := funext fun n ↦ by
        rw [one_mul, Real.rpow_mul hb0, Real.rpow_natCast, pow_add, mul_comm]
      rw [heq]
      exact (summable_geometric_of_lt_one (Real.rpow_nonneg hb0 p) hbp).mul_left _)
  have hS₁_eq : ∀ r : ℝ, (∑' n : ℕ, (1 : ℝ) * r ^ ((n + 1 : ℕ) : ℝ)) = S₁ r := fun r ↦ by
    simp [S₁]
  have hS₂_eq : ∀ r : ℝ, (∑' n : ℕ, (1 : ℝ) * r ^ (p * ((n + 2 : ℕ) : ℝ))) = S₂ r := fun r ↦ by
    simp [S₂]
  have hH_cont : ContinuousOn H (Set.Ico 0 1) :=
    ((hS₁_props.1.congr fun r _ ↦ (hS₁_eq r).symm).add
      (hS₂_props.1.congr fun r _ ↦ (hS₂_eq r).symm)).sub continuousOn_const
  have hH_mono : StrictMonoOn H (Set.Ico 0 1) := fun r₁ hr₁ r₂ hr₂ hlt ↦ by
    dsimp [H]
    have h1 : S₁ r₁ < S₁ r₂ := by
      have h := hS₁_props.2 hr₁ hr₂ hlt
      simpa only [hS₁_eq] using h
    have h2 : S₂ r₁ < S₂ r₂ := by
      have h := hS₂_props.2 hr₁ hr₂ hlt
      simpa only [hS₂_eq] using h
    linarith
  have hH0 : H 0 < 0 := by
    have h1 : S₁ 0 = 0 := by
      have h0 : ∀ n : ℕ, (0 : ℝ) ^ ((n + 1 : ℕ) : ℝ) = 0 := fun n ↦
        Real.zero_rpow (by positivity)
      dsimp [S₁]; simp_rw [h0, tsum_zero]
    have h2 : S₂ 0 = 0 := by
      have h0 : ∀ n : ℕ, (0 : ℝ) ^ (p * ((n + 2 : ℕ) : ℝ)) = 0 := fun n ↦
        Real.zero_rpow (by positivity)
      dsimp [S₂]; simp_rw [h0, tsum_zero]
    dsimp [H]; rw [h1, h2]; norm_num
  have hH_half : 0 < H (1 / 2) := by
    have h2_pos : 0 < S₂ (1 / 2) := by
      have h0 : S₂ 0 < S₂ (1 / 2) := by
        have h := hS₂_props.2 ⟨le_rfl, zero_lt_one⟩ ⟨by norm_num, by norm_num⟩
          (by norm_num : (0 : ℝ) < 1 / 2)
        simpa only [hS₂_eq] using h
      have h20 : S₂ 0 = 0 := by
        have hz : ∀ n : ℕ, (0 : ℝ) ^ (p * ((n + 2 : ℕ) : ℝ)) = 0 := fun n ↦
          Real.zero_rpow (by positivity)
        dsimp [S₂]; simp_rw [hz, tsum_zero]
      linarith
    have hS₁_half : S₁ (1 / 2) = 1 := by
      dsimp [S₁]
      simp only [Real.rpow_natCast, pow_succ', tsum_mul_left]
      rw [(hasSum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).tsum_eq]
      norm_num
    dsimp [H]; linarith
  obtain ⟨⟨r_p, ⟨hrp_ioo, hHrp⟩, hrp_uniq⟩, _⟩ :=
    existsUnique_root_Ioo_of_strictMonoOn (by norm_num) (by norm_num) hH_cont hH_mono hH0 hH_half
  have hS_closed : ∀ r : ℝ, 0 < r → r < 1 →
      S₁ r = r + r ^ 2 / (1 - r) ∧ S₂ r = (r ^ p) ^ 2 / (1 - r ^ p) := by
    intro r hr0 hr1
    have h1r : 1 - r ≠ 0 := sub_ne_zero.mpr hr1.ne'
    have hrp_lt : r ^ p < 1 := Real.rpow_lt_one hr0.le hr1 (by linarith)
    have h1rp : 1 - r ^ p ≠ 0 := sub_ne_zero.mpr hrp_lt.ne'
    refine ⟨?_, ?_⟩
    · dsimp [S₁]
      simp only [Real.rpow_natCast, pow_succ', tsum_mul_left]
      rw [(hasSum_geometric_of_lt_one hr0.le hr1).tsum_eq]
      field_simp [h1r]; ring
    · dsimp [S₂]
      have heq : (fun n : ℕ ↦ r ^ (p * ((n + 2 : ℕ) : ℝ))) =
          fun n : ℕ ↦ (r ^ p) ^ 2 * (r ^ p) ^ n := funext fun n ↦ by
        rw [Real.rpow_mul hr0.le, Real.rpow_natCast, pow_add, mul_comm]
      rw [heq, tsum_mul_left,
        (hasSum_geometric_of_lt_one (Real.rpow_nonneg hr0.le p) hrp_lt).tsum_eq, div_eq_mul_inv]
  have hpoly_iff : ∀ r : ℝ, 0 < r → r < 1 →
      (1 - 3 * r - r ^ p - 2 * r ^ (2 * p) + 3 * r ^ (1 + p) + 2 * r ^ (1 + 2 * p) = 0 ↔
        H r = 0) := by
    intro r hr0 hr1
    have h1r : 1 - r ≠ 0 := sub_ne_zero.mpr hr1.ne'
    have hrp_lt : r ^ p < 1 := Real.rpow_lt_one hr0.le hr1 (by linarith)
    have h1rp : 1 - r ^ p ≠ 0 := sub_ne_zero.mpr hrp_lt.ne'
    obtain ⟨hs1, hs2⟩ := hS_closed r hr0 hr1
    have hr2p : r ^ (2 * p) = (r ^ p) ^ 2 := by
      rw [mul_comm, Real.rpow_mul hr0.le, Real.rpow_two]
    have hr1p : r ^ (1 + p) = r * r ^ p := by rw [Real.rpow_add hr0, Real.rpow_one]
    have hr12p : r ^ (1 + 2 * p) = r * (r ^ p) ^ 2 := by
      rw [Real.rpow_add hr0, Real.rpow_one, hr2p]
    have h_id : 1 - 3 * r - r ^ p - 2 * r ^ (2 * p) + 3 * r ^ (1 + p) + 2 * r ^ (1 + 2 * p) =
        -2 * (1 - r) * (1 - r ^ p) * H r := by
      dsimp [H]
      rw [hs1, hs2, hr2p, hr1p, hr12p]
      field_simp [h1r, h1rp]
      ring
    rw [h_id, mul_eq_zero]
    constructor
    · rintro (h | h)
      · exfalso; exact mul_ne_zero (mul_ne_zero (by norm_num) h1r) h1rp h
      · exact h
    · intro h; right; exact h
  have h_sum_H : ∀ r : ℝ, 0 ≤ r → r < 1 →
      r + (∑' n : ℕ, r ^ (n + 2)) + (∑' n : ℕ, r ^ (p * ((n + 2 : ℕ) : ℝ))) - 1 / 2 = H r := by
    intro r hr0 hr1
    have h1 : r + (∑' n : ℕ, r ^ (n + 2)) = S₁ r := by
      have hhas : HasSum (fun n : ℕ ↦ r ^ (n + 1)) (∑' n : ℕ, r ^ (n + 1)) := by
        have hmul := (hasSum_geometric_of_lt_one hr0 hr1).mul_left r
        have heq : (fun n : ℕ ↦ r * r ^ n) = fun n : ℕ ↦ r ^ (n + 1) :=
          funext fun n ↦ (pow_succ' r n).symm
        rw [heq] at hmul
        exact hmul.summable.hasSum
      have hshift := (hasSum_nat_add_iff' 1).mpr hhas
      simp only [Finset.sum_range_one, zero_add, pow_one] at hshift
      have hS₁_nat : S₁ r = ∑' n : ℕ, r ^ (n + 1) := by
        dsimp [S₁]; simp only [Real.rpow_natCast]
      rw [hshift.tsum_eq, hS₁_nat]
      ring
    dsimp [H, S₂] at h1 ⊢
    linarith
  refine ⟨r_p, ⟨hrp_ioo, (hpoly_iff r_p hrp_ioo.1 hrp_ioo.2).mpr hHrp, ?_, ?_, ?_⟩,
    fun r₂ ⟨hr₂_ioo, hpoly₂, _⟩ ↦
      hrp_uniq r₂ ⟨hr₂_ioo, (hpoly_iff r₂ hr₂_ioo.1 hr₂_ioo.2).mp hpoly₂⟩⟩
  · intro f hf z hz_cb
    have hz_norm : ‖z‖ ≤ r_p := mem_closedBall_zero_iff.mp hz_cb
    have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 :=
      mem_ball_zero_iff.mpr (hz_norm.trans_lt hrp_ioo.2)
    have htail1 : (∑' n : ℕ, ‖Complex.taylorCoeffZero f (n + 2) * z ^ (n + 2)‖) ≤
        ∑' n : ℕ, r_p ^ (n + 2) := by
      have hs1 : Summable (fun n : ℕ ↦ r_p ^ (n + 2)) := by
        simpa [pow_add] using
          (summable_geometric_of_lt_one hrp_ioo.1.le hrp_ioo.2).mul_right (r_p ^ 2)
      have hterm : ∀ n : ℕ,
          ‖Complex.taylorCoeffZero f (n + 2) * z ^ (n + 2)‖ ≤ r_p ^ (n + 2) := fun n ↦ by
        rw [norm_mul, norm_pow]
        calc ‖Complex.taylorCoeffZero f (n + 2)‖ * ‖z‖ ^ (n + 2)
            ≤ 1 * ‖z‖ ^ (n + 2) :=
              mul_le_mul_of_nonneg_right ((classC2_bounds hf).1 (by omega))
                (pow_nonneg (norm_nonneg z) _)
          _ = ‖z‖ ^ (n + 2) := one_mul _
          _ ≤ r_p ^ (n + 2) := pow_le_pow_left₀ (norm_nonneg z) hz_norm _
      exact (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hs1).tsum_le_tsum hterm hs1
    have htail2 : (∑' n : ℕ, ‖Complex.taylorCoeffZero f (n + 2)‖ ^ p *
        ‖z‖ ^ (p * ((n + 2 : ℕ) : ℝ))) ≤
          ∑' n : ℕ, r_p ^ (p * ((n + 2 : ℕ) : ℝ)) := by
      have hs2' : Summable (fun n : ℕ ↦ r_p ^ (p * ((n + 2 : ℕ) : ℝ))) := by
        have hrpp : r_p ^ p < 1 := Real.rpow_lt_one hrp_ioo.1.le hrp_ioo.2 (by linarith)
        have heq : (fun n : ℕ ↦ r_p ^ (p * ((n + 2 : ℕ) : ℝ))) =
            fun n : ℕ ↦ (r_p ^ p) ^ 2 * (r_p ^ p) ^ n := funext fun n ↦ by
          rw [Real.rpow_mul hrp_ioo.1.le, Real.rpow_natCast, pow_add, mul_comm]
        rw [heq]
        exact (summable_geometric_of_lt_one (Real.rpow_nonneg hrp_ioo.1.le p) hrpp).mul_left _
      have hterm : ∀ n : ℕ,
          ‖Complex.taylorCoeffZero f (n + 2)‖ ^ p * ‖z‖ ^ (p * ((n + 2 : ℕ) : ℝ)) ≤
            r_p ^ (p * ((n + 2 : ℕ) : ℝ)) := fun n ↦ by
        have hc1 : ‖Complex.taylorCoeffZero f (n + 2)‖ ^ p ≤ 1 := by
          calc ‖Complex.taylorCoeffZero f (n + 2)‖ ^ p
              ≤ (1 : ℝ) ^ p :=
                Real.rpow_le_rpow (norm_nonneg _) ((classC2_bounds hf).1 (by omega)) (by linarith)
            _ = 1 := Real.one_rpow p
        calc ‖Complex.taylorCoeffZero f (n + 2)‖ ^ p * ‖z‖ ^ (p * ((n + 2 : ℕ) : ℝ))
            ≤ 1 * ‖z‖ ^ (p * ((n + 2 : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_right hc1 (Real.rpow_nonneg (norm_nonneg z) _)
          _ = ‖z‖ ^ (p * ((n + 2 : ℕ) : ℝ)) := one_mul _
          _ ≤ r_p ^ (p * ((n + 2 : ℕ) : ℝ)) :=
              Real.rpow_le_rpow (norm_nonneg z) hz_norm (by positivity)
      exact (Summable.of_nonneg_of_le (fun _ ↦ by positivity) hterm hs2').tsum_le_tsum hterm hs2'
    have hsm := h_sum_H r_p hrp_ioo.1.le hrp_ioo.2
    have hbd := one_half_le_boundaryDistAtZero_of_isClassC2 hf
    linarith
  · obtain ⟨_, _, _, hcoeff_eq⟩ := extremalC2_pos_eval hrp_ioo.1.le hrp_ioo.2
    have htsum1 :
        (∑' n : ℕ, ‖Complex.taylorCoeffZero extremalC2 (n + 2) * (r_p : ℂ) ^ (n + 2)‖) =
          ∑' n : ℕ, r_p ^ (n + 2) := tsum_congr fun n ↦ hcoeff_eq (n + 2) (by omega)
    have htsum2 :
        (∑' n : ℕ, ‖Complex.taylorCoeffZero extremalC2 (n + 2)‖ ^ p *
          r_p ^ (p * ((n + 2 : ℕ) : ℝ))) =
          ∑' n : ℕ, r_p ^ (p * ((n + 2 : ℕ) : ℝ)) := by
      refine tsum_congr fun n ↦ ?_
      rw [taylorCoeffZero_extremalC2 (n + 2)]
      simp [Real.one_rpow]
    rw [htsum1, htsum2, boundaryDistAtZero_extremalC2]
    have hsm := h_sum_H r_p hrp_ioo.1.le hrp_ioo.2
    linarith
  · intro r hr
    have hr_ioo : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨hrp_ioo.1.trans hr.1, hr.2⟩
    obtain ⟨_, _, _, hcoeff_eq⟩ := extremalC2_pos_eval hr_ioo.1.le hr_ioo.2
    have htsum1 :
        (∑' n : ℕ, ‖Complex.taylorCoeffZero extremalC2 (n + 2) * (r : ℂ) ^ (n + 2)‖) =
          ∑' n : ℕ, r ^ (n + 2) := tsum_congr fun n ↦ hcoeff_eq (n + 2) (by omega)
    have htsum2 :
        (∑' n : ℕ, ‖Complex.taylorCoeffZero extremalC2 (n + 2)‖ ^ p *
          r ^ (p * ((n + 2 : ℕ) : ℝ))) =
          ∑' n : ℕ, r ^ (p * ((n + 2 : ℕ) : ℝ)) := by
      refine tsum_congr fun n ↦ ?_
      rw [taylorCoeffZero_extremalC2 (n + 2)]
      simp [Real.one_rpow]
    rw [htsum1, htsum2, boundaryDistAtZero_extremalC2]
    have hHr_pos : 0 < H r := by
      rw [← hHrp]; exact hH_mono ⟨hrp_ioo.1.le, hrp_ioo.2⟩ ⟨hr_ioo.1.le, hr_ioo.2⟩ hr.1
    have hsm := h_sum_H r hr_ioo.1.le hr_ioo.2
    linarith

/-- **Theorem 3.4:** for every integer `N ≥ 2`, there exists a unique root
`r^*_{1,N} ∈ (0, 1)` of `3 * r + 2 * r ^ N - 1 = 0`, and for every `f ∈ IsClassC2` and
`z ∈ Metric.closedBall (0 : ℂ) r^*_{1,N}`,
`‖f z‖ + ∑' n : ℕ, ‖Complex.taylorCoeffZero f (n + N) * z ^ (n + N)‖ ≤ boundaryDistAtZero f`.
The radius `r^*_{1,N}` is sharp (attained by `extremalC2` at `r^*_{1,N}` and exceeded for every
`r ∈ (r^*_{1,N}, 1)`). -/
theorem rogosinski_radius_classC2 {N : ℕ} (hN : 2 ≤ N) :
    ∃! r₁N ∈ Set.Ioo (0 : ℝ) 1,
      3 * r₁N + 2 * r₁N ^ N - 1 = 0 ∧
      (∀ (f : ℂ → ℂ), IsClassC2 f → ∀ z ∈ Metric.closedBall (0 : ℂ) r₁N,
        ‖f z‖ + ∑' n : ℕ, ‖Complex.taylorCoeffZero f (n + N) * z ^ (n + N)‖ ≤
          boundaryDistAtZero f) ∧
      (‖extremalC2 (r₁N : ℂ)‖ +
        ∑' n : ℕ, ‖Complex.taylorCoeffZero extremalC2 (n + N) * (r₁N : ℂ) ^ (n + N)‖ =
          boundaryDistAtZero extremalC2) ∧
      (∀ (r : ℝ), r ∈ Set.Ioo r₁N 1 →
        boundaryDistAtZero extremalC2 <
          ‖extremalC2 (r : ℂ)‖ +
            ∑' n : ℕ, ‖Complex.taylorCoeffZero extremalC2 (n + N) * (r : ℂ) ^ (n + N)‖) := by
  let R : ℝ → ℝ := fun r ↦ 3 * r + 2 * r ^ N - 1
  have hR_cont : ContinuousOn R (Set.Ico 0 1) :=
    ((continuousOn_const.mul continuousOn_id).add
      (continuousOn_const.mul (continuousOn_id.pow N))).sub continuousOn_const
  have hR_mono : StrictMonoOn R (Set.Ico 0 1) := fun r₁ hr₁ r₂ hr₂ hlt ↦ by
    dsimp [R]
    have hp := pow_lt_pow_left₀ hlt hr₁.1 (by omega : N ≠ 0)
    linarith
  have hR0 : R 0 < 0 := by dsimp [R]; simp [zero_pow (by omega : N ≠ 0)]
  have hR_half : 0 < R (1 / 2) := by
    dsimp [R]
    have hp : (0 : ℝ) < (1 / 2 : ℝ) ^ N := by positivity
    linarith
  obtain ⟨⟨r₁N, ⟨hr₁N_ioo, hRr₁N⟩, hr₁N_uniq⟩, _⟩ :=
    existsUnique_root_Ioo_of_strictMonoOn (by norm_num) (by norm_num) hR_cont hR_mono hR0 hR_half
  have h_sum_R : ∀ r : ℝ, 0 ≤ r → r < 1 →
      r / (1 - r) + (∑' n : ℕ, r ^ (n + N)) - 1 / 2 = R r / (2 * (1 - r)) := by
    intro r hr0 hr1
    have h1r : 1 - r ≠ 0 := sub_ne_zero.mpr hr1.ne'
    have htail : (∑' n : ℕ, r ^ (n + N)) = r ^ N / (1 - r) := by
      have heq : (fun n : ℕ ↦ r ^ (n + N)) = fun n : ℕ ↦ r ^ N * r ^ n :=
        funext fun n ↦ by rw [pow_add, mul_comm]
      rw [heq, tsum_mul_left, (hasSum_geometric_of_lt_one hr0 hr1).tsum_eq, div_eq_mul_inv]
    rw [htail]
    dsimp [R]
    field_simp [h1r]
    ring
  refine ⟨r₁N, ⟨hr₁N_ioo, hRr₁N, ?_, ?_, ?_⟩,
    fun r₂ ⟨hr₂_ioo, hRr₂, _⟩ ↦ hr₁N_uniq r₂ ⟨hr₂_ioo, hRr₂⟩⟩
  · intro f hf z hz_cb
    have hz_norm : ‖z‖ ≤ r₁N := mem_closedBall_zero_iff.mp hz_cb
    have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 :=
      mem_ball_zero_iff.mpr (hz_norm.trans_lt hr₁N_ioo.2)
    have hgd := (classC2_bounds hf).2 hz_ball
    have h1r_pos : 0 < 1 - r₁N := sub_pos.mpr hr₁N_ioo.2
    have hf_le : ‖f z‖ ≤ r₁N / (1 - r₁N) :=
      hgd.1.2.trans (div_le_div₀ hr₁N_ioo.1.le hz_norm h1r_pos (by linarith))
    have htail : (∑' n : ℕ, ‖Complex.taylorCoeffZero f (n + N) * z ^ (n + N)‖) ≤
        ∑' n : ℕ, r₁N ^ (n + N) := by
      have hs1 : Summable (fun n : ℕ ↦ r₁N ^ (n + N)) := by
        simpa [pow_add] using
          (summable_geometric_of_lt_one hr₁N_ioo.1.le hr₁N_ioo.2).mul_right (r₁N ^ N)
      have hterm : ∀ n : ℕ,
          ‖Complex.taylorCoeffZero f (n + N) * z ^ (n + N)‖ ≤ r₁N ^ (n + N) := fun n ↦ by
        rw [norm_mul, norm_pow]
        calc ‖Complex.taylorCoeffZero f (n + N)‖ * ‖z‖ ^ (n + N)
            ≤ 1 * ‖z‖ ^ (n + N) :=
              mul_le_mul_of_nonneg_right ((classC2_bounds hf).1 (by omega))
                (pow_nonneg (norm_nonneg z) _)
          _ = ‖z‖ ^ (n + N) := one_mul _
          _ ≤ r₁N ^ (n + N) := pow_le_pow_left₀ (norm_nonneg z) hz_norm _
      exact (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hs1).tsum_le_tsum hterm hs1
    have hsm := h_sum_R r₁N hr₁N_ioo.1.le hr₁N_ioo.2
    rw [hRr₁N, zero_div, sub_eq_zero] at hsm
    have hbd := one_half_le_boundaryDistAtZero_of_isClassC2 hf
    linarith
  · obtain ⟨_, hf_eq, _, hcoeff_eq⟩ := extremalC2_pos_eval hr₁N_ioo.1.le hr₁N_ioo.2
    have htsum_eq :
        (∑' n : ℕ, ‖Complex.taylorCoeffZero extremalC2 (n + N) * (r₁N : ℂ) ^ (n + N)‖) =
          ∑' n : ℕ, r₁N ^ (n + N) := tsum_congr fun n ↦ hcoeff_eq (n + N) (by omega)
    rw [hf_eq, htsum_eq, boundaryDistAtZero_extremalC2]
    have hsm := h_sum_R r₁N hr₁N_ioo.1.le hr₁N_ioo.2
    rw [hRr₁N, zero_div, sub_eq_zero] at hsm
    exact hsm
  · intro r hr
    have hr_ioo : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨hr₁N_ioo.1.trans hr.1, hr.2⟩
    obtain ⟨_, hf_eq, _, hcoeff_eq⟩ := extremalC2_pos_eval hr_ioo.1.le hr_ioo.2
    have htsum_eq :
        (∑' n : ℕ, ‖Complex.taylorCoeffZero extremalC2 (n + N) * (r : ℂ) ^ (n + N)‖) =
          ∑' n : ℕ, r ^ (n + N) := tsum_congr fun n ↦ hcoeff_eq (n + N) (by omega)
    rw [hf_eq, htsum_eq, boundaryDistAtZero_extremalC2]
    have hRr_pos : 0 < R r := by
      rw [← hRr₁N]; exact hR_mono ⟨hr₁N_ioo.1.le, hr₁N_ioo.2⟩ ⟨hr_ioo.1.le, hr_ioo.2⟩ hr.1
    have hsm := h_sum_R r hr_ioo.1.le hr_ioo.2
    have hdiv_pos : 0 < R r / (2 * (1 - r)) :=
      div_pos hRr_pos (mul_pos two_pos (sub_pos.mpr hr_ioo.2))
    linarith

/-- **Theorem 3.5:** for every integer `N ≥ 2`, there exists a
unique root `r^*_{2,N} ∈ (0, 1)` of `1 - 2 * r - r ^ 2 - 2 * r ^ N + 2 * r ^ (1 + N) = 0`,
and for every `f ∈ IsClassC2` and `z ∈ Metric.closedBall (0 : ℂ) r^*_{2,N}`,
`‖f z‖ ^ 2 + ∑' n : ℕ, ‖Complex.taylorCoeffZero f (n + N) * z ^ (n + N)‖ ≤ boundaryDistAtZero f`.
The radius `r^*_{2,N}` is sharp (attained by `extremalC2` at `r^*_{2,N}` and exceeded for every
`r ∈ (r^*_{2,N}, 1)`). -/
theorem bohr_rogosinski_sq_radius_classC2 {N : ℕ} (hN : 2 ≤ N) :
    ∃! r₂N ∈ Set.Ioo (0 : ℝ) 1,
      1 - 2 * r₂N - r₂N ^ 2 - 2 * r₂N ^ N + 2 * r₂N ^ (1 + N) = 0 ∧
      (∀ (f : ℂ → ℂ), IsClassC2 f → ∀ z ∈ Metric.closedBall (0 : ℂ) r₂N,
        ‖f z‖ ^ 2 + ∑' n : ℕ, ‖Complex.taylorCoeffZero f (n + N) * z ^ (n + N)‖ ≤
          boundaryDistAtZero f) ∧
      (‖extremalC2 (r₂N : ℂ)‖ ^ 2 +
        ∑' n : ℕ, ‖Complex.taylorCoeffZero extremalC2 (n + N) * (r₂N : ℂ) ^ (n + N)‖ =
          boundaryDistAtZero extremalC2) ∧
      (∀ (r : ℝ), r ∈ Set.Ioo r₂N 1 →
        boundaryDistAtZero extremalC2 <
          ‖extremalC2 (r : ℂ)‖ ^ 2 +
            ∑' n : ℕ, ‖Complex.taylorCoeffZero extremalC2 (n + N) * (r : ℂ) ^ (n + N)‖) := by
  let H : ℝ → ℝ := fun r ↦ (r / (1 - r)) ^ 2 + r ^ N / (1 - r) - 1 / 2
  have hH_cont : ContinuousOn H (Set.Ico 0 1) :=
    (((continuousOn_id.div (continuousOn_const.sub continuousOn_id)
        (fun (r : ℝ) (hr : r ∈ Set.Ico (0 : ℝ) 1) ↦ sub_ne_zero.mpr hr.2.ne')).pow 2).add
      ((continuousOn_id.pow N).div (continuousOn_const.sub continuousOn_id)
        (fun (r : ℝ) (hr : r ∈ Set.Ico (0 : ℝ) 1) ↦ sub_ne_zero.mpr hr.2.ne'))).sub
      continuousOn_const
  have hH_mono : StrictMonoOn H (Set.Ico 0 1) := by
    intro r₁ hr₁ r₂ hr₂ hlt
    have h1r₁ : 0 < 1 - r₁ := sub_pos.mpr hr₁.2
    have h1r₂ : 0 < 1 - r₂ := sub_pos.mpr hr₂.2
    have hq : r₁ / (1 - r₁) < r₂ / (1 - r₂) := by
      rw [div_lt_div_iff₀ h1r₁ h1r₂]; nlinarith
    have hq_sq : (r₁ / (1 - r₁)) ^ 2 < (r₂ / (1 - r₂)) ^ 2 :=
      pow_lt_pow_left₀ hq (div_nonneg hr₁.1 h1r₁.le) two_ne_zero
    have hN_lt : r₁ ^ N / (1 - r₁) < r₂ ^ N / (1 - r₂) := by
      rw [div_lt_div_iff₀ h1r₁ h1r₂]
      have hp := pow_lt_pow_left₀ hlt hr₁.1 (by omega : N ≠ 0)
      nlinarith [pow_nonneg hr₁.1 N, pow_nonneg hr₂.1 N]
    dsimp [H]; linarith
  have hH0 : H 0 < 0 := by dsimp [H]; simp [zero_pow (by omega : N ≠ 0)]
  have hH_half : 0 < H (1 / 2) := by
    dsimp [H]
    have hp : (0 : ℝ) < (1 / 2 : ℝ) ^ N := by positivity
    norm_num; linarith
  obtain ⟨⟨r₂N, ⟨hr₂N_ioo, hHr₂N⟩, hr₂N_uniq⟩, _⟩ :=
    existsUnique_root_Ioo_of_strictMonoOn (by norm_num) (by norm_num) hH_cont hH_mono hH0 hH_half
  have hpoly_iff : ∀ r : ℝ, 0 < r → r < 1 →
      (1 - 2 * r - r ^ 2 - 2 * r ^ N + 2 * r ^ (1 + N) = 0 ↔ H r = 0) := by
    intro r _ hr1
    have h1r : 1 - r ≠ 0 := sub_ne_zero.mpr hr1.ne'
    have h_id : 1 - 2 * r - r ^ 2 - 2 * r ^ N + 2 * r ^ (1 + N) =
        -2 * (1 - r) ^ 2 * H r := by
      dsimp [H]
      rw [pow_add, pow_one]
      field_simp [h1r]
      ring
    rw [h_id, mul_eq_zero]
    constructor
    · rintro (h | h)
      · exfalso; exact mul_ne_zero (by norm_num) (pow_ne_zero 2 h1r) h
      · exact h
    · intro h; right; exact h
  have h_sum_H : ∀ r : ℝ, 0 ≤ r → r < 1 →
      (r / (1 - r)) ^ 2 + (∑' n : ℕ, r ^ (n + N)) - 1 / 2 = H r := by
    intro r hr0 hr1
    have htail : (∑' n : ℕ, r ^ (n + N)) = r ^ N / (1 - r) := by
      have heq : (fun n : ℕ ↦ r ^ (n + N)) = fun n : ℕ ↦ r ^ N * r ^ n :=
        funext fun n ↦ by rw [pow_add, mul_comm]
      rw [heq, tsum_mul_left, (hasSum_geometric_of_lt_one hr0 hr1).tsum_eq, div_eq_mul_inv]
    dsimp [H]; linarith
  refine ⟨r₂N, ⟨hr₂N_ioo, (hpoly_iff r₂N hr₂N_ioo.1 hr₂N_ioo.2).mpr hHr₂N, ?_, ?_, ?_⟩,
    fun r₂ ⟨hr₂_ioo, hpoly₂, _⟩ ↦
      hr₂N_uniq r₂ ⟨hr₂_ioo, (hpoly_iff r₂ hr₂_ioo.1 hr₂_ioo.2).mp hpoly₂⟩⟩
  · intro f hf z hz_cb
    have hz_norm : ‖z‖ ≤ r₂N := mem_closedBall_zero_iff.mp hz_cb
    have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 :=
      mem_ball_zero_iff.mpr (hz_norm.trans_lt hr₂N_ioo.2)
    have hgd := (classC2_bounds hf).2 hz_ball
    have h1r_pos : 0 < 1 - r₂N := sub_pos.mpr hr₂N_ioo.2
    have hf_le : ‖f z‖ ≤ r₂N / (1 - r₂N) :=
      hgd.1.2.trans (div_le_div₀ hr₂N_ioo.1.le hz_norm h1r_pos (by linarith))
    have hfsq_le : ‖f z‖ ^ 2 ≤ (r₂N / (1 - r₂N)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hf_le 2
    have htail : (∑' n : ℕ, ‖Complex.taylorCoeffZero f (n + N) * z ^ (n + N)‖) ≤
        ∑' n : ℕ, r₂N ^ (n + N) := by
      have hs1 : Summable (fun n : ℕ ↦ r₂N ^ (n + N)) := by
        simpa [pow_add] using
          (summable_geometric_of_lt_one hr₂N_ioo.1.le hr₂N_ioo.2).mul_right (r₂N ^ N)
      have hterm : ∀ n : ℕ,
          ‖Complex.taylorCoeffZero f (n + N) * z ^ (n + N)‖ ≤ r₂N ^ (n + N) := fun n ↦ by
        rw [norm_mul, norm_pow]
        calc ‖Complex.taylorCoeffZero f (n + N)‖ * ‖z‖ ^ (n + N)
            ≤ 1 * ‖z‖ ^ (n + N) :=
              mul_le_mul_of_nonneg_right ((classC2_bounds hf).1 (by omega))
                (pow_nonneg (norm_nonneg z) _)
          _ = ‖z‖ ^ (n + N) := one_mul _
          _ ≤ r₂N ^ (n + N) := pow_le_pow_left₀ (norm_nonneg z) hz_norm _
      exact (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hs1).tsum_le_tsum hterm hs1
    have hsm := h_sum_H r₂N hr₂N_ioo.1.le hr₂N_ioo.2
    have hbd := one_half_le_boundaryDistAtZero_of_isClassC2 hf
    linarith
  · obtain ⟨_, hf_eq, _, hcoeff_eq⟩ := extremalC2_pos_eval hr₂N_ioo.1.le hr₂N_ioo.2
    have htsum_eq :
        (∑' n : ℕ, ‖Complex.taylorCoeffZero extremalC2 (n + N) * (r₂N : ℂ) ^ (n + N)‖) =
          ∑' n : ℕ, r₂N ^ (n + N) := tsum_congr fun n ↦ hcoeff_eq (n + N) (by omega)
    rw [hf_eq, htsum_eq, boundaryDistAtZero_extremalC2]
    have hsm := h_sum_H r₂N hr₂N_ioo.1.le hr₂N_ioo.2
    linarith
  · intro r hr
    have hr_ioo : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨hr₂N_ioo.1.trans hr.1, hr.2⟩
    obtain ⟨_, hf_eq, _, hcoeff_eq⟩ := extremalC2_pos_eval hr_ioo.1.le hr_ioo.2
    have htsum_eq :
        (∑' n : ℕ, ‖Complex.taylorCoeffZero extremalC2 (n + N) * (r : ℂ) ^ (n + N)‖) =
          ∑' n : ℕ, r ^ (n + N) := tsum_congr fun n ↦ hcoeff_eq (n + N) (by omega)
    rw [hf_eq, htsum_eq, boundaryDistAtZero_extremalC2]
    have hHr_pos : 0 < H r := by
      rw [← hHr₂N]; exact hH_mono ⟨hr₂N_ioo.1.le, hr₂N_ioo.2⟩ ⟨hr_ioo.1.le, hr_ioo.2⟩ hr.1
    have hsm := h_sum_H r hr_ioo.1.le hr_ioo.2
    linarith

end ClassC2Radii

end Papers.arxiv_2605_22930
