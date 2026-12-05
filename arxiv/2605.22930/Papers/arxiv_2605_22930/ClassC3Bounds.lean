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

public import Papers.arxiv_2605_22930.ClassC2

import PaperLib.Analysis.UnivalentFunctions.Nunokawa
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn

/-!
# Coefficient, Upper Growth/Distortion, and Extremal Bounds for $\mathcal{C}_3$

Formalizes the foundational estimates and extremal witness of Section 4 of `arXiv:2605.22930`:
- Second half of Marx–Strohhäcker (`re_dslope_gt_half_of_isConvexAnalytic`):
  `1 / 2 < (dslope g₁ 0 z).re` for `g₁ ∈ Complex.IsConvexAnalytic`.
- Inclusion `IsClassC3.isClassC2` and univalence `IsClassC3.isSchlicht`.
- Lemma 4.1 (`\label{lm3}`, `classC3_taylorCoeff_bound`): sharp Taylor coefficient bound
  `‖Complex.taylorCoeffZero f n‖ ≤ 2 / 3 + 1 / (3 * n ^ 2)` for `f ∈ IsClassC3`.
- Dilogarithm integrals `posDilogReal` ($\int_0^r \frac{\log(1+t)}{t}\,dt$) and `negDilogReal`
  ($-\int_0^r \frac{\log(1-t)}{t}\,dt$), together with their derivatives, power series, and
  Euler-zeta boundary values.
- Upper growth and distortion bounds (`classC3_upper_growth_and_distortion`, upper halves of
  Lemma 4.2 `\label{lm4}`).
- Extremal function $f_3(z) = \frac{2z}{3(1-z)} - \frac{1}{3}\int_0^z \frac{\log(1-\zeta)}{\zeta}
  \,d\zeta$ (`extremalC3`, `isClassC3_extremalC3`, `taylorCoeffZero_extremalC3`, and exact
  boundary distance `boundaryDistAtZero_extremalC3 : boundaryDistAtZero extremalC3 =
  1 / 3 + Real.pi ^ 2 / 36`).
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped Interval Real

namespace Papers.arxiv_2605_22930

/-! ### Marx–Strohhäcker difference-quotient bound and $\mathcal{C}_3 \subseteq \mathcal{C}_2$ -/

section ClassC3Inclusion

/-- **Marx–Strohhäcker difference-quotient bound:** for every normalized convex analytic
function `g₁ ∈ Complex.IsConvexAnalytic` and every `z ∈ Metric.ball (0 : ℂ) 1`,
`(1 / 2 : ℝ) < (dslope g₁ 0 z).re`. -/
theorem re_dslope_gt_half_of_isConvexAnalytic {g₁ : ℂ → ℂ}
    (hg₁ : Complex.IsConvexAnalytic g₁) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (1 / 2 : ℝ) < (dslope g₁ 0 z).re := by
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hg₁_diff : DifferentiableOn ℂ g₁ (Metric.ball 0 1) :=
    hg₁.isNormalizedAnalytic.differentiableOn
  have hds_diff : DifferentiableOn ℂ (dslope g₁ 0) (Metric.ball 0 1) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds h0_mem)).mpr hg₁_diff
  let η : ℂ → ℂ := fun w ↦ 1 - (dslope g₁ 0 w)⁻¹
  have hη_diff : DifferentiableOn ℂ η (Metric.ball 0 1) :=
    (differentiableOn_const 1).sub
      (hds_diff.inv (fun _ hw ↦ hg₁.isSchlicht.dslope_ne_zero hw))
  have hη0 : η 0 = 0 := by
    simp [η, dslope_same, hg₁.isNormalizedAnalytic.deriv_zero]
  have hη_lt_one : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖η w‖ < 1 := by
    by_contra hnot
    push Not at hnot
    obtain ⟨w₁, hw₁_ball, hw₁_ge⟩ := hnot
    let S : Set ℝ := {r : ℝ | 0 ≤ r ∧ r < 1 ∧ ∃ w ∈ Metric.closedBall (0 : ℂ) r, 1 ≤ ‖η w‖}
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
      have hcont0 : ContinuousAt (fun u : ℂ ↦ ‖η u‖) 0 :=
        (hη_diff.differentiableAt (isOpen_ball.mem_nhds h0_mem)).continuousAt.norm
      obtain ⟨δ, hδ_pos, hδ_sub⟩ :=
        Metric.continuousAt_iff.mp hcont0 (1 / 2) (by norm_num)
      have hle_min : min (1 / 2) (δ / 2) ≤ r₀ := by
        refine le_csInf hS_ne fun r hr ↦ ?_
        by_contra hr_lt
        have hr_lt' : r < min (1 / 2) (δ / 2) := lt_of_not_ge hr_lt
        obtain ⟨w, hw_cb, _⟩ := hr.2.2
        have hw_dist : dist w 0 < δ := by
          rw [Complex.dist_eq, sub_zero]
          exact (mem_closedBall_zero_iff.mp hw_cb).trans_lt
            (hr_lt'.trans_le ((min_le_right _ _).trans (by linarith)))
        have hdist_norm := hδ_sub hw_dist
        rw [hη0, norm_zero, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hdist_norm
        linarith
      have hmin_pos : 0 < min (1 / 2) (δ / 2) := lt_min (by norm_num) (by linarith)
      linarith
    have hcomp : IsCompact (Metric.closedBall (0 : ℂ) r₀) := isCompact_closedBall 0 r₀
    have hcont_cb : ContinuousOn (fun w : ℂ ↦ ‖η w‖) (Metric.closedBall (0 : ℂ) r₀) :=
      (hη_diff.continuousOn.mono (closedBall_subset_ball hr₀_lt)).norm
    obtain ⟨z₀, hz₀_cb, hz₀_max⟩ :=
      hcomp.exists_isMaxOn (Metric.nonempty_closedBall.mpr hr₀_pos.le) hcont_cb
    have hz₀_ge : 1 ≤ ‖η z₀‖ := by
      by_contra hlt1
      push Not at hlt1
      let V : Set ℂ := Metric.ball (0 : ℂ) 1 ∩ {w : ℂ | ‖η w‖ < 1}
      have hV_open : IsOpen V :=
        (hη_diff.continuousOn.norm).isOpen_inter_preimage isOpen_ball isOpen_Iio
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
    have hηz₀_ne : η z₀ ≠ 0 := fun h0 ↦ by
      rw [h0, norm_zero] at hz₀_ge
      linarith
    have hz₀_le_one : ‖η z₀‖ ≤ 1 := by
      by_contra hgt1
      push Not at hgt1
      have hlim : Tendsto (fun t : ℝ ↦ ‖η ((t : ℂ) * z₀)‖) (𝓝[<] (1 : ℝ)) (𝓝 ‖η z₀‖) := by
        have ht : Tendsto (fun t : ℝ ↦ (t : ℂ) * z₀) (𝓝[<] (1 : ℝ)) (𝓝 z₀) := by
          simpa using ((Complex.continuous_ofReal.tendsto 1).mul_const z₀).mono_left
            nhdsWithin_le_nhds
        have hcont_at : ContinuousAt (fun u : ℂ ↦ ‖η u‖) z₀ :=
          (hη_diff.differentiableAt (isOpen_ball.mem_nhds hz₀_ball)).continuousAt.norm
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
    obtain ⟨k, hk_ge, hk_eq⟩ := Complex.jacks_lemma_of_order hr₀_pos hr₀_lt le_rfl hη_diff
      (fun j hj ↦ by interval_cases j; simpa using hη0) hz₀_norm hz₀_max hηz₀_ne
    have hds_ne : dslope g₁ 0 z₀ ≠ 0 := hg₁.isSchlicht.dslope_ne_zero hz₀_ball
    have hderiv_η : deriv η z₀ = deriv (dslope g₁ 0) z₀ / dslope g₁ 0 z₀ ^ 2 := by
      have h1 := ((hds_diff.differentiableAt (isOpen_ball.mem_nhds hz₀_ball)).hasDerivAt.inv
        hds_ne)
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
    have h1mη : 1 - η z₀ ≠ 0 := by
      have heq : 1 - η z₀ = (dslope g₁ 0 z₀)⁻¹ := by dsimp [η]; ring
      rw [heq]
      exact inv_ne_zero hds_ne
    have hquot_id :
        z₀ * deriv g₁ z₀ / g₁ z₀ = (1 + ((k : ℂ) - 1) * η z₀) / (1 - η z₀) := by
      have hzw_eq : z₀ * deriv η z₀ = (k : ℂ) * η z₀ := (div_eq_iff hηz₀_ne).mp hk_eq
      have h1 : z₀ * deriv (dslope g₁ 0) z₀ = (k : ℂ) * η z₀ * dslope g₁ 0 z₀ ^ 2 := by
        rw [← hzw_eq, hderiv_η]
        field_simp [hds_ne]
      have h2 : deriv g₁ z₀ = dslope g₁ 0 z₀ * (1 + (k : ℂ) * η z₀ * dslope g₁ 0 z₀) := by
        linear_combination -hds_rel + h1
      have h3 : (1 - η z₀) * dslope g₁ 0 z₀ = 1 := by
        have heq : 1 - η z₀ = (dslope g₁ 0 z₀)⁻¹ := by dsimp [η]; ring
        rw [heq, inv_mul_cancel₀ hds_ne]
      have hg₁_eq : g₁ z₀ = z₀ * dslope g₁ 0 z₀ := hg₁.isNormalizedAnalytic.eq_mul_dslope z₀
      rw [hg₁_eq, h2]
      field_simp [hz₀_ne, hds_ne, h1mη]
      linear_combination (k : ℂ) * η z₀ * h3
    have hstar_gt := re_mul_deriv_div_gt_half_of_isConvexAnalytic hg₁ z₀ hz₀_ball hz₀_ne
    rw [hquot_id, Complex.div_re, ← add_div] at hstar_gt
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk_ge
    have hnsq_eq : (η z₀).re * (η z₀).re + (η z₀).im * (η z₀).im = 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
      nlinarith [le_antisymm hz₀_le_one hz₀_ge]
    have hden_pos : 0 < Complex.normSq (1 - η z₀) := Complex.normSq_pos.mpr h1mη
    have hden_eq : Complex.normSq (1 - η z₀) = 2 * (1 - (η z₀).re) := by
      rw [Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub]
      nlinarith
    have hnum_le : ((1 + ((k : ℂ) - 1) * η z₀).re * (1 - η z₀).re +
        (1 + ((k : ℂ) - 1) * η z₀).im * (1 - η z₀).im) ≤
        (1 / 2 : ℝ) * Complex.normSq (1 - η z₀) := by
      rw [hden_eq]
      simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.sub_re,
        Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero, zero_mul,
        Complex.add_im, Complex.one_im, Complex.mul_im, zero_add]
      have hre_le : (η z₀).re ≤ 1 := by
        nlinarith [mul_self_nonneg ((η z₀).re - 1), mul_self_nonneg (η z₀).im]
      nlinarith
    exact not_lt_of_ge ((div_le_iff₀ hden_pos).mpr (by linarith)) hstar_gt
  have hηz := hη_lt_one z hz
  have hinv_norm : ‖(dslope g₁ 0 z)⁻¹ - 1‖ < 1 := by
    have heq : (dslope g₁ 0 z)⁻¹ - 1 = -η z := by dsimp [η]; ring
    rwa [heq, norm_neg]
  simpa using (Complex.norm_sub_one_lt_one_iff_re_inv_gt_half.mp hinv_norm).2

/-- Every function in $\mathcal{C}_3$ belongs to $\mathcal{C}_2$
(via `re_quot_pos_of_re_id_deriv_quot_pos`). -/
theorem IsClassC3.isClassC2 {f : ℂ → ℂ} (hf : IsClassC3 f) : IsClassC2 f := by
  obtain ⟨hfA, g, hg_conv, hre⟩ := hf
  have hg : IsConvexUnivalentAtZero g := isConvexUnivalentAtZero_of_isConvexAnalytic hg_conv
  let F₁ : ℂ → ℂ := fun w ↦ w * deriv f w
  let F₂ : ℂ → ℂ := fun w ↦ w * deriv F₁ w
  let G : ℂ → ℂ := fun w ↦ w * deriv g w
  have hF₁_diff : DifferentiableOn ℂ F₁ (Metric.ball 0 1) :=
    differentiableOn_id.mul (hfA.differentiableOn.deriv isOpen_ball)
  have hF₂_diff : DifferentiableOn ℂ F₂ (Metric.ball 0 1) :=
    differentiableOn_id.mul (hF₁_diff.deriv isOpen_ball)
  have hG_diff : DifferentiableOn ℂ G (Metric.ball 0 1) :=
    differentiableOn_id.mul (hg.1.deriv isOpen_ball)
  have hF₂0 : F₂ 0 = 0 := by simp [F₂]
  have hG0 : G 0 = 0 := by simp [G]
  have hF₁'0 : deriv F₁ 0 = 1 := by
    have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
    have h := ((hasDerivAt_id' (0 : ℂ)).mul
      ((hfA.differentiableOn.deriv isOpen_ball).differentiableAt
        (isOpen_ball.mem_nhds h0)).hasDerivAt).deriv
    convert h using 1
    simp [hfA.deriv_zero]
  have hF₂'0 : deriv F₂ 0 = 1 := by
    have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
    have h := ((hasDerivAt_id' (0 : ℂ)).mul
      ((hF₁_diff.deriv isOpen_ball).differentiableAt
        (isOpen_ball.mem_nhds h0)).hasDerivAt).deriv
    convert h using 1
    simp [hF₁'0]
  have hG'0 : deriv G 0 = deriv g 0 := by
    have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
    have h := ((hasDerivAt_id' (0 : ℂ)).mul
      ((hg.1.deriv isOpen_ball).differentiableAt
        (isOpen_ball.mem_nhds h0)).hasDerivAt).deriv
    convert h using 1
    simp
  have hG_star : ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → 0 < (z * deriv G z / G z).re := by
    intro z hz hz0
    have hconv := (Complex.isConvexAnalytic_iff.mp hg.2.2.2).2.2 z hz
    have hb₁ : deriv g 0 ≠ 0 := hg.deriv_zero_ne_zero
    have hd1 : ∀ w ∈ Metric.ball (0 : ℂ) 1,
        deriv (fun u ↦ g u / deriv g 0) w = deriv g w / deriv g 0 := fun w hw ↦
      ((hg.1.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt.div_const (deriv g 0)).deriv
    have hd2 : deriv (deriv (fun u ↦ g u / deriv g 0)) z = deriv (deriv g) z / deriv g 0 := by
      have hev : deriv (fun u ↦ g u / deriv g 0) =ᶠ[𝓝 z] fun w ↦ deriv g w / deriv g 0 :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) hd1
      have h := (((hg.1.deriv isOpen_ball).differentiableAt
        (isOpen_ball.mem_nhds hz)).hasDerivAt.div_const (deriv g 0)).deriv
      exact (hev.deriv_eq).trans h
    have hdG : deriv G z = deriv g z + z * deriv (deriv g) z := by
      have h := ((hasDerivAt_id' z).mul
        ((hg.1.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt).deriv
      convert h using 1
      ring
    have hq : 1 + z * deriv (deriv (fun u ↦ g u / deriv g 0)) z /
        deriv (fun u ↦ g u / deriv g 0) z = z * deriv G z / G z := by
      rw [hd1 z hz, hd2, hdG]
      dsimp [G]
      field_simp [hb₁, hg.deriv_ne_zero hz, hz0]
    rwa [hq] at hconv
  have hG'_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv G z ≠ 0 := by
    intro z hz
    by_cases hz0 : z = 0
    · subst hz0; rw [hG'0]; exact hg.deriv_zero_ne_zero
    · intro h0
      have hst := hG_star z hz hz0
      rw [h0, mul_zero, zero_div, Complex.zero_re] at hst
      exact lt_irrefl 0 hst
  have hdG_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope G 0 z ≠ 0 := by
    intro z hz
    by_cases hz0 : z = 0
    · subst hz0; rw [dslope_same, hG'0]; exact hg.deriv_zero_ne_zero
    · rw [dslope_of_ne _ hz0, slope_def_field, hG0, sub_zero, sub_zero]
      dsimp [G]
      rw [mul_div_cancel_left₀ _ hz0]
      exact hg.deriv_ne_zero hz
  refine ⟨hfA, g, hg, fun z hz ↦ ?_⟩
  have hdsF : dslope F₂ 0 z = deriv F₁ z := by
    by_cases hz0 : z = 0
    · subst hz0; simp [dslope_same, hF₂'0, hF₁'0]
    · rw [dslope_of_ne _ hz0, slope_def_field, hF₂0, sub_zero, sub_zero]
      dsimp [F₂]
      exact mul_div_cancel_left₀ _ hz0
  have hdsG : dslope G 0 z = deriv g z := by
    by_cases hz0 : z = 0
    · subst hz0; simp [dslope_same, hG'0]
    · rw [dslope_of_ne _ hz0, slope_def_field, hG0, sub_zero, sub_zero]
      dsimp [G]
      exact mul_div_cancel_left₀ _ hz0
  have hG'0_pos : 0 < (deriv G 0).re := by rw [hG'0]; exact hg.2.2.1
  have hq := re_quot_pos_of_re_id_deriv_quot_pos hF₂_diff hF₂0 hF₂'0 hG_diff hG0
    hG'0_pos hG'_ne hdG_ne hG_star hre hz
  rwa [hdsF, hdsG] at hq

/-- Every function in $\mathcal{C}_3$ is univalent (`Complex.IsSchlicht`)
on `Metric.ball (0 : ℂ) 1`. -/
theorem IsClassC3.isSchlicht {f : ℂ → ℂ} (hf : IsClassC3 f) : Complex.IsSchlicht f :=
  hf.isClassC2.isSchlicht

end ClassC3Inclusion

/-! ### Lemma 4.1: Sharp Taylor coefficient bound for $\mathcal{C}_3$ -/

section ClassC3Coefficients

private lemma sum_two_mul_sq_succ_range (m : ℕ) :
    3 * ∑ k ∈ Finset.range m, (2 : ℝ) * ((k + 1 : ℕ) : ℝ) ^ 2 =
      (m : ℝ) * ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

/-- **Lemma 4.1 (`\label{lm3}`, `\eqref{coef3}`):** for every `f ∈ IsClassC3` and every integer
`n ≥ 1`, `‖Complex.taylorCoeffZero f n‖ ≤ 2 / 3 + 1 / (3 * (n : ℝ) ^ 2)`. -/
theorem classC3_taylorCoeff_bound {f : ℂ → ℂ} (hf : IsClassC3 f) {n : ℕ} (hn : 1 ≤ n) :
    ‖Complex.taylorCoeffZero f n‖ ≤ 2 / 3 + 1 / (3 * (n : ℝ) ^ 2) := by
  obtain ⟨hfA, g, hg_conv, hre⟩ := hf
  have hg := isConvexUnivalentAtZero_of_isConvexAnalytic hg_conv
  let F₁ : ℂ → ℂ := fun w ↦ w * deriv f w
  let F₂ : ℂ → ℂ := fun w ↦ w * deriv F₁ w
  let G : ℂ → ℂ := fun w ↦ w * deriv g w
  have hF₁_diff : DifferentiableOn ℂ F₁ (Metric.ball 0 1) :=
    differentiableOn_id.mul (hfA.differentiableOn.deriv isOpen_ball)
  have hF₂_diff : DifferentiableOn ℂ F₂ (Metric.ball 0 1) :=
    differentiableOn_id.mul (hF₁_diff.deriv isOpen_ball)
  have hG_diff : DifferentiableOn ℂ G (Metric.ball 0 1) :=
    differentiableOn_id.mul (hg.1.deriv isOpen_ball)
  have hF₁'0 : deriv F₁ 0 = 1 := by
    have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
    have h := ((hasDerivAt_id' (0 : ℂ)).mul
      ((hfA.differentiableOn.deriv isOpen_ball).differentiableAt
        (isOpen_ball.mem_nhds h0)).hasDerivAt).deriv
    convert h using 1
    simp [hfA.deriv_zero]
  have hF₂'0 : deriv F₂ 0 = 1 := by
    have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
    have h := ((hasDerivAt_id' (0 : ℂ)).mul
      ((hF₁_diff.deriv isOpen_ball).differentiableAt
        (isOpen_ball.mem_nhds h0)).hasDerivAt).deriv
    convert h using 1
    simp [hF₁'0]
  have hG'0 : deriv G 0 = deriv g 0 := by
    have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
    have h := ((hasDerivAt_id' (0 : ℂ)).mul
      ((hg.1.deriv isOpen_ball).differentiableAt
        (isOpen_ball.mem_nhds h0)).hasDerivAt).deriv
    convert h using 1
    simp
  have hG'_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv G z ≠ 0 := by
    intro z hz
    by_cases hz0 : z = 0
    · subst hz0; rw [hG'0]; exact hg.deriv_zero_ne_zero
    · have hconv := (Complex.isConvexAnalytic_iff.mp hg.2.2.2).2.2 z hz
      have hb₁ : deriv g 0 ≠ 0 := hg.deriv_zero_ne_zero
      have hd1 : ∀ w ∈ Metric.ball (0 : ℂ) 1,
          deriv (fun u ↦ g u / deriv g 0) w = deriv g w / deriv g 0 := fun w hw ↦
        ((hg.1.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt.div_const (deriv g 0)).deriv
      have hd2 : deriv (deriv (fun u ↦ g u / deriv g 0)) z = deriv (deriv g) z / deriv g 0 := by
        have hev : deriv (fun u ↦ g u / deriv g 0) =ᶠ[𝓝 z] fun w ↦ deriv g w / deriv g 0 :=
          Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) hd1
        have h := (((hg.1.deriv isOpen_ball).differentiableAt
          (isOpen_ball.mem_nhds hz)).hasDerivAt.div_const (deriv g 0)).deriv
        exact (hev.deriv_eq).trans h
      have hdG : deriv G z = deriv g z + z * deriv (deriv g) z := by
        have h := ((hasDerivAt_id' z).mul
          ((hg.1.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt).deriv
        convert h using 1
        ring
      intro h0
      rw [hdG] at h0
      have hnum0 : deriv (deriv g) z = -deriv g z / z := by
        apply mul_left_cancel₀ hz0
        field_simp [hz0]
        linear_combination h0
      rw [hd1 z hz, hd2, hnum0] at hconv
      have hzero : 1 + z * (-deriv g z / z / deriv g 0) / (deriv g z / deriv g 0) = 0 := by
        field_simp [hb₁, hg.deriv_ne_zero hz, hz0]
        ring
      rw [hzero, Complex.zero_re] at hconv
      exact lt_irrefl 0 hconv
  let p : ℂ → ℂ := fun w ↦ deriv F₂ w / deriv G w
  have hp_diff : DifferentiableOn ℂ p (Metric.ball 0 1) :=
    (hF₂_diff.deriv isOpen_ball).div (hG_diff.deriv isOpen_ball) hG'_ne
  obtain ⟨hh_diff, hh0, hh_coeff, _⟩ :=
    caratheodory_unnorm_bounds hp_diff (fun z hz ↦ hre z hz)
  let h : ℂ → ℂ := fun w ↦ (p 0)⁻¹ * p w
  let g₁ : ℂ → ℂ := fun w ↦ g w / deriv g 0
  let G₁ : ℂ → ℂ := fun w ↦ w * deriv g₁ w
  have hg₁ : Complex.IsConvexAnalytic g₁ := hg.2.2.2
  have hb₁ : deriv g 0 ≠ 0 := hg.deriv_zero_ne_zero
  have hG₁_diff : DifferentiableOn ℂ G₁ (Metric.ball 0 1) :=
    differentiableOn_id.mul (hg₁.isNormalizedAnalytic.differentiableOn.deriv isOpen_ball)
  have hp0 : p 0 = (deriv g 0)⁻¹ := by simp [p, hF₂'0, hG'0]
  have hp0_inv : (p 0)⁻¹ = deriv g 0 := by rw [hp0, inv_inv]
  have hderiv_G₁ : ∀ w ∈ Metric.ball (0 : ℂ) 1, deriv G₁ w = deriv G w / deriv g 0 := by
    intro w hw
    have hev : G₁ =ᶠ[𝓝 w] fun u ↦ G u / deriv g 0 :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hw) fun u hu ↦ by
        have hd : deriv g₁ u = deriv g u / deriv g 0 :=
          ((hg.1.differentiableAt (isOpen_ball.mem_nhds hu)).hasDerivAt.div_const
            (deriv g 0)).deriv
        dsimp [G₁, G]
        rw [hd]
        ring
    have h1 := ((hG_diff.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt.div_const
      (deriv g 0)).deriv
    exact (hev.deriv_eq).trans h1
  have hdF₂_eq : ∀ w ∈ Metric.ball (0 : ℂ) 1, deriv F₂ w = deriv G₁ w * h w := by
    intro w hw
    rw [hderiv_G₁ w hw]
    dsimp [h]
    rw [hp0_inv]
    dsimp [p]
    field_simp [hb₁, hG'_ne w hw]
  have heqOn : Set.EqOn (deriv F₂) (fun w ↦ deriv G₁ w * h w) (Metric.ball (0 : ℂ) 1) :=
    fun w hw ↦ hdF₂_eq w hw
  have hcoeff_eq :
      Complex.taylorCoeffZero (deriv F₂) (n - 1) =
        Complex.taylorCoeffZero (fun w ↦ deriv G₁ w * h w) (n - 1) := by
    rw [Complex.taylorCoeffZero_def, Complex.taylorCoeffZero_def]
    congr 1
    exact (heqOn.eventuallyEq_of_mem (ball_mem_nhds (0 : ℂ) one_pos)).iteratedDeriv_eq (n - 1)
  have hn_ne0 : n ≠ 0 := by omega
  rw [taylorCoeffZero_deriv hF₂_diff (n - 1), Nat.sub_add_cancel hn] at hcoeff_eq
  have hF₂n : Complex.taylorCoeffZero F₂ n =
      (n : ℂ) ^ 2 * Complex.taylorCoeffZero f n := by
    dsimp [F₂, F₁]
    rw [taylorCoeffZero_id_mul (hF₁_diff.deriv isOpen_ball) n]
    simp only [hn_ne0, ↓reduceIte, taylorCoeffZero_deriv hF₁_diff (n - 1), Nat.sub_add_cancel hn]
    rw [taylorCoeffZero_id_mul (hfA.differentiableOn.deriv isOpen_ball) n]
    simp only [hn_ne0, ↓reduceIte, taylorCoeffZero_deriv hfA.differentiableOn (n - 1),
      Nat.sub_add_cancel hn]
    ring
  rw [hF₂n, taylorCoeffZero_mul (hG₁_diff.deriv isOpen_ball) hh_diff (n - 1)] at hcoeff_eq
  have hnorm_lhs : ‖(n : ℂ) * ((n : ℂ) ^ 2 * Complex.taylorCoeffZero f n)‖ =
      (n : ℝ) ^ 3 * ‖Complex.taylorCoeffZero f n‖ := by
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
    ring
  have hG₁'_coeff : ∀ k : ℕ,
      ‖Complex.taylorCoeffZero (deriv G₁) k‖ ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by
    intro k
    have hk1 : k + 1 ≠ 0 := by omega
    rw [taylorCoeffZero_deriv hG₁_diff k]
    dsimp [G₁]
    rw [taylorCoeffZero_id_mul
      (hg₁.isNormalizedAnalytic.differentiableOn.deriv isOpen_ball) (k + 1)]
    simp only [hk1, ↓reduceIte, add_tsub_cancel_right,
      taylorCoeffZero_deriv hg₁.isNormalizedAnalytic.differentiableOn k, norm_mul,
      Complex.norm_natCast]
    have hgk := norm_taylorCoeffZero_le_one_of_isConvexAnalytic hg₁ (by omega : 1 ≤ k + 1)
    calc ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) * ‖Complex.taylorCoeffZero g₁ (k + 1)‖)
        ≤ ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) * 1) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgk (by positivity))
            (by positivity)
      _ = ((k + 1 : ℕ) : ℝ) ^ 2 := by ring
  have hnorm_rhs :
      3 * ‖∑ k ∈ Finset.range (n - 1 + 1),
        Complex.taylorCoeffZero (deriv G₁) k * Complex.taylorCoeffZero h (n - 1 - k)‖ ≤
        2 * (n : ℝ) ^ 3 + (n : ℝ) := by
    rw [Finset.sum_range_succ]
    have h_tri := norm_add_le
      (∑ k ∈ Finset.range (n - 1),
        Complex.taylorCoeffZero (deriv G₁) k * Complex.taylorCoeffZero h (n - 1 - k))
      (Complex.taylorCoeffZero (deriv G₁) (n - 1) * Complex.taylorCoeffZero h (n - 1 - (n - 1)))
    have h_init :
        3 * ‖∑ k ∈ Finset.range (n - 1),
          Complex.taylorCoeffZero (deriv G₁) k * Complex.taylorCoeffZero h (n - 1 - k)‖ ≤
          ((n : ℝ) - 1) * (n : ℝ) * (2 * (n : ℝ) - 1) := by
      have h1 : ‖∑ k ∈ Finset.range (n - 1),
          Complex.taylorCoeffZero (deriv G₁) k * Complex.taylorCoeffZero h (n - 1 - k)‖ ≤
          ∑ k ∈ Finset.range (n - 1), (2 : ℝ) * ((k + 1 : ℕ) : ℝ) ^ 2 := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
        rw [Finset.mem_range] at hk
        rw [norm_mul]
        calc ‖Complex.taylorCoeffZero (deriv G₁) k‖ * ‖Complex.taylorCoeffZero h (n - 1 - k)‖
            ≤ ((k + 1 : ℕ) : ℝ) ^ 2 * 2 :=
              mul_le_mul (hG₁'_coeff k) (hh_coeff (n - 1 - k) (by omega))
                (norm_nonneg _) (by positivity)
          _ = 2 * ((k + 1 : ℕ) : ℝ) ^ 2 := by ring
      calc 3 * ‖∑ k ∈ Finset.range (n - 1),
            Complex.taylorCoeffZero (deriv G₁) k * Complex.taylorCoeffZero h (n - 1 - k)‖
          ≤ 3 * ∑ k ∈ Finset.range (n - 1), (2 : ℝ) * ((k + 1 : ℕ) : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left h1 (by norm_num)
        _ = (((n - 1 : ℕ) : ℝ)) * ((((n - 1 : ℕ) : ℝ)) + 1) *
              (2 * (((n - 1 : ℕ) : ℝ)) + 1) := sum_two_mul_sq_succ_range (n - 1)
        _ = ((n : ℝ) - 1) * (n : ℝ) * (2 * (n : ℝ) - 1) := by
            rw [Nat.cast_sub hn, Nat.cast_one]
            ring
    have h_last :
        ‖Complex.taylorCoeffZero (deriv G₁) (n - 1) *
          Complex.taylorCoeffZero h (n - 1 - (n - 1))‖ ≤ (n : ℝ) ^ 2 := by
      rw [Nat.sub_self, Complex.taylorCoeffZero_zero]
      have hh0' : h 0 = 1 := hh0
      rw [hh0', mul_one]
      have hG := hG₁'_coeff (n - 1)
      rw [Nat.sub_add_cancel hn] at hG
      exact hG
    nlinarith
  have hncube_pos : (0 : ℝ) < (n : ℝ) ^ 3 := by positivity
  have hfinal : (n : ℝ) ^ 3 * ‖Complex.taylorCoeffZero f n‖ ≤
      (n : ℝ) ^ 3 * (2 / 3 + 1 / (3 * (n : ℝ) ^ 2)) := by
    have h1 : 3 * ((n : ℝ) ^ 3 * ‖Complex.taylorCoeffZero f n‖) ≤ 2 * (n : ℝ) ^ 3 + (n : ℝ) := by
      rw [← hnorm_lhs, hcoeff_eq]
      exact hnorm_rhs
    have h2 : (2 * (n : ℝ) ^ 3 + (n : ℝ)) / 3 =
        (n : ℝ) ^ 3 * (2 / 3 + 1 / (3 * (n : ℝ) ^ 2)) := by
      have hn_ne : (n : ℝ) ≠ 0 := by positivity
      field_simp [hn_ne]
    linarith
  exact (mul_le_mul_iff_of_pos_left hncube_pos).mp hfinal

end ClassC3Coefficients

/-! ### Dilogarithm integrals, upper bounds of Lemma 4.2, and extremal function $f_3$ -/

section DilogAndExtremalC3

/-- Continuous extension of `t ↦ Real.log (1 - t) / (-t)` on `(-∞, 1)`, equal to `1` at `0`. -/
noncomputable def negLogOneSubDivKernel (t : ℝ) : ℝ :=
  if t = 0 then 1 else -Real.log (1 - t) / t

@[simp] theorem negLogOneSubDivKernel_zero : negLogOneSubDivKernel 0 = 1 := by
  simp [negLogOneSubDivKernel]

theorem negLogOneSubDivKernel_of_ne_zero {t : ℝ} (ht : t ≠ 0) :
    negLogOneSubDivKernel t = -Real.log (1 - t) / t := by simp [negLogOneSubDivKernel, ht]

/-- Continuous extension of `t ↦ Real.log (1 + t) / t` on `(-1, ∞)`, equal to `1` at `0`. -/
noncomputable def logOneAddDivKernel (t : ℝ) : ℝ :=
  if t = 0 then 1 else Real.log (1 + t) / t

@[simp] theorem logOneAddDivKernel_zero : logOneAddDivKernel 0 = 1 := by simp [logOneAddDivKernel]

theorem logOneAddDivKernel_of_ne_zero {t : ℝ} (ht : t ≠ 0) :
    logOneAddDivKernel t = Real.log (1 + t) / t := by simp [logOneAddDivKernel, ht]

lemma continuousOn_negLogOneSubDivKernel :
    ContinuousOn negLogOneSubDivKernel (Set.Iio (1 : ℝ)) := by
  intro t ht
  by_cases ht0 : t = 0
  · subst ht0
    have hd : HasDerivAt (fun s : ℝ ↦ -Real.log (1 - s)) 1 0 := by
      have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) 0 := by
        simpa using (hasDerivAt_id' (0 : ℝ)).const_sub (1 : ℝ)
      have h2 := (Real.hasDerivAt_log (by norm_num : (1 - (0 : ℝ)) ≠ 0)).comp 0 h1
      exact h2.neg.congr_deriv (by norm_num)
    have hsl := hasDerivAt_iff_tendsto_slope.mp hd
    have hev : slope (fun s : ℝ ↦ -Real.log (1 - s)) 0 =ᶠ[𝓝[≠] (0 : ℝ)] negLogOneSubDivKernel := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hs0 : s ≠ 0 := Set.mem_compl_singleton_iff.mp hs
      rw [slope_def_field]
      simp [negLogOneSubDivKernel, hs0, neg_div]
    have htend0 : Tendsto negLogOneSubDivKernel (𝓝[≠] (0 : ℝ)) (𝓝 (negLogOneSubDivKernel 0)) := by
      simpa [negLogOneSubDivKernel] using hsl.congr' hev
    have hcont : ContinuousAt negLogOneSubDivKernel 0 := by
      rw [Metric.continuousAt_iff]
      intro ε hε
      obtain ⟨δ, hδ, hsub⟩ := Metric.tendsto_nhdsWithin_nhds.mp htend0 ε hε
      refine ⟨δ, hδ, fun {x} hx ↦ ?_⟩
      by_cases hx0 : x = 0
      · subst hx0; simpa using hε
      · exact hsub hx0 hx
    exact hcont.continuousWithinAt
  · have hopen : IsOpen (Set.Iio (1 : ℝ) \ {0}) := isOpen_Iio.sdiff isClosed_singleton
    have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr (ne_of_gt ht)
    have hcont_at : ContinuousAt (fun s : ℝ ↦ -Real.log (1 - s) / s) t :=
      ((Real.continuousAt_log h1t).comp
        (continuous_const.sub continuous_id).continuousAt).neg.div continuousAt_id ht0
    have hev : (fun s : ℝ ↦ -Real.log (1 - s) / s) =ᶠ[𝓝 t] negLogOneSubDivKernel :=
      Filter.eventually_of_mem (hopen.mem_nhds ⟨ht, ht0⟩) fun s hs ↦ by
        have hs0 : s ≠ 0 := Set.mem_compl_singleton_iff.mp hs.2
        simp [negLogOneSubDivKernel, hs0]
    exact (hcont_at.congr hev).continuousWithinAt

lemma continuousOn_logOneAddDivKernel :
    ContinuousOn logOneAddDivKernel (Set.Ioi (-1 : ℝ)) := by
  intro t ht
  by_cases ht0 : t = 0
  · subst ht0
    have hd : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) 1 0 := by
      have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 0 := by
        simpa using (hasDerivAt_id' (0 : ℝ)).const_add (1 : ℝ)
      have h2 := (Real.hasDerivAt_log (by norm_num : (1 + (0 : ℝ)) ≠ 0)).comp 0 h1
      exact h2.congr_deriv (by norm_num)
    have hsl := hasDerivAt_iff_tendsto_slope.mp hd
    have hev : slope (fun s : ℝ ↦ Real.log (1 + s)) 0 =ᶠ[𝓝[≠] (0 : ℝ)] logOneAddDivKernel := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hs0 : s ≠ 0 := Set.mem_compl_singleton_iff.mp hs
      rw [slope_def_field]
      simp [logOneAddDivKernel, hs0]
    have htend0 : Tendsto logOneAddDivKernel (𝓝[≠] (0 : ℝ)) (𝓝 (logOneAddDivKernel 0)) := by
      simpa [logOneAddDivKernel] using hsl.congr' hev
    have hcont : ContinuousAt logOneAddDivKernel 0 := by
      rw [Metric.continuousAt_iff]
      intro ε hε
      obtain ⟨δ, hδ, hsub⟩ := Metric.tendsto_nhdsWithin_nhds.mp htend0 ε hε
      refine ⟨δ, hδ, fun {x} hx ↦ ?_⟩
      by_cases hx0 : x = 0
      · subst hx0; simpa using hε
      · exact hsub hx0 hx
    exact hcont.continuousWithinAt
  · have hopen : IsOpen (Set.Ioi (-1 : ℝ) \ {0}) := isOpen_Ioi.sdiff isClosed_singleton
    have h1t : 1 + t ≠ 0 := by
      have ht' : -1 < t := ht
      linarith
    have hcont_at : ContinuousAt (fun s : ℝ ↦ Real.log (1 + s) / s) t :=
      ((Real.continuousAt_log h1t).comp
        (continuous_const.add continuous_id).continuousAt).div continuousAt_id ht0
    have hev : (fun s : ℝ ↦ Real.log (1 + s) / s) =ᶠ[𝓝 t] logOneAddDivKernel :=
      Filter.eventually_of_mem (hopen.mem_nhds ⟨ht, ht0⟩) fun s hs ↦ by
        have hs0 : s ≠ 0 := Set.mem_compl_singleton_iff.mp hs.2
        simp [logOneAddDivKernel, hs0]
    exact (hcont_at.congr hev).continuousWithinAt

/-- Real dilogarithm integral $-\int_0^r \frac{\log(1 - t)}{t}\,dt = \sum_{n=1}^\infty
\frac{r^n}{n^2}$ for $0 \le r < 1$. -/
noncomputable def negDilogReal (r : ℝ) : ℝ :=
  -∫ t in (0 : ℝ)..r, Real.log (1 - t) / t

/-- Real alternating dilogarithm integral $\int_0^r \frac{\log(1 + t)}{t}\,dt =
\sum_{n=1}^\infty \frac{(-1)^{n-1} r^n}{n^2}$ for $0 \le r \le 1$. -/
noncomputable def posDilogReal (r : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..r, Real.log (1 + t) / t

@[simp]
lemma negDilogReal_zero : negDilogReal 0 = 0 := by
  simp [negDilogReal]

@[simp]
lemma posDilogReal_zero : posDilogReal 0 = 0 := by
  simp [posDilogReal]

lemma negDilogReal_eq_integral_kernel (r : ℝ) :
    negDilogReal r = ∫ t in (0 : ℝ)..r, negLogOneSubDivKernel t := by
  dsimp [negDilogReal]
  rw [← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr_ae ?_
  have hae : ∀ᵐ t ∂volume, t ≠ (0 : ℝ) :=
    compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))
  filter_upwards [hae] with t ht _
  simp [negLogOneSubDivKernel, ht, neg_div]

lemma posDilogReal_eq_integral_kernel (r : ℝ) :
    posDilogReal r = ∫ t in (0 : ℝ)..r, logOneAddDivKernel t := by
  dsimp [posDilogReal]
  refine intervalIntegral.integral_congr_ae ?_
  have hae : ∀ᵐ t ∂volume, t ≠ (0 : ℝ) :=
    compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))
  filter_upwards [hae] with t ht _
  simp [logOneAddDivKernel, ht]

/-- Derivative of `negDilogReal` on `(-∞, 1)` equals `negLogOneSubDivKernel`. -/
theorem hasDerivAt_negDilogReal_kernel {r : ℝ} (hr : r < 1) :
    HasDerivAt negDilogReal (negLogOneSubDivKernel r) r := by
  have heq : negDilogReal = fun u : ℝ ↦ ∫ t in (0 : ℝ)..u, negLogOneSubDivKernel t :=
    funext negDilogReal_eq_integral_kernel
  rw [heq]
  have hsub : Set.uIcc (0 : ℝ) r ⊆ Set.Iio 1 := by
    intro x hx
    rcases Set.mem_uIcc.mp hx with h | h
    · exact h.2.trans_lt hr
    · exact h.2.trans_lt zero_lt_one
  have hint : IntervalIntegrable negLogOneSubDivKernel volume 0 r :=
    (continuousOn_negLogOneSubDivKernel.mono hsub).intervalIntegrable
  have hcontAt : ContinuousAt negLogOneSubDivKernel r :=
    continuousOn_negLogOneSubDivKernel.continuousAt (isOpen_Iio.mem_nhds hr)
  exact intervalIntegral.integral_hasDerivAt_right hint
    (continuousOn_negLogOneSubDivKernel.stronglyMeasurableAtFilter isOpen_Iio r hr) hcontAt

/-- `negDilogReal` is continuous on `[0, 1)`. -/
theorem continuousOn_negDilogReal : ContinuousOn negDilogReal (Set.Ico 0 1) :=
  fun _ hr ↦ (hasDerivAt_negDilogReal_kernel hr.2).continuousAt.continuousWithinAt

/-- Derivative of `negDilogReal` on `(0, 1)` is `-Real.log (1 - r) / r`. -/
theorem hasDerivAt_negDilogReal {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    HasDerivAt negDilogReal (-Real.log (1 - r) / r) r := by
  have hd := hasDerivAt_negDilogReal_kernel hr1
  have hk : negLogOneSubDivKernel r = -Real.log (1 - r) / r := by
    simp [negLogOneSubDivKernel, hr0.ne']
  rwa [hk] at hd

/-- Derivative of `posDilogReal` on `(-1, ∞)` equals `logOneAddDivKernel`. -/
theorem hasDerivAt_posDilogReal_kernel {r : ℝ} (hr : -1 < r) :
    HasDerivAt posDilogReal (logOneAddDivKernel r) r := by
  have heq : posDilogReal = fun u : ℝ ↦ ∫ t in (0 : ℝ)..u, logOneAddDivKernel t :=
    funext posDilogReal_eq_integral_kernel
  rw [heq]
  have hsub : Set.uIcc (0 : ℝ) r ⊆ Set.Ioi (-1 : ℝ) := by
    intro x hx
    rcases Set.mem_uIcc.mp hx with h | h
    · exact (by norm_num : (-1 : ℝ) < 0).trans_le h.1
    · exact hr.trans_le h.1
  have hint : IntervalIntegrable logOneAddDivKernel volume 0 r :=
    (continuousOn_logOneAddDivKernel.mono hsub).intervalIntegrable
  have hcontAt : ContinuousAt logOneAddDivKernel r :=
    continuousOn_logOneAddDivKernel.continuousAt (isOpen_Ioi.mem_nhds hr)
  exact intervalIntegral.integral_hasDerivAt_right hint
    (continuousOn_logOneAddDivKernel.stronglyMeasurableAtFilter isOpen_Ioi r hr) hcontAt

/-- `posDilogReal` is continuous on `[0, 1]`. -/
theorem continuousOn_posDilogReal : ContinuousOn posDilogReal (Set.Icc 0 1) :=
  fun _ hr ↦ (hasDerivAt_posDilogReal_kernel (by linarith [hr.1])).continuousAt.continuousWithinAt

/-- Derivative of `posDilogReal` on `(0, ∞)` is `Real.log (1 + r) / r`. -/
theorem hasDerivAt_posDilogReal {r : ℝ} (hr0 : 0 < r) :
    HasDerivAt posDilogReal (Real.log (1 + r) / r) r := by
  have hd := hasDerivAt_posDilogReal_kernel (by linarith)
  have hk : logOneAddDivKernel r = Real.log (1 + r) / r := by
    simp [logOneAddDivKernel, hr0.ne']
  rwa [hk] at hd

lemma summable_inv_sq_succ : Summable (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) ^ 2) := by
  have h1 := ((hasSum_nat_add_iff' 1).mpr hasSum_zeta_two).summable
  simpa [Nat.add_comm] using h1

lemma continuousOn_and_hasDerivAt_dilogSeries {c : ℕ → ℝ} (hc : ∀ n : ℕ, |c n| ≤ 1) :
    ContinuousOn (fun r : ℝ ↦ ∑' n : ℕ, c n * r ^ (n + 1) / ((n + 1 : ℕ) : ℝ) ^ 2)
      (Set.Icc 0 1) ∧
    ∀ {r : ℝ}, -1 < r → r < 1 →
      HasDerivAt (fun t : ℝ ↦ ∑' n : ℕ, c n * t ^ (n + 1) / ((n + 1 : ℕ) : ℝ) ^ 2)
        (∑' n : ℕ, c n * r ^ n / ((n + 1 : ℕ) : ℝ)) r := by
  refine ⟨?_, ?_⟩
  · have hunif : TendstoUniformlyOn
        (fun s : Finset ℕ ↦ fun r : ℝ ↦ ∑ n ∈ s, c n * r ^ (n + 1) / ((n + 1 : ℕ) : ℝ) ^ 2)
        (fun r : ℝ ↦ ∑' n : ℕ, c n * r ^ (n + 1) / ((n + 1 : ℕ) : ℝ) ^ 2)
        atTop (Set.Icc 0 1) := by
      refine tendstoUniformlyOn_tsum summable_inv_sq_succ fun n r hr ↦ ?_
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_of_nonneg hr.1,
        abs_of_nonneg (sq_nonneg (((n + 1 : ℕ) : ℝ)))]
      have hpow : r ^ (n + 1) ≤ 1 := pow_le_one₀ hr.1 hr.2
      have hnum : |c n| * r ^ (n + 1) ≤ 1 := by
        calc |c n| * r ^ (n + 1) ≤ 1 * 1 := mul_le_mul (hc n) hpow (pow_nonneg hr.1 _) zero_le_one
          _ = 1 := one_mul 1
      exact div_le_div_of_nonneg_right hnum (sq_nonneg _)
    refine hunif.continuousOn (Eventually.of_forall fun s ↦ ?_).frequently
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact continuousOn_const
    | @insert a s ha ih =>
      have hterm : ContinuousOn (fun r : ℝ ↦ c a * r ^ (a + 1) / ((a + 1 : ℕ) : ℝ) ^ 2)
          (Set.Icc 0 1) :=
        ((continuous_const.mul (continuous_id.pow (a + 1))).div_const _).continuousOn
      have hadd := hterm.add ih
      refine hadd.congr fun r _ ↦ ?_
      simp only [Pi.add_apply]
      rw [Finset.sum_insert ha]
  · intro r hr0 hr1
    let R : ℝ := (|r| + 1) / 2
    have hR0 : 0 ≤ R := by dsimp [R]; positivity
    have hR1 : R < 1 := by
      have habs : |r| < 1 := abs_lt.mpr ⟨hr0, hr1⟩
      dsimp [R]; linarith
    have hr_ioo : r ∈ Set.Ioo (-R) R := by
      have habs : |r| < R := by dsimp [R]; linarith [abs_lt.mpr ⟨hr0, hr1⟩]
      exact abs_lt.mp habs
    let f : ℕ → ℝ → ℝ := fun n t ↦ c n * t ^ (n + 1) / ((n + 1 : ℕ) : ℝ) ^ 2
    have hf_deriv : ∀ n (t : ℝ),
        HasDerivAt (f n) (c n * t ^ n / ((n + 1 : ℕ) : ℝ)) t := fun n t ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ s ^ (n + 1)) (((n + 1 : ℕ) : ℝ) * t ^ n) t := by
        convert (hasDerivAt_id' t).pow (n + 1) using 1
        simp
      have h2 := (h1.const_mul (c n)).div_const (((n + 1 : ℕ) : ℝ) ^ 2)
      refine h2.congr_deriv ?_
      have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hn]
    have hsum_R : ∀ t ∈ Set.Ioo (-R) R, Summable fun n : ℕ ↦ f n t := by
      intro t ht
      refine Summable.of_norm_bounded summable_inv_sq_succ fun n ↦ ?_
      dsimp [f]
      rw [abs_div, abs_mul, abs_pow, abs_of_nonneg (sq_nonneg (((n + 1 : ℕ) : ℝ)))]
      have ht_le : |t| ≤ 1 := (abs_lt.mpr ht).le.trans hR1.le
      have hnum : |c n| * |t| ^ (n + 1) ≤ 1 := by
        calc |c n| * |t| ^ (n + 1) ≤ 1 * 1 :=
              mul_le_mul (hc n) (pow_le_one₀ (abs_nonneg t) ht_le) (pow_nonneg (abs_nonneg t) _)
                zero_le_one
          _ = 1 := one_mul 1
      exact div_le_div_of_nonneg_right hnum (sq_nonneg _)
    have hlu : SummableLocallyUniformlyOn
        (fun n ↦ derivWithin (fun t ↦ f n t) (Set.Ioo (-R) R)) (Set.Ioo (-R) R) := by
      refine SummableLocallyUniformlyOn_of_locally_bounded isOpen_Ioo fun _ hK _ ↦ ?_
      refine ⟨fun n : ℕ ↦ R ^ n, summable_geometric_of_lt_one hR0 hR1, fun n t ht ↦ ?_⟩
      have ht_ioo : t ∈ Set.Ioo (-R) R := hK ht
      rw [(hf_deriv n t).hasDerivWithinAt.derivWithin (isOpen_Ioo.uniqueDiffWithinAt ht_ioo),
        Real.norm_eq_abs, abs_div, abs_mul, abs_pow,
        abs_of_nonneg (Nat.cast_nonneg (n + 1) : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ))]
      have h1 : |c n| * |t| ^ n ≤ R ^ n := by
        calc |c n| * |t| ^ n ≤ 1 * R ^ n :=
              mul_le_mul (hc n) (pow_le_pow_left₀ (abs_nonneg t) (abs_lt.mpr ht_ioo).le n)
                (pow_nonneg (abs_nonneg t) n) zero_le_one
          _ = R ^ n := one_mul _
      have h2 : R ^ n / ((n + 1 : ℕ) : ℝ) ≤ R ^ n :=
        div_le_self (pow_nonneg hR0 n) (by exact_mod_cast Nat.succ_pos n)
      exact (div_le_div_of_nonneg_right h1 (by positivity)).trans h2
    have hdw := derivWithin_tsum isOpen_Ioo hr_ioo hsum_R hlu
      (fun n t _ ↦ (hf_deriv n t).differentiableAt)
    have hdw_eq : derivWithin (fun t ↦ ∑' n : ℕ, f n t) (Set.Ioo (-R) R) r =
        ∑' n : ℕ, c n * r ^ n / ((n + 1 : ℕ) : ℝ) := by
      rw [hdw]
      refine tsum_congr fun n ↦ ?_
      exact (hf_deriv n r).hasDerivWithinAt.derivWithin (isOpen_Ioo.uniqueDiffWithinAt hr_ioo)
    have hhd : HasDerivAt (fun t ↦ ∑' n : ℕ, f n t)
        (∑' n : ℕ, derivWithin (fun t ↦ f n t) (Set.Ioo (-R) R) r) r := by
      apply hasDerivAt_of_tendstoLocallyUniformlyOn isOpen_Ioo _ _
        (fun y hy ↦ (hsum_R y hy).hasSum) hr_ioo
        (f' := fun s : Finset ℕ ↦ fun a ↦ ∑ n ∈ s, derivWithin (fun t ↦ f n t) (Set.Ioo (-R) R) a)
      · obtain ⟨g, hg⟩ := hlu
        exact (hasSumLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.mp hg).congr_right
          fun _ hb ↦ (hg.tsum_eqOn hb).symm
      · filter_upwards with s t ht using HasDerivAt.fun_sum fun q _ ↦
          ((hf_deriv q t).differentiableAt.differentiableWithinAt.hasDerivWithinAt.hasDerivAt
            (isOpen_Ioo.mem_nhds ht))
    refine hhd.congr_deriv ?_
    rw [← hdw, hdw_eq]

/-- Power series expansion `negDilogReal r = ∑' n, r ^ (n + 1) / (n + 1) ^ 2` for `0 ≤ r < 1`. -/
theorem hasSum_negDilogReal {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun n : ℕ ↦ r ^ (n + 1) / ((n + 1 : ℕ) : ℝ) ^ 2) (negDilogReal r) := by
  let S : ℝ → ℝ := fun t ↦ ∑' n : ℕ, (1 : ℝ) * t ^ (n + 1) / ((n + 1 : ℕ) : ℝ) ^ 2
  obtain ⟨hS_cont, hS_deriv⟩ := continuousOn_and_hasDerivAt_dilogSeries (c := fun _ ↦ 1)
    (fun _ ↦ by norm_num)
  have hdiff_cont : ContinuousOn (fun t : ℝ ↦ S t - negDilogReal t) (Set.Icc 0 r) :=
    (hS_cont.mono (Set.Icc_subset_Icc_right hr1.le)).sub
      (continuousOn_negDilogReal.mono fun _ hx ↦ ⟨hx.1, hx.2.trans_lt hr1⟩)
  have hdiff_deriv : ∀ t ∈ Set.Ico 0 r, HasDerivAt (fun u : ℝ ↦ S u - negDilogReal u) 0 t := by
    intro t ht
    have ht_lt : t < r := (Set.mem_Ico.mp ht).2
    have ht_ge : 0 ≤ t := (Set.mem_Ico.mp ht).1
    have ht1 : t < 1 := lt_trans ht_lt hr1
    have hd1 := hS_deriv (by linarith) ht1
    by_cases ht0 : t = 0
    · subst ht0
      have hsum0 : HasSum (fun n : ℕ ↦ (1 : ℝ) * (0 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)) 1 := by
        have h := hasSum_single (0 : ℕ)
          (f := fun n : ℕ ↦ (1 : ℝ) * (0 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)) fun n hn ↦ by
            rw [zero_pow hn, mul_zero, zero_div]
        simpa using h
      have hd2 := hasDerivAt_negDilogReal_kernel one_pos
      rw [hsum0.tsum_eq] at hd1
      simp only [negLogOneSubDivKernel, ↓reduceIte] at hd2
      convert hd1.sub hd2 using 1
      ring
    · have ht_gt : 0 < t := lt_of_le_of_ne ht_ge (Ne.symm ht0)
      have hd2 := hasDerivAt_negDilogReal ht_gt ht1
      have hsum_log : HasSum (fun n : ℕ ↦ (1 : ℝ) * t ^ n / ((n + 1 : ℕ) : ℝ))
          (-Real.log (1 - t) / t) := by
        have h1 := (hasSum_pow_succ_div_log (r := t) (by rwa [abs_of_nonneg ht_gt.le])).div_const t
        refine h1.congr_fun fun n ↦ ?_
        have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [ht_gt.ne', hn]
        ring
      rw [hsum_log.tsum_eq] at hd1
      convert hd1.sub hd2 using 1
      ring
  have heq0 : S r - negDilogReal r = S 0 - negDilogReal 0 :=
    constant_of_has_deriv_right_zero hdiff_cont
      (fun t ht ↦ (hdiff_deriv t ht).hasDerivWithinAt) r ⟨hr0, le_rfl⟩
  have hS0 : S 0 = 0 := by simp [S]
  rw [hS0, negDilogReal_zero, sub_zero, sub_eq_zero] at heq0
  have hsumm : Summable (fun n : ℕ ↦ r ^ (n + 1) / ((n + 1 : ℕ) : ℝ) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) summable_inv_sq_succ
    exact div_le_div_of_nonneg_right (pow_le_one₀ hr0 hr1.le) (sq_nonneg _)
  have hSeq : S r = ∑' n : ℕ, r ^ (n + 1) / ((n + 1 : ℕ) : ℝ) ^ 2 := by
    simp [S]
  rw [← heq0, hSeq]
  exact hsumm.hasSum

/-- Power series expansion `posDilogReal r = ∑' n, (-1) ^ n * r ^ (n + 1) / (n + 1) ^ 2` for
`0 ≤ r ≤ 1`. -/
theorem hasSum_posDilogReal {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n * r ^ (n + 1) / ((n + 1 : ℕ) : ℝ) ^ 2) (posDilogReal r) := by
  let S : ℝ → ℝ := fun t ↦ ∑' n : ℕ, (-1 : ℝ) ^ n * t ^ (n + 1) / ((n + 1 : ℕ) : ℝ) ^ 2
  obtain ⟨hS_cont, hS_deriv⟩ := continuousOn_and_hasDerivAt_dilogSeries
    (c := fun n ↦ (-1 : ℝ) ^ n) (fun n ↦ by simp)
  have hdiff_cont : ContinuousOn (fun t : ℝ ↦ S t - posDilogReal t) (Set.Icc 0 r) :=
    (hS_cont.mono (Set.Icc_subset_Icc_right hr1)).sub
      (continuousOn_posDilogReal.mono (Set.Icc_subset_Icc_right hr1))
  have hdiff_deriv : ∀ t ∈ Set.Ico 0 r, HasDerivAt (fun u : ℝ ↦ S u - posDilogReal u) 0 t := by
    intro t ht
    have ht_lt : t < r := (Set.mem_Ico.mp ht).2
    have ht_ge : 0 ≤ t := (Set.mem_Ico.mp ht).1
    have ht1 : t < 1 := lt_of_lt_of_le ht_lt hr1
    have hd1 := hS_deriv (by linarith) ht1
    by_cases ht0 : t = 0
    · subst ht0
      have hsum0 : HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n * (0 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)) 1 := by
        have h := hasSum_single (0 : ℕ)
          (f := fun n : ℕ ↦ (-1 : ℝ) ^ n * (0 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)) fun n hn ↦ by
            rw [zero_pow hn, mul_zero, zero_div]
        simpa using h
      have hd2 := hasDerivAt_posDilogReal_kernel (by norm_num : (-1 : ℝ) < 0)
      rw [hsum0.tsum_eq] at hd1
      simp only [logOneAddDivKernel, ↓reduceIte] at hd2
      convert hd1.sub hd2 using 1
      ring
    · have ht_gt : 0 < t := lt_of_le_of_ne ht_ge (Ne.symm ht0)
      have hd2 := hasDerivAt_posDilogReal ht_gt
      have hsum_log : HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n * t ^ n / ((n + 1 : ℕ) : ℝ))
          (Real.log (1 + t) / t) := by
        have h1 :=
          (hasSum_alt_pow_succ_div_log (r := t) (by rwa [abs_of_nonneg ht_gt.le])).div_const t
        refine h1.congr_fun fun n ↦ ?_
        have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [ht_gt.ne', hn]
        ring
      rw [hsum_log.tsum_eq] at hd1
      convert hd1.sub hd2 using 1
      ring
  have heq0 : S r - posDilogReal r = S 0 - posDilogReal 0 :=
    constant_of_has_deriv_right_zero hdiff_cont
      (fun t ht ↦ (hdiff_deriv t ht).hasDerivWithinAt) r ⟨hr0, le_rfl⟩
  have hS0 : S 0 = 0 := by simp [S]
  rw [hS0, posDilogReal_zero, sub_zero, sub_eq_zero] at heq0
  have hsumm : Summable (fun n : ℕ ↦ (-1 : ℝ) ^ n * r ^ (n + 1) / ((n + 1 : ℕ) : ℝ) ^ 2) := by
    refine Summable.of_norm_bounded summable_inv_sq_succ fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (pow_nonneg hr0 _), abs_of_nonneg (sq_nonneg (((n + 1 : ℕ) : ℝ)))]
    exact div_le_div_of_nonneg_right (pow_le_one₀ hr0 hr1) (sq_nonneg _)
  rw [← heq0]
  exact hsumm.hasSum

/-- Euler alternating dilogarithm boundary value `posDilogReal 1 = π ^ 2 / 12`
(`\int_0^1 \frac{\log(1 + t)}{t}\,dt = \frac{\pi^2}{12}`). -/
theorem posDilogReal_one_eq_pi_sq_div_twelve : posDilogReal 1 = Real.pi ^ 2 / 12 := by
  have h1 := hasSum_posDilogReal zero_le_one le_rfl
  simp only [one_pow, mul_one] at h1
  have hzeta_shift : HasSum (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 6) := by
    have h := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
    simpa [Nat.add_comm] using h
  have hzeta_odd : HasSum (fun k : ℕ ↦ 1 / (((2 * k + 1) + 1 : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 24) := by
    have h := hzeta_shift.div_const 4
    have heq : (Real.pi ^ 2 / 6) / 4 = Real.pi ^ 2 / 24 := by ring
    rw [heq] at h
    refine h.congr_fun fun k ↦ ?_
    have hk : (((2 * k + 1) + 1 : ℕ) : ℝ) = 2 * ((k + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hk]
    ring
  have heven_summ : Summable (fun k : ℕ ↦ 1 / (((2 * k) + 1 : ℕ) : ℝ) ^ 2) :=
    summable_inv_sq_succ.comp_injective fun _ _ h ↦ by omega
  set b : ℝ := ∑' k : ℕ, 1 / (((2 * k) + 1 : ℕ) : ℝ) ^ 2
  have hzeta_even : HasSum (fun k : ℕ ↦ 1 / (((2 * k) + 1 : ℕ) : ℝ) ^ 2) b :=
    heven_summ.hasSum
  have hb_sum : b + Real.pi ^ 2 / 24 = Real.pi ^ 2 / 6 :=
    (hzeta_even.even_add_odd hzeta_odd).unique hzeta_shift
  have halt_even : HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ (2 * k) / (((2 * k) + 1 : ℕ) : ℝ) ^ 2) b := by
    refine hzeta_even.congr_fun fun k ↦ ?_
    simp [pow_mul]
  have halt_odd : HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ (2 * k + 1) / (((2 * k + 1) + 1 : ℕ) : ℝ) ^ 2)
      (-(Real.pi ^ 2 / 24)) := by
    refine hzeta_odd.neg.congr_fun fun k ↦ ?_
    rw [pow_succ, pow_mul]
    norm_num [neg_div]
  have halt_sum : posDilogReal 1 = b + -(Real.pi ^ 2 / 24) :=
    h1.unique (halt_even.even_add_odd halt_odd)
  linarith

/-- **Upper growth and distortion bounds for $\mathcal{C}_3$ (Lemma 4.2 `\label{lm4}`,
`\eqref{growth3}` and `\eqref{distortion3}` upper halves):** for every `f ∈ IsClassC3` and
`z ∈ Metric.ball (0 : ℂ) 1`,
`‖f z‖ ≤ 2 * ‖z‖ / (3 * (1 - ‖z‖)) + negDilogReal ‖z‖ / 3` and
`‖deriv f z‖ ≤ 2 / (3 * (1 - ‖z‖) ^ 2) + negLogOneSubDivKernel ‖z‖ / 3`. -/
theorem classC3_upper_growth_and_distortion {f : ℂ → ℂ} (hf : IsClassC3 f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖f z‖ ≤ 2 * ‖z‖ / (3 * (1 - ‖z‖)) + negDilogReal ‖z‖ / 3 ∧
      ‖deriv f z‖ ≤ 2 / (3 * (1 - ‖z‖) ^ 2) + negLogOneSubDivKernel ‖z‖ / 3 := by
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hr0 : 0 ≤ ‖z‖ := norm_nonneg z
  have h1z_ne : 1 - ‖z‖ ≠ 0 := sub_ne_zero.mpr hz_lt.ne'
  refine ⟨?_, ?_⟩
  · have hsum_f :=
      Complex.hasSum_taylorCoeffZero_mul_pow hf.isNormalizedAnalytic.differentiableOn hz
    have hsum_f' := (hasSum_nat_add_iff' 1).mpr hsum_f
    simp only [Finset.sum_range_one, pow_zero, mul_one, Complex.taylorCoeffZero_zero,
      hf.isNormalizedAnalytic.map_zero, sub_zero] at hsum_f'
    have hsum1 : HasSum (fun n : ℕ ↦ (2 / 3 : ℝ) * ‖z‖ ^ (n + 1))
        (2 * ‖z‖ / (3 * (1 - ‖z‖))) := by
      have h := (hasSum_pow_add_of_lt_one hr0 hz_lt 1).mul_left (2 / 3 : ℝ)
      have heq : (2 / 3 : ℝ) * (‖z‖ ^ 1 / (1 - ‖z‖)) = 2 * ‖z‖ / (3 * (1 - ‖z‖)) := by
        field_simp [h1z_ne]
      rw [heq] at h
      exact h
    have hsum2 : HasSum (fun n : ℕ ↦ ‖z‖ ^ (n + 1) / (3 * ((n + 1 : ℕ) : ℝ) ^ 2))
        (negDilogReal ‖z‖ / 3) := by
      have h := (hasSum_negDilogReal hr0 hz_lt).div_const (3 : ℝ)
      refine h.congr_fun fun n ↦ ?_
      ring
    have hsum_maj := hsum1.add hsum2
    refine le_of_tendsto_of_tendsto hsum_f'.norm hsum_maj
      (Eventually.of_forall fun s ↦ (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_))
    rw [norm_mul, norm_pow]
    have hc := classC3_taylorCoeff_bound hf (by omega : 1 ≤ n + 1)
    calc ‖Complex.taylorCoeffZero f (n + 1)‖ * ‖z‖ ^ (n + 1)
        ≤ (2 / 3 + 1 / (3 * ((n + 1 : ℕ) : ℝ) ^ 2)) * ‖z‖ ^ (n + 1) :=
          mul_le_mul_of_nonneg_right hc (pow_nonneg hr0 _)
      _ = (2 / 3 : ℝ) * ‖z‖ ^ (n + 1) + ‖z‖ ^ (n + 1) / (3 * ((n + 1 : ℕ) : ℝ) ^ 2) := by ring
  · have hf'_diff : DifferentiableOn ℂ (deriv f) (Metric.ball 0 1) :=
      hf.isNormalizedAnalytic.differentiableOn.deriv isOpen_ball
    have hsum_f' := Complex.hasSum_taylorCoeffZero_mul_pow hf'_diff hz
    have hsum1 : HasSum (fun n : ℕ ↦ (2 / 3 : ℝ) * (((n + 1 : ℕ) : ℝ) * ‖z‖ ^ n))
        (2 / (3 * (1 - ‖z‖) ^ 2)) := by
      have hgeom : HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * ‖z‖ ^ n) (1 / (1 - ‖z‖) ^ 2) := by
        have h1 : HasSum (fun n : ℕ ↦ ((n : ℕ) : ℝ) * ‖z‖ ^ n) (‖z‖ / (1 - ‖z‖) ^ 2) :=
          hasSum_coe_mul_geometric_of_norm_lt_one
            (by rw [Real.norm_of_nonneg hr0]; exact hz_lt)
        by_cases hz0 : z = 0
        · subst hz0
          simpa using (hasSum_single (0 : ℕ)
            (f := fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * (0 : ℝ) ^ n) fun n hn ↦ by simp [hn])
        · have hnorm_ne : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz0
          have h1' := (hasSum_nat_add_iff' 1).mpr h1
          simp only [Finset.sum_range_one, CharP.cast_eq_zero, zero_mul, sub_zero] at h1'
          have hdiv := h1'.div_const ‖z‖
          rw [div_div, mul_comm ((1 - ‖z‖) ^ 2), ← div_div, div_self hnorm_ne] at hdiv
          refine hdiv.congr_fun fun n ↦ ?_
          rw [pow_succ, ← mul_assoc, mul_div_cancel_right₀ _ hnorm_ne]
      have h := hgeom.mul_left (2 / 3 : ℝ)
      have heq : (2 / 3 : ℝ) * (1 / (1 - ‖z‖) ^ 2) = 2 / (3 * (1 - ‖z‖) ^ 2) := by
        field_simp [h1z_ne]
      rw [heq] at h
      exact h
    have hsum2 : HasSum (fun n : ℕ ↦ ‖z‖ ^ n / (3 * ((n + 1 : ℕ) : ℝ)))
        (negLogOneSubDivKernel ‖z‖ / 3) := by
      by_cases hz0 : z = 0
      · subst hz0
        simp only [norm_zero, negLogOneSubDivKernel, ↓reduceIte]
        have h := (hasSum_single (0 : ℕ)
          (f := fun n : ℕ ↦ (0 : ℝ) ^ n / (3 * ((n + 1 : ℕ) : ℝ)))
          fun n hn ↦ by simp [hn]).congr_fun fun n ↦ rfl
        simpa using h
      · have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
        have h1 := (hasSum_pow_succ_div_log (r := ‖z‖) (by rwa [abs_of_nonneg hr0])).div_const
          (3 * ‖z‖)
        have heq : -Real.log (1 - ‖z‖) / (3 * ‖z‖) = negLogOneSubDivKernel ‖z‖ / 3 := by
          simp [negLogOneSubDivKernel, hnorm_pos.ne']
          ring
        rw [heq] at h1
        refine h1.congr_fun fun n ↦ ?_
        have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hnorm_pos.ne', hn]
        ring
    have hsum_maj := hsum1.add hsum2
    refine le_of_tendsto_of_tendsto hsum_f'.norm hsum_maj
      (Eventually.of_forall fun s ↦ (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_))
    rw [norm_mul, norm_pow, taylorCoeffZero_deriv hf.isNormalizedAnalytic.differentiableOn n,
      norm_mul, Complex.norm_natCast]
    have hc := classC3_taylorCoeff_bound hf (by omega : 1 ≤ n + 1)
    have hstep : ((n + 1 : ℕ) : ℝ) * ‖Complex.taylorCoeffZero f (n + 1)‖ * ‖z‖ ^ n ≤
        ((n + 1 : ℕ) : ℝ) * (2 / 3 + 1 / (3 * ((n + 1 : ℕ) : ℝ) ^ 2)) * ‖z‖ ^ n :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by positivity))
        (pow_nonneg hr0 n)
    refine hstep.trans_eq ?_
    have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hn]

/-- Extremal function
$f_3(z) = \frac{2z}{3(1 - z)} - \frac{1}{3}\int_0^z \frac{\log(1 - \zeta)}{\zeta}\,d\zeta
= \sum_{n=1}^{\infty} \left(\frac{2}{3} + \frac{1}{3n^2}\right) z^n$ for $\mathcal{C}_3$. -/
noncomputable def extremalC3 (z : ℂ) : ℂ :=
  ∑' n : ℕ, (((2 / 3 + 1 / (3 * ((n + 1 : ℕ) : ℝ) ^ 2) : ℝ)) : ℂ) * z ^ (n + 1)

lemma summable_poly_mul_geom {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1) (k : ℕ) :
    Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ k * R ^ n) := by
  have hnorm : ‖R‖ < 1 := by rwa [Real.norm_of_nonneg hR0]
  have h1 := (summable_pow_mul_geometric_of_norm_lt_one k hnorm)
  by_cases hR_eq : R = 0
  · subst hR_eq
    refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
    have hn0 : n ≠ 0 := Finset.notMem_singleton.mp hn
    simp [zero_pow hn0]
  · have hshift := (summable_nat_add_iff 1).mpr h1
    have hdiv := hshift.div_const R
    refine hdiv.congr fun n ↦ ?_
    rw [pow_succ, mul_div_assoc, mul_div_cancel_right₀ _ hR_eq, Nat.add_comm]

lemma hasDerivAt_complex_powerSeries {a : ℕ → ℂ} {B : ℝ} (hB0 : 0 ≤ B)
    (ha : ∀ n : ℕ, ‖a n‖ ≤ B * ((n + 1 : ℕ) : ℝ) ^ 2)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt (fun w : ℂ ↦ ∑' n : ℕ, a n * w ^ (n + 1))
      (∑' n : ℕ, a n * ((n + 1 : ℕ) : ℂ) * z ^ n) z := by
  let R : ℝ := (‖z‖ + 1) / 2
  have hR0 : 0 ≤ R := by dsimp [R]; positivity
  have hR1 : R < 1 := by
    have := mem_ball_zero_iff.mp hz
    dsimp [R]; linarith
  have hz_ballR : z ∈ Metric.ball (0 : ℂ) R := by
    rw [mem_ball_zero_iff]
    have := mem_ball_zero_iff.mp hz
    dsimp [R]; linarith
  let f : ℕ → ℂ → ℂ := fun n w ↦ a n * w ^ (n + 1)
  have hf_deriv : ∀ n (w : ℂ), HasDerivAt (f n) (a n * ((n + 1 : ℕ) : ℂ) * w ^ n) w :=
    fun n w ↦ by
      have h1 : HasDerivAt (fun u : ℂ ↦ u ^ (n + 1)) (((n + 1 : ℕ) : ℂ) * w ^ n) w := by
        convert (hasDerivAt_id' w).pow (n + 1) using 1
        simp
      simpa [f, mul_assoc] using h1.const_mul (a n)
  have hsum_R : ∀ w ∈ Metric.ball (0 : ℂ) R, Summable fun n : ℕ ↦ f n w := by
    intro w hw
    refine Summable.of_norm_bounded
      ((summable_poly_mul_geom hR0 hR1 2).mul_left B) fun n ↦ ?_
    dsimp [f]
    rw [norm_mul, norm_pow]
    have hw_lt : ‖w‖ ≤ R := (mem_ball_zero_iff.mp hw).le
    calc ‖a n‖ * ‖w‖ ^ (n + 1)
        ≤ (B * ((n + 1 : ℕ) : ℝ) ^ 2) * R ^ (n + 1) :=
          mul_le_mul (ha n) (pow_le_pow_left₀ (norm_nonneg w) hw_lt _)
            (pow_nonneg (norm_nonneg w) _) (mul_nonneg hB0 (sq_nonneg _))
      _ ≤ (B * ((n + 1 : ℕ) : ℝ) ^ 2) * R ^ n := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hB0 (sq_nonneg _))
          rw [pow_succ]
          exact mul_le_of_le_one_right (pow_nonneg hR0 n) hR1.le
      _ = B * (((n + 1 : ℕ) : ℝ) ^ 2 * R ^ n) := by ring
  have hlu : SummableLocallyUniformlyOn
      (fun n ↦ derivWithin (fun w ↦ f n w) (Metric.ball 0 R)) (Metric.ball 0 R) := by
    refine SummableLocallyUniformlyOn_of_locally_bounded isOpen_ball fun _ hK _ ↦ ?_
    refine ⟨fun n : ℕ ↦ B * (((n + 1 : ℕ) : ℝ) ^ 3 * R ^ n),
      (summable_poly_mul_geom hR0 hR1 3).mul_left B, fun n w hw ↦ ?_⟩
    have hw_ball : w ∈ Metric.ball (0 : ℂ) R := hK hw
    rw [(hf_deriv n w).hasDerivWithinAt.derivWithin (isOpen_ball.uniqueDiffWithinAt hw_ball),
      norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
    have hw_le : ‖w‖ ≤ R := (mem_ball_zero_iff.mp hw_ball).le
    calc ‖a n‖ * ((n + 1 : ℕ) : ℝ) * ‖w‖ ^ n
        ≤ (B * ((n + 1 : ℕ) : ℝ) ^ 2) * ((n + 1 : ℕ) : ℝ) * R ^ n :=
          mul_le_mul (mul_le_mul_of_nonneg_right (ha n) (by positivity))
            (pow_le_pow_left₀ (norm_nonneg w) hw_le n) (pow_nonneg (norm_nonneg w) n)
            (by positivity)
      _ = B * (((n + 1 : ℕ) : ℝ) ^ 3 * R ^ n) := by ring
  have hdw := derivWithin_tsum isOpen_ball hz_ballR hsum_R hlu
    (fun n w _ ↦ (hf_deriv n w).differentiableAt)
  have hdw_eq : derivWithin (fun w ↦ ∑' n : ℕ, f n w) (Metric.ball 0 R) z =
      ∑' n : ℕ, a n * ((n + 1 : ℕ) : ℂ) * z ^ n := by
    rw [hdw]
    refine tsum_congr fun n ↦ ?_
    exact (hf_deriv n z).hasDerivWithinAt.derivWithin (isOpen_ball.uniqueDiffWithinAt hz_ballR)
  have hhd : HasDerivAt (fun w ↦ ∑' n : ℕ, f n w)
      (∑' n : ℕ, derivWithin (fun w ↦ f n w) (Metric.ball 0 R) z) z := by
    apply hasDerivAt_of_tendstoLocallyUniformlyOn isOpen_ball _ _
      (fun y hy ↦ (hsum_R y hy).hasSum) hz_ballR
      (f' := fun s : Finset ℕ ↦ fun w ↦ ∑ n ∈ s, derivWithin (fun u ↦ f n u) (Metric.ball 0 R) w)
    · obtain ⟨g, hg⟩ := hlu
      exact (hasSumLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.mp hg).congr_right
        fun _ hb ↦ (hg.tsum_eqOn hb).symm
    · filter_upwards with s w hw using HasDerivAt.fun_sum fun q _ ↦
        ((hf_deriv q w).differentiableAt.differentiableWithinAt.hasDerivWithinAt.hasDerivAt
          (isOpen_ball.mem_nhds hw))
  refine hhd.congr_deriv ?_
  rw [← hdw, hdw_eq]

/-- Taylor coefficients of `extremalC3`: `0` at `0` and `2 / 3 + 1 / (3 * n ^ 2)` for `n ≥ 1`. -/
theorem taylorCoeffZero_extremalC3 (n : ℕ) :
    Complex.taylorCoeffZero extremalC3 n =
      if n = 0 then 0 else (((2 / 3 + 1 / (3 * (n : ℝ) ^ 2) : ℝ)) : ℂ) := by
  have hsum : ∀ (z : ℂ), z ∈ Metric.ball (0 : ℂ) 1 →
      HasSum (fun m : ℕ ↦
        (if m = 0 then (0 : ℂ) else (((2 / 3 + 1 / (3 * (m : ℝ) ^ 2) : ℝ)) : ℂ)) * z ^ m)
        (extremalC3 z) := by
    intro z hz
    refine (hasSum_nat_add_iff' 1).mp ?_
    simp only [Finset.sum_range_one, ↓reduceIte, zero_mul, sub_zero, Nat.add_eq_zero_iff,
      one_ne_zero, and_false]
    have hR : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hsumm : Summable (fun m : ℕ ↦
        (((2 / 3 + 1 / (3 * ((m + 1 : ℕ) : ℝ) ^ 2) : ℝ)) : ℂ) * z ^ (m + 1)) := by
      refine Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg z) hR) fun m ↦ ?_
      rw [norm_mul, norm_pow, Complex.norm_real]
      have hc0 : 0 ≤ 2 / 3 + 1 / (3 * ((m + 1 : ℕ) : ℝ) ^ 2) := by positivity
      have hc1 : 2 / 3 + 1 / (3 * ((m + 1 : ℕ) : ℝ) ^ 2) ≤ 1 := by
        have hsq : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by
          have : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
          nlinarith
        have hdiv : 1 / (3 * ((m + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / 3 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
        linarith
      rw [Real.norm_of_nonneg hc0]
      calc (2 / 3 + 1 / (3 * ((m + 1 : ℕ) : ℝ) ^ 2)) * ‖z‖ ^ (m + 1)
          ≤ 1 * ‖z‖ ^ m := by
            refine mul_le_mul hc1 ?_ (pow_nonneg (norm_nonneg z) _) zero_le_one
            rw [pow_succ]
            exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg z) m) hR.le
        _ = ‖z‖ ^ m := one_mul _
    exact hsumm.hasSum
  exact Complex.taylorCoeffZero_eq_of_hasSum_on_ball hsum n

/-- `extremalC3` belongs to `IsClassC3` (witnessed by `g = extremalC2`). -/
theorem isClassC3_extremalC3 : IsClassC3 extremalC3 := by
  let c₃ : ℕ → ℂ := fun n ↦ (((2 / 3 + 1 / (3 * ((n + 1 : ℕ) : ℝ) ^ 2) : ℝ)) : ℂ)
  have hc₃_norm : ∀ n : ℕ, ‖c₃ n‖ ≤ 1 := fun n ↦ by
    dsimp [c₃]
    rw [Complex.norm_real]
    have hc0 : 0 ≤ 2 / 3 + 1 / (3 * ((n + 1 : ℕ) : ℝ) ^ 2) := by positivity
    have hc1 : 2 / 3 + 1 / (3 * ((n + 1 : ℕ) : ℝ) ^ 2) ≤ 1 := by
      have hsq : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
        nlinarith
      have hdiv : 1 / (3 * ((n + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / 3 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      linarith
    rwa [Real.norm_of_nonneg hc0]
  have hd1 : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt extremalC3 (∑' n : ℕ, c₃ n * ((n + 1 : ℕ) : ℂ) * z ^ n) z := by
    intro z hz
    exact hasDerivAt_complex_powerSeries zero_le_one
      (fun n ↦ (hc₃_norm n).trans (le_mul_of_one_le_right zero_le_one (by
        have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
        nlinarith))) hz
  have hf_diff : DifferentiableOn ℂ extremalC3 (Metric.ball 0 1) :=
    fun z hz ↦ (hd1 z hz).differentiableAt.differentiableWithinAt
  have hf_zero : extremalC3 0 = 0 := by simp [extremalC3]
  have hf'_zero : deriv extremalC3 0 = 1 := by
    rw [(hd1 0 (mem_ball_self one_pos)).deriv]
    have hsum0 : HasSum (fun n : ℕ ↦ c₃ n * ((n + 1 : ℕ) : ℂ) * (0 : ℂ) ^ n)
        (c₃ 0 * ((0 + 1 : ℕ) : ℂ) * (0 : ℂ) ^ 0) :=
      hasSum_single (0 : ℕ) fun n hn ↦ by rw [zero_pow hn, mul_zero]
    rw [hsum0.tsum_eq]
    dsimp [c₃]
    push_cast
    norm_num
  have hfA : Complex.IsNormalizedAnalytic extremalC3 :=
    Complex.isNormalizedAnalytic_iff.mpr ⟨hf_diff, hf_zero, hf'_zero⟩
  have hz_f' : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      z * deriv extremalC3 z = ∑' n : ℕ, (c₃ n * ((n + 1 : ℕ) : ℂ)) * z ^ (n + 1) := by
    intro z hz
    rw [(hd1 z hz).deriv, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [pow_succ']
    ring
  have hd2 : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt (fun w : ℂ ↦ w * deriv extremalC3 w)
        (∑' n : ℕ, (c₃ n * ((n + 1 : ℕ) : ℂ)) * ((n + 1 : ℕ) : ℂ) * z ^ n) z := by
    intro z hz
    have h1 := hasDerivAt_complex_powerSeries (a := fun n ↦ c₃ n * ((n + 1 : ℕ) : ℂ))
      zero_le_one (fun n ↦ by
        rw [norm_mul, Complex.norm_natCast]
        calc ‖c₃ n‖ * ((n + 1 : ℕ) : ℝ) ≤ 1 * ((n + 1 : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_right (hc₃_norm n) (by positivity)
          _ ≤ 1 * ((n + 1 : ℕ) : ℝ) ^ 2 := by
              have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
              nlinarith) hz
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact hz_f' w hw
  have hz_f'' : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      z * deriv (fun w : ℂ ↦ w * deriv extremalC3 w) z =
        ∑' n : ℕ, (c₃ n * ((n + 1 : ℕ) : ℂ) ^ 2) * z ^ (n + 1) := by
    intro z hz
    rw [(hd2 z hz).deriv, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [pow_succ']
    ring
  have hd3 : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt (fun w : ℂ ↦ w * deriv (fun u : ℂ ↦ u * deriv extremalC3 u) w)
        (∑' n : ℕ, (c₃ n * ((n + 1 : ℕ) : ℂ) ^ 2) * ((n + 1 : ℕ) : ℂ) * z ^ n) z := by
    intro z hz
    have h1 := hasDerivAt_complex_powerSeries (a := fun n ↦ c₃ n * ((n + 1 : ℕ) : ℂ) ^ 2)
      zero_le_one (fun n ↦ by
        rw [norm_mul, norm_pow, Complex.norm_natCast]
        calc ‖c₃ n‖ * ((n + 1 : ℕ) : ℝ) ^ 2 ≤ 1 * ((n + 1 : ℕ) : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_right (hc₃_norm n) (sq_nonneg _)) hz
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact hz_f'' w hw
  have h1z_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 - z ≠ 0 := fun _ hz ↦
    (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp hz)).ne_zero
  have hthird_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      deriv (fun w : ℂ ↦ w * deriv (fun u : ℂ ↦ u * deriv extremalC3 u) w) z =
        (1 + z) ^ 2 / (1 - z) ^ 4 := by
    intro z hz
    rw [(hd3 z hz).deriv]
    let a : ℕ → ℂ := fun n ↦ (((2 * ((n + 1 : ℕ) : ℝ) ^ 3 + ((n + 1 : ℕ) : ℝ)) / 3 : ℝ) : ℂ)
    have ha_eq : ∀ n : ℕ, (c₃ n * ((n + 1 : ℕ) : ℂ) ^ 2) * ((n + 1 : ℕ) : ℂ) = a n := by
      intro n
      dsimp [c₃, a]
      push_cast
      have hn : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      field_simp [hn]
    simp_rw [ha_eq]
    have hR : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hsumm : ∀ k : ℕ, Summable (fun n : ℕ ↦ a (n + k) * z ^ n) := by
      intro k
      refine Summable.of_norm_bounded
        ((summable_poly_mul_geom (norm_nonneg z) hR 3).mul_left (((k + 1 : ℕ) : ℝ) ^ 3))
        fun n ↦ ?_
      rw [norm_mul, norm_pow]
      dsimp [a]
      rw [Complex.norm_real]
      have hpos : 0 ≤ (2 * ((n + k + 1 : ℕ) : ℝ) ^ 3 + ((n + k + 1 : ℕ) : ℝ)) / 3 := by positivity
      rw [Real.norm_of_nonneg hpos]
      have hnk : ((n + k + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) := by
        push_cast; nlinarith
      have hcube : ((n + k + 1 : ℕ) : ℝ) ^ 3 ≤
          (((k + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) ^ 3 :=
        pow_le_pow_left₀ (by positivity) hnk 3
      have hle : (2 * ((n + k + 1 : ℕ) : ℝ) ^ 3 + ((n + k + 1 : ℕ) : ℝ)) / 3 ≤
          ((k + 1 : ℕ) : ℝ) ^ 3 * ((n + 1 : ℕ) : ℝ) ^ 3 := by
        have h1 : ((n + k + 1 : ℕ) : ℝ) ≤ ((n + k + 1 : ℕ) : ℝ) ^ 3 := by
          have hge : (1 : ℝ) ≤ ((n + k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (n + k)
          nlinarith [sq_nonneg ((n + k + 1 : ℕ) : ℝ)]
        have h2 : (((k + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) ^ 3 =
            ((k + 1 : ℕ) : ℝ) ^ 3 * ((n + 1 : ℕ) : ℝ) ^ 3 := by ring
        linarith
      calc (2 * ((n + k + 1 : ℕ) : ℝ) ^ 3 + ((n + k + 1 : ℕ) : ℝ)) / 3 * ‖z‖ ^ n
          ≤ (((k + 1 : ℕ) : ℝ) ^ 3 * ((n + 1 : ℕ) : ℝ) ^ 3) * ‖z‖ ^ n :=
            mul_le_mul_of_nonneg_right hle (pow_nonneg (norm_nonneg z) n)
        _ = ((k + 1 : ℕ) : ℝ) ^ 3 * (((n + 1 : ℕ) : ℝ) ^ 3 * ‖z‖ ^ n) := by ring
    have hstep : ∀ b : ℕ → ℂ,
        Summable (fun n : ℕ ↦ b n * z ^ n) →
        Summable (fun n : ℕ ↦ b (n + 1) * z ^ n) →
        (1 - z) * (∑' n : ℕ, b n * z ^ n) =
          b 0 + z * (∑' n : ℕ, (b (n + 1) - b n) * z ^ n) := by
      intro b hb0 hb1
      have h0 := hb0.tsum_eq_zero_add
      simp only [pow_zero, mul_one] at h0
      have hsub : (∑' n : ℕ, b (n + 1) * z ^ n) - (∑' n : ℕ, b n * z ^ n) =
          ∑' n : ℕ, (b (n + 1) - b n) * z ^ n := by
        rw [← hb1.tsum_sub hb0]
        refine tsum_congr fun n ↦ by ring
      calc (1 - z) * (∑' n : ℕ, b n * z ^ n)
          = (∑' n : ℕ, b n * z ^ n) - z * (∑' n : ℕ, b n * z ^ n) := by ring
        _ = (b 0 + ∑' n : ℕ, b (n + 1) * z ^ (n + 1)) - z * (∑' n : ℕ, b n * z ^ n) := by
            rw [h0]
        _ = b 0 + z * ((∑' n : ℕ, b (n + 1) * z ^ n) - (∑' n : ℕ, b n * z ^ n)) := by
            have hmul : (∑' n : ℕ, b (n + 1) * z ^ (n + 1)) =
                z * (∑' n : ℕ, b (n + 1) * z ^ n) := by
              rw [← tsum_mul_left]
              refine tsum_congr fun n ↦ by rw [pow_succ']; ring
            rw [hmul]; ring
        _ = b 0 + z * (∑' n : ℕ, (b (n + 1) - b n) * z ^ n) := by rw [hsub]
    let d1 : ℕ → ℂ := fun n ↦ a (n + 1) - a n
    let d2 : ℕ → ℂ := fun n ↦ d1 (n + 1) - d1 n
    let d3 : ℕ → ℂ := fun n ↦ d2 (n + 1) - d2 n
    have hd1_s0 : Summable (fun n : ℕ ↦ d1 n * z ^ n) := by
      simpa [d1, sub_mul] using (hsumm 1).sub (hsumm 0)
    have hd1_s1 : Summable (fun n : ℕ ↦ d1 (n + 1) * z ^ n) := by
      simpa [d1, sub_mul, Nat.add_assoc] using (hsumm 2).sub (hsumm 1)
    have hd2_s0 : Summable (fun n : ℕ ↦ d2 n * z ^ n) := by
      simpa [d2, sub_mul] using hd1_s1.sub hd1_s0
    have hd2_s1 : Summable (fun n : ℕ ↦ d2 (n + 1) * z ^ n) := by
      have hs2 : Summable (fun n : ℕ ↦ d1 (n + 2) * z ^ n) := by
        simpa [d1, sub_mul, Nat.add_assoc] using (hsumm 3).sub (hsumm 2)
      simpa [d2, sub_mul, Nat.add_assoc] using hs2.sub hd1_s1
    have hd3_s0 : Summable (fun n : ℕ ↦ d3 n * z ^ n) := by
      simpa [d3, sub_mul] using hd2_s1.sub hd2_s0
    have hd3_s1 : Summable (fun n : ℕ ↦ d3 (n + 1) * z ^ n) := by
      have hs2 : Summable (fun n : ℕ ↦ d2 (n + 2) * z ^ n) := by
        have hs3 : Summable (fun n : ℕ ↦ d1 (n + 3) * z ^ n) := by
          simpa [d1, sub_mul, Nat.add_assoc] using (hsumm 4).sub (hsumm 3)
        have hs2' : Summable (fun n : ℕ ↦ d1 (n + 2) * z ^ n) := by
          simpa [d1, sub_mul, Nat.add_assoc] using (hsumm 3).sub (hsumm 2)
        simpa [d2, sub_mul, Nat.add_assoc] using hs3.sub hs2'
      simpa [d3, sub_mul, Nat.add_assoc] using hs2.sub hd2_s1
    have hd4_zero : ∀ n : ℕ, d3 (n + 1) - d3 n = 0 := by
      intro n
      dsimp [d3, d2, d1, a]
      push_cast
      ring
    have hd3_sum : (1 - z) * (∑' n : ℕ, d3 n * z ^ n) = d3 0 := by
      rw [hstep d3 hd3_s0 hd3_s1]
      simp [hd4_zero]
    have ha0 : a 0 = 1 := by dsimp [a]; push_cast; norm_num
    have hd1_0 : d1 0 = 5 := by dsimp [d1, a]; push_cast; norm_num
    have hd2_0 : d2 0 = 8 := by dsimp [d2, d1, a]; push_cast; norm_num
    have hd3_0 : d3 0 = 4 := by dsimp [d3, d2, d1, a]; push_cast; norm_num
    have hpoly : (1 - z) ^ 4 * (∑' n : ℕ, a n * z ^ n) = (1 + z) ^ 2 := by
      calc (1 - z) ^ 4 * (∑' n : ℕ, a n * z ^ n)
          = (1 - z) ^ 3 * ((1 - z) * (∑' n : ℕ, a n * z ^ n)) := by ring
        _ = (1 - z) ^ 3 * (a 0 + z * (∑' n : ℕ, d1 n * z ^ n)) := by
            rw [hstep a (hsumm 0) (hsumm 1)]
        _ = (1 - z) ^ 3 * a 0 +
              z * (1 - z) ^ 2 * ((1 - z) * (∑' n : ℕ, d1 n * z ^ n)) := by ring
        _ = (1 - z) ^ 3 * a 0 +
              z * (1 - z) ^ 2 * (d1 0 + z * (∑' n : ℕ, d2 n * z ^ n)) := by
            rw [hstep d1 hd1_s0 hd1_s1]
        _ = (1 - z) ^ 3 * a 0 + z * (1 - z) ^ 2 * d1 0 +
              z ^ 2 * (1 - z) * ((1 - z) * (∑' n : ℕ, d2 n * z ^ n)) := by ring
        _ = (1 - z) ^ 3 * a 0 + z * (1 - z) ^ 2 * d1 0 +
              z ^ 2 * (1 - z) * (d2 0 + z * (∑' n : ℕ, d3 n * z ^ n)) := by
            rw [hstep d2 hd2_s0 hd2_s1]
        _ = (1 - z) ^ 3 * a 0 + z * (1 - z) ^ 2 * d1 0 + z ^ 2 * (1 - z) * d2 0 +
              z ^ 3 * ((1 - z) * (∑' n : ℕ, d3 n * z ^ n)) := by ring
        _ = (1 - z) ^ 3 * a 0 + z * (1 - z) ^ 2 * d1 0 + z ^ 2 * (1 - z) * d2 0 +
              z ^ 3 * d3 0 := by rw [hd3_sum]
        _ = (1 + z) ^ 2 := by rw [ha0, hd1_0, hd2_0, hd3_0]; ring
    rw [eq_div_iff (pow_ne_zero 4 (h1z_ne z hz)), mul_comm]
    exact hpoly
  have hg_conv : Complex.IsConvexAnalytic extremalC2 := by
    have h1z : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 - z ≠ 0 := h1z_ne
    have hf2_diff : DifferentiableOn ℂ extremalC2 (Metric.ball 0 1) :=
      differentiableOn_id.div ((differentiableOn_const 1).sub differentiableOn_id) h1z
    have hf2A : Complex.IsNormalizedAnalytic extremalC2 :=
      Complex.isNormalizedAnalytic_iff.mpr
        ⟨hf2_diff, extremalC2_zero, by rw [deriv_extremalC2 (mem_ball_self one_pos)]; norm_num⟩
    refine Complex.isConvexAnalytic_iff.mpr
      ⟨hf2A, fun z hz ↦ by
        rw [deriv_extremalC2 hz]; exact div_ne_zero one_ne_zero (pow_ne_zero 2 (h1z z hz)),
      fun z hz ↦ ?_⟩
    have hf2'' : deriv (deriv extremalC2) z = 2 / (1 - z) ^ 3 := by
      have h1 : HasDerivAt (fun w : ℂ ↦ 1 / (1 - w) ^ 2) (2 / (1 - z) ^ 3) z := by
        have hpow : HasDerivAt (fun w : ℂ ↦ (1 - w) ^ 2) (-2 * (1 - z)) z := by
          refine (((hasDerivAt_id' z).const_sub 1).pow 2).congr_deriv ?_
          ring
        have hdiv := (hasDerivAt_const z (1 : ℂ)).div hpow (pow_ne_zero 2 (h1z z hz))
        refine hdiv.congr_deriv ?_
        field_simp [h1z z hz]; ring
      have hev : deriv extremalC2 =ᶠ[𝓝 z] fun w : ℂ ↦ 1 / (1 - w) ^ 2 :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦ deriv_extremalC2 hw
      exact (h1.congr_of_eventuallyEq hev).deriv
    rw [deriv_extremalC2 hz, hf2'']
    have h_alg : 1 + z * (2 / (1 - z) ^ 3) / (1 / (1 - z) ^ 2) = (1 + z) / (1 - z) := by
      field_simp [h1z z hz]; ring
    rw [h_alg]
    rw [Complex.div_re, Complex.normSq_eq_norm_sq, ← add_div]
    have hnum : 0 < (1 + z).re * (1 - z).re + (1 + z).im * (1 - z).im := by
      simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add,
        Complex.sub_re, Complex.sub_im, zero_sub]
      have hnsq : z.re * z.re + z.im * z.im = ‖z‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      nlinarith [norm_nonneg z]
    exact div_pos hnum (sq_pos_of_pos (norm_pos_iff.mpr (h1z z hz)))
  refine ⟨hfA, extremalC2, hg_conv, fun z hz ↦ ?_⟩
  have hd_g : deriv (fun w : ℂ ↦ w * deriv extremalC2 w) z = (1 + z) / (1 - z) ^ 3 := by
    have hev : (fun w : ℂ ↦ w * deriv extremalC2 w) =ᶠ[𝓝 z] fun w : ℂ ↦ w / (1 - w) ^ 2 :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦ by
        dsimp only; rw [deriv_extremalC2 hw, mul_one_div]
    have h1 : HasDerivAt (fun w : ℂ ↦ w / (1 - w) ^ 2) ((1 + z) / (1 - z) ^ 3) z := by
      have hpow : HasDerivAt (fun w : ℂ ↦ (1 - w) ^ 2) (-2 * (1 - z)) z := by
        refine (((hasDerivAt_id' z).const_sub 1).pow 2).congr_deriv ?_
        ring
      have hdiv := (hasDerivAt_id' z).div hpow (pow_ne_zero 2 (h1z_ne z hz))
      refine hdiv.congr_deriv ?_
      field_simp [h1z_ne z hz]; ring
    exact (h1.congr_of_eventuallyEq hev).deriv
  rw [hthird_eq z hz, hd_g]
  have h_alg : ((1 + z) ^ 2 / (1 - z) ^ 4) / ((1 + z) / (1 - z) ^ 3) = (1 + z) / (1 - z) := by
    have h1pz : 1 + z ≠ 0 := by
      intro h0
      have hz_eq : z = -1 := eq_neg_of_add_eq_zero_right h0
      have hnorm := mem_ball_zero_iff.mp hz
      rw [hz_eq, norm_neg, norm_one] at hnorm
      exact lt_irrefl 1 hnorm
    field_simp [h1z_ne z hz, h1pz]
  rw [h_alg, Complex.div_re, Complex.normSq_eq_norm_sq, ← add_div]
  have hnum : 0 < (1 + z).re * (1 - z).re + (1 + z).im * (1 - z).im := by
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add,
      Complex.sub_re, Complex.sub_im, zero_sub]
    have hnsq : z.re * z.re + z.im * z.im = ‖z‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    nlinarith [norm_nonneg z]
  exact div_pos hnum (sq_pos_of_pos (norm_pos_iff.mpr (h1z_ne z hz)))

end DilogAndExtremalC3
end Papers.arxiv_2605_22930
