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

public import Papers.arxiv_2605_22930.Basic

import PaperLib.Analysis.UnivalentFunctions.Nunokawa
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Coefficient, Growth, Distortion, and Extremal Bounds for $\mathcal{C}_1$

Formalizes the inclusion bridge from `Complex.jacks_lemma_of_order`
(`re_quot_pos_of_re_id_deriv_quot_pos`), Kaplan's univalence for $\mathcal{C}_1$
(`IsClassC1.isSchlicht`), Lemma 2.1 (`\label{lm1}`,
`classC1_taylorCoeff_bound`), Lemma 2.2 (`\label{lm2}`, `classC1_growth_and_distortion`), and the
extremal function $f_1(z) = \frac{2z}{1+z} - \log(1+z)$ (`extremalC1`, `isClassC1_extremalC1`,
`boundaryDistAtZero_extremalC1`) from Section 2 of `arXiv:2605.22930`.

## Main declarations

- `Papers.arxiv_2605_22930.re_quot_pos_of_re_id_deriv_quot_pos`: Jack's lemma differential
  inequality implying $\mathrm{Re}(F(z)/G(z)) > 0$ from
  $\mathrm{Re}((zF'(z))/G'(z)) > 0$ when $G$ is starlike.
- `Papers.arxiv_2605_22930.IsClassC1.isSchlicht`: univalence of functions in $\mathcal{C}_1$.
- `Papers.arxiv_2605_22930.classC1_taylorCoeff_bound`: Lemma 2.1,
  `|a_n| ≤ 2 - 1 / n` for `f ∈ IsClassC1`.
- `Papers.arxiv_2605_22930.classC1_growth_and_distortion`: Lemma 2.2, sharp
  growth and distortion bounds on `Metric.ball (0 : ℂ) 1` for `f ∈ IsClassC1`.
- `Papers.arxiv_2605_22930.extremalC1`, `Papers.arxiv_2605_22930.isClassC1_extremalC1`,
  `Papers.arxiv_2605_22930.boundaryDistAtZero_extremalC1`: the extremal function
  $f_1(z) = \frac{2z}{1+z} - \log(1+z)$ and its exact boundary distance $1 - \log 2$.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped Interval Real

namespace Papers.arxiv_2605_22930

/-! ### Jack's lemma inclusion bridge and univalence of $\mathcal{C}_1$ -/

section InclusionAndUnivalence

private lemma differentiableOn_tsum_pow_of_norm_le {c : ℕ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hc : ∀ n : ℕ, ‖c n‖ ≤ M) :
    DifferentiableOn ℂ (fun z : ℂ ↦ ∑' n : ℕ, c n * z ^ n) (Metric.ball 0 1) := by
  intro z hz
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  let r : ℝ := (‖z‖ + 1) / 2
  have hr_pos : 0 < r := by dsimp [r]; linarith [norm_nonneg z]
  have hr_lt : r < 1 := by dsimp [r]; linarith
  have hzr : z ∈ Metric.ball (0 : ℂ) r := by rw [mem_ball_zero_iff]; dsimp [r]; linarith
  have hd_r : DifferentiableOn ℂ (fun w : ℂ ↦ ∑' n : ℕ, c n * w ^ n) (Metric.ball 0 r) :=
    Complex.differentiableOn_tsum_of_summable_norm
      ((summable_geometric_of_lt_one hr_pos.le hr_lt).mul_left M)
      (fun n ↦ (differentiableOn_const _).mul (differentiableOn_id.pow n))
      isOpen_ball
      (fun n w hw ↦ by
        rw [norm_mul, norm_pow]
        exact mul_le_mul (hc n)
          (pow_le_pow_left₀ (norm_nonneg w) (mem_ball_zero_iff.mp hw).le n)
          (pow_nonneg (norm_nonneg w) n) hM)
  exact (hd_r.differentiableAt (isOpen_ball.mem_nhds hzr)).differentiableWithinAt

private lemma mul_deriv_div_eq_neg_of_norm_eq_one {w : ℂ} (hw : ‖w‖ = 1) (hw1 : w ≠ 1) :
    w / (1 - w) ^ 2 = -(((‖1 - w‖ ^ 2 : ℝ) : ℂ)⁻¹) := by
  have hw_ne : w ≠ 0 := fun h0 ↦ by simp [h0] at hw
  have h1w : 1 - w ≠ 0 := sub_ne_zero.mpr hw1.symm
  have hconj : starRingEnd ℂ w = w⁻¹ := by
    apply mul_left_cancel₀ hw_ne
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hw, one_pow, Complex.ofReal_one,
      mul_inv_cancel₀ hw_ne]
  have hnsq : ((‖1 - w‖ ^ 2 : ℝ) : ℂ) = (1 - w) * (1 - w⁻¹) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sub, map_one, hconj]
  rw [hnsq]
  field_simp [h1w, hw_ne]
  ring

private lemma exists_radius_re_add_one_ne_zero {P : ℂ → ℂ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hP : DifferentiableOn ℂ P (Metric.ball 0 1))
    (hre : ∀ z ∈ Metric.closedBall (0 : ℂ) r, 0 ≤ (P z).re) :
    ∃ R : ℝ, r < R ∧ R < 1 ∧ ∀ z ∈ Metric.ball (0 : ℂ) R, P z + 1 ≠ 0 := by
  let U : Set ℂ := Metric.ball (0 : ℂ) 1 ∩ {z : ℂ | P z + 1 ≠ 0}
  have hU_open : IsOpen U :=
    (hP.continuousOn.add continuousOn_const).isOpen_inter_preimage isOpen_ball isOpen_ne
  have hsub : Metric.closedBall (0 : ℂ) r ⊆ U := by
    intro z hz
    refine ⟨closedBall_subset_ball hr1 hz, fun h0 ↦ ?_⟩
    have hre0 := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hre0
    linarith [hre z hz]
  obtain ⟨δ, hδ_pos, hthick⟩ :=
    (isCompact_closedBall (0 : ℂ) r).exists_thickening_subset_open hU_open hsub
  refine ⟨min ((r + 1) / 2) (r + δ), lt_min (by linarith) (by linarith),
    (min_le_left _ _).trans_lt (by linarith), fun z hz ↦ ?_⟩
  have hz_lt : ‖z‖ < r + δ := (mem_ball_zero_iff.mp hz).trans_le (min_le_right _ _)
  by_cases hzr : ‖z‖ ≤ r
  · exact (hsub (mem_closedBall_zero_iff.mpr hzr)).2
  · have hrz : r < ‖z‖ := lt_of_not_ge hzr
    have hz_pos : 0 < ‖z‖ := hr0.trans hrz
    let w : ℂ := ((r / ‖z‖ : ℝ) : ℂ) * z
    have hw_cb : w ∈ Metric.closedBall (0 : ℂ) r := by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg hr0.le hz_pos.le), div_mul_cancel₀ _ hz_pos.ne']
    have hdist : dist z w < δ := by
      rw [dist_eq_norm]
      have hsub_eq : z - w = ((1 - r / ‖z‖ : ℝ) : ℂ) * z := by
        dsimp [w]; push_cast; ring
      have h1r : 0 ≤ 1 - r / ‖z‖ := sub_nonneg.mpr ((div_le_one hz_pos).mpr hrz.le)
      rw [hsub_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg h1r, sub_mul, one_mul,
        div_mul_cancel₀ _ hz_pos.ne']
      linarith
    exact (hthick (mem_thickening_iff.mpr ⟨w, hw_cb, hdist⟩)).2

/-- **Jack's lemma differential-inequality bridge:** if `F, G` are holomorphic on
`Metric.ball 0 1` vanishing at `0` with `deriv F 0 = 1`, `0 < (deriv G 0).re`, `G` starlike
(`0 < (z * deriv G z / G z).re` for `z ≠ 0`), and `0 < (deriv F z / deriv G z).re` on
`Metric.ball 0 1`, then `0 < (dslope F 0 z / dslope G 0 z).re` for all `z ∈ Metric.ball 0 1`. -/
theorem re_quot_pos_of_re_id_deriv_quot_pos {F G : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F (Metric.ball 0 1)) (hF0 : F 0 = 0) (hF'0 : deriv F 0 = 1)
    (hG_diff : DifferentiableOn ℂ G (Metric.ball 0 1)) (hG0 : G 0 = 0)
    (hG'0_re : 0 < (deriv G 0).re)
    (hG'_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv G z ≠ 0)
    (hdG_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope G 0 z ≠ 0)
    (hG_star : ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → 0 < (z * deriv G z / G z).re)
    (hre_deriv : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (deriv F z / deriv G z).re)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    0 < (dslope F 0 z / dslope G 0 z).re := by
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  let p : ℂ → ℂ := fun w ↦ dslope F 0 w / dslope G 0 w
  have hp_diff : DifferentiableOn ℂ p (Metric.ball 0 1) :=
    ((Complex.differentiableOn_dslope (isOpen_ball.mem_nhds h0_mem)).mpr hF_diff).div
      ((Complex.differentiableOn_dslope (isOpen_ball.mem_nhds h0_mem)).mpr hG_diff) hdG_ne
  have hp0 : p 0 = (deriv G 0)⁻¹ := by
    simp [p, dslope_same, hF'0]
  have hp0_re : 0 < (p 0).re := by
    rw [hp0, Complex.inv_re]
    exact div_pos hG'0_re (Complex.normSq_pos.mpr (fun h0 ↦ by simp [h0] at hG'0_re))
  let P : ℂ → ℂ := fun w ↦ (p w - Complex.I * ((p 0).im : ℂ)) / ((p 0).re : ℂ)
  have hP_diff : DifferentiableOn ℂ P (Metric.ball 0 1) :=
    (hp_diff.sub (differentiableOn_const _)).div_const _
  have hP0 : P 0 = 1 := by
    dsimp [P]
    have hsplit : p 0 - Complex.I * ((p 0).im : ℂ) = ((p 0).re : ℂ) := by
      linear_combination -(Complex.re_add_im (p 0))
    rw [hsplit, div_self (Complex.ofReal_ne_zero.mpr hp0_re.ne')]
  have hP_re_eq : ∀ w : ℂ, (P w).re = (p w).re / (p 0).re := fun w ↦ by
    simp [P]
  by_contra hnot_pos
  push Not at hnot_pos
  have hPz_le : (P z).re ≤ 0 := by
    rw [hP_re_eq]
    exact div_nonpos_of_nonpos_of_nonneg hnot_pos hp0_re.le
  let S : Set ℝ := {r ∈ Set.Icc (0 : ℝ) 1 | ∃ w ∈ Metric.closedBall (0 : ℂ) r, (P w).re ≤ 0}
  have hS_ne : S.Nonempty :=
    ⟨‖z‖, ⟨norm_nonneg z, (mem_ball_zero_iff.mp hz).le⟩,
      ⟨z, mem_closedBall_zero_iff.mpr le_rfl, hPz_le⟩⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ hs ↦ hs.1.1⟩
  let r₀ : ℝ := sInf S
  have hr₀_ge : 0 ≤ r₀ := le_csInf hS_ne fun _ hs ↦ hs.1.1
  have hr₀_le : r₀ ≤ ‖z‖ := csInf_le hS_bdd ⟨⟨norm_nonneg z, (mem_ball_zero_iff.mp hz).le⟩,
    ⟨z, mem_closedBall_zero_iff.mpr le_rfl, hPz_le⟩⟩
  have hr₀_lt : r₀ < 1 := hr₀_le.trans_lt (mem_ball_zero_iff.mp hz)
  have hball_pos : ∀ w ∈ Metric.ball (0 : ℂ) r₀, 0 < (P w).re := by
    intro w hw
    by_contra hle
    push Not at hle
    have hw_lt : ‖w‖ < r₀ := mem_ball_zero_iff.mp hw
    have hw_mem : ‖w‖ ∈ S :=
      ⟨⟨norm_nonneg w, hw_lt.le.trans hr₀_lt.le⟩,
        ⟨w, mem_closedBall_zero_iff.mpr le_rfl, hle⟩⟩
    exact not_lt_of_ge (csInf_le hS_bdd hw_mem) hw_lt
  have hr₀_pos : 0 < r₀ := by
    rcases eq_or_lt_of_le hr₀_ge with h0 | hpos
    · exfalso
      have hre_cont : ContinuousOn (fun u : ℂ ↦ (P u).re) (Metric.ball 0 1) :=
        Complex.continuous_re.comp_continuousOn hP_diff.continuousOn
      have hopen1 : IsOpen (Metric.ball (0 : ℂ) 1 ∩ {u : ℂ | 0 < (P u).re}) :=
        hre_cont.isOpen_inter_preimage isOpen_ball isOpen_Ioi
      obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp hopen1
        0 ⟨h0_mem, by simp [hP0]⟩
      let r₁ : ℝ := min ((1 : ℝ) / 2) (δ / 2)
      have hr₁_pos : 0 < r₁ := lt_min (by norm_num) (half_pos hδ_pos)
      have hr₁_le : r₁ ≤ r₀ := by
        refine le_csInf hS_ne fun r hr ↦ ?_
        by_contra hr_lt
        push Not at hr_lt
        obtain ⟨w, hw_cb, hw_le⟩ := hr.2
        have hw_norm_lt : ‖w‖ < δ :=
          (mem_closedBall_zero_iff.mp hw_cb).trans_lt (hr_lt.trans ((min_le_right _ _).trans_lt
            (half_lt_self hδ_pos)))
        have hw_mem : w ∈ Metric.ball (0 : ℂ) 1 ∩ {u : ℂ | 0 < (P u).re} :=
          hδ_ball (by simpa [Metric.mem_ball, Complex.dist_eq] using hw_norm_lt)
        linarith [show 0 < (P w).re from hw_mem.2]
      linarith
    · exact hpos
  have hcb_nonneg : ∀ w ∈ Metric.closedBall (0 : ℂ) r₀, 0 ≤ (P w).re := by
    intro w hw
    by_cases hw_lt : ‖w‖ < r₀
    · exact (hball_pos w (mem_ball_zero_iff.mpr hw_lt)).le
    · have hw_eq : ‖w‖ = r₀ := le_antisymm (mem_closedBall_zero_iff.mp hw) (not_lt.mp hw_lt)
      have hseq : Tendsto (fun n : ℕ ↦ ((1 - 1 / ((n + 2 : ℕ) : ℝ) : ℝ) : ℂ) * w) atTop (𝓝 w) := by
        have h1 : Tendsto (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ)) atTop atTop :=
          tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
        have h2 : Tendsto (fun n : ℕ ↦ (1 - 1 / ((n + 2 : ℕ) : ℝ))) atTop (𝓝 (1 - 0)) :=
          tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop h1)
        rw [sub_zero] at h2
        simpa using ((Complex.continuous_ofReal.tendsto 1).comp h2).mul_const w
      have hw_mem : w ∈ Metric.ball (0 : ℂ) 1 :=
        mem_ball_zero_iff.mpr (hw_eq.trans_lt hr₀_lt)
      have hcont : ContinuousAt (fun u : ℂ ↦ (P u).re) w :=
        Complex.continuous_re.continuousAt.comp
          (hP_diff.differentiableAt (isOpen_ball.mem_nhds hw_mem)).continuousAt
      refine ge_of_tendsto (hcont.tendsto.comp hseq) (Eventually.of_forall fun n ↦ ?_)
      have hn_pos : (0 : ℝ) < (n + 2 : ℕ) := by positivity
      have h1 : 0 < 1 - 1 / ((n + 2 : ℕ) : ℝ) := by
        rw [sub_pos, div_lt_one hn_pos]; exact_mod_cast (by omega : 1 < n + 2)
      have h2 : 1 - 1 / ((n + 2 : ℕ) : ℝ) < 1 := by
        rw [sub_lt_self_iff]; positivity
      refine (hball_pos _ ?_).le
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg h1.le, hw_eq]
      exact mul_lt_of_lt_one_left hr₀_pos h2
  have hex_z₀ : ∃ z₀ ∈ Metric.sphere (0 : ℂ) r₀, (P z₀).re = 0 := by
    have hcomp : IsCompact (Metric.sphere (0 : ℂ) r₀) := isCompact_sphere 0 r₀
    have hsub : Metric.sphere (0 : ℂ) r₀ ⊆ Metric.ball (0 : ℂ) 1 :=
      Metric.sphere_subset_closedBall.trans (closedBall_subset_ball hr₀_lt)
    have hcont : ContinuousOn (fun w : ℂ ↦ (P w).re) (Metric.sphere (0 : ℂ) r₀) :=
      Complex.continuous_re.comp_continuousOn (hP_diff.continuousOn.mono hsub)
    have hsph_ne : (Metric.sphere (0 : ℂ) r₀).Nonempty :=
      ⟨(r₀ : ℂ), by simp [Real.norm_of_nonneg hr₀_pos.le]⟩
    obtain ⟨z₀, hz₀_sph, hz₀_min⟩ := hcomp.exists_isMinOn hsph_ne hcont
    have hz₀_le : (P z₀).re ≤ 0 := by
      by_contra hgt
      push Not at hgt
      have hcb_pos : ∀ w ∈ Metric.closedBall (0 : ℂ) r₀, 0 < (P w).re := by
        intro w hw
        by_cases hw_lt : ‖w‖ < r₀
        · exact hball_pos w (mem_ball_zero_iff.mpr hw_lt)
        · have hw_sph : w ∈ Metric.sphere (0 : ℂ) r₀ :=
            Metric.mem_sphere.mpr (by
              rw [Complex.dist_eq, sub_zero]
              exact le_antisymm (mem_closedBall_zero_iff.mp hw) (not_lt.mp hw_lt))
          exact lt_of_lt_of_le hgt (hz₀_min hw_sph)
      let V : Set ℂ := Metric.ball (0 : ℂ) 1 ∩ {w : ℂ | 0 < (P w).re}
      have hV_open : IsOpen V :=
        (Complex.continuous_re.comp_continuousOn hP_diff.continuousOn).isOpen_inter_preimage
          isOpen_ball isOpen_Ioi
      have hcb_sub : Metric.closedBall (0 : ℂ) r₀ ⊆ V :=
        fun w hw ↦ ⟨closedBall_subset_ball hr₀_lt hw, hcb_pos w hw⟩
      obtain ⟨δ, hδ_pos, hthick⟩ :=
        (isCompact_closedBall (0 : ℂ) r₀).exists_thickening_subset_open hV_open hcb_sub
      let r₂ : ℝ := min ((r₀ + 1) / 2) (r₀ + δ / 2)
      have hr₀_lt_r₂ : r₀ < r₂ := lt_min (by linarith) (by linarith)
      have hr₂_le : r₂ ≤ r₀ := by
        refine le_csInf hS_ne fun r hr ↦ ?_
        by_contra hr_lt
        push Not at hr_lt
        obtain ⟨w, hw_cb, hw_le⟩ := hr.2
        have hw_norm_lt : ‖w‖ < r₀ + δ :=
          (mem_closedBall_zero_iff.mp hw_cb).trans_lt
            (hr_lt.trans ((min_le_right _ _).trans_lt (by linarith)))
        have hw_thick : w ∈ Metric.thickening δ (Metric.closedBall (0 : ℂ) r₀) := by
          by_cases hwr₀ : ‖w‖ ≤ r₀
          · exact Metric.self_subset_thickening hδ_pos (Metric.closedBall (0 : ℂ) r₀)
              (mem_closedBall_zero_iff.mpr hwr₀)
          · push Not at hwr₀
            have hw_pos : 0 < ‖w‖ := hr₀_pos.trans hwr₀
            let u : ℂ := ((r₀ / ‖w‖ : ℝ) : ℂ) * w
            have hu_cb : u ∈ Metric.closedBall (0 : ℂ) r₀ := by
              rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real,
                Real.norm_of_nonneg (div_nonneg hr₀_pos.le hw_pos.le),
                div_mul_cancel₀ _ hw_pos.ne']
            have hdist : dist w u < δ := by
              rw [dist_eq_norm]
              have hsub_eq : w - u = ((1 - r₀ / ‖w‖ : ℝ) : ℂ) * w := by
                dsimp [u]; push_cast; ring
              have h1r : 0 ≤ 1 - r₀ / ‖w‖ := sub_nonneg.mpr ((div_le_one hw_pos).mpr hwr₀.le)
              rw [hsub_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg h1r, sub_mul, one_mul,
                div_mul_cancel₀ _ hw_pos.ne']
              linarith
            exact mem_thickening_iff.mpr ⟨u, hu_cb, hdist⟩
        linarith [show 0 < (P w).re from (hthick hw_thick).2]
      linarith
    exact ⟨z₀, hz₀_sph, le_antisymm hz₀_le
      (hcb_nonneg z₀ (Metric.sphere_subset_closedBall hz₀_sph))⟩
  obtain ⟨z₀, hz₀_sph, hPz₀_re⟩ := hex_z₀
  have hz₀_norm : ‖z₀‖ = r₀ := by simpa [Complex.dist_eq] using Metric.mem_sphere.mp hz₀_sph
  have hz₀_ne : z₀ ≠ 0 := norm_pos_iff.mp (hz₀_norm ▸ hr₀_pos)
  have hz₀_ball : z₀ ∈ Metric.ball (0 : ℂ) 1 :=
    mem_ball_zero_iff.mpr (hz₀_norm.trans_lt hr₀_lt)
  have hz₀_derivP_nonpos : ∃ c : ℝ, 0 ≤ c ∧ z₀ * deriv P z₀ = -((c : ℝ) : ℂ) := by
    by_cases hPz₀_ne : P z₀ ≠ 0
    · obtain ⟨k, hk_eq, hor, hk_pos, hk_neg⟩ := Complex.nunokawa_lemma (m := 1) le_rfl
        hP_diff hP0 (fun _ hk1 hklt ↦ by omega) hz₀_ball
        (fun w hw ↦ hball_pos w (hz₀_norm ▸ hw)) hPz₀_re hPz₀_ne
      have hPz₀_eq : P z₀ = ((P z₀).im : ℂ) * Complex.I := by
        apply Complex.ext
        · simpa using hPz₀_re
        · simp
      have hc_nonneg : 0 ≤ k * (P z₀).im := by
        rcases hor with hp | hn
        · have him : (P z₀).im = ‖P z₀‖ := by simpa using congrArg Complex.im hp
          have hk_ge : (1 : ℝ) ≤ k := by exact_mod_cast (hk_pos hp).2.trans (hk_pos hp).1
          have hnorm_nn : 0 ≤ ‖P z₀‖ := norm_nonneg _
          nlinarith
        · have him : (P z₀).im = -‖P z₀‖ := by simpa using congrArg Complex.im hn
          have hk_le : k ≤ -(1 : ℝ) := by exact_mod_cast (hk_neg hn).1.trans (hk_neg hn).2
          have hnorm_nn : 0 ≤ ‖P z₀‖ := norm_nonneg _
          nlinarith
      refine ⟨k * (P z₀).im, hc_nonneg, ?_⟩
      have hmul : z₀ * deriv P z₀ = ((k : ℂ) * Complex.I) * P z₀ := by
        rw [← hk_eq]; field_simp [hPz₀_ne]
      rw [hmul, hPz₀_eq]
      apply Complex.ext
      · simp
      · simp
    · push Not at hPz₀_ne
      set v : ℂ := z₀ * deriv P z₀
      have hP_at : HasDerivAt P (deriv P z₀) z₀ :=
        (hP_diff.differentiableAt (isOpen_ball.mem_nhds hz₀_ball)).hasDerivAt
      by_cases hv_im : v.im = 0
      · have hray_at : HasDerivAt (fun t : ℝ ↦ (P ((t : ℂ) * z₀)).re) v.re 1 := by
          have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * z₀) z₀ 1 := by
            simpa using (hasDerivAt_id (1 : ℝ)).ofReal_comp.mul_const z₀
          have h2 : HasDerivAt P (deriv P z₀) (((1 : ℝ) : ℂ) * z₀) := by simpa using hP_at
          have h3 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (1 : ℝ) (h2.scomp (1 : ℝ) h1)
          simpa [Function.comp_def, v, mul_comm z₀] using h3
        have hslope_tend := (hasDerivAt_iff_tendsto_slope.mp hray_at).mono_left
          (nhdsWithin_mono (1 : ℝ) (s := Set.Iio 1) (t := {(1 : ℝ)}ᶜ) fun _ ht ↦ ne_of_lt ht)
        have hslope_le : ∀ᶠ t : ℝ in 𝓝[<] (1 : ℝ),
            slope (fun s : ℝ ↦ (P ((s : ℂ) * z₀)).re) 1 t ≤ 0 := by
          filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
          have htz_ball : (t : ℂ) * z₀ ∈ Metric.ball (0 : ℂ) r₀ := by
            rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le,
              hz₀_norm]
            exact mul_lt_of_lt_one_left hr₀_pos ht.2
          rw [slope_def_field]
          have hnum : (P ((t : ℂ) * z₀)).re - (P (((1 : ℝ) : ℂ) * z₀)).re =
              (P ((t : ℂ) * z₀)).re := by simp [hPz₀_ne]
          rw [hnum]
          exact div_nonpos_of_nonneg_of_nonpos (hball_pos _ htz_ball).le (sub_nonpos.mpr ht.2.le)
        have hv_re : v.re ≤ 0 := le_of_tendsto hslope_tend hslope_le
        refine ⟨-v.re, by linarith, ?_⟩
        apply Complex.ext
        · simp [v]
        · simp [v, hv_im]
      · exfalso
        let b : ℝ := -(2 * (|v.re| + 1) / v.im)
        let u : ℂ := (1 : ℂ) + (b : ℂ) * Complex.I
        have hu_re : u.re = 1 := by simp [u]
        have hu_im : u.im = b := by simp [u]
        have huv_re : 0 < (u * v).re := by
          rw [Complex.mul_re, hu_re, hu_im, one_mul]
          have hb_mul : b * v.im = -(2 * (|v.re| + 1)) := by
            dsimp [b]; field_simp [hv_im]
          rw [hb_mul]
          have habs := neg_abs_le v.re
          have habs0 : 0 ≤ |v.re| := abs_nonneg v.re
          linarith
        let γ : ℝ → ℂ := fun s ↦ z₀ - (s : ℂ) * u * z₀
        have hγ0 : γ 0 = z₀ := by simp [γ]
        have hγ_at : HasDerivAt γ (-u * z₀) 0 := by
          have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * (u * z₀)) (u * z₀) 0 := by
            simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const (u * z₀)
          refine ((hasDerivAt_const (0 : ℝ) z₀).sub h1).congr_of_eventuallyEq
            (Eventually.of_forall fun s ↦ by dsimp [γ]; ring) |>.congr_deriv (by ring)
        have hcomp_at : HasDerivAt (fun s : ℝ ↦ (P (γ s)).re) (-(u * v).re) 0 := by
          have hP0' : HasDerivAt P (deriv P z₀) (γ 0) := hγ0.symm ▸ hP_at
          have h1 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hP0'.scomp (0 : ℝ) hγ_at)
          refine h1.congr_deriv ?_
          simp [Complex.reCLM_apply, Complex.mul_re, Complex.mul_im, v]
          ring
        have hslope_tend := (hasDerivAt_iff_tendsto_slope.mp hcomp_at).mono_left
          (nhdsWithin_mono (0 : ℝ) (s := Set.Ioi 0) (t := {(0 : ℝ)}ᶜ) fun _ ht ↦ ne_of_gt ht)
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
          (eventually_nhdsWithin_iff.mp
            (hslope_tend.eventually (gt_mem_nhds (by linarith : -(u * v).re < 0))))
        let M : ℝ := 1 + u.im ^ 2
        have hM_pos : 0 < M := by positivity
        let s : ℝ := min (δ / 2) (1 / (2 * M))
        have hs_pos : 0 < s := lt_min (half_pos hδ_pos) (div_pos one_pos (by positivity))
        have hs_ball : γ s ∈ Metric.ball (0 : ℂ) r₀ := by
          have hγ_eq : γ s = ((1 : ℂ) - (s : ℂ) * u) * z₀ := by dsimp [γ]; ring
          rw [mem_ball_zero_iff, hγ_eq, norm_mul, hz₀_norm]
          have hnorm_lt : ‖(1 : ℂ) - (s : ℂ) * u‖ < 1 := by
            have hsq : ‖(1 : ℂ) - (s : ℂ) * u‖ ^ 2 < 1 := by
              rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
              simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
                Complex.ofReal_im, hu_re, hu_im, zero_mul, sub_zero, mul_one, Complex.sub_im,
                Complex.one_im, Complex.mul_im, add_zero, zero_sub]
              have hs_M : s * M ≤ 1 / 2 := by
                calc s * M ≤ (1 / (2 * M)) * M :=
                      mul_le_mul_of_nonneg_right (min_le_right _ _) hM_pos.le
                  _ = 1 / 2 := by field_simp [hM_pos.ne']
              have hsq_id :
                  (1 - s) * (1 - s) + -(s * b) * -(s * b) = 1 - s * (2 - s * M) := by
                dsimp [M]; rw [hu_im]; ring
              rw [hsq_id]
              nlinarith
            nlinarith [norm_nonneg ((1 : ℂ) - (s : ℂ) * u)]
          exact mul_lt_of_lt_one_left hr₀_pos hnorm_lt
        have hs_lt_δ : s < δ := (min_le_left (δ / 2) (1 / (2 * M))).trans_lt (half_lt_self hδ_pos)
        have hs_neg : slope (fun t : ℝ ↦ (P (γ t)).re) 0 s < 0 :=
          hδ (by simpa [Real.dist_eq, abs_of_pos hs_pos] using hs_lt_δ) hs_pos
        rw [slope_def_field, sub_zero, hγ0, hPz₀_ne, Complex.zero_re, sub_zero] at hs_neg
        have hpos_div : 0 < (P (γ s)).re / s := div_pos (hball_pos _ hs_ball) hs_pos
        linarith
  obtain ⟨c, hc_nonneg, hz₀_derivP⟩ := hz₀_derivP_nonpos
  have hp_at : HasDerivAt p (deriv p z₀) z₀ :=
    (hp_diff.differentiableAt (isOpen_ball.mem_nhds hz₀_ball)).hasDerivAt
  have hP_at2 : HasDerivAt P (deriv p z₀ / ((p 0).re : ℂ)) z₀ := by
    have h1 := (hp_at.sub (hasDerivAt_const z₀ (Complex.I * ((p 0).im : ℂ)))).div_const
      ((p 0).re : ℂ)
    simpa [P] using h1
  have hz₀_derivp : z₀ * deriv p z₀ = -(((p 0).re * c : ℝ) : ℂ) := by
    have hre0 : ((p 0).re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp0_re.ne'
    have hdp : deriv p z₀ = ((p 0).re : ℂ) * deriv P z₀ :=
      ((div_eq_iff hre0).mp hP_at2.deriv.symm).trans (mul_comm _ _)
    rw [hdp, ← mul_assoc, mul_comm z₀ _, mul_assoc, hz₀_derivP]
    push_cast
    ring
  have hFG_eq : ∀ w ∈ Metric.ball (0 : ℂ) 1, F w = G w * p w := by
    intro w hw
    by_cases hw0 : w = 0
    · subst hw0; simp [hF0, hG0]
    · have hF_ds : w * dslope F 0 w = F w := by
        have hs := sub_smul_dslope F 0 w
        rwa [sub_zero, smul_eq_mul, hF0, sub_zero] at hs
      have hG_ds : w * dslope G 0 w = G w := by
        have hs := sub_smul_dslope G 0 w
        rwa [sub_zero, smul_eq_mul, hG0, sub_zero] at hs
      have hdGw : dslope G 0 w ≠ 0 := hdG_ne w hw
      dsimp [p]
      rw [← hF_ds, ← hG_ds]
      field_simp [hdGw, hw0]
  have hF_at : HasDerivAt F (deriv G z₀ * p z₀ + G z₀ * deriv p z₀) z₀ := by
    have hG_at := (hG_diff.differentiableAt (isOpen_ball.mem_nhds hz₀_ball)).hasDerivAt
    exact (hG_at.mul hp_at).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds hz₀_ball) hFG_eq)
  have hGz₀_ne : G z₀ ≠ 0 := by
    intro h0
    have hds := sub_smul_dslope G 0 z₀
    rw [sub_zero, smul_eq_mul, hG0, sub_zero, h0] at hds
    rcases mul_eq_zero.mp hds with hz0 | hd0
    · exact hz₀_ne hz0
    · exact hdG_ne z₀ hz₀_ball hd0
  have hderiv_quot :
      deriv F z₀ / deriv G z₀ = p z₀ + (G z₀ / (z₀ * deriv G z₀)) * (z₀ * deriv p z₀) := by
    rw [hF_at.deriv]
    have hdG : deriv G z₀ ≠ 0 := hG'_ne z₀ hz₀_ball
    field_simp [hdG, hz₀_ne]
  have hstar_inv_re : 0 < (G z₀ / (z₀ * deriv G z₀)).re := by
    have h1 := hG_star z₀ hz₀_ball hz₀_ne
    have hinv : (z₀ * deriv G z₀ / G z₀)⁻¹ = G z₀ / (z₀ * deriv G z₀) := inv_div _ _
    rw [← hinv, Complex.inv_re]
    exact div_pos h1 (Complex.normSq_pos.mpr
      (div_ne_zero (mul_ne_zero hz₀_ne (hG'_ne z₀ hz₀_ball)) hGz₀_ne))
  have hc_prod_nonneg : 0 ≤ (p 0).re * c := mul_nonneg hp0_re.le hc_nonneg
  have hpz₀_re : (p z₀).re = 0 := by
    have h1 := hP_re_eq z₀
    rw [hPz₀_re] at h1
    exact (div_eq_zero_iff.mp h1.symm).resolve_right hp0_re.ne'
  have hcontra := hre_deriv z₀ hz₀_ball
  rw [hderiv_quot, hz₀_derivp, Complex.add_re, hpz₀_re, zero_add, Complex.mul_re] at hcontra
  simp only [Complex.neg_re, Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im, neg_zero,
    mul_zero, sub_zero] at hcontra
  nlinarith

private lemma isStarlikeOfOrder_zero_of_isConvexAnalytic {f : ℂ → ℂ}
    (hf : Complex.IsConvexAnalytic f) : Complex.IsStarlikeOfOrder 0 f := by
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  let p : ℂ → ℂ := fun w ↦ deriv f w / dslope f 0 w
  have hp_diff : DifferentiableOn ℂ p (Metric.ball 0 1) :=
    (hf.isNormalizedAnalytic.differentiableOn.deriv isOpen_ball).div
      ((_root_.Complex.differentiableOn_dslope (isOpen_ball.mem_nhds h0_mem)).mpr
        hf.isNormalizedAnalytic.differentiableOn)
      (fun w hw ↦ hf.isSchlicht.dslope_ne_zero hw)
  have hp0 : p 0 = 1 := by simp [p, dslope_same, hf.isNormalizedAnalytic.deriv_zero]
  have hp_ne : ∀ w ∈ Metric.ball (0 : ℂ) 1, p w ≠ 0 := fun w hw ↦
    div_ne_zero (hf.deriv_ne_zero hw) (hf.isSchlicht.dslope_ne_zero hw)
  have hp_re_pos : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (p z).re := by
    intro z hz
    by_contra hnot
    push Not at hnot
    let S : Set ℝ := {r ∈ Set.Icc (0 : ℝ) 1 | ∃ w ∈ Metric.closedBall (0 : ℂ) r, (p w).re ≤ 0}
    have hS_ne : S.Nonempty :=
      ⟨‖z‖, ⟨norm_nonneg z, (mem_ball_zero_iff.mp hz).le⟩,
        ⟨z, mem_closedBall_zero_iff.mpr le_rfl, hnot⟩⟩
    have hS_bdd : BddBelow S := ⟨0, fun _ hs ↦ hs.1.1⟩
    let r₀ : ℝ := sInf S
    have hr₀_ge : 0 ≤ r₀ := le_csInf hS_ne fun _ hs ↦ hs.1.1
    have hr₀_lt : r₀ < 1 := (csInf_le hS_bdd ⟨⟨norm_nonneg z, (mem_ball_zero_iff.mp hz).le⟩,
      ⟨z, mem_closedBall_zero_iff.mpr le_rfl, hnot⟩⟩).trans_lt (mem_ball_zero_iff.mp hz)
    have hball_pos : ∀ w ∈ Metric.ball (0 : ℂ) r₀, 0 < (p w).re := by
      intro w hw; by_contra hle; push Not at hle
      have hw_lt : ‖w‖ < r₀ := mem_ball_zero_iff.mp hw
      exact not_lt_of_ge (csInf_le hS_bdd ⟨⟨norm_nonneg w, hw_lt.le.trans hr₀_lt.le⟩,
        ⟨w, mem_closedBall_zero_iff.mpr le_rfl, hle⟩⟩) hw_lt
    have hr₀_pos : 0 < r₀ := by
      rcases eq_or_lt_of_le hr₀_ge with h0 | hpos
      · exfalso
        have hopen1 : IsOpen (Metric.ball (0 : ℂ) 1 ∩ {u : ℂ | 0 < (p u).re}) :=
          (Complex.continuous_re.comp_continuousOn hp_diff.continuousOn).isOpen_inter_preimage
            isOpen_ball isOpen_Ioi
        obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp hopen1 0 ⟨h0_mem, by simp [hp0]⟩
        have hr₁_le : min ((1 : ℝ) / 2) (δ / 2) ≤ r₀ := by
          refine le_csInf hS_ne fun r hr ↦ ?_; by_contra hr_lt; push Not at hr_lt
          obtain ⟨w, hw_cb, hw_le⟩ := hr.2
          have hw_norm_lt : ‖w‖ < δ :=
            (mem_closedBall_zero_iff.mp hw_cb).trans_lt
              (hr_lt.trans ((min_le_right _ _).trans_lt (half_lt_self hδ_pos)))
          have hw_mem := hδ_ball (by simpa [Metric.mem_ball, Complex.dist_eq] using hw_norm_lt)
          linarith [show 0 < (p w).re from hw_mem.2]
        linarith [lt_min (by norm_num : (0 : ℝ) < 1 / 2) (half_pos hδ_pos)]
      · exact hpos
    have hcb_nonneg : ∀ w ∈ Metric.closedBall (0 : ℂ) r₀, 0 ≤ (p w).re := by
      intro w hw
      by_cases hw_lt : ‖w‖ < r₀
      · exact (hball_pos w (mem_ball_zero_iff.mpr hw_lt)).le
      · have hw_eq : ‖w‖ = r₀ := le_antisymm (mem_closedBall_zero_iff.mp hw) (not_lt.mp hw_lt)
        have h1 : Tendsto (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ)) atTop atTop :=
          tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
        have h2 : Tendsto (fun n : ℕ ↦ (1 - 1 / ((n + 2 : ℕ) : ℝ))) atTop (𝓝 (1 - 0)) :=
          tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop h1)
        rw [sub_zero] at h2
        have hseq :
            Tendsto (fun n : ℕ ↦ ((1 - 1 / ((n + 2 : ℕ) : ℝ) : ℝ) : ℂ) * w) atTop (𝓝 w) := by
          simpa using ((Complex.continuous_ofReal.tendsto 1).comp h2).mul_const w
        have hcont : ContinuousAt (fun u : ℂ ↦ (p u).re) w :=
          Complex.continuous_re.continuousAt.comp (hp_diff.differentiableAt
            (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (hw_eq.trans_lt hr₀_lt)))).continuousAt
        refine ge_of_tendsto (hcont.tendsto.comp hseq) (Eventually.of_forall fun n ↦ ?_)
        have hn_pos : (0 : ℝ) < (n + 2 : ℕ) := by positivity
        have h1' : 0 < 1 - 1 / ((n + 2 : ℕ) : ℝ) := by
          rw [sub_pos, div_lt_one hn_pos]; exact_mod_cast (by omega : 1 < n + 2)
        have h2' : 1 - 1 / ((n + 2 : ℕ) : ℝ) < 1 := by rw [sub_lt_self_iff]; positivity
        refine (hball_pos _ ?_).le
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg h1'.le, hw_eq]
        exact mul_lt_of_lt_one_left hr₀_pos h2'
    have hcomp : IsCompact (Metric.sphere (0 : ℂ) r₀) := isCompact_sphere 0 r₀
    have hsub : Metric.sphere (0 : ℂ) r₀ ⊆ Metric.ball (0 : ℂ) 1 :=
      Metric.sphere_subset_closedBall.trans (closedBall_subset_ball hr₀_lt)
    obtain ⟨z₀, hz₀_sph, hz₀_min⟩ := hcomp.exists_isMinOn
      ⟨(r₀ : ℂ), by simp [Real.norm_of_nonneg hr₀_pos.le]⟩
      (Complex.continuous_re.comp_continuousOn (hp_diff.continuousOn.mono hsub))
    have hz₀_le : (p z₀).re ≤ 0 := by
      by_contra hgt; push Not at hgt
      have hcb_pos : ∀ w ∈ Metric.closedBall (0 : ℂ) r₀, 0 < (p w).re := by
        intro w hw; by_cases hw_lt : ‖w‖ < r₀
        · exact hball_pos w (mem_ball_zero_iff.mpr hw_lt)
        · exact lt_of_lt_of_le hgt (hz₀_min (Metric.mem_sphere.mpr (by
            rw [Complex.dist_eq, sub_zero]
            exact le_antisymm (mem_closedBall_zero_iff.mp hw) (not_lt.mp hw_lt))))
      let V : Set ℂ := Metric.ball (0 : ℂ) 1 ∩ {w : ℂ | 0 < (p w).re}
      have hV_open : IsOpen V :=
        (Complex.continuous_re.comp_continuousOn hp_diff.continuousOn).isOpen_inter_preimage
          isOpen_ball isOpen_Ioi
      obtain ⟨δ, hδ_pos, hthick⟩ := (isCompact_closedBall (0 : ℂ) r₀).exists_thickening_subset_open
        hV_open (fun w hw ↦ ⟨closedBall_subset_ball hr₀_lt hw, hcb_pos w hw⟩)
      have hr₂_le : min ((r₀ + 1) / 2) (r₀ + δ / 2) ≤ r₀ := by
        refine le_csInf hS_ne fun r hr ↦ ?_; by_contra hr_lt; push Not at hr_lt
        obtain ⟨w, hw_cb, hw_le⟩ := hr.2
        have hw_norm_lt : ‖w‖ < r₀ + δ :=
          (mem_closedBall_zero_iff.mp hw_cb).trans_lt
            (hr_lt.trans ((min_le_right _ _).trans_lt (by linarith)))
        have hw_thick : w ∈ Metric.thickening δ (Metric.closedBall (0 : ℂ) r₀) := by
          by_cases hwr₀ : ‖w‖ ≤ r₀
          · exact Metric.self_subset_thickening hδ_pos (Metric.closedBall (0 : ℂ) r₀)
              (mem_closedBall_zero_iff.mpr hwr₀)
          · push Not at hwr₀
            have hw_pos : 0 < ‖w‖ := hr₀_pos.trans hwr₀
            let u : ℂ := ((r₀ / ‖w‖ : ℝ) : ℂ) * w
            have hu_cb : u ∈ Metric.closedBall (0 : ℂ) r₀ := by
              rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real,
                Real.norm_of_nonneg (div_nonneg hr₀_pos.le hw_pos.le),
                div_mul_cancel₀ _ hw_pos.ne']
            have hdist : dist w u < δ := by
              rw [dist_eq_norm]
              have hsub_eq : w - u = ((1 - r₀ / ‖w‖ : ℝ) : ℂ) * w := by dsimp [u]; push_cast; ring
              have h1r : 0 ≤ 1 - r₀ / ‖w‖ := sub_nonneg.mpr ((div_le_one hw_pos).mpr hwr₀.le)
              rw [hsub_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg h1r, sub_mul, one_mul,
                div_mul_cancel₀ _ hw_pos.ne']
              linarith
            exact mem_thickening_iff.mpr ⟨u, hu_cb, hdist⟩
        linarith [show 0 < (p w).re from (hthick hw_thick).2]
      linarith [lt_min (by linarith : r₀ < (r₀ + 1) / 2) (by linarith : r₀ < r₀ + δ / 2)]
    have hpz₀_re : (p z₀).re = 0 :=
      le_antisymm hz₀_le (hcb_nonneg z₀ (Metric.sphere_subset_closedBall hz₀_sph))
    have hz₀_norm : ‖z₀‖ = r₀ := by simpa [Complex.dist_eq] using Metric.mem_sphere.mp hz₀_sph
    have hz₀_ball : z₀ ∈ Metric.ball (0 : ℂ) 1 := hsub hz₀_sph
    have hz₀_ne : z₀ ≠ 0 := norm_pos_iff.mp (hz₀_norm ▸ hr₀_pos)
    obtain ⟨k, hk_eq, _, _, _⟩ := Complex.nunokawa_lemma (m := 1) le_rfl
      hp_diff hp0 (fun _ hk1 hklt ↦ by omega) hz₀_ball
      (fun w hw ↦ hball_pos w (hz₀_norm ▸ hw)) hpz₀_re (hp_ne z₀ hz₀_ball)
    have hp_eq : ∀ w ∈ Metric.ball (0 : ℂ) 1, w * deriv f w = f w * p w := fun w hw ↦ by
      by_cases hw0 : w = 0
      · subst hw0; simp [hf.isNormalizedAnalytic.map_zero]
      · dsimp [p]
        rw [dslope_of_ne _ hw0, slope_def_field, sub_zero, hf.isNormalizedAnalytic.map_zero,
          sub_zero]
        have hfw : f w ≠ 0 := fun h0 ↦ hw0 (hf.isSchlicht.injOn hw h0_mem
          (h0.trans hf.isNormalizedAnalytic.map_zero.symm))
        field_simp [hfw, hw0]
    have hf_at : HasDerivAt f (deriv f z₀) z₀ :=
      (hf.isNormalizedAnalytic.differentiableOn.differentiableAt
        (isOpen_ball.mem_nhds hz₀_ball)).hasDerivAt
    have hf'_at : HasDerivAt (deriv f) (deriv (deriv f) z₀) z₀ :=
      ((hf.isNormalizedAnalytic.differentiableOn.deriv isOpen_ball).differentiableAt
        (isOpen_ball.mem_nhds hz₀_ball)).hasDerivAt
    have hp_at : HasDerivAt p (deriv p z₀) z₀ :=
      (hp_diff.differentiableAt (isOpen_ball.mem_nhds hz₀_ball)).hasDerivAt
    have hprod_deriv : deriv f z₀ * p z₀ + f z₀ * deriv p z₀ =
        deriv f z₀ + z₀ * deriv (deriv f) z₀ := by
      have h1 := ((hf_at.mul hp_at).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_ball.mem_nhds hz₀_ball) hp_eq)).deriv
      have h2 := ((hasDerivAt_id' z₀).mul hf'_at).deriv
      simpa using h1.symm.trans h2
    have hfz₀_ne : f z₀ ≠ 0 := fun h0 ↦ hz₀_ne (hf.isSchlicht.injOn hz₀_ball h0_mem
      (h0.trans hf.isNormalizedAnalytic.map_zero.symm))
    have hdfz₀_ne : deriv f z₀ ≠ 0 := hf.deriv_ne_zero hz₀_ball
    have hpz₀_val : p z₀ = z₀ * deriv f z₀ / f z₀ := by
      dsimp [p]
      rw [dslope_of_ne _ hz₀_ne, slope_def_field, sub_zero, hf.isNormalizedAnalytic.map_zero,
        sub_zero]
      field_simp [hfz₀_ne, hz₀_ne]
    have hdiv_val : z₀ * deriv p z₀ / p z₀ = f z₀ * deriv p z₀ / deriv f z₀ := by
      rw [hpz₀_val]
      field_simp [hfz₀_ne, hdfz₀_ne, hz₀_ne]
    have hconv_id : 1 + z₀ * deriv (deriv f) z₀ / deriv f z₀ = p z₀ + z₀ * deriv p z₀ / p z₀ := by
      have hprod' : deriv f z₀ * (z₀ * deriv f z₀ / f z₀) + f z₀ * deriv p z₀ =
          deriv f z₀ + z₀ * deriv (deriv f) z₀ := by
        rwa [hpz₀_val] at hprod_deriv
      rw [hdiv_val, hpz₀_val]
      field_simp [hdfz₀_ne, hfz₀_ne, hz₀_ne] at hprod' ⊢
      linear_combination -hprod'
    have hre0 : (1 + z₀ * deriv (deriv f) z₀ / deriv f z₀).re = 0 := by
      rw [hconv_id, hk_eq, Complex.add_re, hpz₀_re, zero_add]
      simp
    linarith [hf.re_one_add_mul_deriv_div_pos hz₀_ball]
  refine Complex.isStarlikeOfOrder_iff.mpr
    ⟨Complex.isNormalizedHolomorphicOn_ball_iff.mpr hf.isNormalizedAnalytic,
      fun z hz ↦ hf.isSchlicht.dslope_ne_zero hz, fun z hz ↦ ?_⟩
  rw [hf.isSchlicht.logDerivNormalized_eq_deriv_div_dslope hz]
  exact hp_re_pos z hz

/-- **Kaplan's univalence theorem for $\mathcal{C}_1$:** every `f ∈ IsClassC1` belongs to
`Complex.IsSchlicht`. -/
theorem IsClassC1.isSchlicht {f : ℂ → ℂ} (hf : IsClassC1 f) : Complex.IsSchlicht f := by
  obtain ⟨hfA, g, hg, hre⟩ := hf
  let b₁ : ℂ := deriv g 0
  have hb₁_ne : b₁ ≠ 0 := hg.deriv_zero_ne_zero
  let G₀ : ℂ → ℂ := fun z ↦ g z / b₁
  have hG₀ : Complex.IsConvexAnalytic G₀ := hg.2.2.2
  have hG₀_star : Complex.IsStarlikeOfOrder 0 G₀ := isStarlikeOfOrder_zero_of_isConvexAnalytic hG₀
  let c : ℕ → ℂ := fun n ↦
    if n = 0 then 0 else Complex.taylorCoeffZero G₀ n / (n : ℂ)
  have hc_bound : ∀ n : ℕ, ‖c n‖ ≤ 1 := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [c]
    · dsimp [c]
      simp only [hn.ne', ↓reduceIte, norm_div, Complex.norm_natCast]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      exact div_le_one_of_le₀
        ((norm_taylorCoeffZero_le_one_of_isConvexAnalytic hG₀ hn).trans hn1) (by positivity)
  let G : ℂ → ℂ := fun z ↦ ∑' n : ℕ, c n * z ^ n
  have hG_summable : ∀ z ∈ Metric.ball (0 : ℂ) 1, Summable (fun n : ℕ ↦ c n * z ^ n) := by
    intro z hz
    refine Summable.of_norm_bounded (g := fun n : ℕ ↦ ‖z‖ ^ n)
      (summable_geometric_of_lt_one (norm_nonneg z) (mem_ball_zero_iff.mp hz)) (fun n ↦ ?_)
    rw [norm_mul, norm_pow]
    calc ‖c n‖ * ‖z‖ ^ n ≤ 1 * ‖z‖ ^ n :=
          mul_le_mul_of_nonneg_right (hc_bound n) (pow_nonneg (norm_nonneg z) n)
      _ = ‖z‖ ^ n := one_mul _
  have hG_diff : DifferentiableOn ℂ G (Metric.ball 0 1) :=
    differentiableOn_tsum_pow_of_norm_le zero_le_one hc_bound
  have hG0_val : G 0 = 0 := by
    have h0 : ∀ n : ℕ, c n * (0 : ℂ) ^ n = 0 := fun n ↦ by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [c]
      · simp [zero_pow hn.ne']
    simp [G, h0]
  have hG_coeff : ∀ n : ℕ, Complex.taylorCoeffZero G n = c n := fun n ↦
    Complex.taylorCoeffZero_eq_of_hasSum_on_ball (fun (z : ℂ) hz ↦ (hG_summable z hz).hasSum) n
  have hG'0 : deriv G 0 = 1 := by
    have h1 := taylorCoeffZero_deriv hG_diff 0
    rw [Complex.taylorCoeffZero_zero, hG_coeff 1] at h1
    simp only [c, one_ne_zero, ↓reduceIte, Complex.taylorCoeffZero_one,
      hG₀.isNormalizedAnalytic.deriv_zero] at h1
    norm_num at h1
    exact h1
  have hG_norm : Complex.IsNormalizedAnalytic G :=
    Complex.isNormalizedAnalytic_iff.mpr ⟨hG_diff, hG0_val, hG'0⟩
  have hG_ode : ∀ z ∈ Metric.ball (0 : ℂ) 1, z * deriv G z = G₀ z := by
    have hcoeff_eq : ∀ n : ℕ,
        Complex.taylorCoeffZero (fun z ↦ z * deriv G z) n = Complex.taylorCoeffZero G₀ n := by
      intro n
      rw [taylorCoeffZero_id_mul (hG_diff.deriv isOpen_ball) n]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [Complex.taylorCoeffZero_zero, hG₀.isNormalizedAnalytic.map_zero]
      · simp only [hn.ne', ↓reduceIte, taylorCoeffZero_deriv hG_diff (n - 1)]
        have hsub : n - 1 + 1 = n := Nat.sub_add_cancel hn
        rw [hsub, hG_coeff n]
        simp only [c, hn.ne', ↓reduceIte]
        have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
        field_simp [hn_ne]
    intro z hz
    have hs1 := Complex.hasSum_taylorCoeffZero_mul_pow
      (differentiableOn_id.mul (hG_diff.deriv isOpen_ball)) hz
    have hs2 := Complex.hasSum_taylorCoeffZero_mul_pow hG₀.isNormalizedAnalytic.differentiableOn hz
    have hs1' : HasSum (fun m : ℕ ↦ Complex.taylorCoeffZero G₀ m * z ^ m) (z * deriv G z) :=
      hs1.congr_fun fun m ↦ by
        rw [← hcoeff_eq m]
        rfl
    exact tendsto_nhds_unique hs1' hs2
  have hG_conv : Complex.IsConvexAnalytic G :=
    Complex.isConvexAnalytic_iff_isStarlikeOfOrder_zero.mpr
      ⟨hG_norm, hG₀_star.congr (fun z hz ↦ (hG_ode z hz).symm)⟩
  let F : ℂ → ℂ := fun z ↦ b₁ * G z
  have hF_diff : DifferentiableOn ℂ F (Metric.ball 0 1) :=
    (differentiableOn_const b₁).mul hG_diff
  have hF_inj : Set.InjOn F (Metric.ball 0 1) := fun z₁ hz₁ z₂ hz₂ h ↦
    hG_conv.isSchlicht.injOn hz₁ hz₂ (mul_left_cancel₀ hb₁_ne h)
  have hF_conv : Convex ℝ (F '' Metric.ball 0 1) := by
    have himg : F '' Metric.ball 0 1 = (LinearMap.mulLeft ℝ b₁) '' (G '' Metric.ball 0 1) := by
      ext w
      simp [F, LinearMap.mulLeft_apply]
    rw [himg]
    exact hG_conv.convex_image_ball.linear_image (LinearMap.mulLeft ℝ b₁)
  have hF_deriv : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv F z = b₁ * deriv G z := fun z hz ↦ by
    have h1 := ((hG_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.const_mul b₁).deriv
    exact h1
  refine Complex.isSchlicht_of_convex_image_of_re_deriv_div_pos hfA hF_diff hF_inj hF_conv
    (fun z hz ↦ by rw [hF_deriv z hz]; exact mul_ne_zero hb₁_ne (hG_conv.deriv_ne_zero hz))
    (fun z hz ↦ ?_)
  have hquot_eq : deriv f z / deriv F z = deriv f z / dslope g 0 z := by
    rw [hF_deriv z hz]
    by_cases hz0 : z = 0
    · subst hz0
      simp [dslope_same, hG'0, b₁]
    · rw [dslope_of_ne _ hz0, slope_def_field, sub_zero, hg.2.1, sub_zero]
      have hzg : z * (b₁ * deriv G z) = g z := by
        have h1 := hG_ode z hz
        dsimp [G₀] at h1
        rw [← mul_assoc, mul_comm z b₁, mul_assoc, h1, mul_div_cancel₀ _ hb₁_ne]
      rw [← hzg]
      field_simp [hz0, hb₁_ne, hG_conv.deriv_ne_zero hz]
  rw [hquot_eq]
  exact hre z hz

end InclusionAndUnivalence

/-! ### Coefficient, growth, distortion, and extremal bounds for $\mathcal{C}_1$ -/

section ClassC1Bounds

/-- **Lemma 2.1 (`\label{lm1}`, Silverman 1972):** if `f ∈ IsClassC1`, then for all `n ≥ 1`,
`‖Complex.taylorCoeffZero f n‖ ≤ 2 - 1 / (n : ℝ)`. -/
theorem classC1_taylorCoeff_bound {f : ℂ → ℂ} (hf : IsClassC1 f) {n : ℕ} (hn : 1 ≤ n) :
    ‖Complex.taylorCoeffZero f n‖ ≤ 2 - 1 / (n : ℝ) := by
  obtain ⟨hfA, g, hg, hre⟩ := hf
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  let p : ℂ → ℂ := fun z ↦ deriv f z / dslope g 0 z
  have hp_diff : DifferentiableOn ℂ p (Metric.ball 0 1) :=
    (hfA.differentiableOn.deriv isOpen_ball).div
      ((_root_.Complex.differentiableOn_dslope (isOpen_ball.mem_nhds h0_mem)).mpr hg.1)
      (fun z hz ↦ hg.dslope_ne_zero hz)
  obtain ⟨hh_diff, hh0, hh_coeff, _⟩ := caratheodory_unnorm_bounds hp_diff hre
  let h : ℂ → ℂ := fun z ↦ (p 0)⁻¹ * p z
  let G₀ : ℂ → ℂ := fun z ↦ g z / deriv g 0
  have hG₀ : Complex.IsConvexAnalytic G₀ := hg.2.2.2
  have hp0 : p 0 = (deriv g 0)⁻¹ := by
    simp [p, dslope_same, hfA.deriv_zero]
  have hh_alt : ∀ z : ℂ, h z = deriv g 0 * p z := fun z ↦ by
    dsimp [h]
    rw [hp0, inv_inv]
  have hprod_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1, z * deriv f z = G₀ z * h z := by
    intro z hz
    by_cases hz0 : z = 0
    · subst hz0; simp [G₀, hg.2.1]
    · rw [hh_alt z]
      dsimp [G₀, p]
      rw [dslope_of_ne _ hz0, slope_def_field, sub_zero, hg.2.1, sub_zero]
      have hb₁ : deriv g 0 ≠ 0 := hg.deriv_zero_ne_zero
      have hgz : g z ≠ 0 := fun h0 ↦ by
        have hds := hg.dslope_ne_zero hz
        rw [dslope_of_ne _ hz0, slope_def_field, sub_zero, hg.2.1, sub_zero, h0, zero_div] at hds
        exact hds rfl
      field_simp [hb₁, hgz, hz0]
  have hcoeff_eq :
      Complex.taylorCoeffZero (fun z ↦ z * deriv f z) n =
        Complex.taylorCoeffZero (fun z ↦ G₀ z * h z) n := by
    rw [Complex.taylorCoeffZero_def, Complex.taylorCoeffZero_def]
    congr 1
    have heqOn : Set.EqOn (fun z : ℂ ↦ z * deriv f z) (fun z : ℂ ↦ G₀ z * h z)
        (Metric.ball (0 : ℂ) 1) := fun z hz ↦ hprod_eq z hz
    exact (heqOn.eventuallyEq_of_mem (ball_mem_nhds 0 one_pos)).iteratedDeriv_eq n
  have hn_ne0 : n ≠ 0 := by omega
  rw [taylorCoeffZero_id_mul (hfA.differentiableOn.deriv isOpen_ball) n,
    taylorCoeffZero_mul hG₀.isNormalizedAnalytic.differentiableOn hh_diff n] at hcoeff_eq
  simp only [hn_ne0, ↓reduceIte, taylorCoeffZero_deriv hfA.differentiableOn (n - 1),
    Nat.sub_add_cancel hn] at hcoeff_eq
  have hsum_split :
      ∑ k ∈ Finset.range (n + 1), Complex.taylorCoeffZero G₀ k * Complex.taylorCoeffZero h (n - k) =
        ∑ k ∈ Finset.range n,
          Complex.taylorCoeffZero G₀ (k + 1) * Complex.taylorCoeffZero h (n - (k + 1)) := by
    rw [Finset.sum_range_succ', Complex.taylorCoeffZero_zero,
      hG₀.isNormalizedAnalytic.map_zero, zero_mul, add_zero]
  rw [hsum_split] at hcoeff_eq
  have hnorm_lhs : ‖((n : ℂ) * Complex.taylorCoeffZero f n)‖ =
      (n : ℝ) * ‖Complex.taylorCoeffZero f n‖ := by
    rw [norm_mul, Complex.norm_natCast]
  have hnorm_rhs :
      ‖∑ k ∈ Finset.range n,
        Complex.taylorCoeffZero G₀ (k + 1) * Complex.taylorCoeffZero h (n - (k + 1))‖ ≤
        2 * (n : ℝ) - 1 := by
    have hn_eq : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
    rw [hn_eq, Finset.sum_range_succ]
    refine (norm_add_le _ _).trans ?_
    have h_init :
        ‖∑ k ∈ Finset.range (n - 1),
          Complex.taylorCoeffZero G₀ (k + 1) *
            Complex.taylorCoeffZero h ((n - 1) + 1 - (k + 1))‖ ≤
          2 * ((n : ℝ) - 1) := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ k ∈ Finset.range (n - 1),
            ‖Complex.taylorCoeffZero G₀ (k + 1) *
              Complex.taylorCoeffZero h ((n - 1) + 1 - (k + 1))‖
          ≤ ∑ _k ∈ Finset.range (n - 1), (2 : ℝ) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            rw [Finset.mem_range] at hk
            rw [norm_mul]
            calc ‖Complex.taylorCoeffZero G₀ (k + 1)‖ *
                  ‖Complex.taylorCoeffZero h ((n - 1) + 1 - (k + 1))‖
                ≤ 1 * 2 := mul_le_mul
                  (norm_taylorCoeffZero_le_one_of_isConvexAnalytic hG₀ (by omega))
                  (hh_coeff ((n - 1) + 1 - (k + 1)) (by omega)) (norm_nonneg _) zero_le_one
              _ = 2 := one_mul 2
        _ = 2 * ((n : ℝ) - 1) := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            rw [Nat.cast_sub hn, Nat.cast_one, mul_comm]
    have h_last :
        ‖Complex.taylorCoeffZero G₀ (n - 1 + 1) *
          Complex.taylorCoeffZero h ((n - 1) + 1 - (n - 1 + 1))‖ ≤ 1 := by
      have hidx : (n - 1) + 1 - (n - 1 + 1) = 0 := Nat.sub_self _
      have hh0' : (p 0)⁻¹ * p 0 = 1 := hh0
      rw [hidx, Complex.taylorCoeffZero_zero]
      dsimp [h]
      rw [hh0', mul_one]
      exact norm_taylorCoeffZero_le_one_of_isConvexAnalytic hG₀ (by omega)
    have hcast_n : ((n - 1 + 1 : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hn_eq.symm
    rw [hcast_n]
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hfinal : (n : ℝ) * ‖Complex.taylorCoeffZero f n‖ ≤ 2 * (n : ℝ) - 1 := by
    rw [← hnorm_lhs, hcoeff_eq]
    exact hnorm_rhs
  rw [le_sub_iff_add_le, ← mul_le_mul_iff_of_pos_left hn_pos]
  calc (n : ℝ) * (‖Complex.taylorCoeffZero f n‖ + 1 / (n : ℝ))
      = (n : ℝ) * ‖Complex.taylorCoeffZero f n‖ + 1 := by
        rw [mul_add, mul_one_div_cancel hn_pos.ne']
    _ ≤ 2 * (n : ℝ) := by linarith
    _ = (n : ℝ) * 2 := mul_comm _ _

/-- **Lemma 2.2 (`\label{lm2}`, Silverman 1972):** if `f ∈ IsClassC1` and
`z ∈ Metric.ball (0 : ℂ) 1`, then `f` satisfies the growth bounds
`2 * ‖z‖ / (1 + ‖z‖) - Real.log (1 + ‖z‖) ≤ ‖f z‖ ≤ 2 * ‖z‖ / (1 - ‖z‖) + Real.log (1 - ‖z‖)`
and the distortion bounds
`(1 - ‖z‖) / (1 + ‖z‖) ^ 2 ≤ ‖deriv f z‖ ≤ (1 + ‖z‖) / (1 - ‖z‖) ^ 2`. -/
theorem classC1_growth_and_distortion {f : ℂ → ℂ} (hf : IsClassC1 f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (2 * ‖z‖ / (1 + ‖z‖) - Real.log (1 + ‖z‖) ≤ ‖f z‖ ∧
      ‖f z‖ ≤ 2 * ‖z‖ / (1 - ‖z‖) + Real.log (1 - ‖z‖)) ∧
    ((1 - ‖z‖) / (1 + ‖z‖) ^ 2 ≤ ‖deriv f z‖ ∧
      ‖deriv f z‖ ≤ (1 + ‖z‖) / (1 - ‖z‖) ^ 2) := by
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1z_pos : 0 < 1 - ‖z‖ := sub_pos.mpr hz_lt
  have h1pz_pos : 0 < 1 + ‖z‖ := by linarith [norm_nonneg z]
  have hdist : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      (1 - ‖w‖) / (1 + ‖w‖) ^ 2 ≤ ‖deriv f w‖ ∧
        ‖deriv f w‖ ≤ (1 + ‖w‖) / (1 - ‖w‖) ^ 2 := by
    intro w hw
    by_cases hw0 : w = 0
    · subst hw0; simp [hf.isNormalizedAnalytic.deriv_zero]
    · obtain ⟨hfA, g, hg, hre⟩ := hf
      have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
      let p : ℂ → ℂ := fun u ↦ deriv f u / dslope g 0 u
      have hp_diff : DifferentiableOn ℂ p (Metric.ball 0 1) :=
        (hfA.differentiableOn.deriv isOpen_ball).div
          ((_root_.Complex.differentiableOn_dslope (isOpen_ball.mem_nhds h0_mem)).mpr hg.1)
          (fun u hu ↦ hg.dslope_ne_zero hu)
      obtain ⟨_, _, _, hh_bounds⟩ := caratheodory_unnorm_bounds hp_diff hre
      let G₀ : ℂ → ℂ := fun u ↦ g u / deriv g 0
      have hG₀ : Complex.IsConvexAnalytic G₀ := hg.2.2.2
      have hG₀_bounds := norm_bounds_of_isConvexAnalytic hG₀ hw
      have hh_w := hh_bounds w hw
      have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
      have h1w_pos : 0 < 1 - ‖w‖ := sub_pos.mpr hw_lt
      have h1pw_pos : 0 < 1 + ‖w‖ := by linarith
      have hp0 : p 0 = (deriv g 0)⁻¹ := by simp [p, dslope_same, hfA.deriv_zero]
      have hp0_inv : (p 0)⁻¹ = deriv g 0 := by rw [hp0, inv_inv]
      have hfw_eq : deriv f w = (G₀ w / w) * ((p 0)⁻¹ * p w) := by
        rw [hp0_inv]
        dsimp [G₀, p]
        rw [dslope_of_ne _ hw0, slope_def_field, sub_zero, hg.2.1, sub_zero]
        have hb₁ : deriv g 0 ≠ 0 := hg.deriv_zero_ne_zero
        have hgw : g w ≠ 0 := fun h0 ↦ by
          have hds := hg.dslope_ne_zero hw
          rw [dslope_of_ne _ hw0, slope_def_field, sub_zero, hg.2.1, sub_zero, h0, zero_div] at hds
          exact hds rfl
        field_simp [hb₁, hgw, hw0]
      have hnorm_fw : ‖deriv f w‖ = (‖G₀ w‖ / ‖w‖) * ‖(p 0)⁻¹ * p w‖ := by
        rw [hfw_eq, norm_mul, norm_div]
      refine ⟨?_, ?_⟩
      · rw [hnorm_fw]
        calc (1 - ‖w‖) / (1 + ‖w‖) ^ 2
            = ((‖w‖ / (1 + ‖w‖)) / ‖w‖) * ((1 - ‖w‖) / (1 + ‖w‖)) := by
              field_simp [hw_pos.ne', h1pw_pos.ne']
          _ ≤ (‖G₀ w‖ / ‖w‖) * ‖(p 0)⁻¹ * p w‖ :=
              mul_le_mul (div_le_div_of_nonneg_right hG₀_bounds.1 hw_pos.le) hh_w.1
                (by positivity) (by positivity)
      · rw [hnorm_fw]
        calc (‖G₀ w‖ / ‖w‖) * ‖(p 0)⁻¹ * p w‖
            ≤ ((‖w‖ / (1 - ‖w‖)) / ‖w‖) * ((1 + ‖w‖) / (1 - ‖w‖)) :=
              mul_le_mul (div_le_div_of_nonneg_right hG₀_bounds.2 hw_pos.le) hh_w.2
                (norm_nonneg _) (by positivity)
          _ = (1 + ‖w‖) / (1 - ‖w‖) ^ 2 := by
              field_simp [hw_pos.ne', h1w_pos.ne']
  refine ⟨⟨?_, ?_⟩, hdist z hz⟩
  · refine lower_growth_of_deriv_lower_bound
      (m := fun t ↦ (1 - t) / (1 + t) ^ 2) (M := fun t ↦ 2 * t / (1 + t) - Real.log (1 + t))
      hf.isNormalizedAnalytic.differentiableOn hf.isNormalizedAnalytic.map_zero hf.isSchlicht.injOn
      (fun t ht ↦ div_pos (sub_pos.mpr ht.2) (sq_pos_of_pos (by linarith [ht.1])))
      (by norm_num)
      (fun t ht ↦ ?_)
      (fun w hw ↦ (hdist w hw).1) hz
    have h1t : 1 + t ≠ 0 := by linarith [ht.1]
    have hd1 : HasDerivAt (fun s : ℝ ↦ 2 * s / (1 + s)) (2 / (1 + t) ^ 2) t := by
      have h := ((hasDerivAt_id' t).const_mul (2 : ℝ)).div ((hasDerivAt_id' t).const_add 1) h1t
      refine h.congr_deriv ?_
      field_simp [h1t]
      ring
    have hd2 : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) (1 / (1 + t)) t := by
      simpa using ((hasDerivAt_id' t).const_add (1 : ℝ)).log h1t
    refine (hd1.sub hd2).congr_deriv ?_
    field_simp [h1t]
    ring
  · have hsum_f :=
      Complex.hasSum_taylorCoeffZero_mul_pow hf.isNormalizedAnalytic.differentiableOn hz
    have hsum_f' := (hasSum_nat_add_iff' 1).mpr hsum_f
    simp only [Finset.sum_range_one, pow_zero, mul_one, Complex.taylorCoeffZero_zero,
      hf.isNormalizedAnalytic.map_zero, sub_zero] at hsum_f'
    have hsum_maj := hasSum_two_sub_inv_mul_pow (norm_nonneg z) hz_lt
    refine le_of_tendsto_of_tendsto hsum_f'.norm hsum_maj
      (Eventually.of_forall fun s ↦ (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_))
    rw [norm_mul, norm_pow]
    have hc_le := classC1_taylorCoeff_bound hf (by omega : 1 ≤ n + 1)
    exact mul_le_mul_of_nonneg_right hc_le (pow_nonneg (norm_nonneg z) _)

/-! ### Extremal function $f_1(z) = \frac{2z}{1+z} - \log(1+z)$ -/

/-- Extremal function $f_1(z) = \frac{2z}{1+z} - \log(1+z) = \sum_{n=1}^{\infty} (-1)^{n+1}
\left(2 - \frac{1}{n}\right) z^n$ for the class $\mathcal{C}_1$. -/
noncomputable def extremalC1 (z : ℂ) : ℂ :=
  2 * z / (1 + z) - Complex.log (1 + z)

/-- Unfolding lemma for `extremalC1`. -/
theorem extremalC1_apply (z : ℂ) :
    extremalC1 z = 2 * z / (1 + z) - Complex.log (1 + z) := rfl

/-- Helper: `1 + z ∈ Complex.slitPlane` for every `z ∈ Metric.ball (0 : ℂ) 1`. -/
lemma one_add_mem_slitPlane_of_mem_ball {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 + z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  have hre : -‖z‖ ≤ z.re := neg_le_of_abs_le (Complex.abs_re_le_norm z)
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  simp only [Complex.add_re, Complex.one_re]
  linarith

/-- Derivative of `extremalC1` on `Metric.ball (0 : ℂ) 1`:
`deriv extremalC1 z = (1 - z) / (1 + z) ^ 2`. -/
theorem deriv_extremalC1 {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    deriv extremalC1 z = (1 - z) / (1 + z) ^ 2 := by
  have h1z : 1 + z ≠ 0 := Complex.slitPlane_ne_zero (one_add_mem_slitPlane_of_mem_ball hz)
  have hd1 : HasDerivAt (fun w : ℂ ↦ 2 * w / (1 + w)) (2 / (1 + z) ^ 2) z := by
    have h := ((hasDerivAt_id' z).const_mul (2 : ℂ)).div ((hasDerivAt_id' z).const_add 1) h1z
    refine h.congr_deriv ?_
    field_simp [h1z]
    ring
  have hd2 : HasDerivAt (fun w : ℂ ↦ Complex.log (1 + w)) ((1 + z)⁻¹) z := by
    refine ((Complex.hasDerivAt_log (one_add_mem_slitPlane_of_mem_ball hz)).comp z
      ((hasDerivAt_id' z).const_add 1)).congr_deriv ?_
    ring
  have htot : HasDerivAt extremalC1 ((1 - z) / (1 + z) ^ 2) z := by
    refine (hd1.sub hd2).congr_deriv ?_
    field_simp [h1z]
    ring
  exact htot.deriv

/-- `extremalC1` belongs to `IsClassC1` (witnessed by the convex function $g(z) = z / (1 + z)$). -/
theorem isClassC1_extremalC1 : IsClassC1 extremalC1 := by
  have h1z_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 + z ≠ 0 := fun _ hz ↦
    Complex.slitPlane_ne_zero (one_add_mem_slitPlane_of_mem_ball hz)
  have hf_diff : DifferentiableOn ℂ extremalC1 (Metric.ball 0 1) := by
    refine ((differentiableOn_const 2).mul differentiableOn_id |>.div
      ((differentiableOn_const 1).add differentiableOn_id) h1z_ne).sub ?_
    intro z hz
    exact ((Complex.hasDerivAt_log (one_add_mem_slitPlane_of_mem_ball hz)).comp z
      ((hasDerivAt_id' z).const_add 1)).differentiableAt.differentiableWithinAt
  have hfA : Complex.IsNormalizedAnalytic extremalC1 :=
    Complex.isNormalizedAnalytic_iff.mpr
      ⟨hf_diff, by simp [extremalC1], by rw [deriv_extremalC1 (mem_ball_self one_pos)]; norm_num⟩
  let g : ℂ → ℂ := fun z ↦ z / (1 + z)
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) :=
    differentiableOn_id.div ((differentiableOn_const 1).add differentiableOn_id) h1z_ne
  have hg'_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv g z = 1 / (1 + z) ^ 2 := fun z hz ↦ by
    have h := (hasDerivAt_id' z).div ((hasDerivAt_id' z).const_add 1) (h1z_ne z hz)
    refine h.deriv.trans ?_
    field_simp [h1z_ne z hz]
    ring
  have hg''_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv (deriv g) z = -2 / (1 + z) ^ 3 := fun z hz ↦ by
    have h1 : HasDerivAt (fun w : ℂ ↦ 1 / (1 + w) ^ 2) (-2 / (1 + z) ^ 3) z := by
      have hpow : HasDerivAt (fun w : ℂ ↦ (1 + w) ^ 2) (2 * (1 + z)) z := by
        refine (((hasDerivAt_id' z).const_add 1).pow 2).congr_deriv ?_
        ring
      have hdiv := (hasDerivAt_const z (1 : ℂ)).div hpow (pow_ne_zero 2 (h1z_ne z hz))
      refine hdiv.congr_deriv ?_
      field_simp [h1z_ne z hz]
      ring
    have hev : deriv g =ᶠ[𝓝 z] fun w : ℂ ↦ 1 / (1 + w) ^ 2 :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) hg'_eq
    exact (h1.congr_of_eventuallyEq hev).deriv
  have hg_conv : Complex.IsConvexAnalytic g := by
    refine Complex.isConvexAnalytic_iff.mpr
      ⟨Complex.isNormalizedAnalytic_iff.mpr
        ⟨hg_diff, by simp [g], by rw [hg'_eq 0 (mem_ball_self one_pos)]; norm_num⟩,
      fun z hz ↦ by rw [hg'_eq z hz]; exact div_ne_zero one_ne_zero (pow_ne_zero 2 (h1z_ne z hz)),
      fun z hz ↦ ?_⟩
    rw [hg'_eq z hz, hg''_eq z hz]
    have h_alg : 1 + z * (-2 / (1 + z) ^ 3) / (1 / (1 + z) ^ 2) = (1 - z) / (1 + z) := by
      field_simp [h1z_ne z hz]
      ring
    rw [h_alg, Complex.div_re, Complex.normSq_eq_norm_sq, ← add_div]
    have hnum : 0 < (1 - z).re * (1 + z).re + (1 - z).im * (1 + z).im := by
      simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im,
        zero_sub, Complex.add_re, Complex.add_im]
      have hnsq : z.re * z.re + z.im * z.im = ‖z‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      nlinarith [norm_nonneg z]
    exact div_pos hnum (sq_pos_of_pos (norm_pos_iff.mpr (h1z_ne z hz)))
  refine ⟨hfA, g, isConvexUnivalentAtZero_of_isConvexAnalytic hg_conv, fun z hz ↦ ?_⟩
  have hquot : deriv extremalC1 z / dslope g 0 z = (1 - z) / (1 + z) := by
    rw [deriv_extremalC1 hz]
    by_cases hz0 : z = 0
    · subst hz0; simp [dslope_same, hg'_eq 0 (mem_ball_self one_pos)]
    · rw [dslope_of_ne _ hz0, slope_def_field]
      have hg0 : g 0 = 0 := by simp [g]
      rw [sub_zero, hg0, sub_zero]
      dsimp [g]
      field_simp [h1z_ne z hz, hz0]
  rw [hquot, Complex.div_re, Complex.normSq_eq_norm_sq, ← add_div]
  have hnum : 0 < (1 - z).re * (1 + z).re + (1 - z).im * (1 + z).im := by
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im,
      zero_sub, Complex.add_re, Complex.add_im]
    have hnsq : z.re * z.re + z.im * z.im = ‖z‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    nlinarith [norm_nonneg z]
  exact div_pos hnum (sq_pos_of_pos (norm_pos_iff.mpr (h1z_ne z hz)))

/-- Taylor coefficients of `extremalC1`: for `n ≥ 1`,
`Complex.taylorCoeffZero extremalC1 n = (-1 : ℂ) ^ (n - 1) * (2 - 1 / (n : ℂ))`. -/
theorem taylorCoeffZero_extremalC1 {n : ℕ} (hn : 1 ≤ n) :
    Complex.taylorCoeffZero extremalC1 n =
      (-1 : ℂ) ^ (n - 1) * (2 - 1 / (n : ℂ)) := by
  have hdiff := isClassC1_extremalC1.isNormalizedAnalytic.differentiableOn
  let c : ℕ → ℂ := fun m ↦ (-1 : ℂ) ^ m * (2 - 1 / ((m + 1 : ℕ) : ℂ))
  have hc_bound : ∀ m : ℕ, ‖c m‖ ≤ 2 := fun m ↦ by
    dsimp [c]
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos m)
    have hdiv : 1 / ((m + 1 : ℕ) : ℂ) = (((1 / ((m + 1 : ℕ) : ℝ) : ℝ)) : ℂ) := by push_cast; rfl
    have h2 : (2 : ℂ) - (((1 / ((m + 1 : ℕ) : ℝ) : ℝ)) : ℂ) =
        (((2 - 1 / ((m + 1 : ℕ) : ℝ) : ℝ)) : ℂ) := by push_cast; rfl
    rw [hdiv, h2, Complex.norm_real, Real.norm_of_nonneg]
    · have : 0 ≤ 1 / ((m + 1 : ℕ) : ℝ) := by positivity
      linarith
    · have : 1 / ((m + 1 : ℕ) : ℝ) ≤ 1 := div_le_one_of_le₀ hm1 (by positivity)
      linarith
  let G : ℂ → ℂ := fun z ↦ ∑' m : ℕ, c m * z ^ m
  have hG_summable : ∀ z ∈ Metric.ball (0 : ℂ) 1, Summable (fun m : ℕ ↦ c m * z ^ m) := by
    intro z hz
    refine Summable.of_norm_bounded (g := fun m : ℕ ↦ 2 * ‖z‖ ^ m)
      ((summable_geometric_of_lt_one (norm_nonneg z) (mem_ball_zero_iff.mp hz)).mul_left 2)
      (fun m ↦ ?_)
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right (hc_bound m) (pow_nonneg (norm_nonneg z) m)
  have hG_diff : DifferentiableOn ℂ G (Metric.ball 0 1) :=
    differentiableOn_tsum_pow_of_norm_le zero_le_two hc_bound
  have hG_coeff : ∀ m : ℕ, Complex.taylorCoeffZero G m = c m := fun m ↦
    Complex.taylorCoeffZero_eq_of_hasSum_on_ball (fun (z : ℂ) hz ↦ (hG_summable z hz).hasSum) m
  let F : ℂ → ℂ := fun z ↦ ∑' m : ℕ, (c m * z) * z ^ m
  have hF_eq : F = fun z ↦ z * G z := funext fun z ↦ by
    dsimp [F, G]
    rw [← tsum_mul_left]
    refine tsum_congr fun m ↦ by ring
  have hF_diff : DifferentiableOn ℂ F (Metric.ball 0 1) := by
    rw [hF_eq]
    exact differentiableOn_id.mul hG_diff
  have hderiv_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv F z = deriv extremalC1 z := by
    intro z hz
    have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have h1z : 1 + z ≠ 0 := Complex.slitPlane_ne_zero (one_add_mem_slitPlane_of_mem_ball hz)
    have hgeom : HasSum (fun m : ℕ ↦ (-z) ^ m) ((1 + z)⁻¹) := by
      have h1 := hasSum_geometric_of_norm_lt_one (by simpa using hz_lt : ‖-z‖ < 1)
      simpa [sub_neg_eq_add] using h1
    have hgeom_norm : Summable (fun m : ℕ ↦ ‖(-z) ^ m‖) := by
      simpa [norm_pow, norm_neg] using summable_geometric_of_lt_one (norm_nonneg z) hz_lt
    have hprod_sum : Summable (fun x : ℕ × ℕ ↦ (-z) ^ x.1 * (-z) ^ x.2) := by
      refine Summable.of_norm ?_
      simpa only [norm_mul] using
        Summable.mul_of_nonneg hgeom_norm hgeom_norm (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    have hsq : HasSum (fun m : ℕ ↦ ((m + 1 : ℕ) : ℂ) * (-z) ^ m) ((1 + z)⁻¹ * (1 + z)⁻¹) := by
      have htsum_eq := hgeom.summable.tsum_mul_tsum_eq_tsum_sum_range hgeom.summable hprod_sum
      rw [hgeom.tsum_eq] at htsum_eq
      have hhas : HasSum (fun m : ℕ ↦ ∑ k ∈ Finset.range (m + 1), (-z) ^ k * (-z) ^ (m - k))
          ((1 + z)⁻¹ * (1 + z)⁻¹) := by
        rw [htsum_eq]
        exact (summable_sum_mul_range_of_summable_mul hprod_sum).hasSum
      refine hhas.congr_fun fun m ↦ ?_
      have hterm : ∀ k ∈ Finset.range (m + 1), (-z) ^ k * (-z) ^ (m - k) = (-z) ^ m := by
        intro k hk
        have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [← pow_add, Nat.add_sub_of_le hkm]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hcomb : HasSum (fun m : ℕ ↦ c m * ((m + 1 : ℕ) : ℂ) * z ^ m)
        (2 * ((1 + z)⁻¹ * (1 + z)⁻¹) - (1 + z)⁻¹) := by
      refine ((hsq.mul_left 2).sub hgeom).congr_fun fun m ↦ ?_
      dsimp [c]
      have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      rw [neg_pow]
      field_simp [hm1]
      ring
    have hderiv_F : HasSum (fun m : ℕ ↦ Complex.taylorCoeffZero (deriv F) m * z ^ m)
        (deriv F z) :=
      Complex.hasSum_taylorCoeffZero_mul_pow (hF_diff.deriv isOpen_ball) hz
    have hcoeff_dF : ∀ m : ℕ,
        Complex.taylorCoeffZero (deriv F) m = c m * ((m + 1 : ℕ) : ℂ) := fun m ↦ by
      rw [taylorCoeffZero_deriv hF_diff m, hF_eq, taylorCoeffZero_id_mul hG_diff (m + 1)]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, add_tsub_cancel_right,
        hG_coeff m, mul_comm]
    have hderiv_F' : HasSum (fun m : ℕ ↦ c m * ((m + 1 : ℕ) : ℂ) * z ^ m) (deriv F z) :=
      hderiv_F.congr_fun fun m ↦ by rw [hcoeff_dF m]
    rw [tendsto_nhds_unique hderiv_F' hcomb, deriv_extremalC1 hz]
    field_simp [h1z]
    ring
  have hd_coeff : Complex.taylorCoeffZero (deriv F) (n - 1) =
      Complex.taylorCoeffZero (deriv extremalC1) (n - 1) := by
    rw [Complex.taylorCoeffZero_def, Complex.taylorCoeffZero_def]
    congr 1
    have heqOn : Set.EqOn (deriv F) (deriv extremalC1) (Metric.ball (0 : ℂ) 1) :=
      fun z hz ↦ hderiv_eq z hz
    exact (heqOn.eventuallyEq_of_mem (ball_mem_nhds 0 one_pos)).iteratedDeriv_eq (n - 1)
  rw [taylorCoeffZero_deriv hF_diff (n - 1), taylorCoeffZero_deriv hdiff (n - 1),
    Nat.sub_add_cancel hn] at hd_coeff
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn_ne0 : n ≠ 0 := by omega
  have hFn : Complex.taylorCoeffZero F n = (-1 : ℂ) ^ (n - 1) * (2 - 1 / (n : ℂ)) := by
    rw [hF_eq, taylorCoeffZero_id_mul hG_diff n]
    simp only [hn_ne0, ↓reduceIte, hG_coeff (n - 1)]
    dsimp [c]
    rw [Nat.sub_add_cancel hn]
  exact (mul_left_cancel₀ hn_ne hd_coeff).symm.trans hFn

/-- Exact Euclidean boundary distance for `extremalC1`:
`boundaryDistAtZero extremalC1 = 1 - Real.log 2`. -/
theorem boundaryDistAtZero_extremalC1 :
    boundaryDistAtZero extremalC1 = 1 - Real.log 2 := by
  have hf := isClassC1_extremalC1
  have hlb : 1 - Real.log 2 ≤ boundaryDistAtZero extremalC1 := by
    refine le_boundaryDistAtZero_of_radial_lower_bound
      (m := fun t : ℝ ↦ 2 * t / (1 + t) - Real.log (1 + t)) hf.isSchlicht
      (fun z hz ↦ (classC1_growth_and_distortion hf hz).1.1) ?_
    have h1 : Tendsto (fun t : ℝ ↦ 2 * t / (1 + t)) (𝓝[<] (1 : ℝ)) (𝓝 (2 * 1 / (1 + 1))) :=
      ((tendsto_const_nhds.mul tendsto_id).div
        (tendsto_const_nhds.add tendsto_id) (by norm_num)).mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun t : ℝ ↦ Real.log (1 + t)) (𝓝[<] (1 : ℝ)) (𝓝 (Real.log (1 + 1))) :=
      ((Real.continuousAt_log (by norm_num : (1 + (1 : ℝ)) ≠ 0)).tendsto.comp
        (tendsto_const_nhds.add tendsto_id)).mono_left nhdsWithin_le_nhds
    convert h1.sub h2 using 1
    norm_num
  refine boundaryDistAtZero_eq_of_radial_tendsto hf.isSchlicht hlb (u := (1 : ℂ))
    (w₀ := ((1 - Real.log 2 : ℝ) : ℂ)) (by simp)
    (by
      rw [Complex.norm_real, Real.norm_of_nonneg]
      have hlog_le : Real.log 2 ≤ 1 := by
        rw [← Real.log_exp 1]
        exact Real.log_le_log (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
      linarith) ?_
  have heq : ∀ᶠ t : ℝ in 𝓝[<] (1 : ℝ),
      extremalC1 ((t : ℂ) * 1) = ((2 * t / (1 + t) - Real.log (1 + t) : ℝ) : ℂ) := by
    have h0 : ∀ᶠ t : ℝ in 𝓝[<] (1 : ℝ), (0 : ℝ) < t :=
      nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds (zero_lt_one : (0 : ℝ) < 1))
    filter_upwards [h0] with t ht0
    dsimp [extremalC1]
    have h1 : (1 : ℂ) + (t : ℂ) = ((1 + t : ℝ) : ℂ) := by push_cast; ring
    rw [mul_one, h1, ← Complex.ofReal_log (by linarith : (0 : ℝ) ≤ 1 + t)]
    push_cast
    ring
  refine Tendsto.congr' (EventuallyEq.symm heq) ?_
  refine (Complex.continuous_ofReal.tendsto (1 - Real.log 2)).comp ?_
  have h1 : Tendsto (fun t : ℝ ↦ 2 * t / (1 + t)) (𝓝[<] (1 : ℝ)) (𝓝 (2 * 1 / (1 + 1))) :=
    ((tendsto_const_nhds.mul tendsto_id).div
      (tendsto_const_nhds.add tendsto_id) (by norm_num)).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun t : ℝ ↦ Real.log (1 + t)) (𝓝[<] (1 : ℝ)) (𝓝 (Real.log (1 + 1))) :=
    ((Real.continuousAt_log (by norm_num : (1 + (1 : ℝ)) ≠ 0)).tendsto.comp
      (tendsto_const_nhds.add tendsto_id)).mono_left nhdsWithin_le_nhds
  convert h1.sub h2 using 1
  norm_num

end ClassC1Bounds

end Papers.arxiv_2605_22930
