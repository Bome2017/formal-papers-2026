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

public import Papers.arxiv_2605_22930.ClassC3Bounds
public import Papers.arxiv_2605_22930.KaplanStarlike

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Lower Growth/Distortion Bounds and Boundary Distance for $\mathcal{C}_3$

Formalizes the lower growth and distortion estimates of Lemma 4.2 (`\label{lm4}`,
`\eqref{growth3}` and `\eqref{distortion3}`), sharpness of Lemma 4.2 at both `+r` and `-r` for
`extremalC3`, the exact boundary distance
`boundaryDistAtZero extremalC3 = 1 / 3 + Real.pi ^ 2 / 36`, and the uniform boundary distance
lower bound `1 / 3 + Real.pi ^ 2 / 36 ≤ boundaryDistAtZero f` (`\eqref{eq16}` / `\eqref{eq18}`) for
every `f ∈ IsClassC3`.
-/

@[expose] public section

open Complex Filter MeasureTheory Metric Set Topology
open scoped Interval Real

namespace Papers.arxiv_2605_22930

/-! ### Lower growth and distortion bounds of Lemma 4.2 -/

section ClassC3LowerBounds

/-- **Lower growth and distortion bounds for $\mathcal{C}_3$ (Lemma 4.2 `\label{lm4}`,
`\eqref{growth3}` and `\eqref{distortion3}` lower halves):** for every `f ∈ IsClassC3` and
`z ∈ Metric.ball (0 : ℂ) 1`,
`2 * ‖z‖ / (3 * (1 + ‖z‖)) + posDilogReal ‖z‖ / 3 ≤ ‖f z‖` and
`2 / (3 * (1 + ‖z‖) ^ 2) + logOneAddDivKernel ‖z‖ / 3 ≤ ‖deriv f z‖`. -/
theorem classC3_lower_growth_and_distortion {f : ℂ → ℂ} (hf : IsClassC3 f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    2 * ‖z‖ / (3 * (1 + ‖z‖)) + posDilogReal ‖z‖ / 3 ≤ ‖f z‖ ∧
      2 / (3 * (1 + ‖z‖) ^ 2) + logOneAddDivKernel ‖z‖ / 3 ≤ ‖deriv f z‖ := by
  have hf_schlicht : Complex.IsSchlicht f := hf.isSchlicht
  obtain ⟨hfA, g, hg, hre⟩ := hf
  let G : ℂ → ℂ := fun w ↦ w * deriv g w
  let F₁ : ℂ → ℂ := fun w ↦ w * deriv f w
  let F₂ : ℂ → ℂ := fun w ↦ w * deriv F₁ w
  have hF₁_diff : DifferentiableOn ℂ F₁ (Metric.ball 0 1) :=
    differentiableOn_id.mul (hfA.differentiableOn.deriv isOpen_ball)
  have hF₂_diff : DifferentiableOn ℂ F₂ (Metric.ball 0 1) :=
    differentiableOn_id.mul (hF₁_diff.deriv isOpen_ball)
  have hG_diff : DifferentiableOn ℂ G (Metric.ball 0 1) :=
    differentiableOn_id.mul (hg.isNormalizedAnalytic.differentiableOn.deriv isOpen_ball)
  have hF₁0 : F₁ 0 = 0 := by simp [F₁]
  have hF₂0 : F₂ 0 = 0 := by simp [F₂]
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
  have hG_star : Complex.IsStarlikeOfOrder 0 G :=
    (Complex.isConvexAnalytic_iff_isStarlikeOfOrder_zero.mp hg).2
  have hG0 : G 0 = 0 := by simp [G]
  have hG'_ne : ∀ w ∈ Metric.ball (0 : ℂ) 1, deriv G w ≠ 0 :=
    fun _ hw ↦ hG_star.deriv_ne_zero le_rfl hw
  -- Injectivity of `F₁` via Kaplan's theorem (using `IsClassC3.isClassC2`)
  have hF₁_inj : Set.InjOn F₁ (Metric.ball 0 1) := by
    have hfC3 : IsClassC3 f := ⟨hfA, g, hg, hre⟩
    obtain ⟨_, g₂, hg₂, hre₂⟩ := hfC3.isClassC2
    have hb₂ : deriv g₂ 0 ≠ 0 := hg₂.deriv_zero_ne_zero
    let g₂_norm : ℂ → ℂ := fun u ↦ g₂ u / deriv g₂ 0
    have hg₂_eq : ∀ u : ℂ, g₂ u = deriv g₂ 0 * g₂_norm u := fun u ↦ by
      dsimp [g₂_norm]; rw [mul_div_cancel₀ _ hb₂]
    have hg₂_inj : Set.InjOn g₂ (Metric.ball 0 1) := by
      intro x hx y hy hxy
      have hxy' : deriv g₂ 0 * g₂_norm x = deriv g₂ 0 * g₂_norm y := by
        simpa only [hg₂_eq] using hxy
      exact hg₂.2.2.2.isSchlicht.injOn hx hy (mul_left_cancel₀ hb₂ hxy')
    have hg₂_conv : Convex ℝ (g₂ '' Metric.ball 0 1) := by
      have himg : g₂ '' Metric.ball 0 1 =
          (LinearMap.mulLeft ℝ (deriv g₂ 0)) '' (g₂_norm '' Metric.ball 0 1) := by
        ext w; simp [hg₂_eq, LinearMap.mulLeft_apply]
      rw [himg]
      exact hg₂.2.2.2.convex_image_ball.linear_image (LinearMap.mulLeft ℝ (deriv g₂ 0))
    have hF₁_norm : Complex.IsNormalizedAnalytic F₁ :=
      Complex.isNormalizedAnalytic_iff.mpr ⟨hF₁_diff, hF₁0, hF₁'0⟩
    exact (Complex.isSchlicht_of_convex_image_of_re_deriv_div_pos hF₁_norm hg₂.1 hg₂_inj
      hg₂_conv (fun _ hw ↦ hg₂.deriv_ne_zero hw) hre₂).injOn
  -- Normalized Carathéodory quotient `p w = deriv F₂ w / deriv G w` with `p 0 = 1`
  let p : ℂ → ℂ := fun w ↦ deriv F₂ w / deriv G w
  have hp_diff : DifferentiableOn ℂ p (Metric.ball 0 1) :=
    (hF₂_diff.deriv isOpen_ball).div (hG_diff.deriv isOpen_ball) hG'_ne
  have hp0 : p 0 = 1 := by
    have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
    have hG'0 : deriv G 0 = 1 := by
      have h := ((hasDerivAt_id' (0 : ℂ)).mul
        ((hg.isNormalizedAnalytic.differentiableOn.deriv isOpen_ball).differentiableAt
          (isOpen_ball.mem_nhds h0)).hasDerivAt).deriv
      convert h using 1
      simp [hg.isNormalizedAnalytic.deriv_zero]
    dsimp [p]; rw [hF₂'0, hG'0, div_one]
  have hp_car : Complex.IsNormalizedCaratheodory p :=
    Complex.isNormalizedCaratheodory_iff.mpr
      ⟨Complex.isCaratheodoryOnDisc_iff.mpr ⟨hp_diff, fun w hw ↦ (hre w hw).le⟩, hp0⟩
  have hp_re_lower : ∀ w ∈ Metric.ball (0 : ℂ) 1, (1 - ‖w‖) / (1 + ‖w‖) ≤ (p w).re := by
    intro w hw
    obtain ⟨_, _, hω_norm, hp_eq⟩ := hp_car.cayleySchwarzMap_spec
    let ω : ℂ := Complex.cayleySchwarzMap p w
    have hω_le : ‖ω‖ ≤ ‖w‖ := hω_norm w hw
    have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    have hω_lt : ‖ω‖ < 1 := hω_le.trans_lt hw_lt
    have h1ω_ne : 1 - ω ≠ 0 := (isUnit_one_sub_of_norm_lt_one hω_lt).ne_zero
    have hpw : p w = (1 + ω) / (1 - ω) := hp_eq w hw
    rw [hpw, Complex.div_re, Complex.normSq_eq_norm_sq, ← add_div]
    have hnum : (1 + ω).re * (1 - ω).re + (1 + ω).im * (1 - ω).im = 1 - ‖ω‖ ^ 2 := by
      simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add,
        Complex.sub_re, Complex.sub_im, zero_sub]
      have hnsq : ω.re * ω.re + ω.im * ω.im = ‖ω‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      linarith
    rw [hnum]
    have h1mω_pos : 0 < 1 - ‖ω‖ := sub_pos.mpr hω_lt
    have h1pω_pos : 0 < 1 + ‖ω‖ := by linarith [norm_nonneg ω]
    have h1mω_le : 1 - ‖ω‖ ≤ ‖1 - ω‖ := by
      have htri : ‖(1 : ℂ)‖ ≤ ‖1 - ω‖ + ‖ω‖ := by simpa using norm_add_le (1 - ω) ω
      rw [norm_one] at htri; linarith
    have h1pω_ge : ‖1 - ω‖ ≤ 1 + ‖ω‖ := by
      calc ‖1 - ω‖ ≤ ‖(1 : ℂ)‖ + ‖ω‖ := norm_sub_le 1 ω
        _ = 1 + ‖ω‖ := by rw [norm_one]
    have hstep1 : (1 - ‖ω‖) / (1 + ‖ω‖) ≤ (1 - ‖ω‖ ^ 2) / ‖1 - ω‖ ^ 2 := by
      have hsq_le : ‖1 - ω‖ ^ 2 ≤ (1 + ‖ω‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1pω_ge 2
      have hdiv1 : (1 - ‖ω‖ ^ 2) / (1 + ‖ω‖) ^ 2 ≤ (1 - ‖ω‖ ^ 2) / ‖1 - ω‖ ^ 2 :=
        div_le_div_of_nonneg_left (by nlinarith [norm_nonneg ω])
          (sq_pos_of_pos (lt_of_lt_of_le h1mω_pos h1mω_le)) hsq_le
      have heq : (1 - ‖ω‖) / (1 + ‖ω‖) = (1 - ‖ω‖ ^ 2) / (1 + ‖ω‖) ^ 2 := by
        have hfac : 1 - ‖ω‖ ^ 2 = (1 - ‖ω‖) * (1 + ‖ω‖) := by ring
        rw [hfac, sq (1 + ‖ω‖), mul_div_mul_right _ _ h1pω_pos.ne']
      rwa [heq]
    have hstep2 : (1 - ‖w‖) / (1 + ‖w‖) ≤ (1 - ‖ω‖) / (1 + ‖ω‖) := by
      rw [div_le_div_iff₀ (by linarith [norm_nonneg w]) h1pω_pos]
      nlinarith [norm_nonneg ω]
    exact hstep2.trans hstep1
  have hdG_lower : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      (1 - ‖w‖) / (1 + ‖w‖) ^ 3 ≤ ‖deriv G w‖ := by
    intro w hw
    have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    have h1pw_pos : 0 < 1 + ‖w‖ := by linarith [norm_nonneg w]
    have hg_d := norm_deriv_bounds_of_isConvexAnalytic hg hw
    let q : ℂ → ℂ := fun u ↦ 1 + u * deriv (deriv g) u / deriv g u
    have hq_diff : DifferentiableOn ℂ q (Metric.ball 0 1) :=
      (differentiableOn_const 1).add
        ((differentiableOn_id.mul ((hg.isNormalizedAnalytic.differentiableOn.deriv
          isOpen_ball).deriv isOpen_ball)).div
          (hg.isNormalizedAnalytic.differentiableOn.deriv isOpen_ball)
          (fun _ hu ↦ hg.deriv_ne_zero hu))
    have hq0 : q 0 = 1 := by simp [q, hg.isNormalizedAnalytic.deriv_zero]
    have hq_re : ∀ u ∈ Metric.ball (0 : ℂ) 1, 0 < (q u).re :=
      (Complex.isConvexAnalytic_iff.mp hg).2.2
    have hcar_q := (caratheodory_unnorm_bounds hq_diff hq_re).2.2.2 w hw
    dsimp only at hcar_q
    rw [hq0, inv_one, one_mul] at hcar_q
    have hdG_prod : deriv G w = deriv g w * q w := by
      have hd : deriv G w = deriv g w + w * deriv (deriv g) w := by
        have h := ((hasDerivAt_id' w).mul
          ((hg.isNormalizedAnalytic.differentiableOn.deriv isOpen_ball).differentiableAt
            (isOpen_ball.mem_nhds hw)).hasDerivAt).deriv
        convert h using 1; ring
      dsimp [q]; rw [hd]; field_simp [hg.deriv_ne_zero hw]
    rw [hdG_prod, norm_mul]
    calc (1 - ‖w‖) / (1 + ‖w‖) ^ 3
        = (1 / (1 + ‖w‖) ^ 2) * ((1 - ‖w‖) / (1 + ‖w‖)) := by field_simp [h1pw_pos.ne']
      _ ≤ ‖deriv g w‖ * ‖q w‖ :=
          mul_le_mul hg_d.1 hcar_q.1 (by positivity) (by positivity)
  -- Integration 1: `(3 + ‖w‖^2) / (3 * (1 + ‖w‖)^3) ≤ ‖deriv F₁ w‖`
  -- Integrate `F₂'(Γ(t)) * Γ'(t) = p(Γ(t)) * G(w)` along `Γ(t) = G⁻¹(t G(w))`
  have hdF₁_lower : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      (3 + ‖w‖ ^ 2) / (3 * (1 + ‖w‖) ^ 3) ≤ ‖deriv F₁ w‖ := by
    intro w hw
    by_cases hw0 : w = 0
    · subst hw0; simp [hF₁'0]
    · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      obtain ⟨Γ, hΓ_cont, hΓ0, hΓ1, hGΓ, hΓ_norm_le, hΓ_deriv⟩ :=
        exists_starlike_radial_lift hG_star hw hw0
      have hGw_ne : G w ≠ 0 := by
        intro h0
        have hw_eq := (hG_star.isSchlicht le_rfl).injOn hw (mem_ball_self one_pos)
          (h0.trans hG0.symm)
        exact hw0 hw_eq
      have hGw_pos : 0 < ‖G w‖ := norm_pos_iff.mpr hGw_ne
      have hΓ_ball : ∀ t ∈ Set.Icc (0 : ℝ) 1, Γ t ∈ Metric.ball (0 : ℂ) 1 := fun t ht ↦
        mem_ball_zero_iff.mpr ((hΓ_norm_le t ht).trans_lt (mem_ball_zero_iff.mp hw))
      have hΓ_ne : ∀ t ∈ Set.Ioc (0 : ℝ) 1, Γ t ≠ 0 := fun t ht h0 ↦ by
        have h1 := hGΓ t ⟨ht.1.le, ht.2⟩
        rw [h0, hG0] at h1
        rcases mul_eq_zero.mp h1.symm with ht0 | hGw0
        · exact ht.1.ne' (Complex.ofReal_eq_zero.mp ht0)
        · exact hGw_ne hGw0
      let M₁ : ℝ → ℝ := fun s ↦ s * (3 + s ^ 2) / (3 * (1 + s) ^ 3)
      have hM₁_deriv : ∀ t ∈ Set.Ico (0 : ℝ) 1,
          HasDerivAt M₁ ((1 - t) ^ 2 / (1 + t) ^ 4) t := by
        intro t ht
        have h1t : 1 + t ≠ 0 := by linarith [ht.1]
        have hnum : HasDerivAt (fun s : ℝ ↦ s * (3 + s ^ 2)) (3 + 3 * t ^ 2) t := by
          have h := (hasDerivAt_id' t).mul
            ((hasDerivAt_const t (3 : ℝ)).add ((hasDerivAt_id' t).pow 2))
          refine h.congr_deriv ?_; simp; ring
        have hden : HasDerivAt (fun s : ℝ ↦ 3 * (1 + s) ^ 3) (9 * (1 + t) ^ 2) t := by
          have h := (((hasDerivAt_id' t).const_add 1).pow 3).const_mul (3 : ℝ)
          refine h.congr_deriv ?_; simp; ring
        have hd := hnum.div hden (mul_ne_zero three_ne_zero (pow_ne_zero 3 h1t))
        refine hd.congr_deriv ?_
        field_simp [h1t]; ring
      let u₀ : ℂ := (‖G w‖ : ℂ) / G w
      have hu₀_norm : ‖u₀‖ = 1 := by
        dsimp [u₀]
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hGw_pos.le,
          div_self hGw_pos.ne']
      have hu₀_mul : u₀ * G w = (‖G w‖ : ℂ) := by
        dsimp [u₀]; rw [div_mul_cancel₀ _ hGw_ne]
      let φ : ℝ → ℝ := fun t ↦ M₁ ‖Γ t‖ - (u₀ * F₂ (Γ t)).re
      have hφ_cont : ContinuousOn φ (Set.Icc 0 1) := by
        have hM₁_cont : ContinuousOn M₁ (Set.Ico 0 1) := fun s hs ↦
          (hM₁_deriv s hs).continuousAt.continuousWithinAt
        have hF₂Γ_cont : ContinuousOn (fun t : ℝ ↦ F₂ (Γ t)) (Set.Icc 0 1) :=
          hF₂_diff.continuousOn.comp hΓ_cont hΓ_ball
        have hre_cont : ContinuousOn (fun t : ℝ ↦ (u₀ * F₂ (Γ t)).re) (Set.Icc 0 1) :=
          Complex.continuous_re.comp_continuousOn (continuousOn_const.mul hF₂Γ_cont)
        refine (hM₁_cont.comp hΓ_cont.norm fun t ht ↦ ?_).sub hre_cont
        exact ⟨norm_nonneg _, mem_ball_zero_iff.mp (hΓ_ball t ht)⟩
      have hφ_hasDeriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
          HasDerivAt φ
            (((1 - ‖Γ t‖) ^ 2 / (1 + ‖Γ t‖) ^ 4) *
                ((starRingEnd ℂ (Γ t) * (G w / deriv G (Γ t))).re / ‖Γ t‖) -
              ‖G w‖ * (p (Γ t)).re) t := by
        intro t ht
        have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
        have hnorm_at : HasDerivAt (fun s : ℝ ↦ ‖Γ s‖)
            ((starRingEnd ℂ (Γ t) * (G w / deriv G (Γ t))).re / ‖Γ t‖) t := by
          have hsq : HasDerivAt (fun s : ℝ ↦ ‖Γ s‖ ^ 2)
              (2 * (starRingEnd ℂ (Γ t) * (G w / deriv G (Γ t))).re) t := by
            have h1 : (fun s : ℝ ↦ ‖Γ s‖ ^ 2) = fun s : ℝ ↦ (Γ s).re ^ 2 + (Γ s).im ^ 2 := by
              ext s; rw [Complex.sq_norm, Complex.normSq_apply]; ring
            rw [h1]
            have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hΓ_deriv t ht)
            have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hΓ_deriv t ht)
            refine ((hre.pow 2).add (him.pow 2)).congr_deriv ?_
            simp only [Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply,
              Complex.mul_re, Complex.conj_re, Complex.conj_im]
            ring
          have hΓt_pos : 0 < ‖Γ t‖ := norm_pos_iff.mpr (hΓ_ne t ⟨ht.1, ht.2.le⟩)
          have hinv_sq : HasDerivAt Real.sqrt ((2 : ℝ) * ‖Γ t‖ ^ (2 - 1))⁻¹ (‖Γ t‖ ^ 2) :=
            HasDerivAt.of_local_left_inverse Real.continuous_sqrt.continuousAt
              (by simpa [Real.sqrt_sq hΓt_pos.le] using hasDerivAt_pow 2 ‖Γ t‖)
              (by positivity)
              (Filter.eventually_of_mem (Ioi_mem_nhds (pow_pos hΓt_pos 2)) fun x hx ↦
                Real.sq_sqrt (le_of_lt hx))
          have hsqrt := hinv_sq.comp t hsq
          change HasDerivAt (fun s : ℝ ↦ Real.sqrt (‖Γ s‖ ^ 2)) _ t at hsqrt
          have hev_sqrt : (fun s : ℝ ↦ Real.sqrt (‖Γ s‖ ^ 2)) = fun s : ℝ ↦ ‖Γ s‖ := by
            ext s; exact Real.sqrt_sq (norm_nonneg _)
          rw [hev_sqrt] at hsqrt
          refine hsqrt.congr_deriv ?_
          norm_num; field_simp [hΓt_pos.ne']
        have hΓt_lt : ‖Γ t‖ < 1 := mem_ball_zero_iff.mp (hΓ_ball t ht_icc)
        have h1_at := (hM₁_deriv ‖Γ t‖ ⟨norm_nonneg _, hΓt_lt⟩).comp t hnorm_at
        have hF₂_at : HasDerivAt (fun s : ℝ ↦ F₂ (Γ s))
            (deriv F₂ (Γ t) * (G w / deriv G (Γ t))) t :=
          ((hF₂_diff.differentiableAt (isOpen_ball.mem_nhds (hΓ_ball t ht_icc))).hasDerivAt).comp
            t (hΓ_deriv t ht)
        have hprod_at : HasDerivAt (fun s : ℝ ↦ u₀ * F₂ (Γ s))
            ((‖G w‖ : ℂ) * p (Γ t)) t := by
          refine (hF₂_at.const_mul u₀).congr_deriv ?_
          have h1 : u₀ * (deriv F₂ (Γ t) * (G w / deriv G (Γ t))) =
              (u₀ * G w) * (deriv F₂ (Γ t) / deriv G (Γ t)) := by ring
          rw [h1, hu₀_mul]
        have hre_at : HasDerivAt (fun s : ℝ ↦ (u₀ * F₂ (Γ s)).re)
            (‖G w‖ * (p (Γ t)).re) t := by
          refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hprod_at).congr_deriv ?_
          simp
        exact h1_at.sub hre_at
      have hφ_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, deriv φ t ≤ 0 := by
        intro t ht
        have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
        have hΓt_ball := hΓ_ball t ht_icc
        have hΓt_lt : ‖Γ t‖ < 1 := mem_ball_zero_iff.mp hΓt_ball
        have hΓt_pos : 0 < ‖Γ t‖ := norm_pos_iff.mpr (hΓ_ne t ⟨ht.1, ht.2.le⟩)
        have h1m_pos : 0 < 1 - ‖Γ t‖ := sub_pos.mpr hΓt_lt
        have h1p_pos : 0 < 1 + ‖Γ t‖ := by linarith [norm_nonneg (Γ t)]
        have hG'_pos : 0 < ‖deriv G (Γ t)‖ := norm_pos_iff.mpr (hG'_ne (Γ t) hΓt_ball)
        rw [(hφ_hasDeriv t ht).deriv, sub_nonpos]
        have hre_le : (starRingEnd ℂ (Γ t) * (G w / deriv G (Γ t))).re / ‖Γ t‖ ≤
            ‖G w‖ / ‖deriv G (Γ t)‖ := by
          have h1 := Complex.re_le_norm (starRingEnd ℂ (Γ t) * (G w / deriv G (Γ t)))
          rw [norm_mul, Complex.norm_conj, norm_div] at h1
          have h2 := mul_le_mul_of_nonneg_right h1 hG'_pos.le
          rw [mul_assoc, div_mul_cancel₀ _ hG'_pos.ne'] at h2
          rw [div_le_div_iff₀ hΓt_pos hG'_pos]
          linarith
        have hstep1 : ((1 - ‖Γ t‖) ^ 2 / (1 + ‖Γ t‖) ^ 4) *
            ((starRingEnd ℂ (Γ t) * (G w / deriv G (Γ t))).re / ‖Γ t‖) ≤
            ‖G w‖ * ((1 - ‖Γ t‖) / (1 + ‖Γ t‖)) := by
          calc ((1 - ‖Γ t‖) ^ 2 / (1 + ‖Γ t‖) ^ 4) *
                ((starRingEnd ℂ (Γ t) * (G w / deriv G (Γ t))).re / ‖Γ t‖)
              ≤ ((1 - ‖Γ t‖) ^ 2 / (1 + ‖Γ t‖) ^ 4) * (‖G w‖ / ‖deriv G (Γ t)‖) :=
                  mul_le_mul_of_nonneg_left hre_le (by positivity)
            _ ≤ ((1 - ‖Γ t‖) ^ 2 / (1 + ‖Γ t‖) ^ 4) *
                  (‖G w‖ / ((1 - ‖Γ t‖) / (1 + ‖Γ t‖) ^ 3)) :=
                  mul_le_mul_of_nonneg_left
                    (div_le_div_of_nonneg_left hGw_pos.le (by positivity)
                      (hdG_lower (Γ t) hΓt_ball)) (by positivity)
            _ = ‖G w‖ * ((1 - ‖Γ t‖) / (1 + ‖Γ t‖)) := by
                  field_simp [h1m_pos.ne', h1p_pos.ne']
        exact hstep1.trans
          (mul_le_mul_of_nonneg_left (hp_re_lower (Γ t) hΓt_ball) hGw_pos.le)
      have hanti := antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hφ_cont
        (fun t ht ↦ by
          rw [interior_Icc] at ht
          exact (hφ_hasDeriv t ht).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ by rw [interior_Icc] at ht; exact hφ_deriv t ht)
      have hle01 := hanti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
      have hφ0 : φ 0 = 0 := by simp [φ, hΓ0, M₁, hF₂0]
      have hφ1 : φ 1 = M₁ ‖w‖ - (u₀ * F₂ w).re := by simp [φ, hΓ1]
      rw [hφ0, hφ1] at hle01
      have hre_bound : (u₀ * F₂ w).re ≤ ‖F₂ w‖ := by
        calc (u₀ * F₂ w).re ≤ ‖u₀ * F₂ w‖ := Complex.re_le_norm _
          _ = ‖F₂ w‖ := by rw [norm_mul, hu₀_norm, one_mul]
      have hM₁_le : M₁ ‖w‖ ≤ ‖F₂ w‖ := (sub_nonpos.mp hle01).trans hre_bound
      have hF₂w : ‖F₂ w‖ = ‖w‖ * ‖deriv F₁ w‖ := norm_mul w (deriv F₁ w)
      have heq : M₁ ‖w‖ = ‖w‖ * ((3 + ‖w‖ ^ 2) / (3 * (1 + ‖w‖) ^ 3)) := by
        dsimp [M₁]; ring
      rw [hF₂w, heq] at hM₁_le
      exact le_of_mul_le_mul_left hM₁_le hw_pos
  -- Integration 2: `2 / (3 * (1 + ‖w‖)^2) + logOneAddDivKernel ‖w‖ / 3 ≤ ‖deriv f w‖`
  let m₂ : ℝ → ℝ := fun t ↦ 2 / (3 * (1 + t) ^ 2) + logOneAddDivKernel t / 3
  have hm₂_pos : ∀ t ∈ Set.Ico (0 : ℝ) 1, 0 < m₂ t := by
    intro t ht
    by_cases ht0 : t = 0
    · subst ht0; dsimp [m₂]; simp; norm_num
    · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      have h1 : 0 < 2 / (3 * (1 + t) ^ 2) := by positivity
      have h2 : 0 < logOneAddDivKernel t / 3 := by
        rw [logOneAddDivKernel_of_ne_zero ht0]
        exact div_pos (div_pos (Real.log_pos (by linarith)) ht_pos) (by norm_num)
      dsimp [m₂]; linarith
  have hd_f_lower : ∀ w ∈ Metric.ball (0 : ℂ) 1, m₂ ‖w‖ ≤ ‖deriv f w‖ := by
    intro w hw
    by_cases hw0 : w = 0
    · subst hw0; dsimp [m₂]; simp [hfA.deriv_zero]; norm_num
    · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      have hM2_deriv : ∀ t ∈ Set.Ico (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ ↦ s * m₂ s) ((3 + t ^ 2) / (3 * (1 + t) ^ 3)) t := by
        intro t ht
        have h1t : 1 + t ≠ 0 := by linarith [ht.1]
        by_cases ht0 : t = 0
        · subst ht0
          have hm₂_cont : ContinuousAt m₂ 0 :=
            ((continuousAt_const.div ((continuous_const.mul
              ((continuous_const.add continuous_id).pow 2)).continuousAt)
              (by norm_num)).add ((continuousOn_logOneAddDivKernel.continuousAt
                (isOpen_Ioi.mem_nhds (by norm_num : (-1 : ℝ) < 0))).div_const 3))
          have hslope : HasDerivAt (fun s : ℝ ↦ s * m₂ s) (m₂ 0) 0 := by
            rw [hasDerivAt_iff_tendsto_slope]
            have hev : slope (fun s : ℝ ↦ s * m₂ s) 0 =ᶠ[𝓝[≠] (0 : ℝ)] m₂ := by
              filter_upwards [self_mem_nhdsWithin] with s hs
              have hs0 : s ≠ 0 := Set.mem_compl_singleton_iff.mp hs
              rw [slope_def_field]; simp [hs0]
            exact (hm₂_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm
          refine hslope.congr_deriv ?_
          dsimp [m₂]; simp; norm_num
        · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
          have hev : (fun s : ℝ ↦ s * m₂ s) =ᶠ[𝓝 t]
              fun s : ℝ ↦ 2 * s / (3 * (1 + s) ^ 2) + Real.log (1 + s) / 3 := by
            filter_upwards [isOpen_Ioi.mem_nhds ht_pos] with s hs
            have hs0 : s ≠ 0 := (Set.mem_Ioi.mp hs).ne'
            dsimp [m₂]; rw [logOneAddDivKernel_of_ne_zero hs0]
            field_simp [hs0]
          have hd_rat : HasDerivAt (fun s : ℝ ↦ 2 * s / (3 * (1 + s) ^ 2))
              (2 * (1 - t) / (3 * (1 + t) ^ 3)) t := by
            have hnum : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
              simpa using (hasDerivAt_id' t).const_mul (2 : ℝ)
            have hden : HasDerivAt (fun s : ℝ ↦ 3 * (1 + s) ^ 2) (6 * (1 + t)) t := by
              have h := (((hasDerivAt_id' t).const_add 1).pow 2).const_mul (3 : ℝ)
              refine h.congr_deriv ?_; simp; ring
            have hd := hnum.div hden (mul_ne_zero three_ne_zero (pow_ne_zero 2 h1t))
            refine hd.congr_deriv ?_
            field_simp [h1t]; ring
          have hd_lg : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s) / 3) (1 / (3 * (1 + t))) t := by
            have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := by
              simpa using (hasDerivAt_id' t).const_add (1 : ℝ)
            have h2 := ((Real.hasDerivAt_log h1t).comp t h1).div_const (3 : ℝ)
            refine h2.congr_deriv ?_
            field_simp [h1t]
          have hsum := (hd_rat.add hd_lg).congr_of_eventuallyEq hev
          refine hsum.congr_deriv ?_
          field_simp [h1t]; ring
      have hlow := lower_growth_of_deriv_lower_bound
        (m := fun t ↦ (3 + t ^ 2) / (3 * (1 + t) ^ 3))
        (M := fun t ↦ t * m₂ t)
        hF₁_diff hF₁0 hF₁_inj
        (fun t (ht : t ∈ Set.Ico 0 1) ↦
          div_pos (by linarith [sq_nonneg t])
            (mul_pos three_pos (pow_pos (by have ht0 : 0 ≤ t := ht.1; linarith) 3)))
        (by simp) hM2_deriv hdF₁_lower hw
      have hF₁w : ‖F₁ w‖ = ‖w‖ * ‖deriv f w‖ := norm_mul w (deriv f w)
      rw [hF₁w] at hlow
      exact le_of_mul_le_mul_left hlow hw_pos
  -- Integration 3: `2 * ‖z‖ / (3 * (1 + ‖z‖)) + posDilogReal ‖z‖ / 3 ≤ ‖f z‖`
  have hM3_deriv : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ 2 * s / (3 * (1 + s)) + posDilogReal s / 3) (m₂ t) t := by
    intro t ht
    have h1t : 1 + t ≠ 0 := by linarith [ht.1]
    have hd_rat : HasDerivAt (fun s : ℝ ↦ 2 * s / (3 * (1 + s))) (2 / (3 * (1 + t) ^ 2)) t := by
      have hnum : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
        simpa using (hasDerivAt_id' t).const_mul (2 : ℝ)
      have hden : HasDerivAt (fun s : ℝ ↦ 3 * (1 + s)) 3 t := by
        have h := ((hasDerivAt_id' t).const_add 1).const_mul (3 : ℝ)
        refine h.congr_deriv ?_; simp
      have hd := hnum.div hden (mul_ne_zero three_ne_zero h1t)
      refine hd.congr_deriv ?_
      field_simp [h1t]; ring
    have hd_dilog : HasDerivAt (fun s : ℝ ↦ posDilogReal s / 3) (logOneAddDivKernel t / 3) t :=
      (hasDerivAt_posDilogReal_kernel (by linarith [ht.1])).div_const (3 : ℝ)
    exact hd_rat.add hd_dilog
  have hgrowth_lb := lower_growth_of_deriv_lower_bound
    (m := m₂)
    (M := fun s : ℝ ↦ 2 * s / (3 * (1 + s)) + posDilogReal s / 3)
    hfA.differentiableOn hfA.map_zero hf_schlicht.injOn hm₂_pos
    (by simp [posDilogReal_zero]) hM3_deriv hd_f_lower hz
  exact ⟨hgrowth_lb, hd_f_lower z hz⟩

end ClassC3LowerBounds

/-! ### Sharpness of Lemma 4.2 and $\mathcal{C}_3$ boundary distance -/

section ClassC3BoundaryDistance

/-- Exact evaluation of `extremalC3` and `deriv extremalC3` at positive real `r ∈ [0, 1)`,
establishing equality in the upper growth and distortion bounds of Lemma 4.2. -/
lemma extremalC3_pos_eval {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    extremalC3 (r : ℂ) = (((2 * r / (3 * (1 - r)) + negDilogReal r / 3 : ℝ)) : ℂ) ∧
      deriv extremalC3 (r : ℂ) =
        (((2 / (3 * (1 - r) ^ 2) + negLogOneSubDivKernel r / 3 : ℝ)) : ℂ) ∧
      ‖extremalC3 (r : ℂ)‖ = 2 * r / (3 * (1 - r)) + negDilogReal r / 3 ∧
      ‖deriv extremalC3 (r : ℂ)‖ = 2 / (3 * (1 - r) ^ 2) + negLogOneSubDivKernel r / 3 := by
  have h1r : 1 - r ≠ 0 := sub_ne_zero.mpr hr1.ne'
  have hsum1 : HasSum (fun n : ℕ ↦ (2 / 3 : ℝ) * r ^ (n + 1)) (2 * r / (3 * (1 - r))) := by
    have h := (hasSum_pow_add_of_lt_one hr0 hr1 1).mul_left (2 / 3 : ℝ)
    have heq : (2 / 3 : ℝ) * (r ^ 1 / (1 - r)) = 2 * r / (3 * (1 - r)) := by field_simp [h1r]
    rwa [heq] at h
  have hsum2 : HasSum (fun n : ℕ ↦ r ^ (n + 1) / (3 * ((n + 1 : ℕ) : ℝ) ^ 2))
      (negDilogReal r / 3) := by
    refine ((hasSum_negDilogReal hr0 hr1).div_const (3 : ℝ)).congr_fun fun n ↦ by ring
  have hval_real : HasSum
      (fun n : ℕ ↦ (2 / 3 + 1 / (3 * ((n + 1 : ℕ) : ℝ) ^ 2)) * r ^ (n + 1))
      (2 * r / (3 * (1 - r)) + negDilogReal r / 3) := by
    refine (hsum1.add hsum2).congr_fun fun n ↦ by ring
  have hval_c : extremalC3 (r : ℂ) = (((2 * r / (3 * (1 - r)) + negDilogReal r / 3 : ℝ)) : ℂ) := by
    have hc := Complex.hasSum_ofReal.mpr hval_real
    have hfun : (fun n : ℕ ↦
        ((((2 / 3 + 1 / (3 * ((n + 1 : ℕ) : ℝ) ^ 2)) * r ^ (n + 1) : ℝ)) : ℂ)) =
        fun n : ℕ ↦
          (((2 / 3 + 1 / (3 * ((n + 1 : ℕ) : ℝ) ^ 2) : ℝ)) : ℂ) * (r : ℂ) ^ (n + 1) := by
      ext n; push_cast; ring
    rw [hfun] at hc
    exact hc.tsum_eq
  let c₃ : ℕ → ℂ := fun n ↦ (((2 / 3 + 1 / (3 * ((n + 1 : ℕ) : ℝ) ^ 2) : ℝ)) : ℂ)
  have hc₃_bound : ∀ n : ℕ, ‖c₃ n‖ ≤ 1 * ((n + 1 : ℕ) : ℝ) ^ 2 := fun n ↦ by
    dsimp [c₃]; rw [Complex.norm_real]
    have hc0 : 0 ≤ 2 / 3 + 1 / (3 * ((n + 1 : ℕ) : ℝ) ^ 2) := by positivity
    have hsq : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      nlinarith
    have hc1 : 2 / 3 + 1 / (3 * ((n + 1 : ℕ) : ℝ) ^ 2) ≤ 1 := by
      have hdiv : 1 / (3 * ((n + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / 3 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    rw [Real.norm_of_nonneg hc0]; linarith
  have hr_ball : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr0]; exact hr1
  have hd_eq : deriv extremalC3 (r : ℂ) =
      ∑' n : ℕ, c₃ n * ((n + 1 : ℕ) : ℂ) * (r : ℂ) ^ n :=
    (hasDerivAt_complex_powerSeries zero_le_one hc₃_bound hr_ball).deriv
  have hdsum1 : HasSum (fun n : ℕ ↦ (2 / 3 : ℝ) * (((n + 1 : ℕ) : ℝ) * r ^ n))
      (2 / (3 * (1 - r) ^ 2)) := by
    have hgeom : HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * r ^ n) (1 / (1 - r) ^ 2) := by
      have h1 : HasSum (fun n : ℕ ↦ ((n : ℕ) : ℝ) * r ^ n) (r / (1 - r) ^ 2) :=
        hasSum_coe_mul_geometric_of_norm_lt_one (by rw [Real.norm_of_nonneg hr0]; exact hr1)
      by_cases hr_zero : r = 0
      · subst hr_zero
        simpa using (hasSum_single (0 : ℕ)
          (f := fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * (0 : ℝ) ^ n) fun n hn ↦ by simp [hn])
      · have h1' := (hasSum_nat_add_iff' 1).mpr h1
        simp only [Finset.sum_range_one, CharP.cast_eq_zero, zero_mul, sub_zero] at h1'
        have hdiv := h1'.div_const r
        rw [div_div, mul_comm ((1 - r) ^ 2), ← div_div, div_self hr_zero] at hdiv
        refine hdiv.congr_fun fun n ↦ ?_
        rw [pow_succ, ← mul_assoc, mul_div_cancel_right₀ _ hr_zero]
    have h := hgeom.mul_left (2 / 3 : ℝ)
    have heq : (2 / 3 : ℝ) * (1 / (1 - r) ^ 2) = 2 / (3 * (1 - r) ^ 2) := by field_simp [h1r]
    rwa [heq] at h
  have hdsum2 : HasSum (fun n : ℕ ↦ r ^ n / (3 * ((n + 1 : ℕ) : ℝ)))
      (negLogOneSubDivKernel r / 3) := by
    by_cases hr_zero : r = 0
    · subst hr_zero
      rw [negLogOneSubDivKernel_zero]
      simpa using (hasSum_single (0 : ℕ)
        (f := fun n : ℕ ↦ (0 : ℝ) ^ n / (3 * ((n + 1 : ℕ) : ℝ))) fun n hn ↦ by simp [hn])
    · have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr_zero)
      have h1 := (hasSum_pow_succ_div_log (r := r) (by rwa [abs_of_nonneg hr0])).div_const (3 * r)
      have heq : -Real.log (1 - r) / (3 * r) = negLogOneSubDivKernel r / 3 := by
        rw [negLogOneSubDivKernel_of_ne_zero hr_zero]; ring
      rw [heq] at h1
      refine h1.congr_fun fun n ↦ ?_
      have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hr_zero, hn]; ring
  have hd_real : HasSum
      (fun n : ℕ ↦ (2 / 3 + 1 / (3 * ((n + 1 : ℕ) : ℝ) ^ 2)) * ((n + 1 : ℕ) : ℝ) * r ^ n)
      (2 / (3 * (1 - r) ^ 2) + negLogOneSubDivKernel r / 3) := by
    refine (hdsum1.add hdsum2).congr_fun fun n ↦ ?_
    have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hn]
  have hd_c : deriv extremalC3 (r : ℂ) =
      (((2 / (3 * (1 - r) ^ 2) + negLogOneSubDivKernel r / 3 : ℝ)) : ℂ) := by
    rw [hd_eq]
    have hc := Complex.hasSum_ofReal.mpr hd_real
    have hfun : (fun n : ℕ ↦
        ((((2 / 3 + 1 / (3 * ((n + 1 : ℕ) : ℝ) ^ 2)) * ((n + 1 : ℕ) : ℝ) * r ^ n : ℝ)) : ℂ)) =
        fun n : ℕ ↦ c₃ n * ((n + 1 : ℕ) : ℂ) * (r : ℂ) ^ n := by
      ext n; dsimp [c₃]; push_cast; ring
    rw [hfun] at hc
    exact hc.tsum_eq
  refine ⟨hval_c, hd_c, ?_, ?_⟩
  · rw [hval_c, Complex.norm_real, Real.norm_of_nonneg (hval_real.nonneg fun _ ↦ by positivity)]
  · rw [hd_c, Complex.norm_real, Real.norm_of_nonneg (hd_real.nonneg fun _ ↦ by positivity)]

/-- Exact evaluation of `extremalC3` and `deriv extremalC3` at negative real `-r` for
`r ∈ [0, 1)`, establishing equality in the lower growth and distortion bounds of Lemma 4.2. -/
lemma extremalC3_neg_eval {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    extremalC3 (-((r : ℝ) : ℂ)) =
        (((-(2 * r / (3 * (1 + r)) + posDilogReal r / 3) : ℝ)) : ℂ) ∧
      deriv extremalC3 (-((r : ℝ) : ℂ)) =
        (((2 / (3 * (1 + r) ^ 2) + logOneAddDivKernel r / 3 : ℝ)) : ℂ) ∧
      ‖extremalC3 (-((r : ℝ) : ℂ))‖ = 2 * r / (3 * (1 + r)) + posDilogReal r / 3 ∧
      ‖deriv extremalC3 (-((r : ℝ) : ℂ))‖ = 2 / (3 * (1 + r) ^ 2) + logOneAddDivKernel r / 3 := by
  have h1r : 1 + r ≠ 0 := by linarith
  have hnr_abs : |-r| < 1 := by rw [abs_neg, abs_of_nonneg hr0]; exact hr1
  have hsum1 : HasSum (fun n : ℕ ↦ (2 / 3 : ℝ) * (-r) ^ (n + 1)) (-(2 * r / (3 * (1 + r)))) := by
    have h := (hasSum_geometric_of_abs_lt_one hnr_abs).mul_left ((2 / 3 : ℝ) * (-r))
    have hfn : (fun n : ℕ ↦ (2 / 3 : ℝ) * (-r) * (-r) ^ n) =
        fun n : ℕ ↦ (2 / 3 : ℝ) * (-r) ^ (n + 1) := by
      ext n; rw [pow_succ']; ring
    rw [hfn] at h
    have heq : (2 / 3 : ℝ) * (-r) * (1 - -r)⁻¹ = -(2 * r / (3 * (1 + r))) := by
      have : 1 - -r = 1 + r := by ring
      rw [this]; field_simp [h1r]
    rwa [heq] at h
  have hsum2 : HasSum (fun n : ℕ ↦ (-r) ^ (n + 1) / (3 * ((n + 1 : ℕ) : ℝ) ^ 2))
      (-(posDilogReal r / 3)) := by
    refine (((hasSum_posDilogReal hr0 hr1.le).div_const (3 : ℝ)).neg).congr_fun fun n ↦ ?_
    rw [neg_pow, pow_succ]; ring
  have hval_real : HasSum
      (fun n : ℕ ↦ (2 / 3 + 1 / (3 * ((n + 1 : ℕ) : ℝ) ^ 2)) * (-r) ^ (n + 1))
      (-(2 * r / (3 * (1 + r)) + posDilogReal r / 3)) := by
    convert (hsum1.add hsum2).congr_fun fun n ↦ ?_ using 1
    · ring
    · ring
  have hval_c : extremalC3 (-((r : ℝ) : ℂ)) =
      (((-(2 * r / (3 * (1 + r)) + posDilogReal r / 3) : ℝ)) : ℂ) := by
    have hc := Complex.hasSum_ofReal.mpr hval_real
    have hfun : (fun n : ℕ ↦
        ((((2 / 3 + 1 / (3 * ((n + 1 : ℕ) : ℝ) ^ 2)) * (-r) ^ (n + 1) : ℝ)) : ℂ)) =
        fun n : ℕ ↦
          (((2 / 3 + 1 / (3 * ((n + 1 : ℕ) : ℝ) ^ 2) : ℝ)) : ℂ) * (-((r : ℝ) : ℂ)) ^ (n + 1) := by
      ext n; push_cast; ring
    rw [hfun] at hc
    exact hc.tsum_eq
  let c₃ : ℕ → ℂ := fun n ↦ (((2 / 3 + 1 / (3 * ((n + 1 : ℕ) : ℝ) ^ 2) : ℝ)) : ℂ)
  have hc₃_bound : ∀ n : ℕ, ‖c₃ n‖ ≤ 1 * ((n + 1 : ℕ) : ℝ) ^ 2 := fun n ↦ by
    dsimp [c₃]; rw [Complex.norm_real]
    have hc0 : 0 ≤ 2 / 3 + 1 / (3 * ((n + 1 : ℕ) : ℝ) ^ 2) := by positivity
    have hsq : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      nlinarith
    have hc1 : 2 / 3 + 1 / (3 * ((n + 1 : ℕ) : ℝ) ^ 2) ≤ 1 := by
      have hdiv : 1 / (3 * ((n + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / 3 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    rw [Real.norm_of_nonneg hc0]; linarith
  have hnr_ball : (-((r : ℝ) : ℂ)) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_neg, Complex.norm_real, Real.norm_of_nonneg hr0]; exact hr1
  have hd_eq : deriv extremalC3 (-((r : ℝ) : ℂ)) =
      ∑' n : ℕ, c₃ n * ((n + 1 : ℕ) : ℂ) * (-((r : ℝ) : ℂ)) ^ n :=
    (hasDerivAt_complex_powerSeries zero_le_one hc₃_bound hnr_ball).deriv
  have hdsum1 : HasSum (fun n : ℕ ↦ (2 / 3 : ℝ) * (((n + 1 : ℕ) : ℝ) * (-r) ^ n))
      (2 / (3 * (1 + r) ^ 2)) := by
    have hgeom : HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * (-r) ^ n) (1 / (1 + r) ^ 2) := by
      have h1 : HasSum (fun n : ℕ ↦ ((n : ℕ) : ℝ) * (-r) ^ n) ((-r) / (1 - -r) ^ 2) :=
        hasSum_coe_mul_geometric_of_norm_lt_one (by rw [Real.norm_eq_abs]; exact hnr_abs)
      by_cases hr_zero : r = 0
      · subst hr_zero
        simpa using (hasSum_single (0 : ℕ)
          (f := fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * (-0 : ℝ) ^ n) fun n hn ↦ by simp [hn])
      · have hnr_ne : -r ≠ 0 := neg_ne_zero.mpr hr_zero
        have h1' := (hasSum_nat_add_iff' 1).mpr h1
        simp only [Finset.sum_range_one, CharP.cast_eq_zero, zero_mul, sub_zero] at h1'
        have hdiv := h1'.div_const (-r)
        rw [div_div, mul_comm ((1 - -r) ^ 2), ← div_div, div_self hnr_ne] at hdiv
        have heq : 1 / (1 - -r) ^ 2 = 1 / (1 + r) ^ 2 := by ring
        rw [heq] at hdiv
        refine hdiv.congr_fun fun n ↦ ?_
        rw [pow_succ, ← mul_assoc, mul_div_cancel_right₀ _ hnr_ne]
    have h := hgeom.mul_left (2 / 3 : ℝ)
    have heq : (2 / 3 : ℝ) * (1 / (1 + r) ^ 2) = 2 / (3 * (1 + r) ^ 2) := by field_simp [h1r]
    rwa [heq] at h
  have hdsum2 : HasSum (fun n : ℕ ↦ (-r) ^ n / (3 * ((n + 1 : ℕ) : ℝ)))
      (logOneAddDivKernel r / 3) := by
    by_cases hr_zero : r = 0
    · subst hr_zero
      rw [logOneAddDivKernel_zero]
      simpa using (hasSum_single (0 : ℕ)
        (f := fun n : ℕ ↦ (-0 : ℝ) ^ n / (3 * ((n + 1 : ℕ) : ℝ))) fun n hn ↦ by simp [hn])
    · have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr_zero)
      have h1 := (hasSum_alt_pow_succ_div_log (r := r) (by rwa [abs_of_nonneg hr0])).div_const
        (3 * r)
      have heq : Real.log (1 + r) / (3 * r) = logOneAddDivKernel r / 3 := by
        rw [logOneAddDivKernel_of_ne_zero hr_zero]; ring
      rw [heq] at h1
      refine h1.congr_fun fun n ↦ ?_
      have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [neg_pow]
      field_simp [hr_zero, hn]; ring
  have hd_real : HasSum
      (fun n : ℕ ↦ (2 / 3 + 1 / (3 * ((n + 1 : ℕ) : ℝ) ^ 2)) * ((n + 1 : ℕ) : ℝ) * (-r) ^ n)
      (2 / (3 * (1 + r) ^ 2) + logOneAddDivKernel r / 3) := by
    refine (hdsum1.add hdsum2).congr_fun fun n ↦ ?_
    have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hn]
  have hd_c : deriv extremalC3 (-((r : ℝ) : ℂ)) =
      (((2 / (3 * (1 + r) ^ 2) + logOneAddDivKernel r / 3 : ℝ)) : ℂ) := by
    rw [hd_eq]
    have hc := Complex.hasSum_ofReal.mpr hd_real
    have hfun : (fun n : ℕ ↦
        ((((2 / 3 + 1 / (3 * ((n + 1 : ℕ) : ℝ) ^ 2)) * ((n + 1 : ℕ) : ℝ) * (-r) ^ n : ℝ)) : ℂ)) =
        fun n : ℕ ↦ c₃ n * ((n + 1 : ℕ) : ℂ) * (-((r : ℝ) : ℂ)) ^ n := by
      ext n; dsimp [c₃]; push_cast; ring
    rw [hfun] at hc
    exact hc.tsum_eq
  have hd_nn : 0 ≤ 2 / (3 * (1 + r) ^ 2) + logOneAddDivKernel r / 3 := by
    by_cases hr_zero : r = 0
    · subst hr_zero; simp; norm_num
    · have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr_zero)
      have h1 : 0 < 2 / (3 * (1 + r) ^ 2) := by positivity
      have h2 : 0 < logOneAddDivKernel r / 3 := by
        rw [logOneAddDivKernel_of_ne_zero hr_zero]
        exact div_pos (div_pos (Real.log_pos (by linarith)) hr_pos) (by norm_num)
      linarith
  have hval_nn : 0 ≤ 2 * r / (3 * (1 + r)) + posDilogReal r / 3 := by
    have hpos_int : 0 ≤ posDilogReal r := by
      rw [posDilogReal_eq_integral_kernel]
      refine intervalIntegral.integral_nonneg hr0 fun t ht ↦ ?_
      by_cases ht0 : t = 0
      · subst ht0; simp
      · rw [logOneAddDivKernel_of_ne_zero ht0]
        exact div_nonneg (Real.log_nonneg (by linarith [ht.1])) ht.1
    positivity
  refine ⟨hval_c, hd_c, ?_, ?_⟩
  · rw [hval_c, Complex.norm_real, Real.norm_of_nonpos (neg_nonpos.mpr hval_nn), neg_neg]
  · rw [hd_c, Complex.norm_real, Real.norm_of_nonneg hd_nn]

private lemma tendsto_classC3_lower_growth_at_one :
    Tendsto (fun t : ℝ ↦ 2 * t / (3 * (1 + t)) + posDilogReal t / 3)
      (𝓝[<] (1 : ℝ)) (𝓝 (1 / 3 + Real.pi ^ 2 / 36)) := by
  have h1 : Tendsto (fun t : ℝ ↦ 2 * t / (3 * (1 + t))) (𝓝[<] (1 : ℝ)) (𝓝 (1 / 3)) := by
    have hc : ContinuousAt (fun t : ℝ ↦ 2 * t / (3 * (1 + t))) 1 :=
      (continuous_const.mul continuous_id).continuousAt.div
        ((continuous_const.mul (continuous_const.add continuous_id)).continuousAt) (by norm_num)
    have hval : 2 * (1 : ℝ) / (3 * (1 + 1)) = 1 / 3 := by norm_num
    rw [← hval]
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun t : ℝ ↦ posDilogReal t / 3) (𝓝[<] (1 : ℝ)) (𝓝 (Real.pi ^ 2 / 36)) := by
    have hc : Tendsto (fun t : ℝ ↦ posDilogReal t / 3)
        (𝓝[Set.Icc (1 / 2 : ℝ) 1] 1) (𝓝 (posDilogReal 1 / 3)) :=
      ((continuousOn_posDilogReal.mono
        (Set.Icc_subset_Icc_left (by norm_num : (0 : ℝ) ≤ 1 / 2))).continuousWithinAt
        (⟨by norm_num, le_rfl⟩ : (1 : ℝ) ∈ Set.Icc (1 / 2) 1)).div_const (3 : ℝ)
    rw [posDilogReal_one_eq_pi_sq_div_twelve] at hc
    have hval : (Real.pi ^ 2 / 12) / 3 = Real.pi ^ 2 / 36 := by ring
    rw [hval] at hc
    exact hc.mono_left (nhdsWithin_le_of_mem
      (Filter.mem_of_superset (Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1))
        fun _ hx ↦ ⟨hx.1.le, hx.2.le⟩))
  exact h1.add h2

/-- Uniform boundary distance lower bound `1 / 3 + Real.pi ^ 2 / 36 ≤ boundaryDistAtZero f`
(`\eqref{eq16}` / `\eqref{eq18}`) for every `f ∈ IsClassC3`. -/
theorem one_third_add_pi_sq_div_36_le_boundaryDistAtZero_of_isClassC3
    {f : ℂ → ℂ} (hf : IsClassC3 f) :
    1 / 3 + Real.pi ^ 2 / 36 ≤ boundaryDistAtZero f :=
  le_boundaryDistAtZero_of_radial_lower_bound hf.isSchlicht
    (m := fun t : ℝ ↦ 2 * t / (3 * (1 + t)) + posDilogReal t / 3)
    (fun _ hz ↦ (classC3_lower_growth_and_distortion hf hz).1)
    tendsto_classC3_lower_growth_at_one

/-- Exact Euclidean boundary distance `boundaryDistAtZero extremalC3 = 1 / 3 + Real.pi ^ 2 / 36`
for the extremal function `extremalC3`. -/
theorem boundaryDistAtZero_extremalC3 :
    boundaryDistAtZero extremalC3 = 1 / 3 + Real.pi ^ 2 / 36 := by
  let L : ℝ := 1 / 3 + Real.pi ^ 2 / 36
  have hL_nn : 0 ≤ L := by dsimp [L]; positivity
  refine boundaryDistAtZero_eq_of_radial_tendsto isClassC3_extremalC3.isSchlicht
    (one_third_add_pi_sq_div_36_le_boundaryDistAtZero_of_isClassC3 isClassC3_extremalC3)
    (u := -1) (w₀ := (((-L : ℝ)) : ℂ)) (by simp)
    (by rw [Complex.norm_real, Real.norm_of_nonpos (neg_nonpos.mpr hL_nn), neg_neg]) ?_
  have hlim_real : Tendsto (fun t : ℝ ↦ -(2 * t / (3 * (1 + t)) + posDilogReal t / 3))
      (𝓝[<] (1 : ℝ)) (𝓝 (-L)) := tendsto_classC3_lower_growth_at_one.neg
  have hev : (fun t : ℝ ↦ extremalC3 ((t : ℂ) * (-1))) =ᶠ[𝓝[<] (1 : ℝ)]
      fun t : ℝ ↦ (((-(2 * t / (3 * (1 + t)) + posDilogReal t / 3) : ℝ)) : ℂ) := by
    have hpos : ∀ᶠ t : ℝ in 𝓝[<] (1 : ℝ), (0 : ℝ) < t :=
      nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds zero_lt_one)
    filter_upwards [hpos, self_mem_nhdsWithin] with t ht0 ht1
    have heq : (t : ℂ) * (-1) = -((t : ℝ) : ℂ) := by ring
    rw [heq]
    exact (extremalC3_neg_eval ht0.le ht1).1
  exact ((Complex.continuous_ofReal.tendsto (-L)).comp hlim_real).congr' hev.symm

end ClassC3BoundaryDistance

end Papers.arxiv_2605_22930
