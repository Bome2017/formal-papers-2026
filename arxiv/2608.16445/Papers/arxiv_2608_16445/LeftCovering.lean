module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joanna Horbaczewska, Radosław Opoka,
   Łukasz Pawelec, "Dimension of the accumulation set of any hair for the exponential map",
   arXiv:2608.16445, https://arxiv.org/abs/2608.16445. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_16445.LeftExitDistortion

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Left-Half-Plane Pullbacks and Left First-Level Covering (`\mathcal{L}^1`)

This module formalizes the general left-half-plane pullback `leftPullback` and the left
first-level covering $\mathcal{L}_{\mathbf{c}}^1$ (`leftLevelOneCell`) from Subsections 3.3 and
3.4 (`lines 595--607`, `842--870`) of `arXiv:2608.16445`:

* `leftPullback` diameter bound `leftPullback_diam_le` via Koebe distortion and Corollary
  `\label{cor:dist}`.
* General per-strip $(1 + \delta)$-sum bound `tsum_leftPullback_strip_le` for pulling back any
  right-half-plane covering family inside $R_{-k}^p$ along $\exp^{[t_k + 1]}$.
* Definition of $\mathcal{L}_{\mathbf{c}}^1$ (`leftLevelOneCell`) covering
  $\Lambda_{\mathbf{c}} \cap H_{-M}^-$ (`k ≥ ⌊M⌋`), together with `\eqref{eq:estimation_on_L1}`
  (`tsum_leftLevelOneCell_strip_le`) and `\eqref{eq:L<1}` (`tsum_leftLevelOneCell_le`).

## Source correspondence

In `final.tex` (`arXiv:2608.16445`, Subsections 3.3--3.4):

* Lines 603--606: `leftLevelOneCell`,
  `itinerarySet_inter_closedLeftHalfPlane_neg_subset_iUnion_leftLevelOneCell`.
* `\eqref{eq:estimation_on_L1}`--`\eqref{eq:L<1}` (`lines 851--870`): `leftPullback_diam_le`,
  `tsum_leftPullback_strip_le`, `tsum_leftLevelOneCell_strip_le`, `tsum_leftLevelOneCell_le`.
-/

public section

namespace Papers.arxiv_2608_16445

open Complex Metric Set Filter Topology

/-! ### Exponential Lower Bound and Left Pullback Geometry -/

private lemma abs_le_three_mul_abs_sin_half {θ : ℝ} (hθ : |θ| ≤ 105 / 100) :
    |θ| ≤ 3 * |Real.sin (θ / 2)| := by
  have hhalf_le : |θ / 2| ≤ 105 / 200 := by rw [abs_div, Nat.abs_ofNat]; linarith
  have hsin_ge : 2 * |θ / 2| / 3 ≤ |Real.sin (θ / 2)| := by
    rcases le_total 0 (θ / 2) with h0 | h0
    · rw [abs_of_nonneg h0] at hhalf_le ⊢
      rcases eq_or_lt_of_le h0 with hzero | hpos
      · simp [← hzero]
      · have hcube := Real.sin_gt_sub_cube hpos
        have hsq_le : (θ / 2) ^ 2 ≤ 2 := by nlinarith
        have hsub : 2 * (θ / 2) / 3 ≤ θ / 2 - (θ / 2) ^ 3 / 6 := by nlinarith
        exact (hsub.trans hcube.le).trans (le_abs_self _)
    · rw [abs_of_nonpos h0] at hhalf_le ⊢
      rcases eq_or_lt_of_le h0 with hzero | hneg
      · simp [hzero]
      · have hpos : 0 < -(θ / 2) := neg_pos.mpr hneg
        have hcube := Real.sin_gt_sub_cube hpos
        have hsq_le : (-(θ / 2)) ^ 2 ≤ 2 := by nlinarith
        have hsub : 2 * (-(θ / 2)) / 3 ≤ -(θ / 2) - (-(θ / 2)) ^ 3 / 6 := by nlinarith
        have hsin_neg : 2 * (-(θ / 2)) / 3 ≤ -Real.sin (θ / 2) := by
          rw [← Real.sin_neg]; exact hsub.trans hcube.le
        exact hsin_neg.trans (neg_le_abs _)
  rw [abs_div, Nat.abs_ofNat] at hsin_ge
  linarith

private lemma norm_le_three_mul_norm_exp_sub_one {h : ℂ} (hh : ‖h‖ ≤ 105 / 100) :
    ‖h‖ ≤ 3 * ‖Complex.exp h - 1‖ := by
  have hu : |h.re| ≤ 105 / 100 := (Complex.abs_re_le_norm h).trans hh
  have hv : |h.im| ≤ 105 / 100 := (Complex.abs_im_le_norm h).trans hh
  have hexp_105 : Real.exp (105 / 100 : ℝ) ≤ 3 := by
    have hb1 := Real.exp_bound' (x := 1) zero_le_one le_rfl (by norm_num : 0 < 4)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
      Nat.cast_one, one_pow, div_one, zero_add] at hb1; norm_num at hb1
    have hb2 : Real.exp (5 / 100 : ℝ) ≤ 20 / 19 := by
      have h := Real.add_one_le_exp (-(5 / 100 : ℝ)); rw [Real.exp_neg] at h
      have h1 := inv_anti₀ (by norm_num : (0 : ℝ) < 19 / 20)
        (show (19 / 20 : ℝ) ≤ (Real.exp (5 / 100 : ℝ))⁻¹ by linarith)
      rw [inv_inv] at h1; linarith
    have hsplit : Real.exp (105 / 100 : ℝ) = Real.exp 1 * Real.exp (5 / 100 : ℝ) := by
      rw [← Real.exp_add]; congr 1; ring
    have hp2 : 0 ≤ Real.exp (5 / 100 : ℝ) := (Real.exp_pos _).le
    rw [hsplit]; nlinarith
  have hexp_re_lo : (1 / 3 : ℝ) ≤ Real.exp h.re := by
    have h1 : Real.exp (-(105 / 100 : ℝ)) ≤ Real.exp h.re :=
      Real.exp_le_exp.mpr (by linarith [(abs_le.mp hu).1])
    have h2 : (1 / 3 : ℝ) ≤ Real.exp (-(105 / 100 : ℝ)) := by
      rw [Real.exp_neg, one_div]; exact inv_anti₀ (Real.exp_pos _) hexp_105
    exact h2.trans h1
  have hre_sq : h.re ^ 2 ≤ 9 * (Real.exp h.re - 1) ^ 2 := by
    rcases le_total 0 h.re with h0 | h0
    · have h1 := pow_le_pow_left₀ h0
        (by linarith [Real.add_one_le_exp h.re] : h.re ≤ Real.exp h.re - 1) 2
      nlinarith [sq_nonneg (Real.exp h.re - 1)]
    · have h1 : -h.re ≤ Real.exp (-h.re) - 1 := by linarith [Real.add_one_le_exp (-h.re)]
      have h2 : 1 - Real.exp h.re = Real.exp h.re * (Real.exp (-h.re) - 1) := by
        rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have h3 : (1 / 3 : ℝ) * (-h.re) ≤ 1 - Real.exp h.re := by nlinarith [Real.exp_pos h.re]
      have h4 := pow_le_pow_left₀ (by linarith : 0 ≤ -h.re)
        (by linarith : -h.re ≤ 3 * (1 - Real.exp h.re)) 2
      linarith [show (-h.re) ^ 2 = h.re ^ 2 by ring,
        show (3 * (1 - Real.exp h.re)) ^ 2 = 9 * (Real.exp h.re - 1) ^ 2 by ring]
  have him_sq : h.im ^ 2 ≤ 9 * (4 * Real.exp h.re * Real.sin (h.im / 2) ^ 2) := by
    have h1 := pow_le_pow_left₀ (abs_nonneg h.im) (abs_le_three_mul_abs_sin_half hv) 2
    simp only [sq_abs, mul_pow] at h1
    have hsin_nn : 0 ≤ Real.sin (h.im / 2) ^ 2 := sq_nonneg _
    nlinarith
  have hnorm_sq : ‖Complex.exp h - 1‖ ^ 2 =
      (Real.exp h.re - 1) ^ 2 + 4 * Real.exp h.re * Real.sin (h.im / 2) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.exp_re, Complex.exp_im, Complex.one_re,
      Complex.one_im, sub_zero]
    have hcos : Real.cos h.im = 1 - 2 * Real.sin (h.im / 2) ^ 2 := by
      have := Real.cos_two_mul (h.im / 2)
      rw [show 2 * (h.im / 2) = h.im by ring, Real.cos_sq'] at this; linarith
    have hsin : Real.sin h.im = 2 * Real.sin (h.im / 2) * Real.cos (h.im / 2) := by
      have := Real.sin_two_mul (h.im / 2); rwa [show 2 * (h.im / 2) = h.im by ring] at this
    have hsc := Real.sin_sq_add_cos_sq (h.im / 2)
    rw [hcos, hsin]; linear_combination (4 * Real.exp h.re ^ 2 * Real.sin (h.im / 2) ^ 2) * hsc
  have hh_sq : ‖h‖ ^ 2 = h.re ^ 2 + h.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hsq : ‖h‖ ^ 2 ≤ (3 * ‖Complex.exp h - 1‖) ^ 2 := by
    nlinarith [hh_sq, hnorm_sq, hre_sq, him_sq]
  exact (Real.le_sqrt_of_sq_le hsq).trans_eq (Real.sqrt_sq (by positivity))

private lemma real_exp_one_le_twenty_eight_tenths : Real.exp 1 ≤ 28 / 10 := by
  have hb := Complex.exp_bound' (x := (1 : ℂ)) (n := 5) (by norm_num)
  have hexp : Complex.exp (1 : ℂ) = ((Real.exp 1 : ℝ) : ℂ) := by simp
  have hsum : (∑ m ∈ Finset.range 5, (1 : ℂ) ^ m / (m.factorial : ℂ)) = ((65 / 24 : ℝ) : ℂ) := by
    simp [Finset.sum_range_succ]; norm_num
  have h65 : (65 / 24 : ℝ) ≤ Real.exp 1 := by
    have hs := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) zero_le_one 5
    have hsumR : (∑ i ∈ Finset.range 5, (1 : ℝ) ^ i / (Nat.factorial i : ℝ)) = 65 / 24 := by
      simp [Finset.sum_range_succ]; norm_num
    linarith
  rw [hexp, hsum, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_of_nonneg (sub_nonneg.mpr h65)] at hb
  simp only [norm_one, one_pow, one_div] at hb
  norm_num at hb
  linarith

/-- General pullback $R_{-k}^{p, \sigma_0} \cap (\exp^{[t_k + 1]})^{-1}(S)$ inside a left
half-rectangle. -/
noncomputable def leftPullback (p : ℤ) (k : ℕ) (σ₀ : Bool) (S : Set ℂ) : Set ℂ :=
  halfStripRect (-k) p σ₀ ∩ (iterExp (leftExitTime k + 1)) ⁻¹' S

lemma leftPullback_def (p : ℤ) (k : ℕ) (σ₀ : Bool) (S : Set ℂ) :
    leftPullback p k σ₀ S =
      halfStripRect (-k) p σ₀ ∩ (iterExp (leftExitTime k + 1)) ⁻¹' S := by
  unfold leftPullback; rfl

@[simp]
lemma mem_leftPullback_iff (p : ℤ) (k : ℕ) (σ₀ : Bool) (S : Set ℂ) (z : ℂ) :
    z ∈ leftPullback p k σ₀ S ↔
      z ∈ halfStripRect (-k) p σ₀ ∧ iterExp (leftExitTime k + 1) z ∈ S := by
  rw [leftPullback_def]; rfl

lemma leftPullback_subset_halfStripRect (p : ℤ) (k : ℕ) (σ₀ : Bool) (S : Set ℂ) :
    leftPullback p k σ₀ S ⊆ halfStripRect (-k) p σ₀ := fun _ h ↦
  (mem_leftPullback_iff p k σ₀ S _).mp h |>.1

lemma leftPullback_isBounded (p : ℤ) (k : ℕ) (σ₀ : Bool) (S : Set ℂ) :
    Bornology.IsBounded (leftPullback p k σ₀ S) :=
  (halfStripRect_isBounded (-k) p σ₀).subset (leftPullback_subset_halfStripRect p k σ₀ S)

/-- Diameter bound on `leftPullback p k σ₀ S` for any bounded target set `S` via Corollary
`\label{cor:dist}`. -/
theorem leftPullback_diam_le {M : ℝ} {N_M : ℕ} (hN_M : 4 ≤ N_M) (hM : M = iterRealExp N_M 0)
    (p : ℤ) {k : ℕ} (hk : ⌊M⌋ ≤ (k : ℤ)) (σ₀ : Bool) {S : Set ℂ}
    (hS : Bornology.IsBounded S) :
    Metric.diam (leftPullback p k σ₀ S) ≤
      15 * constD * (Metric.diam (stripRect (-k) p) /
        Metric.diam (iterExp (leftExitTime k + 1) '' stripRect (-k) p)) *
        Metric.diam S := by
  have hD_pos := constD_pos
  have hdiam_R_nn : 0 ≤ Metric.diam (stripRect (-k) p) := Metric.diam_nonneg
  have hdiam_FR_nn : 0 ≤ Metric.diam (iterExp (leftExitTime k + 1) '' stripRect (-k) p) :=
    Metric.diam_nonneg
  have hdiam_S_nn : 0 ≤ Metric.diam S := Metric.diam_nonneg
  refine Metric.diam_le_of_forall_dist_le (by positivity) fun z₁ hz₁ z₂ hz₂ ↦ ?_
  rw [mem_leftPullback_iff] at hz₁ hz₂
  rw [Complex.dist_eq]
  let t := leftExitTime k; let R := stripRect (-k) p; let F := iterExp (t + 1)
  have hspec := leftExitTime_spec hN_M hM hk
  have ht1 : 1 ≤ t := hspec.1
  have ht5 : 5 ≤ t := hspec.2.2.2
  have hz₁_R : z₁ ∈ R := hz₁.1.1; have hz₂_R : z₂ ∈ R := hz₂.1.1
  have hstep1 : ‖z₁ - z₂‖ ≤ Real.pi / 2 * Real.exp (k : ℝ) * ‖Complex.exp z₁ - Complex.exp z₂‖ := by
    have h := norm_sub_le_of_mem_halfStripRect hz₁.1 hz₂.1
    have hcast : (-((-k : ℤ) : ℝ)) = (k : ℝ) := by push_cast; ring
    rwa [hcast] at h
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t - 1 ≠ 0)
  have hm_eq : t - 1 = m + 1 := hm
  have hm_add_2 : m + 2 = t := by omega
  let r : ℝ := iterRealExp (m + 1) 0 - iterRealExp m 0
  have hr_ge : (5000 : ℝ) ≤ r := by
    have := iterRealExp_sub_prev_ge (n := m + 1) (by omega); simpa [r] using this
  let r₁ : ℝ := r - Real.pi / 6
  have hr₁_ge : (4999 : ℝ) ≤ r₁ := by dsimp [r₁]; linarith [Real.pi_lt_d2]
  have hr₁_pos : 0 < r₁ := by linarith
  have hw₁_ball : iterExp t z₁ ∈ Metric.ball (iterExp (m + 1) 0) (Real.pi / 6) := by
    have := mapsTo_iterExp_stripRect_left_ball hN_M hM hk p ht1 le_rfl hz₁_R
    rwa [hm_eq] at this
  have hw₂_ball : iterExp t z₂ ∈ Metric.ball (iterExp (m + 1) 0) (Real.pi / 6) := by
    have := mapsTo_iterExp_stripRect_left_ball hN_M hM hk p ht1 le_rfl hz₂_R
    rwa [hm_eq] at this
  have hball_sub : Metric.ball (iterExp t z₁) r₁ ⊆ slitPlaneAt (iterRealExp m 0) := by
    intro w hw
    have hw_m := Metric.mem_ball.mp hw; have hw₁_m := Metric.mem_ball.mp hw₁_ball
    have hw_big : dist w (iterExp (m + 1) 0) < r := by
      have htr := dist_triangle w (iterExp t z₁) (iterExp (m + 1) 0)
      dsimp [r₁] at hw_m; linarith
    rw [dist_eq_norm, norm_sub_rev, ← Complex.ofReal_zero, iterExp_ofReal] at hw_big
    rw [mem_slitPlaneAt_iff]; refine Or.inr ?_
    have h1 : (((iterRealExp (m + 1) 0 : ℝ) : ℂ) - w).re = iterRealExp (m + 1) 0 - w.re := by
      simp only [Complex.sub_re, Complex.ofReal_re]
    have hre_lt : iterRealExp (m + 1) 0 - w.re < r := (h1 ▸ Complex.re_le_norm _).trans_lt hw_big
    dsimp [r] at hre_lt; linarith
  let φ : ℂ → ℂ := iterInvBranch zeroItinerary (m + 1)
  have hφ_diff : DifferentiableOn ℂ φ (Metric.ball (iterExp t z₁) r₁) :=
    (differentiableOn_iterInvBranch zeroItinerary m).mono hball_sub
  have hφ_inj : Set.InjOn φ (Metric.ball (iterExp t z₁) r₁) :=
    (injOn_iterInvBranch zeroItinerary m).mono hball_sub
  have hstrip_exp : ∀ z ∈ R, ∀ j ≤ m, iterExp j (Complex.exp z) ∈ strip (zeroItinerary j) := by
    intro z hz j hj
    have hj_pos : 1 ≤ j + 1 := by omega
    have hj_le : j + 1 ≤ t := by omega
    have hb := mapsTo_iterExp_stripRect_left_ball hN_M hM hk p hj_pos hj_le hz
    rw [iterExp_succ', Nat.add_sub_cancel, Metric.mem_ball, dist_eq_norm,
      ← Complex.ofReal_zero, iterExp_ofReal] at hb
    rw [zeroItinerary_apply, mem_strip_iff]
    have him : |(iterExp j (Complex.exp z)).im| < Real.pi / 6 := by
      simpa using (Complex.abs_im_le_norm (iterExp j (Complex.exp z) -
        ((iterRealExp j 0 : ℝ) : ℂ))).trans_lt hb
    push_cast; rcases abs_lt.mp him with ⟨h1, h2⟩; constructor <;> linarith [Real.pi_pos]
  have hw₂_ball1 : iterExp t z₂ ∈ Metric.ball (iterExp t z₁) (Real.pi / 3) := by
    rw [Metric.mem_ball]
    linarith [Metric.mem_ball.mp hw₁_ball, Metric.mem_ball.mp hw₂_ball,
      dist_triangle_right (iterExp t z₂) (iterExp t z₁) (iterExp (m + 1) 0)]
  have hpi3_lt_r₁ : Real.pi / 3 < r₁ := by linarith [Real.pi_lt_d2]
  have hφ_eq1 : φ (iterExp t z₁) = Complex.exp z₁ := by
    have h1 : iterExp (m + 1) (Complex.exp z₁) = iterExp t z₁ := by
      rw [← iterExp_succ', hm_add_2]
    rw [← h1]
    exact iterInvBranch_iterExp zeroItinerary m (hstrip_exp z₁ hz₁_R)
      (hball_sub (h1 ▸ Metric.mem_ball_self hr₁_pos))
  have hφ_eq2 : φ (iterExp t z₂) = Complex.exp z₂ := by
    have h2 : iterExp (m + 1) (Complex.exp z₂) = iterExp t z₂ := by
      rw [← iterExp_succ', hm_add_2]
    rw [← h2]
    exact iterInvBranch_iterExp zeroItinerary m (hstrip_exp z₂ hz₂_R)
      (hball_sub (h2 ▸ Metric.ball_subset_ball hpi3_lt_r₁.le hw₂_ball1))
  have hdφ_center : ‖deriv φ (iterExp t z₁)‖ = ‖deriv (iterExp (m + 1)) (Complex.exp z₁)‖⁻¹ := by
    have hd := deriv_iterInvBranch_eq zeroItinerary m (hball_sub (Metric.mem_ball_self hr₁_pos))
    change deriv φ (iterExp t z₁) = (deriv (iterExp (m + 1)) (φ (iterExp t z₁)))⁻¹ at hd
    rw [hφ_eq1] at hd; rw [hd, norm_inv]
  have hφ_deriv_le : ∀ u ∈ Metric.ball (iterExp t z₁) (Real.pi / 3),
      ‖deriv φ u‖ ≤ (11 / 10 : ℝ) * ‖deriv (iterExp (m + 1)) (φ (iterExp t z₁))‖⁻¹ := by
    intro u hu
    have hk_u := (koebe_distortion_ball hr₁_pos hφ_diff hφ_inj
      (Metric.ball_subset_ball hpi3_lt_r₁.le hu)).2
    set θu : ℝ := ‖u - iterExp t z₁‖ / r₁
    have hθu_nonneg : 0 ≤ θu := by dsimp [θu]; positivity
    have hθu_le : θu ≤ 1 / 1000 := by
      dsimp [θu]; rw [div_le_div_iff₀ hr₁_pos (by norm_num)]
      have hm_u := Metric.mem_ball.mp hu; rw [dist_eq_norm] at hm_u; linarith [Real.pi_lt_d2]
    have hden_pos : 0 < 1 - θu := by linarith
    have hfrac : (1 + θu) / (1 - θu) ^ 3 ≤ 11 / 10 := by
      calc (1 + θu) / (1 - θu) ^ 3
          ≤ (1 + 1 / 1000) / (1 - 1 / 1000) ^ 3 := by
            rw [div_le_div_iff₀ (pow_pos hden_pos 3) (by positivity)]
            exact mul_le_mul (by linarith) (pow_le_pow_left₀ (by linarith) (by linarith) 3)
              (by positivity) (by linarith)
        _ ≤ 11 / 10 := by norm_num
    rw [hdφ_center, ← hφ_eq1] at hk_u
    exact hk_u.trans (mul_le_mul_of_nonneg_right hfrac
      (inv_nonneg.mpr (norm_nonneg (deriv (iterExp (m + 1)) (φ (iterExp t z₁))))))
  have hstep2 : ‖Complex.exp z₁ - Complex.exp z₂‖ ≤
      (11 / 10 : ℝ) * ‖deriv (iterExp (m + 1)) (Complex.exp z₁)‖⁻¹ *
        ‖iterExp t z₁ - iterExp t z₂‖ := by
    have hm := (convex_ball (iterExp t z₁) (Real.pi / 3)).norm_image_sub_le_of_norm_deriv_le
      (fun u hu ↦ (hφ_diff u (Metric.ball_subset_ball hpi3_lt_r₁.le hu)).differentiableAt
        (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball hpi3_lt_r₁.le hu)))
      hφ_deriv_le hw₂_ball1 (Metric.mem_ball_self (by positivity))
    rwa [hφ_eq1, hφ_eq2] at hm
  have hstep3 : ‖iterExp t z₁ - iterExp t z₂‖ ≤
      3 * Real.exp (-(iterExp t z₁).re) * ‖F z₁ - F z₂‖ := by
    have hnorm_le : ‖iterExp t z₂ - iterExp t z₁‖ ≤ 105 / 100 := by
      have hm2 := Metric.mem_ball.mp hw₂_ball1; rw [dist_eq_norm] at hm2; linarith [Real.pi_lt_d2]
    have hexp_diff : ‖F z₁ - F z₂‖ =
        Real.exp (iterExp t z₁).re * ‖Complex.exp (iterExp t z₂ - iterExp t z₁) - 1‖ := by
      have h1 : F z₂ - F z₁ = Complex.exp (iterExp t z₁) *
          (Complex.exp (iterExp t z₂ - iterExp t z₁) - 1) := by
        dsimp [F]; rw [iterExp_succ, iterExp_succ, mul_sub, mul_one, ← Complex.exp_add,
          add_sub_cancel]
      rw [norm_sub_rev, h1, norm_mul, Complex.norm_exp]
    rw [norm_sub_rev, hexp_diff]
    calc ‖iterExp t z₂ - iterExp t z₁‖
        ≤ 3 * ‖Complex.exp (iterExp t z₂ - iterExp t z₁) - 1‖ :=
          norm_le_three_mul_norm_exp_sub_one hnorm_le
      _ = 3 * Real.exp (-(iterExp t z₁).re) *
            (Real.exp (iterExp t z₁).re * ‖Complex.exp (iterExp t z₂ - iterExp t z₁) - 1‖) := by
          rw [← mul_assoc, mul_assoc (3 : ℝ), ← Real.exp_add, neg_add_cancel, Real.exp_zero,
            mul_one]
  have hstep4 : ‖F z₁ - F z₂‖ ≤ Metric.diam S := by
    rw [← Complex.dist_eq]
    exact Metric.dist_le_diam_of_mem hS hz₁.2 hz₂.2
  have hdecomp := norm_deriv_iterExp_succ_decomp t ht1 z₁
  rw [hm_eq] at hdecomp
  have hd1 : 0 < ‖deriv (iterExp (m + 1)) (Complex.exp z₁)‖ := by
    rw [norm_deriv_iterExp_eq_exp_sum]; exact Real.exp_pos _
  have hdF : 0 < ‖deriv F z₁‖ := by rw [norm_deriv_iterExp_eq_exp_sum]; exact Real.exp_pos _
  have hprod_eq :
      Real.pi / 2 * Real.exp (k : ℝ) *
        ((11 / 10 : ℝ) * ‖deriv (iterExp (m + 1)) (Complex.exp z₁)‖⁻¹ *
          (3 * Real.exp (-(iterExp t z₁).re))) =
      ((33 / 20 : ℝ) * Real.pi * Real.exp (z₁.re + (k : ℝ))) * ‖deriv F z₁‖⁻¹ := by
    rw [hdecomp, mul_inv, mul_inv, Real.exp_add, Real.exp_neg]
    field_simp [hd1.ne', (Real.exp_pos (iterExp t z₁).re).ne', (Real.exp_pos z₁.re).ne']; ring
  have hz₁_lt : z₁.re < -(k : ℝ) + 1 := by simpa using hz₁_R.2.2
  have hexp_zk : Real.exp (z₁.re + (k : ℝ)) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
  have he1_le : Real.exp 1 ≤ 28 / 10 := real_exp_one_le_twenty_eight_tenths
  have hpref_15 : (33 / 20 : ℝ) * Real.pi * Real.exp (z₁.re + (k : ℝ)) ≤ 15 := by
    have hpi_le : (33 / 20 : ℝ) * Real.pi ≤ 52 / 10 := by linarith [Real.pi_lt_d2]
    calc (33 / 20 : ℝ) * Real.pi * Real.exp (z₁.re + (k : ℝ))
        ≤ (52 / 10 : ℝ) * (28 / 10) := mul_le_mul hpi_le (hexp_zk.trans he1_le)
          (Real.exp_pos _).le (by norm_num)
      _ ≤ 15 := by norm_num
  have hcor := leftIter_inv_deriv_le_diam_ratio hN_M hM hk p
  have hinv_le : ‖deriv F z₁‖⁻¹ ≤ constD * (Metric.diam R / Metric.diam (F '' R)) := by
    have hb_lo : BddBelow (Set.range fun z : R ↦ ‖deriv F z‖) :=
      ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩
    have hle_inf : ⨅ z : R, ‖deriv F z‖ ≤ ‖deriv F z₁‖ := ciInf_le hb_lo ⟨z₁, hz₁_R⟩
    have : Nonempty R := ⟨⟨z₁, hz₁_R⟩⟩
    have hinf_pos : 0 < ⨅ z : R, ‖deriv F z‖ := by
      have hle : ‖deriv F z₁‖ / constD ≤ ⨅ z : R, ‖deriv F z‖ :=
        le_ciInf fun ⟨z, hz⟩ ↦ by
          rw [div_le_iff₀ constD_pos, mul_comm]
          exact leftIter_norm_deriv_le_mul hN_M hM hk p hz₁_R hz
      exact lt_of_lt_of_le (div_pos hdF constD_pos) hle
    exact (inv_anti₀ hinf_pos hle_inf).trans
      ((hcor.1.trans hcor.2).trans_eq (by dsimp only [R, F]; ring))
  have hcomb_pref :
      Real.pi / 2 * Real.exp (k : ℝ) *
        ((11 / 10 : ℝ) * ‖deriv (iterExp (m + 1)) (Complex.exp z₁)‖⁻¹ *
          (3 * Real.exp (-(iterExp t z₁).re))) ≤
      15 * constD * (Metric.diam R / Metric.diam (F '' R)) := by
    rw [hprod_eq]
    exact (mul_le_mul hpref_15 hinv_le (inv_nonneg.mpr (norm_nonneg _)) (by norm_num)).trans_eq
      (by ring)
  calc ‖z₁ - z₂‖
      ≤ Real.pi / 2 * Real.exp (k : ℝ) *
          ((11 / 10 : ℝ) * ‖deriv (iterExp (m + 1)) (Complex.exp z₁)‖⁻¹ *
            (3 * Real.exp (-(iterExp t z₁).re) * ‖F z₁ - F z₂‖)) :=
        hstep1.trans (mul_le_mul_of_nonneg_left
          (hstep2.trans (mul_le_mul_of_nonneg_left hstep3 (by positivity))) (by positivity))
    _ = (Real.pi / 2 * Real.exp (k : ℝ) *
          ((11 / 10 : ℝ) * ‖deriv (iterExp (m + 1)) (Complex.exp z₁)‖⁻¹ *
            (3 * Real.exp (-(iterExp t z₁).re)))) * ‖F z₁ - F z₂‖ := by ring
    _ ≤ (15 * constD * (Metric.diam R / Metric.diam (F '' R))) * Metric.diam S :=
        mul_le_mul hcomb_pref hstep4 (norm_nonneg _) (by positivity)

private lemma leftPullback_prefactor_le {M δ : ℝ} {N_M : ℕ} (hN_M : 4 ≤ N_M)
    (hM : M = iterRealExp N_M 0) (hδ0 : 0 < δ) (hδ1 : δ < 1) (p : ℤ)
    {k : ℕ} (hk : ⌊M⌋ ≤ (k : ℤ)) :
    let R := stripRect (-k) p
    let d := Metric.diam (iterExp (leftExitTime k + 1) '' R)
    let α := 15 * constD * (Metric.diam R / d)
    2 * (6 * d) * α ^ (1 + δ) * constC ≤ constCTilde := by
  intro R d α
  have hD_pos := constD_pos
  have hD_ge1 : (1 : ℝ) ≤ constD := by
    rw [constD_def]
    have : 1 ≤ Real.exp (Real.pi / 3 + 1) := Real.one_le_exp (by positivity)
    linarith
  have hd_ge : Real.pi / 6 ≤ d :=
    pi_div_six_le_diam_iterExp_leftExitTime_succ_stripRect hN_M hM hk p
  have hd_pos : 0 < d := lt_of_lt_of_le (by positivity [Real.pi_pos]) hd_ge
  have h1d_pos : 0 < 1 + δ := by linarith
  have hR1 : 1 ≤ Real.sqrt (4 * Real.pi ^ 2 + 1) := by
    nth_rw 1 [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by nlinarith [Real.pi_pos])
  have hR_pow : (Metric.diam R) ^ (1 + δ) ≤ 4 * Real.pi ^ 2 + 1 := by
    calc (Metric.diam R) ^ (1 + δ)
        ≤ (Real.sqrt (4 * Real.pi ^ 2 + 1)) ^ (1 + δ) :=
          Real.rpow_le_rpow Metric.diam_nonneg (stripRect_diam_le (-k) p) h1d_pos.le
      _ ≤ (Real.sqrt (4 * Real.pi ^ 2 + 1)) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hR1 (by linarith)
      _ = 4 * Real.pi ^ 2 + 1 := by rw [Real.rpow_two, Real.sq_sqrt (by positivity)]
  have hR_nn : 0 ≤ (Metric.diam R) ^ (1 + δ) := Real.rpow_nonneg Metric.diam_nonneg _
  have hα_pow : α ^ (1 + δ) =
      (15 : ℝ) ^ (1 + δ) * constD ^ (1 + δ) * (Metric.diam R) ^ (1 + δ) * (1 / d) ^ (1 + δ) := by
    have hR_pos := stripRect_diam_pos (-k) p
    dsimp [α]
    rw [div_eq_mul_one_div, ← mul_assoc,
      Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) hR_pos.le,
      Real.mul_rpow (by norm_num) hD_pos.le]
  have hd_split : d * (1 / d) ^ (1 + δ) = (1 / d) ^ δ := by
    rw [one_div, Real.inv_rpow hd_pos.le, Real.rpow_add hd_pos, Real.rpow_one, mul_inv,
      ← mul_assoc, mul_inv_cancel₀ hd_pos.ne', one_mul, ← Real.inv_rpow hd_pos.le]
  have h1d_le : (1 / d) ^ δ ≤ 6 / Real.pi := by
    have h6pi_ge1 : (1 : ℝ) ≤ 6 / Real.pi := by
      rw [one_le_div Real.pi_pos]; linarith [Real.pi_lt_d2]
    have hfrac : 1 / d ≤ 6 / Real.pi := by
      rw [div_le_div_iff₀ hd_pos Real.pi_pos]; linarith
    calc (1 / d) ^ δ
        ≤ (6 / Real.pi) ^ δ := Real.rpow_le_rpow (by positivity) hfrac hδ0.le
      _ ≤ (6 / Real.pi) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h6pi_ge1 hδ1.le
      _ = 6 / Real.pi := Real.rpow_one _
  have h15_pow : (15 : ℝ) ^ (1 + δ) ≤ 15 ^ 2 := by
    simpa [Real.rpow_two] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 15) (by linarith : 1 + δ ≤ 2)
  have hD_pow : constD ^ (1 + δ) ≤ constD ^ 2 := by
    simpa [Real.rpow_two] using
      Real.rpow_le_rpow_of_exponent_le hD_ge1 (by linarith : 1 + δ ≤ 2)
  have hC_pos := constC_pos
  have hE_eq : (2 : ℝ) * 6 * 15 ^ 2 = constE := by rw [constE_def]; norm_num
  rw [hα_pow, constCTilde_def]
  calc 2 * (6 * d) *
        ((15 : ℝ) ^ (1 + δ) * constD ^ (1 + δ) * (Metric.diam R) ^ (1 + δ) * (1 / d) ^ (1 + δ)) *
        constC
      = constC * (constD ^ (1 + δ) * (2 * 6 * (15 : ℝ) ^ (1 + δ))) *
          (Metric.diam R) ^ (1 + δ) * (d * (1 / d) ^ (1 + δ)) := by ring
    _ = constC * (constD ^ (1 + δ) * (2 * 6 * (15 : ℝ) ^ (1 + δ))) *
          (Metric.diam R) ^ (1 + δ) * (1 / d) ^ δ := by rw [hd_split]
    _ ≤ constC * (constD ^ 2 * (2 * 6 * (15 : ℝ) ^ 2)) *
          (4 * Real.pi ^ 2 + 1) * (6 / Real.pi) := by
        refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left
          (mul_le_mul hD_pow (mul_le_mul_of_nonneg_left h15_pow (by norm_num))
            (by positivity) (sq_nonneg constD)) hC_pos.le)
          hR_pow hR_nn (by positivity)) h1d_le (by positivity) (by positivity)
    _ = constC * constD ^ 2 * constE * (4 * Real.pi ^ 2 + 1) * (6 / Real.pi) := by
        rw [hE_eq]; ring

/-- General per-strip $(1 + \delta)$-sum bound for pulling back any right-half-plane family `S`
inside $R_{-k}^p$ along $\exp^{[t_k + 1]}$. Used for both $\mathcal{L}^1$ and $\mathcal{L}^n$. -/
theorem tsum_leftPullback_strip_le {M δ : ℝ} {N_M : ℕ} (hN_M : 4 ≤ N_M)
    (hM : M = iterRealExp N_M 0) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (p : ℤ) {k : ℕ} (hk : ⌊M⌋ ≤ (k : ℤ))
    {ι : {l : ℤ // ⌊M⌋ ≤ l} → Type*} (S : (l : {l : ℤ // ⌊M⌋ ≤ l}) → ι l → Set ℂ)
    (hS_sub : ∀ l i, S l i ⊆ {w : ℂ | (l.1 : ℝ) ≤ w.re ∧ w.re < (l.1 : ℝ) + 1})
    (hS_bdd : ∀ l i, Bornology.IsBounded (S l i))
    (hS_sum : ∀ l, Summable (fun i ↦ (Metric.diam (S l i)) ^ (1 + δ)) ∧
      ∑' i, (Metric.diam (S l i)) ^ (1 + δ) ≤ constC * Real.exp (-(l.1 : ℝ) * δ)) :
    Summable (fun q : Bool × Sigma ι ↦
      (Metric.diam (leftPullback p k q.1 (S q.2.1 q.2.2))) ^ (1 + δ)) ∧
    ∑' q : Bool × Sigma ι,
      (Metric.diam (leftPullback p k q.1 (S q.2.1 q.2.2))) ^ (1 + δ) ≤
      constCTilde * Real.exp (-(k : ℝ) * δ) := by
  classical
  let t := leftExitTime k; let R := stripRect (-k) p; let F := iterExp (t + 1)
  let z₀ : ℂ := (((-k : ℤ) : ℝ) + 1 / 2 : ℝ) + ((2 * (p : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I
  let d : ℝ := Metric.diam (F '' R)
  have h1d_pos : 0 < 1 + δ := by linarith
  have hC_pos := constC_pos
  let L_fin : Finset {l : ℤ // ⌊M⌋ ≤ l} :=
    (Finset.Icc (max (k : ℤ) ⌊(F z₀).re - d⌋) ⌊(F z₀).re + d⌋).attach.map
      ⟨fun x ↦ ⟨x.1, by
        have hx1 := (Finset.mem_Icc.mp x.2).1
        exact hk.trans ((le_max_left (k : ℤ) ⌊(F z₀).re - d⌋).trans hx1)⟩,
       fun a b h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  have hL_empty : ∀ l : {l : ℤ // ⌊M⌋ ≤ l}, l ∉ L_fin → ∀ σ₀ i,
      leftPullback p k σ₀ (S l i) = ∅ := by
    intro l hl σ₀ i
    by_contra hne
    obtain ⟨z, hz⟩ := Set.nonempty_iff_ne_empty.mpr hne
    rw [mem_leftPullback_iff] at hz
    have hFz_gt_k : (k : ℝ) < (F z).re := by
      have hsub := mapsTo_iterExp_leftExitTime_succ_closedRightHalfPlane hN_M hM hk p hz.1.1
      rw [mem_closedRightHalfPlane_iff] at hsub
      exact (leftExitRadius_gt_self hN_M hM hk).trans_le hsub
    have hFz_re := hS_sub l i hz.2
    have hkl : (k : ℤ) ≤ l.1 := by
      have : (k : ℤ) < l.1 + 1 := by exact_mod_cast (hFz_gt_k.trans hFz_re.2)
      omega
    have hdiff : |(F z).re - (F z₀).re| ≤ d := by
      have hdist := Metric.dist_le_diam_of_mem (isBounded_iterExp_image_stripRect (t + 1) (-k) p)
        ⟨z, hz.1.1, rfl⟩ ⟨z₀, stripRect_center_mem (-k) p, rfl⟩
      rw [Complex.dist_eq] at hdist
      have hre : (F z - F z₀).re = (F z).re - (F z₀).re := rfl
      exact (hre ▸ Complex.abs_re_le_norm (F z - F z₀)).trans hdist
    have hre_bounds := abs_le.mp hdiff
    have hfl_lo : ⌊(F z₀).re - d⌋ ≤ l.1 := by
      by_contra hlt; push Not at hlt
      have h1 : (l.1 : ℝ) + 1 ≤ (⌊(F z₀).re - d⌋ : ℝ) := by exact_mod_cast hlt
      have h2 := Int.floor_le ((F z₀).re - d)
      linarith [hre_bounds.1, hFz_re.2]
    have hfl_hi : l.1 ≤ ⌊(F z₀).re + d⌋ :=
      Int.le_floor.mpr (by linarith [hre_bounds.2, hFz_re.1])
    have hl_mem : l.1 ∈ Finset.Icc (max (k : ℤ) ⌊(F z₀).re - d⌋) ⌊(F z₀).re + d⌋ :=
      Finset.mem_Icc.mpr ⟨max_le hkl hfl_lo, hfl_hi⟩
    apply hl
    simp only [L_fin, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists]
    exact ⟨l.1, hl_mem, Subtype.ext rfl⟩
  let α : ℝ := 15 * constD * (Metric.diam R / d)
  have hα_pos : 0 < α := by
    have hd_ge := pi_div_six_le_diam_iterExp_leftExitTime_succ_stripRect hN_M hM hk p
    have hd_pos : 0 < d := lt_of_lt_of_le (by positivity [Real.pi_pos]) hd_ge
    have hD := constD_pos; have hR := stripRect_diam_pos (-k) p
    dsimp [α]; positivity
  have hα_pow_nn : 0 ≤ α ^ (1 + δ) := Real.rpow_nonneg hα_pos.le _
  have hinner_sum : ∀ (σ₀ : Bool) (l : {l : ℤ // ⌊M⌋ ≤ l}),
      Summable (fun i : ι l ↦ (Metric.diam (leftPullback p k σ₀ (S l i))) ^ (1 + δ)) := by
    intro σ₀ l
    refine Summable.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg Metric.diam_nonneg _) (fun i ↦ ?_)
      ((hS_sum l).1.mul_left (α ^ (1 + δ)))
    have hd_le := leftPullback_diam_le hN_M hM p hk σ₀ (hS_bdd l i)
    have hrpow := Real.rpow_le_rpow Metric.diam_nonneg hd_le h1d_pos.le
    rwa [Real.mul_rpow hα_pos.le Metric.diam_nonneg] at hrpow
  have houter_l : ∀ σ₀ : Bool, Summable (fun l : {l : ℤ // ⌊M⌋ ≤ l} ↦
      ∑' i : ι l, (Metric.diam (leftPullback p k σ₀ (S l i))) ^ (1 + δ)) := fun σ₀ ↦
    summable_of_ne_finset_zero (s := L_fin) fun l hl ↦ by
      simp [hL_empty l hl σ₀, Real.zero_rpow h1d_pos.ne']
  have hsig_sum : ∀ σ₀ : Bool, Summable (fun q : Sigma ι ↦
      (Metric.diam (leftPullback p k σ₀ (S q.1 q.2))) ^ (1 + δ)) := fun σ₀ ↦
    (summable_sigma_of_nonneg fun _ ↦ Real.rpow_nonneg Metric.diam_nonneg _).mpr
      ⟨hinner_sum σ₀, houter_l σ₀⟩
  have hprod_sum : Summable (fun q : Bool × Sigma ι ↦
      (Metric.diam (leftPullback p k q.1 (S q.2.1 q.2.2))) ^ (1 + δ)) :=
    (summable_prod_of_nonneg fun _ ↦ Real.rpow_nonneg Metric.diam_nonneg _).mpr
      ⟨hsig_sum, (hasSum_fintype fun σ₀ ↦
        ∑' q : Sigma ι, (Metric.diam (leftPullback p k σ₀ (S q.1 q.2))) ^ (1 + δ)).summable⟩
  refine ⟨hprod_sum, ?_⟩
  have hslice_le : ∀ (σ₀ : Bool) (l : {l : ℤ // ⌊M⌋ ≤ l}), l ∈ L_fin →
      ∑' i : ι l, (Metric.diam (leftPullback p k σ₀ (S l i))) ^ (1 + δ) ≤
        α ^ (1 + δ) * (constC * Real.exp (-(k : ℝ) * δ)) := by
    intro σ₀ l hl
    have hkl : (k : ℤ) ≤ l.1 := by
      simp only [L_fin, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists] at hl
      obtain ⟨x, hx, rfl⟩ := hl
      exact (le_max_left (k : ℤ) ⌊(F z₀).re - d⌋).trans (Finset.mem_Icc.mp hx).1
    have hle_i : ∀ i : ι l,
        (Metric.diam (leftPullback p k σ₀ (S l i))) ^ (1 + δ) ≤
          α ^ (1 + δ) * (Metric.diam (S l i)) ^ (1 + δ) := fun i ↦ by
      have hd_le := leftPullback_diam_le hN_M hM p hk σ₀ (hS_bdd l i)
      have hrpow := Real.rpow_le_rpow Metric.diam_nonneg hd_le h1d_pos.le
      rwa [Real.mul_rpow hα_pos.le Metric.diam_nonneg] at hrpow
    have hexp_kl : Real.exp (-(l.1 : ℝ) * δ) ≤ Real.exp (-(k : ℝ) * δ) := by
      have : (k : ℝ) ≤ (l.1 : ℝ) := by exact_mod_cast hkl
      exact Real.exp_le_exp.mpr (by nlinarith)
    calc ∑' i : ι l, (Metric.diam (leftPullback p k σ₀ (S l i))) ^ (1 + δ)
        ≤ ∑' i : ι l, α ^ (1 + δ) * (Metric.diam (S l i)) ^ (1 + δ) :=
          (hinner_sum σ₀ l).tsum_le_tsum hle_i ((hS_sum l).1.mul_left _)
      _ = α ^ (1 + δ) * ∑' i : ι l, (Metric.diam (S l i)) ^ (1 + δ) := tsum_mul_left
      _ ≤ α ^ (1 + δ) * (constC * Real.exp (-(l.1 : ℝ) * δ)) :=
          mul_le_mul_of_nonneg_left (hS_sum l).2 hα_pow_nn
      _ ≤ α ^ (1 + δ) * (constC * Real.exp (-(k : ℝ) * δ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_kl constC_pos.le) hα_pow_nn
  have hL_card : (L_fin.card : ℝ) ≤ 6 * d := by
    have hd_ge := pi_div_six_le_diam_iterExp_leftExitTime_succ_stripRect hN_M hM hk p
    have hd_half : (1 / 2 : ℝ) ≤ d := by linarith [Real.pi_gt_three]
    have hcard_eq : L_fin.card = (⌊(F z₀).re + d⌋ + 1 - max (k : ℤ) ⌊(F z₀).re - d⌋).toNat := by
      simp [L_fin, Int.card_Icc]
    rw [hcard_eq]
    rcases le_or_gt 0 (⌊(F z₀).re + d⌋ + 1 - max (k : ℤ) ⌊(F z₀).re - d⌋) with hnn | hneg
    · have htoNat : ((⌊(F z₀).re + d⌋ + 1 - max (k : ℤ) ⌊(F z₀).re - d⌋).toNat : ℝ) =
          (⌊(F z₀).re + d⌋ : ℝ) + 1 - (max (k : ℤ) ⌊(F z₀).re - d⌋ : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hnn
      rw [htoNat]
      have h1 : (⌊(F z₀).re + d⌋ : ℝ) ≤ (F z₀).re + d := Int.floor_le _
      have h2a : (F z₀).re - d - 1 ≤ (⌊(F z₀).re - d⌋ : ℝ) := by
        linarith [Int.lt_floor_add_one ((F z₀).re - d)]
      have h2b : (⌊(F z₀).re - d⌋ : ℝ) ≤ (max (k : ℤ) ⌊(F z₀).re - d⌋ : ℝ) := by
        exact_mod_cast le_max_right (k : ℤ) ⌊(F z₀).re - d⌋
      linarith
    · rw [Int.toNat_of_nonpos hneg.le]; simp; linarith
  rw [hprod_sum.tsum_prod, tsum_eq_sum (s := Finset.univ) (by simp)]
  have hbool : ∀ σ₀ : Bool,
      ∑' q : Sigma ι, (Metric.diam (leftPullback p k σ₀ (S q.1 q.2))) ^ (1 + δ) ≤
        (6 * d) * (α ^ (1 + δ) * (constC * Real.exp (-(k : ℝ) * δ))) := by
    intro σ₀
    rw [(hsig_sum σ₀).tsum_sigma' (hinner_sum σ₀), tsum_eq_sum (s := L_fin) (fun l hl ↦ by
      simp [hL_empty l hl σ₀, Real.zero_rpow h1d_pos.ne'])]
    calc ∑ l ∈ L_fin, ∑' i : ι l, (Metric.diam (leftPullback p k σ₀ (S l i))) ^ (1 + δ)
        ≤ ∑ _l ∈ L_fin, α ^ (1 + δ) * (constC * Real.exp (-(k : ℝ) * δ)) :=
          Finset.sum_le_sum fun l hl ↦ hslice_le σ₀ l hl
      _ = (L_fin.card : ℝ) * (α ^ (1 + δ) * (constC * Real.exp (-(k : ℝ) * δ))) := by simp
      _ ≤ (6 * d) * (α ^ (1 + δ) * (constC * Real.exp (-(k : ℝ) * δ))) :=
          mul_le_mul_of_nonneg_right hL_card (mul_nonneg hα_pow_nn (by positivity))
  have hpref := leftPullback_prefactor_le hN_M hM hδ0 hδ1 p hk
  calc ∑ σ₀ : Bool, ∑' q : Sigma ι,
        (Metric.diam (leftPullback p k σ₀ (S q.1 q.2))) ^ (1 + δ)
      ≤ ∑ _σ₀ : Bool,
          (6 * d) * (α ^ (1 + δ) * (constC * Real.exp (-(k : ℝ) * δ))) :=
        Finset.sum_le_sum fun σ₀ _ ↦ hbool σ₀
    _ = (2 * (6 * d) * α ^ (1 + δ) * constC) * Real.exp (-(k : ℝ) * δ) := by
        rw [Fintype.sum_bool]; ring
    _ ≤ constCTilde * Real.exp (-(k : ℝ) * δ) :=
        mul_le_mul_of_nonneg_right hpref (Real.exp_pos _).le

/-! ### Left First-Level Covering (`\mathcal{L}^1`) -/

/-- Index type for $\mathcal{L}_{\mathbf{c}}^1$ (with `⌊M⌋ ≤ k` covering all of $H_{-M}^-$). -/
abbrev leftLevelOneIndex (M : ℝ) :=
  {k : ℕ // ⌊M⌋ ≤ (k : ℤ)} × Bool × rightLevelOneIndex M

/-- Cell of $\mathcal{L}_{\mathbf{c}}^1$:
$R_{-k}^{c_0, \sigma_0} \cap (\exp^{[t_k+1]})^{-1}(S)$. -/
noncomputable def leftLevelOneCell (M : ℝ) (c : Itinerary) (v : leftLevelOneIndex M) : Set ℂ :=
  leftPullback (c 0) v.1.1 v.2.1
    (rightLevelOneCell M (shiftItinerary^[leftExitTime v.1.1 + 1] c) v.2.2)

lemma leftLevelOneCell_def (M : ℝ) (c : Itinerary) (v : leftLevelOneIndex M) :
    leftLevelOneCell M c v =
      leftPullback (c 0) v.1.1 v.2.1
        (rightLevelOneCell M (shiftItinerary^[leftExitTime v.1.1 + 1] c) v.2.2) := by
  unfold leftLevelOneCell; rfl

@[simp]
lemma mem_leftLevelOneCell_iff (M : ℝ) (c : Itinerary) (v : leftLevelOneIndex M) (z : ℂ) :
    z ∈ leftLevelOneCell M c v ↔
      z ∈ halfStripRect (-v.1.1) (c 0) v.2.1 ∧
        iterExp (leftExitTime v.1.1 + 1) z ∈
          rightLevelOneCell M (shiftItinerary^[leftExitTime v.1.1 + 1] c) v.2.2 := by
  rw [leftLevelOneCell_def, mem_leftPullback_iff]

theorem itinerarySet_inter_closedLeftHalfPlane_neg_subset_iUnion_leftLevelOneCell
    {M : ℝ} {N_M : ℕ} (hN_M : 4 ≤ N_M) (hM : M = iterRealExp N_M 0) (c : Itinerary) :
    itinerarySet c ∩ closedLeftHalfPlane (-M) ⊆
      ⋃ v : leftLevelOneIndex M, leftLevelOneCell M c v := by
  rintro z ⟨hz_it, hz_le⟩
  rw [mem_closedLeftHalfPlane_iff] at hz_le
  have hM4 : iterRealExp 4 0 ≤ M := by rw [hM]; exact iterRealExp_zero_strictMono.monotone hN_M
  have hflM : 0 ≤ ⌊M⌋ := Int.floor_nonneg.mpr (by linarith [ten_thousand_le_iterRealExp_four])
  have hfl_le : ⌊z.re⌋ ≤ -⌊M⌋ := by
    rw [Int.floor_le_iff]
    have hM_ge : (⌊M⌋ : ℝ) ≤ M := Int.floor_le M
    push_cast; linarith
  let k : ℕ := (-⌊z.re⌋).toNat
  have hk_eq : -(k : ℤ) = ⌊z.re⌋ := by
    dsimp [k]; have := Int.toNat_of_nonneg (by omega : 0 ≤ -⌊z.re⌋); omega
  have hk_ge : ⌊M⌋ ≤ (k : ℤ) := by omega
  let σ₀ : Bool := decide ((2 * (c 0 : ℝ) * Real.pi) ≤ z.im)
  have hz_rect : z ∈ stripRect (-k) (c 0) := by
    rw [mem_stripRect_iff, hk_eq]
    exact ⟨by simpa using hz_it 0, Int.floor_le z.re, Int.lt_floor_add_one z.re⟩
  have himg_re : iterExp (leftExitTime k + 1) z ∈ closedRightHalfPlane M := by
    have hsub := mapsTo_iterExp_leftExitTime_succ_closedRightHalfPlane hN_M hM hk_ge (c 0) hz_rect
    rw [mem_closedRightHalfPlane_iff] at hsub ⊢
    have hrk := leftExitRadius_gt_succ hN_M hM hk_ge
    have hM_lt : M < (⌊M⌋ : ℝ) + 1 := Int.lt_floor_add_one M
    have hk_re : (⌊M⌋ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge
    linarith
  obtain ⟨s, hs⟩ := Set.mem_iUnion.mp
    (itinerarySet_inter_closedRightHalfPlane_subset_iUnion_rightLevelOneCell M
      (shiftItinerary^[leftExitTime k + 1] c)
      ⟨iterExp_mem_itinerarySet_shift hz_it (leftExitTime k + 1), himg_re⟩)
  rw [Set.mem_iUnion]; refine ⟨(⟨k, hk_ge⟩, σ₀, s), ?_⟩
  rw [mem_leftLevelOneCell_iff]
  refine ⟨⟨hz_rect, ?_⟩, hs⟩
  by_cases h0 : (2 * (c 0 : ℝ) * Real.pi) ≤ z.im <;> simp [σ₀, h0, lt_of_not_ge]

theorem leftLevelOneCell_diam_le {M : ℝ} {N_M : ℕ} (hN_M : 4 ≤ N_M)
    (hM : M = iterRealExp N_M 0) (c : Itinerary) (v : leftLevelOneIndex M) :
    Metric.diam (leftLevelOneCell M c v) ≤
      15 * constD * (Metric.diam (stripRect (-v.1.1) (c 0)) /
        Metric.diam (iterExp (leftExitTime v.1.1 + 1) '' stripRect (-v.1.1) (c 0))) *
        Metric.diam (rightLevelOneCell M (shiftItinerary^[leftExitTime v.1.1 + 1] c) v.2.2) := by
  rw [leftLevelOneCell_def]
  exact leftPullback_diam_le hN_M hM (c 0) v.1.2 v.2.1
    (rightLevelOneCell_isBounded M (shiftItinerary^[leftExitTime v.1.1 + 1] c) v.2.2)

/-- Per-strip left-level-one sum bound `\eqref{eq:estimation_on_L1}`. -/
theorem tsum_leftLevelOneCell_strip_le {M δ : ℝ} {N_M : ℕ} (hN_M : 4 ≤ N_M)
    (hM : M = iterRealExp N_M 0) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (c : Itinerary) {k : ℕ} (hk : ⌊M⌋ ≤ (k : ℤ)) :
    Summable (fun p : Bool × rightLevelOneIndex M ↦
      (Metric.diam (leftLevelOneCell M c (⟨k, hk⟩, p.1, p.2))) ^ (1 + δ)) ∧
    ∑' p : Bool × rightLevelOneIndex M,
      (Metric.diam (leftLevelOneCell M c (⟨k, hk⟩, p.1, p.2))) ^ (1 + δ) ≤
      constCTilde * Real.exp (-(k : ℝ) * δ) := by
  have hM4 : iterRealExp 4 0 ≤ M := by rw [hM]; exact iterRealExp_zero_strictMono.monotone hN_M
  have hM100 : 100 ≤ M := by linarith [ten_thousand_le_iterRealExp_four]
  let c' := shiftItinerary^[leftExitTime k + 1] c
  let e : (Bool × (l : {l : ℤ // ⌊M⌋ ≤ l}) × (Bool × ℤ × Bool)) ≃
      Bool × rightLevelOneIndex M :=
    { toFun := fun ⟨σ₀, l, b₁, z, b₂⟩ ↦ (σ₀, l, b₁, z, b₂)
      invFun := fun ⟨σ₀, l, b₁, z, b₂⟩ ↦ ⟨σ₀, l, b₁, z, b₂⟩
      left_inv := fun ⟨_, ⟨_, _, _, _⟩⟩ ↦ rfl
      right_inv := fun ⟨_, ⟨_, _, _, _⟩⟩ ↦ rfl }
  have hmain := tsum_leftPullback_strip_le hN_M hM hδ0 hδ1 (c 0) hk
    (ι := fun _ ↦ Bool × ℤ × Bool)
    (fun l q ↦ rightLevelOneCell M c' (l, q.1, q.2.1, q.2.2))
    (fun l q _ hz ↦ by
      rw [mem_rightLevelOneCell_iff] at hz; exact ⟨hz.1.1.2.1, hz.1.1.2.2⟩)
    (fun l q ↦ rightLevelOneCell_isBounded M c' (l, q.1, q.2.1, q.2.2))
    (fun l ↦ tsum_rightLevelOneCell_strip_le hM100 hδ0 hδ1 c' l.2)
  have heq : (fun x : Bool × (l : {l : ℤ // ⌊M⌋ ≤ l}) × (Bool × ℤ × Bool) ↦
      (Metric.diam (leftPullback (c 0) k x.1
        (rightLevelOneCell M c' (x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2)))) ^ (1 + δ)) =
      (fun x ↦ (Metric.diam (leftLevelOneCell M c (⟨k, hk⟩, (e x).1, (e x).2))) ^ (1 + δ)) := by
    ext x; rcases x with ⟨σ₀, ⟨l, b₁, z, b₂⟩⟩; simp [e, leftLevelOneCell_def, c']
  rw [heq] at hmain
  refine ⟨e.summable_iff.mp hmain.1, ?_⟩
  rw [← e.tsum_eq (fun p ↦ (Metric.diam (leftLevelOneCell M c (⟨k, hk⟩, p.1, p.2))) ^ (1 + δ))]
  exact hmain.2

/-- Total left-level-one sum bound `\eqref{eq:L<1}`. -/
theorem tsum_leftLevelOneCell_le {M δ : ℝ} {N_M : ℕ} (hN_M : 4 ≤ N_M)
    (hM : M = iterRealExp N_M 0) (hδ0 : 0 < δ) (hδ1 : δ < 1) (c : Itinerary) :
    Summable (fun v : leftLevelOneIndex M ↦
      (Metric.diam (leftLevelOneCell M c v)) ^ (1 + δ)) ∧
    ∑' v : leftLevelOneIndex M, (Metric.diam (leftLevelOneCell M c v)) ^ (1 + δ) ≤
      constCTilde * (Real.exp (-(⌊M⌋ : ℝ) * δ) / (1 - Real.exp (-δ))) := by
  classical
  have hM4 : iterRealExp 4 0 ≤ M := by rw [hM]; exact iterRealExp_zero_strictMono.monotone hN_M
  have hflM : 0 ≤ ⌊M⌋ := Int.floor_nonneg.mpr (by linarith [ten_thousand_le_iterRealExp_four])
  let e : (ℕ × (Bool × rightLevelOneIndex M)) ≃ leftLevelOneIndex M :=
    { toFun := fun ⟨n, σ₀, v⟩ ↦ (⟨(⌊M⌋ + (n : ℤ)).toNat, by
        have := Int.toNat_of_nonneg (by omega : 0 ≤ ⌊M⌋ + (n : ℤ)); omega⟩, σ₀, v)
      invFun := fun ⟨⟨k, _⟩, σ₀, v⟩ ↦ (((k : ℤ) - ⌊M⌋).toNat, σ₀, v)
      left_inv := fun ⟨n, σ₀, v⟩ ↦ by
        simp only [Prod.mk.injEq, and_true]
        omega
      right_inv := fun ⟨⟨k, hk⟩, σ₀, v⟩ ↦ by
        simp only [Prod.mk.injEq, Subtype.mk.injEq, and_true]
        omega }
  have hslice : ∀ n : ℕ,
      Summable (fun p : Bool × rightLevelOneIndex M ↦
        (Metric.diam (leftLevelOneCell M c (e (n, p)))) ^ (1 + δ)) ∧
      ∑' p : Bool × rightLevelOneIndex M,
        (Metric.diam (leftLevelOneCell M c (e (n, p)))) ^ (1 + δ) ≤
        constCTilde * Real.exp (-((⌊M⌋ + (n : ℤ) : ℤ) : ℝ) * δ) := by
    intro n
    let k0 : {k : ℕ // ⌊M⌋ ≤ (k : ℤ)} :=
      ⟨(⌊M⌋ + (n : ℤ)).toNat, by
        have := Int.toNat_of_nonneg (by omega : 0 ≤ ⌊M⌋ + (n : ℤ)); omega⟩
    have hk0_eq : (k0.1 : ℝ) = ((⌊M⌋ + (n : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ ⌊M⌋ + (n : ℤ))
    have hst := tsum_leftLevelOneCell_strip_le hN_M hM hδ0 hδ1 c k0.2
    rw [hk0_eq] at hst
    simpa [e, k0] using hst
  have houter := tsum_shifted_exp_neg_mul (k₀ := ⌊M⌋) hδ0
  have houter_dom : Summable (fun n : ℕ ↦
      ∑' p : Bool × rightLevelOneIndex M,
        (Metric.diam (leftLevelOneCell M c (e (n, p)))) ^ (1 + δ)) :=
    Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ Real.rpow_nonneg Metric.diam_nonneg _)
      (fun n ↦ (hslice n).2) (houter.1.mul_left constCTilde)
  have hprod_sum : Summable (fun q : ℕ × (Bool × rightLevelOneIndex M) ↦
      (Metric.diam (leftLevelOneCell M c (e q))) ^ (1 + δ)) :=
    (summable_prod_of_nonneg fun _ ↦ Real.rpow_nonneg Metric.diam_nonneg _).mpr
      ⟨fun n ↦ (hslice n).1, houter_dom⟩
  refine ⟨e.summable_iff.mp hprod_sum, ?_⟩
  rw [← e.tsum_eq (fun v ↦ (Metric.diam (leftLevelOneCell M c v)) ^ (1 + δ)), hprod_sum.tsum_prod]
  calc ∑' n : ℕ, ∑' p : Bool × rightLevelOneIndex M,
        (Metric.diam (leftLevelOneCell M c (e (n, p)))) ^ (1 + δ)
      ≤ ∑' n : ℕ, constCTilde * Real.exp (-((⌊M⌋ + (n : ℤ) : ℤ) : ℝ) * δ) :=
        houter_dom.tsum_le_tsum (fun n ↦ (hslice n).2) (houter.1.mul_left constCTilde)
    _ = constCTilde * (Real.exp (-(⌊M⌋ : ℝ) * δ) / (1 - Real.exp (-δ))) := by
        rw [tsum_mul_left, houter.2]

end Papers.arxiv_2608_16445
