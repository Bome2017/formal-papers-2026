module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Meikle, Adri Olde Daalhuis,
   "Second-Order Linear $q$-Difference Equations", arXiv:2611.12688 (v1),
   https://arxiv.org/abs/2611.12688v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.QCalculus.Basic
public import PaperLib.Analysis.SectorialCalculus.Sector
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2611_12688.AnalyticKummer
public import Papers.arxiv_2611_12688.Defs
public import Papers.arxiv_2611_12688.HypergeometricConnections
public import Papers.arxiv_2611_12688.LogCoverE
public import TauCeti.Analysis.SpecialFunctions.QPochhammer

import PaperLib.Analysis.Complex.HardySpace.HalfPlane
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Papers.arxiv_2611_12688.ExactSolutions
import Papers.arxiv_2611_12688.ThetaIdentities
import Papers.arxiv_2611_12688.ThetaLaplaceAnalyticity

/-!
# Half-Plane Regularity and Decay for ${}_2\phi_1$ in the ${}_2\phi_0$ Cauchy–Heine Proof

This module proves the right-half-plane boundedness, algebraic decay, continuity, measurability,
and logarithmic-cover holomorphicity of the ${}_2\phi_1$ integrand and of `yELog2Phi0` on the cut
plane $\mathbb{C} \setminus (-\infty, 0]$.
-/

public section

namespace Papers.arxiv_2611_12688

open Complex Filter MeasureTheory Metric Set
open TauCeti (qPochhammer qPochhammerInf)
open QCalculus (phi11)
open scoped BigOperators Real Topology

/-! ### Common Helpers -/

section Helpers

private lemma q_norm_lt_one_hch {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : ‖(q : ℂ)‖ < 1 := by
  simpa [Real.norm_of_nonneg hq0.le] using hq1

private lemma q_ne_zero_hch {q : ℝ} (hq0 : 0 < q) : (q : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr hq0.ne'

/-- Auxiliary lemma `qPochhammer_self_ne_zero_hch` for the Cauchy–Heine proof. -/
lemma qPochhammer_self_ne_zero_hch {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) :
    qPochhammer (q : ℂ) (q : ℂ) n ≠ 0 :=
  QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one (q_norm_lt_one_hch hq0 hq1) n

/-- Auxiliary lemma `norm_qPochhammer_self_hch` for the Cauchy–Heine proof. -/
lemma norm_qPochhammer_self_hch {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    ‖qPochhammer (q : ℂ) (q : ℂ) n‖ = qPochhammer q q n := by
  rw [TauCeti.qPochhammer_def, TauCeti.qPochhammer_def, norm_prod]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hnn : 0 ≤ 1 - q * q ^ k := by
    have : q * q ^ k ≤ 1 := (mul_le_of_le_one_right hq0 (pow_le_one₀ hq0 hq1.le)).trans hq1.le
    linarith
  rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_of_nonneg hnn]

/-- Auxiliary lemma `slitPlane_mul_ofReal_pos_hch` for the Cauchy–Heine proof. -/
lemma slitPlane_mul_ofReal_pos_hch {r : ℝ} (hr : 0 < r) {z : ℂ}
    (hz : z ∈ Complex.slitPlane) : (r : ℂ) * z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff] at hz ⊢
  rcases hz with hre | him
  · exact Or.inl (by simpa using mul_pos hr hre)
  · exact Or.inr (by simpa using mul_ne_zero hr.ne' him)

/-- Auxiliary lemma `slitPlane_div_ofReal_pos_hch` for the Cauchy–Heine proof. -/
lemma slitPlane_div_ofReal_pos_hch {r : ℝ} (hr : 0 < r) {z : ℂ}
    (hz : z ∈ Complex.slitPlane) : z / (r : ℂ) ∈ Complex.slitPlane := by
  rw [div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm]
  exact slitPlane_mul_ofReal_pos_hch (inv_pos.mpr hr) hz

/-- Auxiliary lemma `exp_mem_openSector_of_im_lt_hch` for the Cauchy–Heine proof. -/
lemma exp_mem_openSector_of_im_lt_hch {θ : ℝ} {w : ℂ} (hw : |w.im| < θ) :
    Complex.exp w ∈ Complex.openSector θ := by
  have hsplit : Complex.exp w =
      ((Real.exp w.re : ℝ) : ℂ) * Complex.exp ((w.im : ℂ) * Complex.I) := by
    conv_lhs => rw [← Complex.re_add_im w]
    rw [Complex.exp_add, Complex.ofReal_exp]
  rw [hsplit]
  exact (Complex.ofReal_mul_mem_openSector_iff (Real.exp_pos w.re)).mpr
    (Complex.exp_mul_I_mem_openSector hw)

/-- Auxiliary lemma `isPreconnected_slitPlane` for the Cauchy–Heine proof. -/
lemma isPreconnected_slitPlane : IsPreconnected Complex.slitPlane := by
  have hstar : StarConvex ℝ (1 : ℂ) Complex.slitPlane := by
    intro z hz a b ha hb hab
    rw [Complex.mem_slitPlane_iff] at hz ⊢
    rcases eq_or_lt_of_le hb with rfl | hb_pos
    · left; simp only [zero_smul, add_zero, Complex.real_smul, mul_one, Complex.ofReal_re]
      linarith
    · rcases hz with hre | him
      · left; simp only [Complex.real_smul, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, mul_one]
        nlinarith
      · right; simp only [Complex.real_smul, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.one_im, mul_zero, zero_mul, add_zero, zero_add]
        exact mul_ne_zero hb_pos.ne' him
  exact (StarConvex.isPathConnected hstar
    (Complex.mem_slitPlane_iff.mpr (Or.inl zero_lt_one))).isConnected.isPreconnected

/-- Auxiliary lemma `integrableOn_Ioi_one_add_rpow_hch` for the Cauchy–Heine proof. -/
lemma integrableOn_Ioi_one_add_rpow_hch {p : ℝ} (hp : 1 < p) :
    IntegrableOn (fun t : ℝ ↦ (1 + t) ^ (-p)) (Set.Ioi (0 : ℝ)) := by
  have h0 : IntegrableOn (fun u : ℝ ↦ u ^ (-p)) (Set.Ioi (1 : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by linarith : -p < -1) (by norm_num : (0 : ℝ) < 1)
  have hpre : (fun t : ℝ ↦ t + 1) ⁻¹' Set.Ioi 1 = Set.Ioi 0 := by ext t; simp [Set.mem_Ioi]
  have hmp := (measurePreserving_add_right volume (1 : ℝ)).integrableOn_comp_preimage
    (measurableEmbedding_addRight (1 : ℝ)) (f := fun u : ℝ ↦ u ^ (-p)) (s := Set.Ioi 1)
  rw [hpre] at hmp
  exact (hmp.mpr h0).congr_fun (fun t _ ↦ by dsimp [Function.comp_def]; rw [add_comm])
    measurableSet_Ioi

/-- Auxiliary lemma `slitPlane_add_ofReal_linear_lower` for the Cauchy–Heine proof. -/
lemma slitPlane_add_ofReal_linear_lower {x₀ : ℂ} (hx₀ : x₀ ∈ Complex.slitPlane) :
    ∃ r > (0 : ℝ), ∃ c > (0 : ℝ),
      Metric.ball x₀ r ⊆ Complex.slitPlane ∧
      ∀ x ∈ Metric.ball x₀ r, ∀ t : ℝ, 0 ≤ t → c * (1 + t) ≤ ‖(t : ℂ) + x‖ := by
  obtain ⟨r, hr0, c₀, hc₀, hball, hlow₀⟩ : ∃ r > (0 : ℝ), ∃ c₀ > (0 : ℝ),
      Metric.ball x₀ r ⊆ Complex.slitPlane ∧
      ∀ x ∈ Metric.ball x₀ r, ∀ t : ℝ, 0 ≤ t → c₀ ≤ ‖(t : ℂ) + x‖ := by
    rcases hx₀ with hre | him
    · refine ⟨x₀.re / 2, half_pos hre, x₀.re / 2, half_pos hre, fun x hx ↦ Or.inl ?_,
        fun x hx t ht ↦ ?_⟩
      · have hdx : |x.re - x₀.re| < x₀.re / 2 := (Complex.abs_re_le_norm (x - x₀)).trans_lt
          (by simpa [Metric.mem_ball, dist_eq_norm] using hx)
        linarith [(abs_lt.mp hdx).1]
      · have hdx : |x.re - x₀.re| < x₀.re / 2 := (Complex.abs_re_le_norm (x - x₀)).trans_lt
          (by simpa [Metric.mem_ball, dist_eq_norm] using hx)
        have hxre : x₀.re / 2 < x.re := by linarith [(abs_lt.mp hdx).1]
        exact (show x₀.re / 2 ≤ ((t : ℂ) + x).re by simp; linarith).trans (Complex.re_le_norm _)
    · have him_pos : 0 < |x₀.im| := abs_pos.mpr him
      refine ⟨|x₀.im| / 2, half_pos him_pos, |x₀.im| / 2, half_pos him_pos, fun x hx ↦ Or.inr ?_,
        fun x hx t _ ↦ ?_⟩
      · have hdx : |x.im - x₀.im| < |x₀.im| / 2 := (Complex.abs_im_le_norm (x - x₀)).trans_lt
          (by simpa [Metric.mem_ball, dist_eq_norm] using hx)
        have htri := abs_sub_abs_le_abs_sub x₀.im x.im; rw [abs_sub_comm] at htri
        exact abs_pos.mp (by linarith)
      · have hdx : |x.im - x₀.im| < |x₀.im| / 2 := (Complex.abs_im_le_norm (x - x₀)).trans_lt
          (by simpa [Metric.mem_ball, dist_eq_norm] using hx)
        have htri := abs_sub_abs_le_abs_sub x₀.im x.im; rw [abs_sub_comm] at htri
        exact (by linarith : |x₀.im| / 2 ≤ |x.im|).trans
          (by simpa using Complex.abs_im_le_norm ((t : ℂ) + x))
  let T₀ : ℝ := max 1 (2 * (‖x₀‖ + r))
  have hT₀ : 1 ≤ T₀ := le_max_left _ _
  let c : ℝ := min (c₀ / (1 + T₀)) (1 / 4)
  refine ⟨r, hr0, c, lt_min (div_pos hc₀ (by positivity)) (by norm_num), hball, fun x hx t ht ↦ ?_⟩
  by_cases ht_le : t ≤ T₀
  · calc c * (1 + t) ≤ (c₀ / (1 + T₀)) * (1 + T₀) :=
        mul_le_mul (min_le_left _ _) (by linarith) (by positivity) (by positivity)
      _ = c₀ := div_mul_cancel₀ _ (by positivity)
      _ ≤ ‖(t : ℂ) + x‖ := hlow₀ x hx t ht
  · have ht_gt : T₀ < t := lt_of_not_ge ht_le
    have hx_le : ‖x‖ ≤ ‖x₀‖ + r := by
      have h1 : ‖x - x₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hx
      have h2 := norm_sub_le (x - x₀) (-x₀)
      rw [show (x - x₀) - (-x₀) = x by ring, norm_neg] at h2; linarith
    have ht_half : t / 2 ≤ t - ‖x‖ := by
      have : 2 * (‖x₀‖ + r) ≤ T₀ := le_max_right _ _
      linarith
    have htri : t - ‖x‖ ≤ ‖(t : ℂ) + x‖ := by
      have h1 := norm_sub_norm_le (t : ℂ) (-x)
      rw [sub_neg_eq_add, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht] at h1
      exact h1
    calc c * (1 + t) ≤ (1 / 4) * (2 * t) :=
        mul_le_mul (min_le_right _ _) (by linarith) (by positivity) (by norm_num)
      _ = t / 2 := by ring
      _ ≤ t - ‖x‖ := ht_half
      _ ≤ ‖(t : ℂ) + x‖ := htri

end Helpers

/-! ### Part 1: `twoPhi1Merom` Decay on the Closed Right Half-Plane -/

section RightHalfPlaneTwoPhi1

private lemma twoPhi1Merom_eq_qBorel_on_Ioi {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {a b : ℂ}
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ < 1) {t : ℝ} (ht : 0 < t) :
    qBorelMerom (q : ℂ) (twoPhi0ACoeff a b) (twoPhi0BCoeff a b) (t : ℂ) =
      twoPhi1Merom a b (q : ℂ) ((q : ℂ) * (t : ℂ)) := by
  have hne : ∀ m : ℕ, (q : ℂ) * (t : ℂ) ≠ -((q : ℂ) ^ (-(m : ℤ))) := fun m hm ↦ by
    have hre := congrArg Complex.re hm
    have hq_pos : 0 < q * t := mul_pos hq0 ht
    have hpow_neg : -q ^ (-(m : ℤ)) < 0 := neg_lt_zero.mpr (zpow_pos hq0 _)
    rw [← Complex.ofReal_mul, Complex.ofReal_re, Complex.neg_re, ← Complex.ofReal_zpow,
      Complex.ofReal_re] at hre
    linarith
  have heq := twoPhi1Merom_eq_qBorelMerom hq0 hq1 ha hb hne
  rw [mul_div_cancel_left₀ _ (q_ne_zero_hch hq0)] at heq
  exact heq.symm

private lemma uKumMeromE_eq_qLaplaceE_twoPhi1 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {a b : ℂ}
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ < 1) (x : ℂ) :
    uKumMeromE q a b x = qLaplaceE q (fun t ↦ twoPhi1Merom a b (q : ℂ) t) x := by
  rw [uKumMeromE_def, qLaplaceE_def, qLaplaceE_def]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have ht_pos : 0 < t := Set.mem_Ioi.mp ht
  have hdiv : 0 < t / q := div_pos ht_pos hq0
  have h1 := twoPhi1Merom_eq_qBorel_on_Ioi hq0 hq1 ha hb hdiv
  have hqt : (q : ℂ) * ((t / q : ℝ) : ℂ) = (t : ℂ) := by
    push_cast; exact mul_div_cancel₀ (t : ℂ) (Complex.ofReal_ne_zero.mpr hq0.ne')
  rw [hqt, show ((t / q : ℝ) : ℂ) = (t : ℂ) / (q : ℂ) by push_cast; rfl] at h1
  rw [h1]

/-- Auxiliary lemma `uKumMeromTheta_eq_qLaplaceTheta_twoPhi1` for the Cauchy–Heine proof. -/
lemma uKumMeromTheta_eq_qLaplaceTheta_twoPhi1 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {a b : ℂ}
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ < 1) (x : ℂ) :
    uKumMeromTheta q a b x = qLaplaceTheta q (fun t ↦ twoPhi1Merom a b (q : ℂ) t) x := by
  rw [uKumMeromTheta_def, qLaplaceTheta_def, qLaplaceTheta_def]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have ht_pos : 0 < t := Set.mem_Ioi.mp ht
  have hdiv : 0 < t / q := div_pos ht_pos hq0
  have h1 := twoPhi1Merom_eq_qBorel_on_Ioi hq0 hq1 ha hb hdiv
  have hqt : (q : ℂ) * ((t / q : ℝ) : ℂ) = (t : ℂ) := by
    push_cast; exact mul_div_cancel₀ (t : ℂ) (Complex.ofReal_ne_zero.mpr hq0.ne')
  rw [hqt, show ((t / q : ℝ) : ℂ) = (t : ℂ) / (q : ℂ) by push_cast; rfl] at h1
  rw [h1]

private lemma norm_one_add_ge_one_of_re_nonneg {u : ℂ} (hu : 0 ≤ u.re) :
    1 ≤ ‖1 + u‖ ∧ ‖u‖ ≤ ‖1 + u‖ := by
  have h1 : 1 ≤ (1 + u).re := by simp only [Complex.add_re, Complex.one_re]; linarith
  have hsq : ‖u‖ ^ 2 ≤ ‖1 + u‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add]
    nlinarith
  exact ⟨h1.trans (Complex.re_le_norm _), le_of_sq_le_sq hsq (norm_nonneg _)⟩

private lemma re_inv_nonneg_of_re_nonneg {u : ℂ} (hu : 0 ≤ u.re) : 0 ≤ (u⁻¹).re := by
  rw [Complex.inv_re]
  exact div_nonneg hu (Complex.normSq_nonneg u)

private lemma qPochhammerInf_neg_ne_zero_of_re_nonneg {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {s : ℂ} (hs : 0 ≤ s.re) : qPochhammerInf (-s) (q : ℂ) ≠ 0 := by
  refine TauCeti.qPochhammerInf_ne_zero (q_norm_lt_one_hch hq0 hq1) fun k hk ↦ ?_
  have hre : 0 ≤ (s * (q : ℂ) ^ k).re := by
    rw [← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero]
    exact mul_nonneg hs (pow_nonneg hq0.le k)
  have h1 : (1 : ℝ) ≤ (-s * (q : ℂ) ^ k).re := by rw [hk]; simp
  rw [neg_mul, Complex.neg_re] at h1
  linarith

private lemma twoPhi1Merom_local_dom {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (a : ℂ)
    {b : ℂ} (hb : ‖b‖ < 1) (w : ℂ) {r : ℝ} (hr0 : 0 < r)
    (hclosed : ∀ t ∈ Metric.closedBall w r ∩ {t : ℂ | 0 ≤ t.re}, 0 ≤ t.re) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ n : ℕ, ∀ t ∈ Metric.ball w r ∩ {t : ℂ | 0 ≤ t.re},
      ‖qPochhammerInf (-a * t * (q : ℂ) ^ n) (q : ℂ) /
          qPochhammerInf (-t * (q : ℂ) ^ n) (q : ℂ) * b ^ n /
          qPochhammer (q : ℂ) (q : ℂ) n‖ ≤ u n := by
  have hqnorm := q_norm_lt_one_hch hq0 hq1
  have hnorm_r : ‖q‖ < 1 := by simpa [Real.norm_of_nonneg hq0.le] using hq1
  have hqp_half : 0 < qPochhammerInf (1 / 2 : ℝ) q := by
    have hne := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hnorm_r
      (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)
    have hmul := TauCeti.multipliable_one_sub_pow_mul hnorm_r (1 / 2 : ℝ)
    have h2nn : 0 ≤ ∏' k : ℕ, (1 - q ^ (k + 1) * (1 / 2 : ℝ)) :=
      ge_of_tendsto hmul.hasProd.tendsto_prod_nat (Eventually.of_forall fun N ↦
        Finset.prod_nonneg fun k _ ↦ by
          have : q ^ (k + 1) ≤ 1 := pow_le_one₀ hq0.le hq1.le; nlinarith)
    exact (by rw [TauCeti.qPochhammerInf_def]; exact mul_nonneg (by linarith) h2nn :
      0 ≤ qPochhammerInf (1 / 2 : ℝ) q).lt_of_ne' hne
  have hinv_half : ∀ u : ℂ, ‖u‖ ≤ 1 / 2 →
      ‖(qPochhammerInf u (q : ℂ))⁻¹‖ ≤ (qPochhammerInf (1 / 2 : ℝ) q)⁻¹ := fun u hu ↦ by
    have hge : qPochhammerInf (1 / 2 : ℝ) q ≤ ‖qPochhammerInf u (q : ℂ)‖ := by
      refine le_of_tendsto_of_tendsto (TauCeti.tendsto_qPochhammer hnorm_r (1 / 2 : ℝ))
        (TauCeti.tendsto_qPochhammer hqnorm u).norm (Eventually.of_forall fun N ↦ ?_)
      dsimp only; rw [TauCeti.qPochhammer_def, TauCeti.qPochhammer_def, norm_prod]
      refine Finset.prod_le_prod₀ (fun k _ ↦ ?_) (fun k _ ↦ ?_)
      · have : q ^ k ≤ 1 := pow_le_one₀ hq0.le hq1.le; nlinarith
      · have := norm_sub_norm_le (1 : ℂ) (u * (q : ℂ) ^ k)
        rw [norm_one, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0.le] at this
        have h1 : ‖u‖ * q ^ k ≤ (1 / 2 : ℝ) * q ^ k := by gcongr
        linarith
    rw [norm_inv]; exact inv_anti₀ hqp_half hge
  obtain ⟨N₀, hN₀⟩ := exists_pow_lt_of_lt_one (by positivity : (0 : ℝ) < (1 / 2) / (‖w‖ + r + 1))
    hq1
  let Kset : Set ℂ := Metric.closedBall w r ∩ {t : ℂ | 0 ≤ t.re}
  have hK_cpt : IsCompact Kset :=
    (isCompact_closedBall w r).inter_right (isClosed_le continuous_const Complex.continuous_re)
  have hlow_head : ∀ n : ℕ, ∃ δ > (0 : ℝ), ∀ t ∈ Kset,
      δ ≤ ‖qPochhammerInf (-t * (q : ℂ) ^ n) (q : ℂ)‖ := fun n ↦ by
    by_cases hne_k : Kset.Nonempty
    · have hcont : Continuous fun t : ℂ ↦ ‖qPochhammerInf (-t * (q : ℂ) ^ n) (q : ℂ)‖ :=
        ((TauCeti.differentiable_qPochhammerInf_left hqnorm).comp
          (differentiable_id.neg.mul_const _)).continuous.norm
      have hne : ∀ t ∈ Kset, qPochhammerInf (-t * (q : ℂ) ^ n) (q : ℂ) ≠ 0 := fun t ht ↦ by
        have hre_n : 0 ≤ (t * (q : ℂ) ^ n).re := by
          rw [← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
            sub_zero]
          exact mul_nonneg (hclosed t ht) (pow_nonneg hq0.le n)
        simpa [neg_mul] using qPochhammerInf_neg_ne_zero_of_re_nonneg hq0 hq1 hre_n
      obtain ⟨t₀, ht₀_mem, ht₀⟩ := hK_cpt.exists_isMinOn hne_k hcont.continuousOn
      exact ⟨‖qPochhammerInf (-t₀ * (q : ℂ) ^ n) (q : ℂ)‖,
        norm_pos_iff.mpr (hne t₀ ht₀_mem), fun t ht ↦ ht₀ ht⟩
    · exact ⟨1, one_pos, fun t ht ↦ absurd ⟨t, ht⟩ hne_k⟩
  choose δ hδ_pos hδ_le using hlow_head
  let C_den : ℝ := (qPochhammerInf (1 / 2 : ℝ) q)⁻¹ + ∑ n ∈ Finset.range N₀, (δ n)⁻¹
  let C_num : ℝ := (1 + ‖a‖ * (‖w‖ + r)) * Real.exp (‖a‖ * (‖w‖ + r) / (1 - q))
  let u : ℕ → ℝ := fun n ↦ C_num * C_den * (‖b‖ ^ n / qPochhammer q q n)
  refine ⟨u, ?_, fun n t ht ↦ ?_⟩
  · exact (((summable_geometric_of_lt_one (norm_nonneg b) hb).mul_left
      (qPochhammerInf q q)⁻¹).of_nonneg_of_le
      (fun _ ↦ div_nonneg (pow_nonneg (norm_nonneg b) _) (qPochhammer_self_pos hq0.le hq1 _).le)
      fun n ↦ by
        rw [div_eq_mul_inv, mul_comm]
        exact mul_le_mul_of_nonneg_right
          (inv_anti₀ (qPochhammerInf_self_pos hq0.le hq1) (qPochhammer_self_inf_le hq0.le hq1 n))
          (pow_nonneg (norm_nonneg b) n)).mul_left (C_num * C_den)
  · have ht_le : ‖t‖ ≤ ‖w‖ + r := by
      have hlt : ‖t - w‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using ht.1
      have := norm_sub_le (t - w) (-w)
      rw [show (t - w) - (-w) = t by ring, norm_neg] at this; linarith
    have hnum_le : ‖qPochhammerInf (-a * t * (q : ℂ) ^ n) (q : ℂ)‖ ≤ C_num := by
      refine (TauCeti.norm_qPochhammerInf_le hqnorm _).trans ?_
      have harg : ‖-a * t * (q : ℂ) ^ n‖ ≤ ‖a‖ * (‖w‖ + r) := by
        rw [norm_mul, norm_mul, norm_neg, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0.le]
        exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hq0.le hq1.le)).trans
          (mul_le_mul_of_nonneg_left ht_le (norm_nonneg a))
      have h1 : ‖1 - -a * t * (q : ℂ) ^ n‖ ≤ 1 + ‖a‖ * (‖w‖ + r) :=
        (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
      have h2 : Real.exp (‖-a * t * (q : ℂ) ^ n‖ * q / (1 - q)) ≤
          Real.exp (‖a‖ * (‖w‖ + r) / (1 - q)) := by
        refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ (sub_pos.mpr hq1).le)
        exact (mul_le_of_le_one_right (norm_nonneg _) hq1.le).trans harg
      rw [show ‖(q : ℂ)‖ = q by simp [Real.norm_of_nonneg hq0.le], mul_comm q _]
      exact mul_le_mul h1 h2 (Real.exp_nonneg _) (by positivity)
    have hden_le : ‖(qPochhammerInf (-t * (q : ℂ) ^ n) (q : ℂ))⁻¹‖ ≤ C_den := by
      rcases lt_or_ge n N₀ with hn_lt | hn_ge
      · have hle1 := Finset.single_le_sum (f := fun m ↦ (δ m)⁻¹)
          (fun m _ ↦ inv_nonneg.mpr (hδ_pos m).le) (Finset.mem_range.mpr hn_lt)
        have hle2 := inv_anti₀ (hδ_pos n) (hδ_le n t ⟨Metric.ball_subset_closedBall ht.1, ht.2⟩)
        rw [norm_inv]; linarith [inv_nonneg.mpr hqp_half.le]
      · have harg : ‖-t * (q : ℂ) ^ n‖ ≤ 1 / 2 := by
          rw [norm_mul, norm_neg, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0.le]
          calc ‖t‖ * q ^ n ≤ (‖w‖ + r) * q ^ N₀ :=
                mul_le_mul ht_le (pow_le_pow_of_le_one hq0.le hq1.le hn_ge) (by positivity)
                  (by positivity)
            _ ≤ (‖w‖ + r + 1) * ((1 / 2) / (‖w‖ + r + 1)) :=
                mul_le_mul (by linarith) hN₀.le (by positivity) (by positivity)
            _ = 1 / 2 := by field_simp [show ‖w‖ + r + 1 ≠ 0 by positivity]
        have hle := hinv_half (-t * (q : ℂ) ^ n) harg
        have hsum_nn : 0 ≤ ∑ m ∈ Finset.range N₀, (δ m)⁻¹ :=
          Finset.sum_nonneg fun m _ ↦ inv_nonneg.mpr (hδ_pos m).le
        linarith
    have hqp_nn := (qPochhammer_self_pos hq0.le hq1 n).le
    dsimp only [u]
    rw [norm_div, norm_mul, norm_div, norm_pow, norm_qPochhammer_self_hch hq0.le hq1 n,
      div_eq_mul_inv ‖qPochhammerInf (-a * t * (q : ℂ) ^ n) (q : ℂ)‖, ← norm_inv]
    calc (‖qPochhammerInf (-a * t * (q : ℂ) ^ n) (q : ℂ)‖ *
            ‖(qPochhammerInf (-t * (q : ℂ) ^ n) (q : ℂ))⁻¹‖) * ‖b‖ ^ n / qPochhammer q q n
        ≤ (C_num * C_den) * ‖b‖ ^ n / qPochhammer q q n := by gcongr
      _ = C_num * C_den * (‖b‖ ^ n / qPochhammer q q n) := by ring

/-- Auxiliary lemma `twoPhi1Merom_differentiableOn_re_pos` for the Cauchy–Heine proof. -/
lemma twoPhi1Merom_differentiableOn_re_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (a : ℂ) {b : ℂ} (hb : ‖b‖ < 1) :
    DifferentiableOn ℂ (twoPhi1Merom a b (q : ℂ)) {t : ℂ | 0 < t.re} := by
  have hqnorm := q_norm_lt_one_hch hq0 hq1
  intro w hw
  have hw_re : 0 < w.re := hw
  set r : ℝ := w.re / 2; have hr0 : 0 < r := half_pos hw_re
  have hball_re : ∀ t ∈ Metric.ball w r, 0 ≤ t.re := fun t ht ↦ by
    have hdx : |t.re - w.re| < w.re / 2 := (Complex.abs_re_le_norm (t - w)).trans_lt
      (by simpa [Metric.mem_ball, dist_eq_norm] using ht)
    linarith [hw_re, (abs_lt.mp hdx).1]
  obtain ⟨u, hsum_u, hM⟩ := twoPhi1Merom_local_dom hq0 hq1 a hb w hr0 fun _ ht ↦ ht.2
  let term : ℕ → ℂ → ℂ := fun n t ↦
    qPochhammerInf (-a * t * (q : ℂ) ^ n) (q : ℂ) / qPochhammerInf (-t * (q : ℂ) ^ n) (q : ℂ) *
      b ^ n / qPochhammer (q : ℂ) (q : ℂ) n
  have hterm_diff : ∀ n : ℕ, DifferentiableOn ℂ (term n) (Metric.ball w r) := fun n ↦
    ((((TauCeti.differentiable_qPochhammerInf_left hqnorm).comp
      (((differentiable_const (-a)).mul differentiable_id).mul_const _)).differentiableOn.div
      ((TauCeti.differentiable_qPochhammerInf_left hqnorm).comp
        (differentiable_id.neg.mul_const _)).differentiableOn fun t ht ↦ by
        have hre_n : 0 ≤ (t * (q : ℂ) ^ n).re := by
          rw [← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
            sub_zero]
          exact mul_nonneg (hball_re t ht) (pow_nonneg hq0.le n)
        simpa [neg_mul] using qPochhammerInf_neg_ne_zero_of_re_nonneg hq0 hq1 hre_n).mul_const
      _).div_const _
  have hdiff_sum := differentiableOn_tsum_of_summable_norm hsum_u hterm_diff Metric.isOpen_ball
    fun n t ht ↦ hM n t ⟨ht, hball_re t ht⟩
  have hball_diff : DifferentiableOn ℂ (twoPhi1Merom a b (q : ℂ)) (Metric.ball w r) :=
    ((differentiableOn_const (qPochhammerInf b (q : ℂ))).mul hdiff_sum).congr fun t _ ↦ by
      dsimp only [Pi.mul_apply, term]; rw [twoPhi1Merom_def]
  exact (hball_diff.differentiableAt (Metric.isOpen_ball.mem_nhds
    (Metric.mem_ball_self hr0))).differentiableWithinAt

/-- Auxiliary lemma `twoPhi1Merom_continuousOn_re_nonneg` for the Cauchy–Heine proof. -/
lemma twoPhi1Merom_continuousOn_re_nonneg {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (a : ℂ) {b : ℂ} (hb : ‖b‖ < 1) :
    ContinuousOn (twoPhi1Merom a b (q : ℂ)) {t : ℂ | 0 ≤ t.re} := by
  have hqnorm := q_norm_lt_one_hch hq0 hq1
  intro w hw
  obtain ⟨u, hsum_u, hM⟩ := twoPhi1Merom_local_dom hq0 hq1 a hb w one_pos fun _ ht ↦ ht.2
  let term : ℕ → ℂ → ℂ := fun n t ↦
    qPochhammerInf (-a * t * (q : ℂ) ^ n) (q : ℂ) / qPochhammerInf (-t * (q : ℂ) ^ n) (q : ℂ) *
      b ^ n / qPochhammer (q : ℂ) (q : ℂ) n
  let S : Set ℂ := Metric.ball w 1 ∩ {t : ℂ | 0 ≤ t.re}
  have hterm_cont : ∀ n : ℕ, ContinuousOn (term n) S := fun n ↦
    ((((TauCeti.differentiable_qPochhammerInf_left hqnorm).comp
      (((differentiable_const (-a)).mul differentiable_id).mul_const _)).continuous.continuousOn.div
      ((TauCeti.differentiable_qPochhammerInf_left hqnorm).comp
        (differentiable_id.neg.mul_const _)).continuous.continuousOn fun t ht ↦ by
        have hre_n : 0 ≤ (t * (q : ℂ) ^ n).re := by
          rw [← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
            sub_zero]
          exact mul_nonneg ht.2 (pow_nonneg hq0.le n)
        simpa [neg_mul] using qPochhammerInf_neg_ne_zero_of_re_nonneg hq0 hq1 hre_n).mul_const
      _).div_const _
  have hcont_S : ContinuousOn (twoPhi1Merom a b (q : ℂ)) S :=
    ((continuousOn_const (c := qPochhammerInf b (q : ℂ))).mul
      (continuousOn_tsum hterm_cont hsum_u hM)).congr fun t _ ↦ by
      dsimp only [Pi.mul_apply, term]; rw [twoPhi1Merom_def]
  have hmem : S ∈ 𝓝[{t : ℂ | 0 ≤ t.re}] w := by
    rw [show S = {t : ℂ | 0 ≤ t.re} ∩ Metric.ball w 1 from Set.inter_comm _ _]
    exact inter_mem_nhdsWithin _ (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))
  exact (hcont_S.continuousWithinAt ⟨Metric.mem_ball_self zero_lt_one, hw⟩).mono_of_mem_nhdsWithin
    hmem

/-- Auxiliary lemma `aestronglyMeasurable_twoPhi1Merom_ray` for the Cauchy–Heine proof. -/
lemma aestronglyMeasurable_twoPhi1Merom_ray {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (a : ℂ) {b : ℂ} (hb : ‖b‖ < 1) {e : ℂ} (he : 0 ≤ e.re) :
    AEStronglyMeasurable (fun s : ℝ ↦ twoPhi1Merom a b (q : ℂ) ((s : ℂ) * e))
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
  have hcont : ContinuousOn (fun s : ℝ ↦ twoPhi1Merom a b (q : ℂ) ((s : ℂ) * e))
      (Set.Ioi (0 : ℝ)) :=
    (twoPhi1Merom_continuousOn_re_nonneg hq0 hq1 a hb).comp
      (Complex.continuous_ofReal.continuousOn.mul continuousOn_const) fun s hs ↦ by
      have hs_pos : 0 < s := Set.mem_Ioi.mp hs
      change 0 ≤ ((s : ℂ) * e).re
      rw [Complex.re_ofReal_mul]
      exact mul_nonneg hs_pos.le he
  exact hcont.aestronglyMeasurable measurableSet_Ioi

private lemma norm_qPochhammerInf_ratio_le_of_re_nonneg {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {a : ℂ} (ha : ‖a‖ < 1) :
    ∃ C_rat > (0 : ℝ), ∀ s : ℂ, 0 ≤ s.re →
      ‖qPochhammerInf (-a * s) (q : ℂ) / qPochhammerInf (-s) (q : ℂ)‖ ≤ C_rat := by
  have hqnorm := q_norm_lt_one_hch hq0 hq1
  have h1a : 0 < 1 - ‖a‖ := sub_pos.mpr ha
  obtain ⟨K₀, hK₀⟩ := exists_pow_lt_of_lt_one (by positivity : (0 : ℝ) < (1 - ‖a‖) / 4) hq1
  let C_rat : ℝ := (2 : ℝ) ^ K₀ * Real.exp (2 / (1 - q))
  refine ⟨C_rat, by positivity, fun s hs_re ↦ ?_⟩
  have hden_ne_all : ∀ k : ℕ, 1 + s * (q : ℂ) ^ k ≠ 0 := fun k hk ↦ by
    have hre : 0 ≤ (s * (q : ℂ) ^ k).re := by
      rw [← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        sub_zero]
      exact mul_nonneg hs_re (pow_nonneg hq0.le k)
    have h1 := (norm_one_add_ge_one_of_re_nonneg hre).1
    rw [hk, norm_zero] at h1; linarith
  have hden_ne : qPochhammerInf (-s) (q : ℂ) ≠ 0 :=
    qPochhammerInf_neg_ne_zero_of_re_nonneg hq0 hq1 hs_re
  have hlim : Tendsto (fun N : ℕ ↦
      ‖qPochhammer (-a * s) (q : ℂ) N‖ / ‖qPochhammer (-s) (q : ℂ) N‖) atTop
      (𝓝 ‖qPochhammerInf (-a * s) (q : ℂ) / qPochhammerInf (-s) (q : ℂ)‖) := by
    rw [norm_div]
    exact (TauCeti.tendsto_qPochhammer hqnorm (-a * s)).norm.div
      (TauCeti.tendsto_qPochhammer hqnorm (-s)).norm (norm_ne_zero_iff.mpr hden_ne)
  refine le_of_tendsto hlim (Eventually.of_forall fun N ↦ ?_)
  have hN_pos : 0 < ‖qPochhammer (-s) (q : ℂ) N‖ := by
    rw [TauCeti.qPochhammer_def, norm_prod]
    exact Finset.prod_pos fun k _ ↦ norm_pos_iff.mpr (by
      have h := hden_ne_all k; simpa [sub_eq_add_neg, neg_mul] using h)
  rw [TauCeti.qPochhammer_def, TauCeti.qPochhammer_def, norm_prod, norm_prod,
    ← Finset.prod_div_distrib]
  have hfac_re : ∀ k : ℕ, 0 ≤ (s * (q : ℂ) ^ k).re := fun k ↦ by
    rw [← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero]
    exact mul_nonneg hs_re (pow_nonneg hq0.le k)
  have hfac_norm : ∀ k : ℕ,
      ‖1 - -a * s * (q : ℂ) ^ k‖ / ‖1 - -s * (q : ℂ) ^ k‖ ≤ 2 := fun k ↦ by
    rw [show 1 - -a * s * (q : ℂ) ^ k = 1 + a * (s * (q : ℂ) ^ k) by ring,
      show 1 - -s * (q : ℂ) ^ k = 1 + (s * (q : ℂ) ^ k) by ring]
    obtain ⟨hge1, hle_u⟩ := norm_one_add_ge_one_of_re_nonneg (hfac_re k)
    have hnum : ‖1 + a * (s * (q : ℂ) ^ k)‖ ≤ 1 + ‖s * (q : ℂ) ^ k‖ :=
      (norm_add_le _ _).trans (by
        rw [norm_one, norm_mul]
        linarith [mul_le_of_le_one_left (norm_nonneg (s * (q : ℂ) ^ k)) ha.le])
    exact div_le_of_le_mul₀ (by positivity) (by positivity) (by linarith)
  have hfac_small : ∀ k : ℕ, ‖s‖ * q ^ k ≤ 1 / 2 →
      ‖1 - -a * s * (q : ℂ) ^ k‖ / ‖1 - -s * (q : ℂ) ^ k‖ ≤
        Real.exp (4 * (‖s‖ * q ^ k)) := fun k hk ↦ by
    set u : ℂ := s * (q : ℂ) ^ k
    have hu_norm : ‖u‖ = ‖s‖ * q ^ k := by
      simp [u, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0.le]
    rw [show 1 - -a * s * (q : ℂ) ^ k = 1 + a * u by dsimp [u]; ring,
      show 1 - -s * (q : ℂ) ^ k = 1 + u by dsimp [u]; ring]
    have h1 : 1 - ‖u‖ ≤ ‖1 + u‖ := by
      have := norm_sub_norm_le 1 (-u); simpa [sub_neg_eq_add] using this
    have h1_pos : 0 < 1 - ‖u‖ := by linarith [hu_norm ▸ hk]
    have hnum : ‖1 + a * u‖ ≤ 1 + ‖u‖ := (norm_add_le _ _).trans (by
      rw [norm_one, norm_mul]
      linarith [mul_le_of_le_one_left (norm_nonneg u) ha.le])
    have hdiv : ‖1 + a * u‖ / ‖1 + u‖ ≤ (1 + ‖u‖) / (1 - ‖u‖) :=
      div_le_div₀ (by positivity) hnum h1_pos h1
    have hlin : (1 + ‖u‖) / (1 - ‖u‖) ≤ 1 + 4 * ‖u‖ := by
      rw [div_le_iff₀ h1_pos]; nlinarith [hu_norm ▸ hk, norm_nonneg u]
    exact (hdiv.trans hlin).trans ((Real.add_one_le_exp (4 * ‖u‖)).trans_eq' (by ring) |>.trans_eq
      (by rw [hu_norm]))
  have hfac_large : ∀ k : ℕ, 2 / (1 - ‖a‖) ≤ ‖s‖ * q ^ k →
      ‖1 - -a * s * (q : ℂ) ^ k‖ / ‖1 - -s * (q : ℂ) ^ k‖ ≤ 1 := fun k hk ↦ by
    set u : ℂ := s * (q : ℂ) ^ k
    have hu_norm : ‖u‖ = ‖s‖ * q ^ k := by
      simp [u, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0.le]
    have hu_ge2 : 2 ≤ ‖u‖ := by
      have : 2 ≤ 2 / (1 - ‖a‖) := le_div_self (by norm_num) h1a (by linarith [norm_nonneg a])
      linarith [hu_norm ▸ hk]
    rw [show 1 - -a * s * (q : ℂ) ^ k = 1 + a * u by dsimp [u]; ring,
      show 1 - -s * (q : ℂ) ^ k = 1 + u by dsimp [u]; ring]
    have hnum : ‖1 + a * u‖ ≤ 1 + ‖a‖ * ‖u‖ :=
      (norm_add_le _ _).trans (by rw [norm_one, norm_mul])
    have hden : ‖u‖ - 1 ≤ ‖1 + u‖ := by
      have := norm_sub_norm_le u (-1); simpa [add_comm] using this
    have hle : 1 + ‖a‖ * ‖u‖ ≤ ‖u‖ - 1 := by
      rw [← hu_norm] at hk
      have hmul : 2 ≤ ‖u‖ * (1 - ‖a‖) := (div_le_iff₀ h1a).mp hk
      linarith
    exact div_le_one_of_le₀ (hnum.trans (hle.trans hden)) (norm_nonneg _)
  let P_mid := (Finset.range N).filter fun k ↦ 1 / 2 < ‖s‖ * q ^ k ∧ ‖s‖ * q ^ k < 2 / (1 - ‖a‖)
  let P_sm := (Finset.range N).filter fun k ↦ ‖s‖ * q ^ k ≤ 1 / 2
  have hfac_split : ∀ k ∈ Finset.range N,
      ‖1 - -a * s * (q : ℂ) ^ k‖ / ‖1 - -s * (q : ℂ) ^ k‖ ≤
        (if k ∈ P_mid then (2 : ℝ) else 1) *
          (if k ∈ P_sm then Real.exp (4 * (‖s‖ * q ^ k)) else 1) := fun k hk ↦ by
    rcases le_or_gt (‖s‖ * q ^ k) (1 / 2) with h1 | h1
    · have hm : k ∉ P_mid := fun h ↦ absurd (Finset.mem_filter.mp h).2.1 (not_lt.mpr h1)
      have hs : k ∈ P_sm := Finset.mem_filter.mpr ⟨hk, h1⟩
      simp only [hm, ↓reduceIte, hs, one_mul]
      exact hfac_small k h1
    · have hs : k ∉ P_sm := fun h ↦ absurd (Finset.mem_filter.mp h).2 (not_le.mpr h1)
      rcases lt_or_ge (‖s‖ * q ^ k) (2 / (1 - ‖a‖)) with h2 | h2
      · have hm : k ∈ P_mid := Finset.mem_filter.mpr ⟨hk, h1, h2⟩
        simp only [hm, ↓reduceIte, hs, mul_one]
        exact hfac_norm k
      · have hm : k ∉ P_mid := fun h ↦ absurd (Finset.mem_filter.mp h).2.2 (not_lt.mpr h2)
        simp only [hm, ↓reduceIte, hs, mul_one]
        exact hfac_large k h2
  have hprod_le :
      ∏ k ∈ Finset.range N, ‖1 - -a * s * (q : ℂ) ^ k‖ / ‖1 - -s * (q : ℂ) ^ k‖ ≤
        (∏ k ∈ Finset.range N, (if k ∈ P_mid then (2 : ℝ) else 1)) *
          (∏ k ∈ Finset.range N, (if k ∈ P_sm then Real.exp (4 * (‖s‖ * q ^ k)) else 1)) := by
    rw [← Finset.prod_mul_distrib]
    gcongr with k hk
    exact hfac_split k hk
  have hmid_bd : (∏ k ∈ Finset.range N, (if k ∈ P_mid then (2 : ℝ) else 1)) ≤ (2 : ℝ) ^ K₀ := by
    have hpeq :
        (∏ k ∈ Finset.range N, (if k ∈ P_mid then (2 : ℝ) else 1)) = (2 : ℝ) ^ P_mid.card := by
      rw [← Finset.prod_filter (p := (· ∈ P_mid)),
        Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (Finset.filter_subset _ _)]
      simp [P_mid]
    rw [hpeq]
    refine pow_le_pow_right₀ (by norm_num) ?_
    by_cases hne : P_mid.Nonempty
    · let k₀ := P_mid.min' hne
      have hk₀_mem := P_mid.min'_mem hne
      have hk₀_hi : ‖s‖ * q ^ k₀ < 2 / (1 - ‖a‖) := (Finset.mem_filter.mp hk₀_mem).2.2
      have hsub : P_mid ⊆ Finset.Ico k₀ (k₀ + K₀) := fun k hk ↦ by
        refine Finset.mem_Ico.mpr ⟨P_mid.min'_le k hk, ?_⟩
        by_contra hge; push Not at hge
        have hk_lo : 1 / 2 < ‖s‖ * q ^ k := (Finset.mem_filter.mp hk).2.1
        have hq_pow : q ^ k ≤ q ^ k₀ * q ^ K₀ := by
          rw [← pow_add]; exact pow_le_pow_of_le_one hq0.le hq1.le hge
        have hmul : ‖s‖ * q ^ k < 1 / 2 := calc
          ‖s‖ * q ^ k ≤ (‖s‖ * q ^ k₀) * q ^ K₀ := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hq_pow (norm_nonneg _)
          _ < (2 / (1 - ‖a‖)) * ((1 - ‖a‖) / 4) :=
            mul_lt_mul' hk₀_hi.le hK₀ (pow_nonneg hq0.le _) (by positivity)
          _ = 1 / 2 := by field_simp [h1a.ne']; ring
        linarith
      exact (Finset.card_le_card hsub).trans (by simp)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _
  have hsm_bd : (∏ k ∈ Finset.range N, (if k ∈ P_sm then Real.exp (4 * (‖s‖ * q ^ k)) else 1)) ≤
      Real.exp (2 / (1 - q)) := by
    have hpeq : (∏ k ∈ Finset.range N, (if k ∈ P_sm then Real.exp (4 * (‖s‖ * q ^ k)) else 1)) =
        Real.exp (∑ k ∈ P_sm, 4 * (‖s‖ * q ^ k)) := by
      rw [← Finset.prod_filter (p := (· ∈ P_sm)), Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr (Finset.filter_subset _ _), Real.exp_sum]
    rw [hpeq, Real.exp_le_exp]
    by_cases hne : P_sm.Nonempty
    · let m₀ := P_sm.min' hne
      have hm₀_mem := P_sm.min'_mem hne
      have hm₀_le : ‖s‖ * q ^ m₀ ≤ 1 / 2 := (Finset.mem_filter.mp hm₀_mem).2
      have hterm : ∀ k ∈ P_sm, 4 * (‖s‖ * q ^ k) ≤ 2 * q ^ (k - m₀) := fun k hk ↦ by
        have hmk : m₀ ≤ k := P_sm.min'_le k hk
        have hqk : q ^ k = q ^ m₀ * q ^ (k - m₀) := by rw [← pow_add, Nat.add_sub_of_le hmk]
        calc 4 * (‖s‖ * q ^ k) = 4 * (‖s‖ * q ^ m₀) * q ^ (k - m₀) := by rw [hqk]; ring
          _ ≤ 4 * (1 / 2) * q ^ (k - m₀) := by gcongr
          _ = 2 * q ^ (k - m₀) := by ring
      calc ∑ k ∈ P_sm, 4 * (‖s‖ * q ^ k)
          ≤ ∑ k ∈ P_sm, 2 * q ^ (k - m₀) := Finset.sum_le_sum hterm
        _ ≤ ∑ j ∈ Finset.range N, 2 * q ^ j := by
            have hinj : ∀ k₁ ∈ P_sm, ∀ k₂ ∈ P_sm, k₁ - m₀ = k₂ - m₀ → k₁ = k₂ :=
              fun k₁ hk₁ k₂ hk₂ heq ↦ by
                have h1 := P_sm.min'_le k₁ hk₁; have h2 := P_sm.min'_le k₂ hk₂; omega
            rw [← Finset.sum_image (f := fun j : ℕ ↦ 2 * q ^ j) (g := fun k ↦ k - m₀) hinj]
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
            intro j hj; rcases Finset.mem_image.mp hj with ⟨k, hk, rfl⟩
            have hlt : k < N := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
            exact Finset.mem_range.mpr (by omega)
        _ ≤ 2 / (1 - q) := by
            rw [← Finset.mul_sum, geom_sum_eq hq1.ne]
            have h1q : 0 < 1 - q := sub_pos.mpr hq1
            calc 2 * ((q ^ N - 1) / (q - 1)) = 2 * (1 - q ^ N) / (1 - q) := by
                  field_simp [h1q.ne, sub_ne_zero.mpr hq1.ne]; ring
              _ ≤ 2 / (1 - q) := by gcongr; linarith [pow_nonneg hq0.le N]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      exact div_nonneg (by norm_num) (sub_pos.mpr hq1).le
  exact hprod_le.trans (mul_le_mul hmid_bd hsm_bd (by positivity) (by positivity))

/-- Auxiliary lemma `norm_twoPhi1Merom_le_const_of_re_nonneg` for the Cauchy–Heine proof. -/
lemma norm_twoPhi1Merom_le_const_of_re_nonneg {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    ∃ C > (0 : ℝ), ∀ {t : ℂ}, 0 ≤ t.re → ‖twoPhi1Merom a b (q : ℂ) t‖ ≤ C := by
  obtain ⟨C_rat, hCrat_pos, hCrat⟩ := norm_qPochhammerInf_ratio_le_of_re_nonneg hq0 hq1 ha
  have hsum : Summable fun n : ℕ ↦ ‖b‖ ^ n / qPochhammer q q n :=
    ((summable_geometric_of_lt_one (norm_nonneg b) hb).mul_left
      (qPochhammerInf q q)⁻¹).of_nonneg_of_le (fun _ ↦ div_nonneg (pow_nonneg (norm_nonneg b) _)
      (qPochhammer_self_pos hq0.le hq1 _).le) fun n ↦ by
      rw [div_eq_mul_inv, mul_comm]
      exact mul_le_mul_of_nonneg_right
        (inv_anti₀ (qPochhammerInf_self_pos hq0.le hq1) (qPochhammer_self_inf_le hq0.le hq1 n))
        (pow_nonneg (norm_nonneg b) n)
  let C := ‖qPochhammerInf b (q : ℂ)‖ * C_rat * (∑' n : ℕ, ‖b‖ ^ n / qPochhammer q q n) + 1
  have hC_pos : 0 < C := by
    have h1 : 0 ≤ ‖qPochhammerInf b (q : ℂ)‖ * C_rat *
        (∑' n : ℕ, ‖b‖ ^ n / qPochhammer q q n) :=
      mul_nonneg (mul_nonneg (norm_nonneg _) hCrat_pos.le)
        (tsum_nonneg fun n ↦ div_nonneg (pow_nonneg (norm_nonneg b) n)
          (qPochhammer_self_pos hq0.le hq1 n).le)
    dsimp only [C]; linarith
  refine ⟨C, hC_pos, fun {t} ht_re ↦ ?_⟩
  have hbd : ∀ n : ℕ, ‖(qPochhammerInf (-a * t * (q : ℂ) ^ n) (q : ℂ) /
        qPochhammerInf (-t * (q : ℂ) ^ n) (q : ℂ)) *
        b ^ n / qPochhammer (q : ℂ) (q : ℂ) n‖ ≤ C_rat * (‖b‖ ^ n / qPochhammer q q n) := fun n ↦ by
    have hre_n : 0 ≤ (t * (q : ℂ) ^ n).re := by
      rw [← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        sub_zero]
      exact mul_nonneg ht_re (pow_nonneg hq0.le n)
    have hrat := hCrat (t * (q : ℂ) ^ n) hre_n
    rw [show -a * t * (q : ℂ) ^ n = -a * (t * (q : ℂ) ^ n) by ring,
      show -t * (q : ℂ) ^ n = -(t * (q : ℂ) ^ n) by ring,
      norm_div, norm_mul, norm_pow, norm_qPochhammer_self_hch hq0.le hq1 n, mul_div_assoc']
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hrat (pow_nonneg (norm_nonneg b) n))
      (qPochhammer_self_pos hq0.le hq1 n).le
  have hterm_sum := (hsum.mul_left C_rat).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbd
  rw [twoPhi1Merom_def, norm_mul]
  calc ‖qPochhammerInf b (q : ℂ)‖ * ‖∑' n : ℕ, _‖
      ≤ ‖qPochhammerInf b (q : ℂ)‖ * ∑' n : ℕ, ‖_‖ :=
        mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hterm_sum) (norm_nonneg _)
    _ ≤ ‖qPochhammerInf b (q : ℂ)‖ * ∑' n : ℕ, C_rat * (‖b‖ ^ n / qPochhammer q q n) :=
        mul_le_mul_of_nonneg_left (hterm_sum.tsum_le_tsum hbd (hsum.mul_left C_rat))
          (norm_nonneg _)
    _ = ‖qPochhammerInf b (q : ℂ)‖ * C_rat * ∑' n : ℕ, ‖b‖ ^ n / qPochhammer q q n := by
        rw [tsum_mul_left]; ring
    _ ≤ C := by dsimp only [C]; linarith

end RightHalfPlaneTwoPhi1

/-- Auxiliary lemma `norm_twoPhi1Merom_le_rpow_of_re_nonneg` for the Cauchy–Heine proof. -/
lemma norm_twoPhi1Merom_le_rpow_of_re_nonneg {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    ∃ C > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ t : ℂ, 0 ≤ t.re →
      ‖twoPhi1Merom a b (q : ℂ) t‖ ≤ C * (1 + ‖t‖) ^ (-ε) := by
  have hqnorm := q_norm_lt_one_hch hq0 hq1
  have hq_ne := q_ne_zero_hch hq0
  obtain ⟨C₀, hC₀, hC₀_bd⟩ := norm_twoPhi1Merom_le_const_of_re_nonneg hq0 hq1 ha hb
  obtain ⟨C_rat, hCrat, hCrat_bd⟩ := norm_qPochhammerInf_ratio_le_of_re_nonneg hq0 hq1 ha
  let r₁ : ℝ := (1 + ‖a‖) / 2
  have hr₁_pos : 0 < r₁ := by positivity
  have hr₁_lt : r₁ < 1 := by dsimp [r₁]; linarith
  obtain ⟨J, hJ⟩ := exists_pow_lt_of_lt_one (by linarith : 0 < (1 - ‖a‖) / 2) hq1
  let β : ℝ := Real.sqrt ‖b‖
  have hβ_nn : 0 ≤ β := Real.sqrt_nonneg _
  have hβ_lt : β < 1 := (Real.sqrt_lt' (by positivity : (0 : ℝ) < 1)).mpr (by simpa using hb)
  have hβ_sq : β ^ 2 = ‖b‖ := Real.sq_sqrt (norm_nonneg b)
  let ρ : ℝ := max r₁ β
  have hρ_pos : 0 < ρ := lt_max_iff.mpr (Or.inl hr₁_pos)
  have hρ_lt : ρ < 1 := max_lt hr₁_lt hβ_lt
  have hlogq : Real.log q < 0 := Real.log_neg hq0 hq1
  let ε : ℝ := -Real.log ρ / -Real.log q
  have hε_pos : 0 < ε := div_pos (neg_pos.mpr (Real.log_neg hρ_pos hρ_lt)) (neg_pos.mpr hlogq)
  have hsum_β : Summable fun n : ℕ ↦ β ^ n / qPochhammer q q n :=
    ((summable_geometric_of_lt_one hβ_nn hβ_lt).mul_left (qPochhammerInf q q)⁻¹).of_nonneg_of_le
      (fun _ ↦ div_nonneg (pow_nonneg hβ_nn _) (qPochhammer_self_pos hq0.le hq1 _).le) fun n ↦ by
      rw [div_eq_mul_inv, mul_comm]
      exact mul_le_mul_of_nonneg_right
        (inv_anti₀ (qPochhammerInf_self_pos hq0.le hq1) (qPochhammer_self_inf_le hq0.le hq1 n))
        (pow_nonneg hβ_nn n)
  have hshift_bd : ∀ (u : ℂ) (m : ℕ), 0 ≤ u.re → 1 ≤ ‖u‖ →
      ‖qPochhammerInf (-a * (u * (q : ℂ) ^ (-(m : ℤ)))) (q : ℂ) /
          qPochhammerInf (-(u * (q : ℂ) ^ (-(m : ℤ)))) (q : ℂ)‖ ≤
        C_rat * (2 / r₁) ^ J * r₁ ^ m := fun u m hu_re hu1 ↦ by
    have hu_ne : u ≠ 0 := norm_pos_iff.mp (by linarith)
    have hm_shift : ∀ w : ℂ, qPochhammerInf (w * (q : ℂ) ^ (-(m : ℤ))) (q : ℂ) =
        (∏ j ∈ Finset.range m, (1 - w * (q : ℂ) ^ (-((j + 1 : ℕ) : ℤ)))) *
          qPochhammerInf w (q : ℂ) := fun w ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        have hstep := TauCeti.qPochhammerInf_eq_mul_shift hqnorm
          (w * (q : ℂ) ^ (-((m + 1 : ℕ) : ℤ)))
        have hexp : w * (q : ℂ) ^ (-((m + 1 : ℕ) : ℤ)) * (q : ℂ) = w * (q : ℂ) ^ (-(m : ℤ)) := by
          rw [Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ hq_ne, zpow_neg_one]
          field_simp [hq_ne]
        rw [hexp] at hstep; rw [hstep, ih, Finset.prod_range_succ]; ring
    have hnum_eq : -a * (u * (q : ℂ) ^ (-(m : ℤ))) = (-a * u) * (q : ℂ) ^ (-(m : ℤ)) := by ring
    have hden_eq : -(u * (q : ℂ) ^ (-(m : ℤ))) = (-u) * (q : ℂ) ^ (-(m : ℤ)) := by ring
    rw [hnum_eq, hden_eq, hm_shift (-a * u), hm_shift (-u), mul_div_mul_comm, norm_mul]
    have hrat := hCrat_bd u hu_re
    have hprod_eq : (∏ j ∈ Finset.range m,
          (1 - -a * u * (q : ℂ) ^ (-((j + 1 : ℕ) : ℤ)))) /
        (∏ j ∈ Finset.range m, (1 - -u * (q : ℂ) ^ (-((j + 1 : ℕ) : ℤ)))) =
        ∏ j ∈ Finset.range m,
          ((1 + a * u * (q : ℂ) ^ (-((j + 1 : ℕ) : ℤ))) /
            (1 + u * (q : ℂ) ^ (-((j + 1 : ℕ) : ℤ)))) := by
      rw [← Finset.prod_div_distrib]; exact Finset.prod_congr rfl fun j _ ↦ by ring_nf
    rw [hprod_eq, norm_prod]
    have hfac : ∀ j ∈ Finset.range m,
        ‖(1 + a * u * (q : ℂ) ^ (-((j + 1 : ℕ) : ℤ))) /
          (1 + u * (q : ℂ) ^ (-((j + 1 : ℕ) : ℤ)))‖ ≤
          (if j < J then 2 / r₁ else 1) * r₁ := fun j _ ↦ by
      by_cases hj : j < J
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj h), div_mul_cancel₀ _ hr₁_pos.ne']
        have hre_j : 0 ≤ (u * (q : ℂ) ^ (-((j + 1 : ℕ) : ℤ))).re := by
          rw [← Complex.ofReal_zpow, Complex.re_mul_ofReal]
          exact mul_nonneg hu_re (zpow_nonneg hq0.le _)
        obtain ⟨h1, h2⟩ := norm_one_add_ge_one_of_re_nonneg hre_j
        have hnum : ‖1 + a * u * (q : ℂ) ^ (-((j + 1 : ℕ) : ℤ))‖ ≤
            1 + ‖u * (q : ℂ) ^ (-((j + 1 : ℕ) : ℤ))‖ :=
          (norm_add_le _ _).trans (by
            rw [norm_one, mul_assoc, norm_mul]
            linarith [mul_le_of_le_one_left (norm_nonneg (u * (q : ℂ) ^ (-((j + 1 : ℕ) : ℤ))))
              ha.le])
        rw [norm_div]
        exact div_le_of_le_mul₀ (by positivity) (by positivity) (by linarith)
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj), one_mul]
        push Not at hj
        have huq_ne : u * (q : ℂ) ^ (-((j + 1 : ℕ) : ℤ)) ≠ 0 :=
          mul_ne_zero hu_ne (zpow_ne_zero _ hq_ne)
        have hrat_eq : (1 + a * u * (q : ℂ) ^ (-((j + 1 : ℕ) : ℤ))) /
              (1 + u * (q : ℂ) ^ (-((j + 1 : ℕ) : ℤ))) =
            (a + (q : ℂ) ^ (j + 1) / u) / (1 + (q : ℂ) ^ (j + 1) / u) := by
          field_simp [huq_ne, hu_ne]
          rw [zpow_neg, zpow_natCast]; field_simp [pow_ne_zero (j + 1) hq_ne]; ring
        have hre_div : 0 ≤ ((q : ℂ) ^ (j + 1) / u).re := by
          rw [div_eq_mul_inv, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
          exact mul_nonneg (pow_nonneg hq0.le _) (re_inv_nonneg_of_re_nonneg hu_re)
        have hden : 1 ≤ ‖1 + (q : ℂ) ^ (j + 1) / u‖ :=
          (norm_one_add_ge_one_of_re_nonneg hre_div).1
        have hnum : ‖a + (q : ℂ) ^ (j + 1) / u‖ ≤ r₁ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0.le]
          have hqd : q ^ (j + 1) / ‖u‖ ≤ q ^ J / 1 :=
            div_le_div₀ (pow_nonneg hq0.le _) (pow_le_pow_of_le_one hq0.le hq1.le (by omega))
              one_pos hu1
          dsimp [r₁]; linarith
        rw [hrat_eq, norm_div]; exact (div_le_self (norm_nonneg _) hden).trans hnum
    have hprod_le : (∏ j ∈ Finset.range m, ‖(1 + a * u * (q : ℂ) ^ (-((j + 1 : ℕ) : ℤ))) /
          (1 + u * (q : ℂ) ^ (-((j + 1 : ℕ) : ℤ)))‖) ≤ (2 / r₁) ^ J * r₁ ^ m := by
      refine (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) hfac).trans ?_
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
      have h2r : 1 ≤ 2 / r₁ := by rw [one_le_div hr₁_pos]; linarith
      have hleft : (∏ j ∈ Finset.range m, if j < J then 2 / r₁ else 1) ≤ (2 / r₁) ^ J := by
        rw [show (∏ j ∈ Finset.range m, if j < J then 2 / r₁ else 1) =
            (2 / r₁) ^ ((Finset.range m).filter (· < J)).card by
          rw [← Finset.prod_filter (p := (· < J)), Finset.prod_const]]
        exact pow_le_pow_right₀ h2r
          ((Finset.card_le_card fun x hx ↦
            Finset.mem_range.mpr (Finset.mem_filter.mp hx).2).trans (Finset.card_range J).le)
      exact mul_le_mul_of_nonneg_right hleft (by positivity)
    calc (∏ j ∈ Finset.range m, ‖_‖) *
          ‖qPochhammerInf (-a * u) (q : ℂ) / qPochhammerInf (-u) (q : ℂ)‖
        ≤ ((2 / r₁) ^ J * r₁ ^ m) * C_rat :=
          mul_le_mul hprod_le hrat (norm_nonneg _) (by positivity)
      _ = C_rat * (2 / r₁) ^ J * r₁ ^ m := by ring
  let C_inf : ℝ := ‖qPochhammerInf b (q : ℂ)‖ * (C_rat * (2 / r₁) ^ J) *
    ∑' n : ℕ, β ^ n / qPochhammer q q n
  have hCinf_nn : 0 ≤ C_inf := mul_nonneg (mul_nonneg (norm_nonneg _) (by positivity))
    (tsum_nonneg fun n ↦ div_nonneg (pow_nonneg hβ_nn n) (qPochhammer_self_pos hq0.le hq1 n).le)
  let C_tot : ℝ := max (C₀ * (2 : ℝ) ^ ε) (C_inf * (2 / q) ^ ε) + 1
  refine ⟨C_tot, by positivity, ε, hε_pos, fun t ht_re ↦ ?_⟩
  rcases lt_or_ge ‖t‖ 1 with ht1 | ht1
  · calc ‖twoPhi1Merom a b (q : ℂ) t‖ ≤ C₀ := hC₀_bd ht_re
      _ = (C₀ * (2 : ℝ) ^ ε) * (2 : ℝ) ^ (-ε) := by
          rw [mul_assoc, ← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero, mul_one]
      _ ≤ C_tot * (1 + ‖t‖) ^ (-ε) := by
          refine mul_le_mul ?_ (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith)
            (by linarith)) (by positivity) (by positivity)
          dsimp [C_tot]; linarith [le_max_left (C₀ * (2 : ℝ) ^ ε) (C_inf * (2 / q) ^ ε)]
  · have ht_pos : 0 < ‖t‖ := by linarith
    let k : ℕ := Nat.floor (Real.log ‖t‖ / (-Real.log q))
    let s : ℝ := ‖t‖ * q ^ k
    have hs_ge1 : 1 ≤ s := by
      have hk_le := Nat.floor_le (div_nonneg (Real.log_nonneg ht1) (neg_pos.mpr hlogq).le)
      have hlog_s : 0 ≤ Real.log s := by
        dsimp [s]; rw [Real.log_mul ht_pos.ne' (pow_ne_zero k hq0.ne'), Real.log_pow]
        have h1 : (k : ℝ) * (-Real.log q) ≤ Real.log ‖t‖ :=
          (le_div_iff₀ (neg_pos.mpr hlogq)).mp hk_le
        linarith
      simpa [s, Real.exp_log (mul_pos ht_pos (pow_pos hq0 k))] using Real.exp_le_exp.mpr hlog_s
    have hs_lt_qinv : s < q⁻¹ := by
      have hk_lt := Nat.lt_floor_add_one (Real.log ‖t‖ / (-Real.log q))
      have hlog_s : Real.log s < -Real.log q := by
        dsimp [s]; rw [Real.log_mul ht_pos.ne' (pow_ne_zero k hq0.ne'), Real.log_pow]
        have h1 : Real.log ‖t‖ < ((k : ℝ) + 1) * (-Real.log q) :=
          (div_lt_iff₀ (neg_pos.mpr hlogq)).mp hk_lt
        linarith
      dsimp [s]
      rw [← Real.exp_log (mul_pos ht_pos (pow_pos hq0 k)), ← Real.exp_log (inv_pos.mpr hq0)]
      exact Real.exp_lt_exp.mpr (by rw [Real.log_inv]; exact hlog_s)
    let u : ℂ := t * (q : ℂ) ^ k
    have hu_re : 0 ≤ u.re := by
      dsimp [u]; rw [← Complex.ofReal_pow, Complex.re_mul_ofReal]
      exact mul_nonneg ht_re (pow_nonneg hq0.le k)
    have hu_norm : ‖u‖ = s := by
      simp [u, s, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0.le]
    have ht_eq : t = u * (q : ℂ) ^ (-(k : ℤ)) := by
      dsimp [u]; rw [zpow_neg, zpow_natCast, mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero k hq_ne), mul_one]
    have hterm_bd : ∀ n : ℕ,
        ‖(qPochhammerInf (-a * t * (q : ℂ) ^ n) (q : ℂ) /
            qPochhammerInf (-t * (q : ℂ) ^ n) (q : ℂ)) * b ^ n /
          qPochhammer (q : ℂ) (q : ℂ) n‖ ≤
        (C_rat * (2 / r₁) ^ J * ρ ^ k) * (β ^ n / qPochhammer q q n) := fun n ↦ by
      have hbn : ‖b‖ ^ n = β ^ n * β ^ n := by
        rw [← hβ_sq, ← pow_mul, mul_comm 2 n, pow_mul, sq]
      rw [norm_div, norm_mul, norm_pow, norm_qPochhammer_self_hch hq0.le hq1 n]
      have hqp_pos := (qPochhammer_self_pos hq0.le hq1 n).le
      rcases lt_or_ge n k with hnk | hkn
      · have htqn : t * (q : ℂ) ^ n = u * (q : ℂ) ^ (-((k - n : ℕ) : ℤ)) := by
          rw [ht_eq, mul_assoc, ← zpow_natCast (q : ℂ) n, ← zpow_add₀ hq_ne,
            show -(k : ℤ) + (n : ℤ) = -((k - n : ℕ) : ℤ) by omega]
        have hsh := hshift_bd u (k - n) hu_re (hu_norm ▸ hs_ge1)
        rw [show -a * t * (q : ℂ) ^ n = -a * (u * (q : ℂ) ^ (-((k - n : ℕ) : ℤ))) by
            rw [← htqn]; ring,
          show -t * (q : ℂ) ^ n = -(u * (q : ℂ) ^ (-((k - n : ℕ) : ℤ))) by rw [← htqn]; ring]
        calc ‖_‖ * ‖b‖ ^ n / qPochhammer q q n
            ≤ (C_rat * (2 / r₁) ^ J * r₁ ^ (k - n)) * (β ^ n * β ^ n) / qPochhammer q q n := by
              rw [hbn]; gcongr
          _ ≤ (C_rat * (2 / r₁) ^ J * ρ ^ (k - n)) * (ρ ^ n * β ^ n) / qPochhammer q q n := by
              gcongr
              · exact le_max_left _ _
              · exact le_max_right _ _
          _ = C_rat * (2 / r₁) ^ J * (ρ ^ (k - n) * ρ ^ n) * (β ^ n / qPochhammer q q n) := by
              ring
          _ = (C_rat * (2 / r₁) ^ J * ρ ^ k) * (β ^ n / qPochhammer q q n) := by
              rw [← pow_add, Nat.sub_add_cancel hnk.le]
      · have hre_n : 0 ≤ (t * (q : ℂ) ^ n).re := by
          rw [← Complex.ofReal_pow, Complex.re_mul_ofReal]
          exact mul_nonneg ht_re (pow_nonneg hq0.le n)
        have hrat := hCrat_bd (t * (q : ℂ) ^ n) hre_n
        have hr1_ge1 : 1 ≤ (2 / r₁) ^ J :=
          one_le_pow₀ (by rw [one_le_div hr₁_pos]; linarith)
        rw [show -a * t * (q : ℂ) ^ n = -a * (t * (q : ℂ) ^ n) by ring,
          show -t * (q : ℂ) ^ n = -(t * (q : ℂ) ^ n) by ring]
        calc ‖_‖ * ‖b‖ ^ n / qPochhammer q q n
            ≤ C_rat * (β ^ n * β ^ n) / qPochhammer q q n := by rw [hbn]; gcongr
          _ ≤ C_rat * ((2 / r₁) ^ J * (ρ ^ k * β ^ n)) / qPochhammer q q n := by
              refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hCrat.le) hqp_pos
              calc β ^ n * β ^ n
                  ≤ ρ ^ k * β ^ n :=
                    mul_le_mul_of_nonneg_right ((pow_le_pow_of_le_one hβ_nn hβ_lt.le hkn).trans
                      (pow_le_pow_left₀ hβ_nn (le_max_right _ _) k)) (pow_nonneg hβ_nn n)
                _ = 1 * (ρ ^ k * β ^ n) := (one_mul _).symm
                _ ≤ (2 / r₁) ^ J * (ρ ^ k * β ^ n) :=
                    mul_le_mul_of_nonneg_right hr1_ge1 (by positivity)
          _ = (C_rat * (2 / r₁) ^ J * ρ ^ k) * (β ^ n / qPochhammer q q n) := by ring
    have hterm_sum := (hsum_β.mul_left (C_rat * (2 / r₁) ^ J * ρ ^ k)).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) hterm_bd
    have hρk_le : ρ ^ k ≤ (q / 2) ^ (-ε) * (1 + ‖t‖) ^ (-ε) := by
      have h1t_le : 1 + ‖t‖ ≤ 2 * q ^ (-((k : ℝ) + 1)) := by
        have ht_le : ‖t‖ < q ^ (-((k : ℤ) + 1)) := by
          have : ‖t‖ = s * q ^ (-(k : ℤ)) := by
            dsimp [s]; rw [zpow_neg, zpow_natCast, mul_assoc,
              mul_inv_cancel₀ (pow_ne_zero k hq0.ne'), mul_one]
          rw [this, neg_add, zpow_add₀ hq0.ne', zpow_neg_one]
          exact (mul_lt_mul_of_pos_right hs_lt_qinv (zpow_pos hq0 (-(k : ℤ)))).trans_eq
            (mul_comm _ _)
        have hq_ge1 : 1 ≤ q ^ (-((k : ℤ) + 1)) := by
          rw [zpow_neg, show ((k : ℤ) + 1) = (((k + 1 : ℕ) : ℤ)) by push_cast; rfl,
            zpow_natCast, ← inv_pow]
          exact one_le_pow₀ ((one_le_inv₀ hq0).mpr hq1.le)
        have hpow_eq : q ^ (-((k : ℤ) + 1)) = q ^ (-((k : ℝ) + 1)) := by
          rw [← Real.rpow_intCast q]; norm_cast
        linarith
      have hρ_eq : ρ ^ k = (q ^ (-(k : ℝ))) ^ (-ε) := by
        have h1 : (q ^ (-(k : ℝ))) ^ (-ε) = Real.exp ((k : ℝ) * Real.log ρ) := by
          rw [Real.rpow_def_of_pos hq0, ← Real.exp_mul]; congr 1; dsimp [ε]
          field_simp [hlogq.ne]
        rw [h1, ← Real.rpow_natCast ρ k, Real.rpow_def_of_pos hρ_pos, mul_comm]
      have hpow_le : (q / 2) * (1 + ‖t‖) ≤ q ^ (-(k : ℝ)) := by
        have hexp : (1 : ℝ) + -((k : ℝ) + 1) = -(k : ℝ) := by ring
        calc (q / 2) * (1 + ‖t‖) ≤ (q / 2) * (2 * q ^ (-((k : ℝ) + 1))) :=
              mul_le_mul_of_nonneg_left h1t_le (by positivity)
          _ = q ^ (1 : ℝ) * q ^ (-((k : ℝ) + 1)) := by rw [Real.rpow_one]; ring
          _ = q ^ (-(k : ℝ)) := by rw [← Real.rpow_add hq0, hexp]
      rw [hρ_eq]
      calc (q ^ (-(k : ℝ))) ^ (-ε) ≤ ((q / 2) * (1 + ‖t‖)) ^ (-ε) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hpow_le (by linarith)
        _ = (q / 2) ^ (-ε) * (1 + ‖t‖) ^ (-ε) := Real.mul_rpow (by positivity) (by positivity)
    rw [twoPhi1Merom_def, norm_mul]
    calc ‖qPochhammerInf b (q : ℂ)‖ * ‖∑' n : ℕ, _‖
        ≤ ‖qPochhammerInf b (q : ℂ)‖ * ∑' n : ℕ, ‖_‖ :=
          mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hterm_sum) (norm_nonneg _)
      _ ≤ ‖qPochhammerInf b (q : ℂ)‖ *
            ∑' n : ℕ, (C_rat * (2 / r₁) ^ J * ρ ^ k) * (β ^ n / qPochhammer q q n) :=
          mul_le_mul_of_nonneg_left (hterm_sum.tsum_le_tsum hterm_bd (hsum_β.mul_left _))
            (norm_nonneg _)
      _ = C_inf * ρ ^ k := by rw [tsum_mul_left]; dsimp [C_inf]; ring
      _ ≤ C_inf * ((q / 2) ^ (-ε) * (1 + ‖t‖) ^ (-ε)) :=
          mul_le_mul_of_nonneg_left hρk_le hCinf_nn
      _ = (C_inf * (2 / q) ^ ε) * (1 + ‖t‖) ^ (-ε) := by
          rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]; ring
      _ ≤ C_tot * (1 + ‖t‖) ^ (-ε) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          dsimp [C_tot]; linarith [le_max_right (C₀ * (2 : ℝ) ^ ε) (C_inf * (2 / q) ^ ε)]


/-! ### Part 2: Global Holomorphicity on `slitPlane` and $w_2$-Kernel Decay -/

section GlobalAnalyticity

/-- Entire logarithmic-cover $E$-resummation $y_{E,\log}(w)$ for ${}_2\phi_0(a, b; -; q, e^w)$. -/
noncomputable def yELog2Phi0 (q : ℝ) (a b w : ℂ) : ℂ :=
  qLaplaceELog q (fun t ↦ twoPhi1Merom a b (q : ℂ) ((q : ℂ) * t)) w

/-- Defining formula for `yELog2Phi0`. -/
theorem yELog2Phi0_def (q : ℝ) (a b w : ℂ) :
    yELog2Phi0 q a b w = qLaplaceELog q (fun t ↦ twoPhi1Merom a b (q : ℂ) ((q : ℂ) * t)) w := by
  unfold yELog2Phi0; rfl

/-- Auxiliary lemma `qExpKernelLog_integrand_bound_hch` for the Cauchy–Heine proof. -/
lemma qExpKernelLog_integrand_bound_hch {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {A_re B_re B_im : ℝ} (_hAB : A_re ≤ B_re) (hBim : 0 ≤ B_im) :
    ∃ K > (0 : ℝ), ∀ {w : ℂ}, A_re ≤ w.re → w.re ≤ B_re → |w.im| ≤ B_im →
      ∀ {t : ℝ}, 0 < t →
        (1 + ‖-((Real.log t : ℂ) - w - Complex.log (Real.sqrt q : ℂ)) /
            (Real.log q : ℂ)‖) *
          ‖qExpKernelLog q ((Real.log t : ℂ) - w)‖ / t ≤
          if t ≤ 1 then K else K * t ^ (-2 : ℝ) := by
  let L : ℝ := -Real.log q
  have hL : 0 < L := neg_pos.mpr (Real.log_neg hq0 hq1)
  let M₀ : ℝ := max |A_re| |B_re| + |Real.log q| / 2
  have hM₀ : 0 ≤ M₀ := by positivity
  let C_im : ℝ := Real.exp (B_im ^ 2 / (2 * L))
  let C_d : ℝ := 1 + (M₀ + B_im) / L + 2 / L
  let K : ℝ := C_im * C_d * Real.exp (2 * L + 2 * M₀)
  refine ⟨K, by positivity, fun {w} hwA hwB hwim {t} ht ↦ ?_⟩
  have hwre : |w.re| ≤ max |A_re| |B_re| :=
    abs_le.mpr ⟨by linarith [neg_abs_le A_re, le_max_left |A_re| |B_re|],
      by linarith [le_abs_self B_re, le_max_right |A_re| |B_re|]⟩
  let u : ℝ := Real.log t - w.re - Real.log q / 2
  have hu_le : |u| ≤ |Real.log t| + M₀ := by
    have h1 : u = Real.log t + (-w.re) + (-(Real.log q / 2)) := by dsimp [u]; ring
    rw [h1]
    calc |Real.log t + (-w.re) + (-(Real.log q / 2))|
        ≤ |Real.log t + (-w.re)| + |-(Real.log q / 2)| := abs_add_le _ _
      _ ≤ |Real.log t| + |-w.re| + |-(Real.log q / 2)| := by gcongr; exact abs_add_le _ _
      _ = |Real.log t| + |w.re| + |Real.log q| / 2 := by rw [abs_neg, abs_neg, abs_div, abs_two]
      _ ≤ |Real.log t| + M₀ := by dsimp [M₀]; linarith
  have hu_ge : |Real.log t| - M₀ ≤ |u| := by
    have h1 : Real.log t = u + w.re + Real.log q / 2 := by dsimp [u]; ring
    have h2 : |Real.log t| ≤ |u| + M₀ := by
      rw [h1]
      calc |u + w.re + Real.log q / 2| ≤ |u + w.re| + |Real.log q / 2| := abs_add_le _ _
        _ ≤ |u| + |w.re| + |Real.log q| / 2 := by
            gcongr
            · exact abs_add_le _ _
            · rw [abs_div, abs_two]
        _ ≤ |u| + M₀ := by dsimp [M₀]; linarith
    linarith
  have hder_eq :
      -((Real.log t : ℂ) - w - Complex.log (Real.sqrt q : ℂ)) =
        ((-u : ℝ) : ℂ) + (w.im : ℂ) * Complex.I := by
    have hsq : Complex.log (Real.sqrt q : ℂ) = ((Real.log q / 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_log (Real.sqrt_pos.mpr hq0).le, Real.log_sqrt hq0.le]
    rw [hsq]; apply Complex.ext <;> simp [u]
  have hder_bd : 1 + ‖-((Real.log t : ℂ) - w - Complex.log (Real.sqrt q : ℂ)) /
      (Real.log q : ℂ)‖ ≤ C_d * Real.exp ((1 / 2 : ℝ) * |Real.log t|) := by
    have hnorm_num : ‖-((Real.log t : ℂ) - w - Complex.log (Real.sqrt q : ℂ))‖ ≤ |u| + B_im := by
      rw [hder_eq]
      calc ‖((-u : ℝ) : ℂ) + (w.im : ℂ) * Complex.I‖
          ≤ ‖((-u : ℝ) : ℂ)‖ + ‖(w.im : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = |u| + |w.im| := by simp [Complex.norm_real]
        _ ≤ |u| + B_im := by linarith
    have hnorm_div : ‖-((Real.log t : ℂ) - w - Complex.log (Real.sqrt q : ℂ)) /
        (Real.log q : ℂ)‖ ≤ (|u| + B_im) / L := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
        show |Real.log q| = L by dsimp [L]; exact abs_of_neg (Real.log_neg hq0 hq1)]
      exact div_le_div_of_nonneg_right hnorm_num hL.le
    have hlog_exp : |Real.log t| ≤ 2 * Real.exp ((1 / 2 : ℝ) * |Real.log t|) := by
      have h1 : (1 / 2 : ℝ) * |Real.log t| + 1 ≤ Real.exp ((1 / 2 : ℝ) * |Real.log t|) :=
        Real.add_one_le_exp _
      linarith
    have hexp1 : 1 ≤ Real.exp ((1 / 2 : ℝ) * |Real.log t|) :=
      Real.one_le_exp (mul_nonneg (by positivity) (abs_nonneg _))
    calc 1 + ‖-((Real.log t : ℂ) - w - Complex.log (Real.sqrt q : ℂ)) / (Real.log q : ℂ)‖
        ≤ 1 + (|u| + B_im) / L := by linarith [hnorm_div]
      _ ≤ 1 + (|Real.log t| + M₀ + B_im) / L := by gcongr
      _ = (1 + (M₀ + B_im) / L) + |Real.log t| / L := by ring
      _ ≤ (1 + (M₀ + B_im) / L) * Real.exp ((1 / 2 : ℝ) * |Real.log t|) +
            (2 * Real.exp ((1 / 2 : ℝ) * |Real.log t|)) / L := by
          gcongr; exact le_mul_of_one_le_right (by positivity) hexp1
      _ = C_d * Real.exp ((1 / 2 : ℝ) * |Real.log t|) := by dsimp [C_d]; ring
  have hker_bd : ‖qExpKernelLog q ((Real.log t : ℂ) - w)‖ ≤
      C_im * Real.exp (2 * L + 2 * M₀) * Real.exp (-2 * |Real.log t|) := by
    rw [qExpKernelLog_norm_eq hq0 hq1 ht w]
    have him_le : Real.exp (w.im ^ 2 / (-2 * Real.log q)) ≤ C_im := by
      refine Real.exp_le_exp.mpr ?_
      rw [show w.im ^ 2 / (-2 * Real.log q) = w.im ^ 2 / (2 * L) by dsimp [L]; ring]
      exact div_le_div_of_nonneg_right (sq_le_sq' (by linarith [abs_le.mp hwim])
        (abs_le.mp hwim).2) (by positivity)
    have hsq_le : u ^ 2 / (2 * Real.log q) ≤ 2 * L + 2 * M₀ - 2 * |Real.log t| := by
      have hquad : 0 ≤ (|u| - 2 * L) ^ 2 / (2 * L) := div_nonneg (sq_nonneg _) (by positivity)
      have h1 : u ^ 2 / (2 * Real.log q) = -(|u| ^ 2 / (2 * L)) := by
        dsimp [L]; rw [sq_abs]; ring
      have h2 : |u| ^ 2 / (2 * L) = 2 * |u| - 2 * L + (|u| - 2 * L) ^ 2 / (2 * L) := by
        field_simp [hL.ne']; ring
      linarith
    calc Real.exp (w.im ^ 2 / (-2 * Real.log q)) * Real.exp (u ^ 2 / (2 * Real.log q))
        ≤ C_im * Real.exp (2 * L + 2 * M₀ - 2 * |Real.log t|) :=
          mul_le_mul him_le (Real.exp_le_exp.mpr hsq_le) (Real.exp_pos _).le (by positivity)
      _ = C_im * Real.exp (2 * L + 2 * M₀) * Real.exp (-2 * |Real.log t|) := by
          rw [show 2 * L + 2 * M₀ - 2 * |Real.log t| =
            (2 * L + 2 * M₀) + (-2 * |Real.log t|) by ring, Real.exp_add, mul_assoc]
  have hpow : Real.exp ((1 / 2 : ℝ) * |Real.log t|) * Real.exp (-2 * |Real.log t|) / t ≤
      if t ≤ 1 then 1 else t ^ (-2 : ℝ) := by
    rw [← Real.exp_add, show (1 / 2 : ℝ) * |Real.log t| + -2 * |Real.log t| =
        -(3 / 2 : ℝ) * |Real.log t| by ring]
    by_cases hle : t ≤ 1
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hle h)]
      have hlog_np : Real.log t ≤ 0 := Real.log_nonpos ht.le hle
      rw [abs_of_nonpos hlog_np, div_le_one ht]
      calc Real.exp (-(3 / 2 : ℝ) * -Real.log t)
          = Real.exp (Real.log t * (3 / 2 : ℝ)) := by ring_nf
        _ = t ^ (3 / 2 : ℝ) := (Real.rpow_def_of_pos ht _).symm
        _ ≤ t ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge ht hle (by norm_num)
        _ = t := Real.rpow_one t
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hle)]
      push Not at hle
      have hlog_nn : 0 ≤ Real.log t := (Real.log_pos hle).le
      rw [abs_of_nonneg hlog_nn, Real.rpow_def_of_pos ht]
      conv_lhs => rhs; rw [← Real.exp_log ht]
      rw [← Real.exp_sub, Real.exp_le_exp]
      linarith
  calc (1 + ‖-((Real.log t : ℂ) - w - Complex.log (Real.sqrt q : ℂ)) / (Real.log q : ℂ)‖) *
        ‖qExpKernelLog q ((Real.log t : ℂ) - w)‖ / t
      ≤ (C_d * Real.exp ((1 / 2 : ℝ) * |Real.log t|)) *
          (C_im * Real.exp (2 * L + 2 * M₀) * Real.exp (-2 * |Real.log t|)) / t := by gcongr
    _ = K * (Real.exp ((1 / 2 : ℝ) * |Real.log t|) * Real.exp (-2 * |Real.log t|) / t) := by
        dsimp [K]; ring
    _ ≤ K * (if t ≤ 1 then 1 else t ^ (-2 : ℝ)) := mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = if t ≤ 1 then K else K * t ^ (-2 : ℝ) := by split_ifs <;> ring

/-- Auxiliary lemma `differentiable_yELog2Phi0` for the Cauchy–Heine proof. -/
lemma differentiable_yELog2Phi0 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {a b : ℂ}
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ < 1) :
    Differentiable ℂ (yELog2Phi0 q a b) := by
  obtain ⟨C_B, hCB, hB_bd⟩ := norm_twoPhi1Merom_le_const_of_nonneg hq0 hq1 ha hb
  have hB_meas : AEStronglyMeasurable (fun t : ℝ ↦ twoPhi1Merom a b (q : ℂ) ((q : ℂ) * (t : ℂ)))
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
    (aestronglyMeasurable_twoPhi1Merom_ray hq0 hq1 a hb (e := (q : ℂ))
      (by simp [hq0.le])).congr (ae_of_all _ fun t ↦ by ring_nf)
  intro w₀
  obtain ⟨K, hK0, hK⟩ := qExpKernelLog_integrand_bound_hch hq0 hq1
    (A_re := w₀.re - 1) (B_re := w₀.re + 1) (B_im := |w₀.im| + 1)
    (by linarith) (by positivity)
  let g : ℝ → ℝ := fun t ↦ if t ≤ 1 then C_B * K else (C_B * K) * t ^ (-2 : ℝ)
  have hg_int : Integrable g (volume.restrict (Set.Ioi (0 : ℝ))) := by
    change IntegrableOn g (Set.Ioi (0 : ℝ))
    rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
    exact IntegrableOn.union
      ((integrableOn_const (C := C_B * K) (hs := measure_Ioc_lt_top.ne)).congr_fun
        (fun t ht ↦ by simp [g, ht.2]) measurableSet_Ioc)
      (IntegrableOn.congr_fun
        ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul
          (C_B * K)) (fun t ht ↦ by simp [g, not_le.mpr (Set.mem_Ioi.mp ht)]) measurableSet_Ioi)
  let F : ℂ → ℝ → ℂ := fun w t ↦
    twoPhi1Merom a b (q : ℂ) ((q : ℂ) * (t : ℂ)) *
      qExpKernelLog q ((Real.log t : ℂ) - w) / (t : ℂ)
  let F' : ℂ → ℝ → ℂ := fun w t ↦
    (-((Real.log t : ℂ) - w - Complex.log (Real.sqrt q : ℂ)) / (Real.log q : ℂ)) * F w t
  have hF_meas : ∀ w ∈ Metric.ball w₀ 1,
      AEStronglyMeasurable (F w) (volume.restrict (Set.Ioi (0 : ℝ))) := fun w _ ↦ by
    have hc : ContinuousOn (fun t : ℝ ↦ qExpKernelLog q ((Real.log t : ℂ) - w) / (t : ℂ))
        (Set.Ioi (0 : ℝ)) := fun t ht ↦ by
      have ht_pos : 0 < t := Set.mem_Ioi.mp ht
      exact ((qExpKernelLog_continuousAt q w ht_pos).div Complex.continuous_ofReal.continuousAt
        (Complex.ofReal_ne_zero.mpr ht_pos.ne')).continuousWithinAt
    have heq : F w = fun t : ℝ ↦ twoPhi1Merom a b (q : ℂ) ((q : ℂ) * (t : ℂ)) *
        (qExpKernelLog q ((Real.log t : ℂ) - w) / (t : ℂ)) :=
      funext fun t ↦ by dsimp [F]; ring
    rw [heq]; exact hB_meas.mul (hc.aestronglyMeasurable measurableSet_Ioi)
  have hF_bd : ∀ w ∈ Metric.ball w₀ 1, ∀ t : ℝ, 0 < t →
      ‖F w t‖ ≤ g t ∧ ‖F' w t‖ ≤ g t := fun w hw t ht ↦ by
    have hbox := ball_re_im_box w₀ w hw
    have hker := hK hbox.1 hbox.2.1 hbox.2.2 ht
    have hB_le : ‖twoPhi1Merom a b (q : ℂ) ((q : ℂ) * (t : ℂ))‖ ≤ C_B := by
      simpa [← Complex.ofReal_mul] using hB_bd (q * t) (mul_pos hq0 ht).le
    have hpre_nn : 0 ≤ ‖-((Real.log t : ℂ) - w - Complex.log (Real.sqrt q : ℂ)) /
        (Real.log q : ℂ)‖ := norm_nonneg _
    have h1 : ‖F w t‖ ≤ C_B * (‖qExpKernelLog q ((Real.log t : ℂ) - w)‖ / t) := by
      dsimp [F]; rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le,
        mul_div_assoc]
      exact mul_le_mul_of_nonneg_right hB_le (by positivity)
    have h2 : ‖F' w t‖ ≤ C_B * ((1 + ‖-((Real.log t : ℂ) - w -
        Complex.log (Real.sqrt q : ℂ)) / (Real.log q : ℂ)‖) *
        ‖qExpKernelLog q ((Real.log t : ℂ) - w)‖ / t) := by
      dsimp only [F']; rw [norm_mul]
      calc ‖-((Real.log t : ℂ) - w - Complex.log (Real.sqrt q : ℂ)) / (Real.log q : ℂ)‖ *
              ‖F w t‖
          ≤ (1 + ‖-((Real.log t : ℂ) - w - Complex.log (Real.sqrt q : ℂ)) /
                (Real.log q : ℂ)‖) *
              (C_B * (‖qExpKernelLog q ((Real.log t : ℂ) - w)‖ / t)) :=
            mul_le_mul (by linarith) h1 (norm_nonneg _) (by positivity)
        _ = _ := by ring
    have hker1 : ‖qExpKernelLog q ((Real.log t : ℂ) - w)‖ / t ≤
        (1 + ‖-((Real.log t : ℂ) - w - Complex.log (Real.sqrt q : ℂ)) / (Real.log q : ℂ)‖) *
          ‖qExpKernelLog q ((Real.log t : ℂ) - w)‖ / t := by
      gcongr; exact le_mul_of_one_le_left (norm_nonneg _) (by linarith)
    refine ⟨h1.trans ((mul_le_mul_of_nonneg_left (hker1.trans hker) hCB.le).trans_eq ?_),
      h2.trans ((mul_le_mul_of_nonneg_left hker hCB.le).trans_eq ?_)⟩ <;>
      · dsimp [g]; split_ifs <;> ring
  have hF_int : Integrable (F w₀) (volume.restrict (Set.Ioi (0 : ℝ))) :=
    hg_int.mono' (hF_meas w₀ (Metric.mem_ball_self one_pos))
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
        (hF_bd w₀ (Metric.mem_ball_self one_pos) t (Set.mem_Ioi.mp ht)).1)
  have hF'_meas : AEStronglyMeasurable (F' w₀) (volume.restrict (Set.Ioi (0 : ℝ))) := by
    have hc : ContinuousOn (fun t : ℝ ↦
        (-((Real.log t : ℂ) - w₀ - Complex.log (Real.sqrt q : ℂ)) / (Real.log q : ℂ)) *
          (qExpKernelLog q ((Real.log t : ℂ) - w₀) / (t : ℂ))) (Set.Ioi (0 : ℝ)) := fun t ht ↦ by
      have ht_pos : 0 < t := Set.mem_Ioi.mp ht
      have hc1 : ContinuousAt (fun s : ℝ ↦
          -((Real.log s : ℂ) - w₀ - Complex.log (Real.sqrt q : ℂ)) / (Real.log q : ℂ)) t :=
        (((Complex.continuous_ofReal.continuousAt.comp (Real.continuousAt_log ht_pos.ne')).sub
          continuousAt_const).sub continuousAt_const).neg.div_const _
      exact (hc1.mul ((qExpKernelLog_continuousAt q w₀ ht_pos).div
        Complex.continuous_ofReal.continuousAt
        (Complex.ofReal_ne_zero.mpr ht_pos.ne'))).continuousWithinAt
    have heq : F' w₀ = fun t : ℝ ↦ twoPhi1Merom a b (q : ℂ) ((q : ℂ) * (t : ℂ)) *
        ((-((Real.log t : ℂ) - w₀ - Complex.log (Real.sqrt q : ℂ)) / (Real.log q : ℂ)) *
          (qExpKernelLog q ((Real.log t : ℂ) - w₀) / (t : ℂ))) :=
      funext fun t ↦ by dsimp [F', F]; ring
    rw [heq]; exact hB_meas.mul (hc.aestronglyMeasurable measurableSet_Ioi)
  have h_bound : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))), ∀ w ∈ Metric.ball w₀ 1,
      ‖F' w t‖ ≤ g t :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun t ht w hw ↦
      (hF_bd w hw t (Set.mem_Ioi.mp ht)).2
  have h_diff : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))), ∀ w ∈ Metric.ball w₀ 1,
      HasDerivAt (F · t) (F' w t) w :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun t _ w _ ↦
      (((qExpKernelLog_hasDerivAt hq0 hq1 t w).const_mul
        (twoPhi1Merom a b (q : ℂ) ((q : ℂ) * (t : ℂ)))).div_const (t : ℂ)).congr_deriv
        (by dsimp [F, F']; ring)
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds w₀ one_pos)
    (Eventually.mono (Metric.ball_mem_nhds w₀ one_pos) hF_meas) hF_int hF'_meas h_bound hg_int
    h_diff).2
  exact (hd.differentiableAt.const_mul (qNormConst q : ℂ)).congr_of_eventuallyEq
    (Eventually.of_forall fun w ↦ by rw [yELog2Phi0_def, qLaplaceELog_def])

/-- Auxiliary lemma `yELog2Phi0_eq_uKumMeromE` for the Cauchy–Heine proof. -/
lemma yELog2Phi0_eq_uKumMeromE {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {a b : ℂ}
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ < 1) {w : ℂ} (hw : |w.im| < Real.pi) :
    yELog2Phi0 q a b w = uKumMeromE q a b ((q : ℂ) * Complex.exp w) := by
  have hq_ne : (q : ℂ) ≠ 0 := q_ne_zero_hch hq0
  rw [uKumMeromE_eq_qLaplaceE_twoPhi1 hq0 hq1 ha hb, yELog2Phi0_def, qLaplaceELog_def,
    qLaplaceE_def]
  have hcov := (MeasureTheory.integral_comp_mul_left_Ioi'
    (fun t : ℝ ↦ twoPhi1Merom a b (q : ℂ) (t : ℂ) *
      qExpKernel q ((t : ℂ) / ((q : ℂ) * Complex.exp w)) / (t : ℂ)) 0 hq0).symm
  rw [mul_zero, ← MeasureTheory.integral_smul] at hcov
  rw [hcov]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have ht_pos : 0 < t := Set.mem_Ioi.mp ht
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
  rw [Complex.real_smul, qExpKernelLog_eq_qExpKernel_of_im_lt_pi hq0 ht_pos hw]
  push_cast
  rw [mul_div_mul_left _ _ hq_ne]
  field_simp [hq_ne, ht0]

/-- Auxiliary lemma `differentiableOn_uKumMeromE_slitPlane` for the Cauchy–Heine proof. -/
lemma differentiableOn_uKumMeromE_slitPlane {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ < 1) :
    DifferentiableOn ℂ (uKumMeromE q a b) Complex.slitPlane := by
  intro x hx
  have hxq : x / (q : ℂ) ∈ Complex.slitPlane := slitPlane_div_ofReal_pos_hch hq0 hx
  have hlog : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.log (z / (q : ℂ))) x :=
    DifferentiableAt.comp x (Complex.differentiableAt_log hxq)
      (differentiableAt_fun_id.div_const (q : ℂ))
  have hdiff : DifferentiableAt ℂ (fun z : ℂ ↦ yELog2Phi0 q a b (Complex.log (z / (q : ℂ)))) x :=
    (differentiable_yELog2Phi0 hq0 hq1 ha hb _).comp x hlog
  refine (hdiff.congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [(Complex.isOpen_slitPlane.preimage (continuous_id.div_const _)).mem_nhds hxq]
    with z hz
  have hz' : z / (q : ℂ) ∈ Complex.slitPlane := hz
  have him : |(Complex.log (z / (q : ℂ))).im| < Real.pi := by
    rw [Complex.log_im]
    exact Complex.mem_slitPlane_iff_arg.mp hz' |> fun h ↦
      abs_lt.mpr ⟨Complex.neg_pi_lt_arg _, lt_of_le_of_ne (Complex.arg_le_pi _) h.1⟩
  rw [yELog2Phi0_eq_uKumMeromE hq0 hq1 ha hb him,
    Complex.exp_log (Complex.slitPlane_ne_zero hz'), mul_div_cancel₀ _ (q_ne_zero_hch hq0)]

/-- Auxiliary lemma `differentiableOn_uKumMeromTheta_slitPlane` for the Cauchy–Heine proof. -/
lemma differentiableOn_uKumMeromTheta_slitPlane {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ < 1) :
    DifferentiableOn ℂ (uKumMeromTheta q a b) Complex.slitPlane := by
  obtain ⟨C_B, hCB, hB_bd⟩ := norm_twoPhi1Merom_le_const_of_nonneg hq0 hq1 ha hb
  have hB_meas : AEStronglyMeasurable (fun t : ℝ ↦ twoPhi1Merom a b (q : ℂ) (t : ℂ))
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
    (aestronglyMeasurable_twoPhi1Merom_ray hq0 hq1 a hb (e := 1) (by simp)).congr
      (ae_of_all _ fun t ↦ by simp)
  have hd := differentiableOn_qLaplaceTheta_of_bdd hq0 hq1 hB_meas hCB.le
    (fun t ht ↦ hB_bd t ht.le)
  intro x hx
  have hxq : x / (q : ℂ) ∈ Complex.slitPlane := slitPlane_div_ofReal_pos_hch hq0 hx
  have h1 := (hd.differentiableAt (Complex.isOpen_slitPlane.mem_nhds hxq)).comp x
    (differentiableAt_fun_id.div_const (q : ℂ))
  refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_)).differentiableWithinAt
  dsimp only [Function.comp_def]
  rw [uKumMeromTheta_eq_qLaplaceTheta_twoPhi1 hq0 hq1 ha hb,
    mul_div_cancel₀ _ (q_ne_zero_hch hq0)]


end GlobalAnalyticity

end Papers.arxiv_2611_12688
