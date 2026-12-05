/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: El Mahdi Chayti, Mohamad Fakhouri, "RanSOM:
   Second-Order Momentum with Randomized Scaling for Constrained and Unconstrained
   Optimization", arXiv:2602.06824 (v3), https://arxiv.org/abs/2602.06824v3. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticApproximation.MartingaleDifference
public import Papers.arxiv_2602_06824.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Hilbert-Space Martingale Moment Bounds, Affine Noise Peeling, and Geometric Sums

Formalizes the stochastic concentration, power, and geometric series inequalities of Appendix C.6
in the RanSOM analysis:
- Elementary power and 2-smoothness inequalities (`1 < r ≤ 2`) on real inner product spaces.
- The Hilbert-space **von Bahr–Esseen inequality**
  with constant `C_r = 2 ^ (2 - r) ≤ 2` and its first-moment corollary.
- **Affine Noise Peeling** via conditional
  Jensen and `r`-th root subadditivity.
- **Weighted Martingale Sum with Affine Conditional Moments**, yielding a first-moment bound
  linear in `E[Y_j]`.
- **Geometric Sum Bound** for `(1 - β) ^ (r * k)` and its `1 / r`-th
  root corollary.

## Main declarations

- `rpow_le_tangent_of_pos`, `add_rpow_le_two_rpow_mul`, `add_rpow_le_rpow_add_of_le_one`,
  `rpow_add_rpow_le_add_rpow`: elementary real power inequalities.
- `norm_add_rpow_le_of_one_lt_le_two`: Hilbert-space 2-smoothness inequality for `1 < r ≤ 2`.
- `vonBahrEsseen_hilbert`, `integral_norm_martingaleSum_le`: Hilbert-space von Bahr–Esseen
  martingale moment bounds.
- `affine_noise_peeling_pointwise`, `affine_noise_peeling`: affine noise peeling bounds.
- `weighted_affine_martingale_sum_sharp`, `weighted_affine_martingale_sum`: weighted martingale
  sum with affine conditional moments.
- `geom_series_rpow_eq`, `inv_one_sub_rpow_le_chain`, `geom_series_rpow_tsum_le`,
  `geom_series_rpow_le`, `geom_series_rpow_tsum_root_le`, `geom_series_rpow_tsum_root_le_two`,
  `geom_series_rpow_root_le`, `geom_series_rpow_root_le_two`: geometric series and root bounds.

## Source correspondence

Formalizes Appendix C.6 of
`appendix_body.tex` (`arXiv:2602.06824v3`).

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2602_06824

open Filter MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace Topology

/-! ### Elementary power inequalities -/

section PowerInequalities

/-- Concavity linearization `x ^ θ ≤ b ^ θ + θ * b ^ (θ - 1) * (x - b)` for `0 ≤ x`, `0 < b`,
and `0 < θ ≤ 1`, proved via weighted AM–GM. -/
theorem rpow_le_tangent_of_pos {x b θ : ℝ} (hx : 0 ≤ x) (hb : 0 < b) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    x ^ θ ≤ b ^ θ + θ * b ^ (θ - 1) * (x - b) := by
  by_cases hθeq : θ = 1
  · subst hθeq; simp
  · have hθlt : θ < 1 := lt_of_le_of_ne hθ1 hθeq
    have h1θ : 0 < 1 - θ := sub_pos.2 hθlt
    have hxb : 0 ≤ x / b := div_nonneg hx hb.le
    have hamgm := Real.geom_mean_le_arith_mean2_weighted hθ0.le h1θ.le hxb zero_le_one
      (add_sub_cancel θ 1)
    rw [Real.one_rpow, mul_one, Real.div_rpow hx hb.le] at hamgm
    have hmul := mul_le_mul_of_nonneg_left hamgm (Real.rpow_pos_of_pos hb θ).le
    rw [mul_div_cancel₀ _ (Real.rpow_pos_of_pos hb θ).ne'] at hmul
    have hmul' : x ^ θ ≤ b ^ θ * (θ * (x * b⁻¹) + (1 - θ)) := by
      rw [← div_eq_mul_inv]
      simpa using hmul
    calc
      x ^ θ ≤ b ^ θ * (θ * (x * b⁻¹) + (1 - θ)) := hmul'
      _ = b ^ θ - θ * b ^ θ + θ * (b ^ θ * b⁻¹) * x := by ring
      _ = b ^ θ - θ * b ^ θ * (b * b⁻¹) + θ * (b ^ θ * b⁻¹) * x := by
        rw [mul_inv_cancel₀ hb.ne', mul_one]
      _ = b ^ θ + θ * (b ^ θ * b⁻¹) * (x - b) := by ring
      _ = b ^ θ + θ * b ^ (θ - 1) * (x - b) := by
        conv_rhs => rw [sub_eq_add_neg, Real.rpow_add hb, Real.rpow_neg_one]

/-- Convexity power-sum bound `(a + b) ^ r ≤ 2 ^ (r - 1) * (a ^ r + b ^ r)` for `0 ≤ a, b`
and `1 ≤ r`. -/
theorem add_rpow_le_two_rpow_mul {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 1 ≤ r) :
    (a + b) ^ r ≤ (2 : ℝ) ^ (r - 1) * (a ^ r + b ^ r) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have h1r0 : 0 < 1 / r := one_div_pos.2 hr0
  have h1r1 : 1 / r ≤ 1 := by rw [one_div]; exact inv_le_one_of_one_le₀ hr
  set s : ℝ := a ^ r + b ^ r
  have hs_nn : 0 ≤ s := add_nonneg (Real.rpow_nonneg ha r) (Real.rpow_nonneg hb r)
  by_cases hs0 : s = 0
  · have ha0 : a = 0 := by
      by_contra hne
      have : 0 < a ^ r := Real.rpow_pos_of_pos (lt_of_le_of_ne ha (Ne.symm hne)) r
      linarith [Real.rpow_nonneg hb r]
    have hb0 : b = 0 := by
      by_contra hne
      have : 0 < b ^ r := Real.rpow_pos_of_pos (lt_of_le_of_ne hb (Ne.symm hne)) r
      linarith [Real.rpow_nonneg ha r]
    subst ha0; subst hb0
    simp [s, Real.zero_rpow hr0.ne']
  · have hs_pos : 0 < s := lt_of_le_of_ne hs_nn (Ne.symm hs0)
    have hhalf_pos : 0 < s / 2 := half_pos hs_pos
    have htan_a := rpow_le_tangent_of_pos (Real.rpow_nonneg ha r) hhalf_pos h1r0 h1r1
    have htan_b := rpow_le_tangent_of_pos (Real.rpow_nonneg hb r) hhalf_pos h1r0 h1r1
    rw [← Real.rpow_mul ha, mul_one_div_cancel hr0.ne', Real.rpow_one] at htan_a
    rw [← Real.rpow_mul hb, mul_one_div_cancel hr0.ne', Real.rpow_one] at htan_b
    have hsum_ab : a + b ≤ 2 * (s / 2) ^ (1 / r) := by
      have hcancel : ((s / 2) ^ (1 / r) + 1 / r * (s / 2) ^ (1 / r - 1) * (a ^ r - s / 2)) +
          ((s / 2) ^ (1 / r) + 1 / r * (s / 2) ^ (1 / r - 1) * (b ^ r - s / 2)) =
          2 * (s / 2) ^ (1 / r) := by
        dsimp [s]; ring
      linarith
    have hrpow := Real.rpow_le_rpow (add_nonneg ha hb) hsum_ab hr0.le
    rw [Real.mul_rpow zero_le_two (Real.rpow_nonneg hhalf_pos.le _),
      ← Real.rpow_mul hhalf_pos.le, one_div_mul_cancel hr0.ne', Real.rpow_one] at hrpow
    have h2_id : (2 : ℝ) ^ r * (s / 2) = (2 : ℝ) ^ (r - 1) * s := by
      have h2r : (2 : ℝ) ^ r / 2 = (2 : ℝ) ^ (r - 1) := by
        rw [sub_eq_add_neg, Real.rpow_add zero_lt_two, Real.rpow_neg_one, div_eq_mul_inv]
      calc
        (2 : ℝ) ^ r * (s / 2) = ((2 : ℝ) ^ r / 2) * s := by ring
        _ = (2 : ℝ) ^ (r - 1) * s := by rw [h2r]
    linarith

/-- Subadditivity `(a + b) ^ θ ≤ a ^ θ + b ^ θ` for `0 ≤ a, b` and `0 < θ ≤ 1`. -/
theorem add_rpow_le_rpow_add_of_le_one {a b θ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) : (a + b) ^ θ ≤ a ^ θ + b ^ θ := by
  by_cases ha0 : a = 0
  · subst ha0; simp [Real.zero_rpow hθ0.ne']
  · by_cases hb0 : b = 0
    · subst hb0; simp [Real.zero_rpow hθ0.ne']
    · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
      have habpos : 0 < a + b := add_pos hapos hbpos
      have hθ_nonpos : θ - 1 ≤ 0 := sub_nonpos.2 hθ1
      have h1 : (a + b) ^ (θ - 1) ≤ a ^ (θ - 1) :=
        Real.rpow_le_rpow_of_nonpos hapos (by linarith) hθ_nonpos
      have h2 : (a + b) ^ (θ - 1) ≤ b ^ (θ - 1) :=
        Real.rpow_le_rpow_of_nonpos hbpos (by linarith) hθ_nonpos
      have hsplit : (a + b) ^ θ = a * (a + b) ^ (θ - 1) + b * (a + b) ^ (θ - 1) := by
        have h : (a + b) ^ θ = (a + b) * (a + b) ^ (θ - 1) := by
          conv_lhs => rw [show θ = 1 + (θ - 1) by ring, Real.rpow_add habpos, Real.rpow_one]
        linarith
      have ha_eq : a * a ^ (θ - 1) = a ^ θ := by
        conv_rhs => rw [show θ = 1 + (θ - 1) by ring, Real.rpow_add hapos, Real.rpow_one]
      have hb_eq : b * b ^ (θ - 1) = b ^ θ := by
        conv_rhs => rw [show θ = 1 + (θ - 1) by ring, Real.rpow_add hbpos, Real.rpow_one]
      nlinarith

/-- Superadditivity `a ^ q + b ^ q ≤ (a + b) ^ q` for `0 ≤ a, b` and `1 ≤ q`. -/
theorem rpow_add_rpow_le_add_rpow {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 1 ≤ q) :
    a ^ q + b ^ q ≤ (a + b) ^ q := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  by_cases hab : a + b = 0
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    subst ha0; subst hb0
    simp [Real.zero_rpow hq0.ne']
  · have hab_pos : 0 < a + b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm hab)
    have h1 : (a / (a + b)) ^ q ≤ a / (a + b) :=
      Real.rpow_le_self_of_le_one (div_nonneg ha hab_pos.le)
        ((div_le_one hab_pos).2 (by linarith)) hq
    have h2 : (b / (a + b)) ^ q ≤ b / (a + b) :=
      Real.rpow_le_self_of_le_one (div_nonneg hb hab_pos.le)
        ((div_le_one hab_pos).2 (by linarith)) hq
    rw [Real.div_rpow ha hab_pos.le] at h1
    rw [Real.div_rpow hb hab_pos.le] at h2
    have hsum : (a ^ q + b ^ q) / (a + b) ^ q ≤ 1 := by
      calc
        (a ^ q + b ^ q) / (a + b) ^ q = a ^ q / (a + b) ^ q + b ^ q / (a + b) ^ q := add_div _ _ _
        _ ≤ a / (a + b) + b / (a + b) := add_le_add h1 h2
        _ = (a + b) / (a + b) := (add_div _ _ _).symm
        _ = 1 := div_self hab_pos.ne'
    exact (div_le_one (Real.rpow_pos_of_pos hab_pos q)).1 hsum

/-- Auxiliary 1D endpoint bound `(t - 1) ^ r + r * t ≤ 1 + 2 ^ (2 - r) * t ^ r` for `1 < t`
and `1 < r ≤ 2`. -/
private lemma sub_one_rpow_add_mul_le {t r : ℝ} (ht1 : 1 < t) (hr1 : 1 < r) (hr2 : r ≤ 2) :
    (t - 1) ^ r + r * t ≤ 1 + (2 : ℝ) ^ (2 - r) * t ^ r := by
  have hr0 : 0 < r := zero_lt_one.trans hr1
  have htpos : 0 < t := zero_lt_one.trans ht1
  by_cases ht2 : t ≤ 2
  · have ht1_pos : 0 < t - 1 := sub_pos.2 ht1
    have hw1 : 0 ≤ 2 - r := sub_nonneg.2 hr2
    have hw2 : 0 ≤ r - 1 := sub_nonneg.2 hr1.le
    have hwsum : (2 - r) + (r - 1) = 1 := by ring
    have hamgm := Real.geom_mean_le_arith_mean2_weighted hw1 hw2
      ht1_pos.le (sq_nonneg (t - 1)) hwsum
    have hpow_id : (t - 1) ^ (2 - r) * ((t - 1) ^ 2) ^ (r - 1) = (t - 1) ^ r := by
      rw [← Real.rpow_natCast (t - 1) 2, ← Real.rpow_mul ht1_pos.le, ← Real.rpow_add ht1_pos]
      congr 1; ring
    rw [hpow_id] at hamgm
    have hquad : (t - 1) ^ r + r * t ≤ 1 + t ^ 2 := by nlinarith [sq_nonneg (t - 1)]
    have ht2_r : t ^ 2 ≤ (2 : ℝ) ^ (2 - r) * t ^ r := by
      have hhalf : (t / 2) ^ (2 : ℝ) ≤ (t / 2) ^ r :=
        Real.rpow_le_rpow_of_exponent_ge (by positivity) (by linarith) hr2
      rw [Real.div_rpow htpos.le zero_le_two, Real.div_rpow htpos.le zero_le_two,
        Real.rpow_two] at hhalf
      have hmul := mul_le_mul_of_nonneg_left hhalf (by norm_num : (0 : ℝ) ≤ 4)
      have h4 : (4 : ℝ) * (t ^ r / (2 : ℝ) ^ r) = (2 : ℝ) ^ (2 - r) * t ^ r := by
        rw [sub_eq_add_neg, Real.rpow_add zero_lt_two, Real.rpow_neg zero_le_two, Real.rpow_two]
        ring
      linarith
    linarith
  · push Not at ht2
    let g : ℝ → ℝ := fun x ↦ (x - 1) ^ r + r * x - (2 : ℝ) ^ (2 - r) * x ^ r
    let g' : ℝ → ℝ := fun x ↦ r * ((x - 1) ^ (r - 1) + 1 - (2 : ℝ) ^ (2 - r) * x ^ (r - 1))
    have hg_cont : ContinuousOn g (Set.Ici 2) := by
      refine Continuous.continuousOn ?_
      exact (((continuous_id.sub continuous_const).rpow_const fun _ ↦ Or.inr hr0.le).add
        (continuous_const.mul continuous_id)).sub
        (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hr0.le))
    have hg_deriv : ∀ x ∈ Set.Ioi (2 : ℝ), HasDerivAt g (g' x) x := by
      intro x _
      have d1 : HasDerivAt (fun y : ℝ ↦ (y - 1) ^ r) (1 * r * (x - 1) ^ (r - 1)) x :=
        ((hasDerivAt_id x).sub_const 1).rpow_const (Or.inr hr1.le)
      have d2 : HasDerivAt (fun y : ℝ ↦ r * y) (r * 1) x := (hasDerivAt_id x).const_mul r
      have d3 : HasDerivAt (fun y : ℝ ↦ (2 : ℝ) ^ (2 - r) * y ^ r)
          ((2 : ℝ) ^ (2 - r) * (1 * r * x ^ (r - 1))) x :=
        ((hasDerivAt_id x).rpow_const (Or.inr hr1.le)).const_mul ((2 : ℝ) ^ (2 - r))
      convert (d1.add d2).sub d3 using 1
      dsimp [g']; ring
    have hg_nonpos : ∀ x ∈ Set.Ioi (2 : ℝ), g' x ≤ 0 := by
      intro x hx
      rw [Set.mem_Ioi] at hx
      set θ : ℝ := r - 1
      have hθ0 : 0 < θ := sub_pos.2 hr1
      have hθ1 : θ ≤ 1 := by linarith
      have hx2 : 0 < x / 2 := half_pos (by linarith)
      have ht1_tan := rpow_le_tangent_of_pos (by linarith : (0 : ℝ) ≤ x - 1) hx2 hθ0 hθ1
      have h1_tan := rpow_le_tangent_of_pos zero_le_one hx2 hθ0 hθ1
      rw [Real.one_rpow] at h1_tan
      have hsum_tan : (x - 1) ^ θ + 1 ≤ 2 * (x / 2) ^ θ := by
        have hcancel : ((x / 2) ^ θ + θ * (x / 2) ^ (θ - 1) * (x - 1 - x / 2)) +
            ((x / 2) ^ θ + θ * (x / 2) ^ (θ - 1) * (1 - x / 2)) = 2 * (x / 2) ^ θ := by ring
        linarith
      have h2_id : 2 * (x / 2) ^ (r - 1) = (2 : ℝ) ^ (2 - r) * x ^ (r - 1) := by
        rw [Real.div_rpow (by linarith : 0 ≤ x) zero_le_two]
        have hpow2 : (2 : ℝ) / (2 : ℝ) ^ (r - 1) = (2 : ℝ) ^ (2 - r) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg zero_le_two]
          conv_lhs => arg 1; rw [← Real.rpow_one (2 : ℝ)]
          rw [← Real.rpow_add zero_lt_two]
          congr 1; ring
        calc
          2 * (x ^ (r - 1) / (2 : ℝ) ^ (r - 1)) =
              ((2 : ℝ) / (2 : ℝ) ^ (r - 1)) * x ^ (r - 1) := by ring
          _ = (2 : ℝ) ^ (2 - r) * x ^ (r - 1) := by rw [hpow2]
      dsimp [g', θ] at hsum_tan ⊢
      have hbr : (x - 1) ^ (r - 1) + 1 - (2 : ℝ) ^ (2 - r) * x ^ (r - 1) ≤ 0 := by linarith
      exact mul_nonpos_of_nonneg_of_nonpos hr0.le hbr
    have hant : AntitoneOn g (Set.Ici 2) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici (2 : ℝ)) hg_cont
        (fun x hx ↦ (hg_deriv x (by rwa [interior_Ici] at hx)).hasDerivWithinAt)
        (fun x hx ↦ hg_nonpos x (by rwa [interior_Ici] at hx))
    have hgt : g t ≤ g 2 := hant self_mem_Ici (le_of_lt ht2) (le_of_lt ht2)
    have hg2 : g 2 ≤ 1 := by
      dsimp [g]
      norm_num
      rw [← Real.rpow_add zero_lt_two]
      norm_num
      linarith
    have hgoal : (t - 1) ^ r + r * t - (2 : ℝ) ^ (2 - r) * t ^ r ≤ 1 := by
      change g t ≤ 1
      linarith
    linarith

/-- Unit-sphere specialization of the Hilbert-space 2-smoothness inequality (`‖u₀‖ = 1`). -/
private lemma norm_unit_add_rpow_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u₀ w : E} (hu₀ : ‖u₀‖ = 1) (hw0 : w ≠ 0) {r : ℝ} (hr1 : 1 < r) (hr2 : r ≤ 2) :
    ‖u₀ + w‖ ^ r ≤ 1 + r * inner ℝ u₀ w + (2 : ℝ) ^ (2 - r) * ‖w‖ ^ r := by
  have hr0 : 0 < r := zero_lt_one.trans hr1
  have h2pow : (1 : ℝ) ≤ (2 : ℝ) ^ (2 - r) := Real.one_le_rpow one_le_two (sub_nonneg.2 hr2)
  set α : ℝ := inner ℝ u₀ w
  set t : ℝ := ‖w‖
  have htpos : 0 < t := norm_pos_iff.2 hw0
  have hα_abs : |α| ≤ t := by simpa [α, t, hu₀] using abs_real_inner_le_norm u₀ w
  have hα_ge : -t ≤ α := (abs_le.1 hα_abs).1
  have hsq_id : ‖u₀ + w‖ ^ 2 = 1 + 2 * α + t ^ 2 := by
    rw [norm_add_sq_real, hu₀]
    simp [α, t]
  have hnorm_r : ‖u₀ + w‖ ^ r = (1 + 2 * α + t ^ 2) ^ (r / 2) := by
    have h1 : ‖u₀ + w‖ ^ r = (‖u₀ + w‖ ^ (2 : ℝ)) ^ (r / 2) := by
      rw [← Real.rpow_mul (norm_nonneg _)]
      ring_nf
    rw [h1, Real.rpow_two, hsq_id]
  have hx_nonneg : 0 ≤ 1 + 2 * α + t ^ 2 := by rw [← hsq_id]; exact sq_nonneg _
  have hr2_pos : 0 < r / 2 := half_pos hr0
  have hr2_le : r / 2 ≤ 1 := by linarith
  rw [hnorm_r]
  by_cases ht2 : t ≤ 2
  · have htan := rpow_le_tangent_of_pos hx_nonneg zero_lt_one hr2_pos hr2_le
    rw [Real.one_rpow, Real.one_rpow] at htan
    have ht2_r : t ^ 2 ≤ (2 : ℝ) ^ (2 - r) * t ^ r := by
      have hhalf : (t / 2) ^ (2 : ℝ) ≤ (t / 2) ^ r :=
        Real.rpow_le_rpow_of_exponent_ge (by positivity) (by linarith) hr2
      rw [Real.div_rpow htpos.le zero_le_two, Real.div_rpow htpos.le zero_le_two,
        Real.rpow_two] at hhalf
      have hmul := mul_le_mul_of_nonneg_left hhalf (by norm_num : (0 : ℝ) ≤ 4)
      have h4 : (4 : ℝ) * (t ^ r / (2 : ℝ) ^ r) = (2 : ℝ) ^ (2 - r) * t ^ r := by
        rw [sub_eq_add_neg, Real.rpow_add zero_lt_two, Real.rpow_neg zero_le_two, Real.rpow_two]
        ring
      linarith
    have hr_half : (r / 2) * t ^ 2 ≤ (2 : ℝ) ^ (2 - r) * t ^ r := by
      have h1 : (r / 2) * t ^ 2 ≤ 1 * t ^ 2 := mul_le_mul_of_nonneg_right hr2_le (sq_nonneg t)
      linarith
    linarith
  · push Not at ht2
    have ht1 : 1 < t := by linarith
    by_cases hα0 : 0 ≤ α
    · have hb_pos : 0 < t ^ 2 := sq_pos_of_pos htpos
      have hb1 : (t ^ 2) ^ (r / 2) = t ^ r := by
        rw [← Real.rpow_two, ← Real.rpow_mul htpos.le]; ring_nf
      have hb2 : (t ^ 2) ^ (r / 2 - 1) = t ^ (r - 2) := by
        rw [← Real.rpow_two, ← Real.rpow_mul htpos.le]; ring_nf
      have htr2_le1 : t ^ (r - 2) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos ht1.le (sub_nonpos.2 hr2)
      have htr2_pos : 0 < t ^ (r - 2) := Real.rpow_pos_of_pos htpos _
      have htan := rpow_le_tangent_of_pos hx_nonneg hb_pos hr2_pos hr2_le
      rw [hb1, hb2] at htan
      have htan_expand : t ^ r + r / 2 * t ^ (r - 2) * (1 + 2 * α + t ^ 2 - t ^ 2) =
            t ^ r + (r / 2) * t ^ (r - 2) + r * t ^ (r - 2) * α := by ring
      rw [htan_expand] at htan
      have h1 : r * t ^ (r - 2) * α ≤ r * α := by
        have := mul_le_mul_of_nonneg_left htr2_le1 hr0.le
        nlinarith
      have h2 : (r / 2) * t ^ (r - 2) ≤ 1 := by nlinarith
      have h3 : t ^ r ≤ (2 : ℝ) ^ (2 - r) * t ^ r :=
        le_mul_of_one_le_left (Real.rpow_nonneg htpos.le r) h2pow
      linarith
    · push Not at hα0
      have ht1_ge1 : 1 ≤ t - 1 := by linarith
      have hb_pos : 0 < (t - 1) ^ 2 := sq_pos_of_pos (by linarith)
      have hb1 : ((t - 1) ^ 2) ^ (r / 2) = (t - 1) ^ r := by
        rw [← Real.rpow_two, ← Real.rpow_mul (by linarith : 0 ≤ t - 1)]; ring_nf
      have hb2 : ((t - 1) ^ 2) ^ (r / 2 - 1) = (t - 1) ^ (r - 2) := by
        rw [← Real.rpow_two, ← Real.rpow_mul (by linarith : 0 ≤ t - 1)]; ring_nf
      have htr2_le1 : (t - 1) ^ (r - 2) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos ht1_ge1 (sub_nonpos.2 hr2)
      have htan := rpow_le_tangent_of_pos hx_nonneg hb_pos hr2_pos hr2_le
      rw [hb1, hb2] at htan
      have htan_expand :
          (t - 1) ^ r + r / 2 * (t - 1) ^ (r - 2) * (1 + 2 * α + t ^ 2 - (t - 1) ^ 2) =
            (t - 1) ^ r + r * (t - 1) ^ (r - 2) * (t + α) := by ring
      rw [htan_expand] at htan
      have hta_nn : 0 ≤ t + α := by linarith
      have h1 : r * (t - 1) ^ (r - 2) * (t + α) ≤ r * (t + α) := by
        have := mul_le_mul_of_nonneg_left htr2_le1 hr0.le
        nlinarith
      have hend := sub_one_rpow_add_mul_le ht1 hr1 hr2
      linarith

/-- **Hilbert-space 2-smoothness inequality (`1 < r ≤ 2`)**:
for any vectors `u, v` in a real inner product space `E`,
`‖u + v‖ ^ r ≤ ‖u‖ ^ r + (if u = 0 then 0 else r * ‖u‖ ^ (r - 2) * ⟪u, v⟫) +
2 ^ (2 - r) * ‖v‖ ^ r`. -/
theorem norm_add_rpow_le_of_one_lt_le_two {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [DecidableEq E] (u v : E) {r : ℝ} (hr1 : 1 < r) (hr2 : r ≤ 2) :
    ‖u + v‖ ^ r ≤ ‖u‖ ^ r + (if u = 0 then 0 else r * ‖u‖ ^ (r - 2) * inner ℝ u v) +
        (2 : ℝ) ^ (2 - r) * ‖v‖ ^ r := by
  have hr0 : 0 < r := zero_lt_one.trans hr1
  have h2pow : (1 : ℝ) ≤ (2 : ℝ) ^ (2 - r) := Real.one_le_rpow one_le_two (sub_nonneg.2 hr2)
  by_cases hu : u = 0
  · subst hu
    simp only [zero_add, norm_zero, Real.zero_rpow hr0.ne', ↓reduceIte]
    nlinarith [Real.rpow_nonneg (norm_nonneg v) r]
  · simp only [hu, ↓reduceIte]
    by_cases hv : v = 0
    · subst hv; simp [Real.zero_rpow hr0.ne']
    · have hupos : 0 < ‖u‖ := norm_pos_iff.2 hu
      set c : ℝ := ‖u‖
      set u₀ : E := c⁻¹ • u
      set w : E := c⁻¹ • v
      have hu₀_norm : ‖u₀‖ = 1 := by simp [u₀, c, norm_smul, inv_mul_cancel₀ hupos.ne']
      have hw0 : w ≠ 0 := smul_ne_zero (inv_ne_zero hupos.ne') hv
      have hunit_ineq := norm_unit_add_rpow_le hu₀_norm hw0 hr1 hr2
      have hscale_lhs : ‖u + v‖ ^ r = c ^ r * ‖u₀ + w‖ ^ r := by
        have huv : u + v = c • (u₀ + w) := by
          dsimp [u₀, w]
          rw [smul_add, smul_smul, mul_inv_cancel₀ hupos.ne', one_smul,
            smul_smul, mul_inv_cancel₀ hupos.ne', one_smul]
        rw [huv, norm_smul, Real.norm_of_nonneg hupos.le, Real.mul_rpow hupos.le (norm_nonneg _)]
      have hscale_v : ‖v‖ ^ r = c ^ r * ‖w‖ ^ r := by
        have hv_eq : v = c • w := by
          dsimp [w]; rw [smul_smul, mul_inv_cancel₀ hupos.ne', one_smul]
        rw [hv_eq, norm_smul, Real.norm_of_nonneg hupos.le, Real.mul_rpow hupos.le (norm_nonneg _)]
      have hscale_inner : c ^ r * (r * inner ℝ u₀ w) = r * ‖u‖ ^ (r - 2) * inner ℝ u v := by
        have hcr : ‖u‖ ^ r * (‖u‖⁻¹ * ‖u‖⁻¹) = ‖u‖ ^ (r - 2) := by
          have h2 : ‖u‖⁻¹ * ‖u‖⁻¹ = ‖u‖ ^ (-(2 : ℝ)) := by
            rw [Real.rpow_neg hupos.le, Real.rpow_two]; ring
          rw [h2, ← Real.rpow_add hupos, sub_eq_add_neg]
        dsimp [u₀, w, c]
        rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
        calc
          ‖u‖ ^ r * (r * (‖u‖⁻¹ * (‖u‖⁻¹ * inner ℝ u v))) =
              r * (‖u‖ ^ r * (‖u‖⁻¹ * ‖u‖⁻¹)) * inner ℝ u v := by ring
          _ = r * ‖u‖ ^ (r - 2) * inner ℝ u v := by rw [hcr]
      rw [hscale_lhs, hscale_v, ← hscale_inner]
      have hmul := mul_le_mul_of_nonneg_left hunit_ineq (Real.rpow_pos_of_pos hupos r).le
      calc
        c ^ r * ‖u₀ + w‖ ^ r ≤ c ^ r * (1 + r * inner ℝ u₀ w + (2 : ℝ) ^ (2 - r) * ‖w‖ ^ r) := hmul
        _ = c ^ r + c ^ r * (r * inner ℝ u₀ w) + (2 : ℝ) ^ (2 - r) * (c ^ r * ‖w‖ ^ r) := by ring

end PowerInequalities

/-! ### Hilbert-space von Bahr–Esseen martingale inequality (Lemma B.1) -/

private lemma integrable_of_integrable_norm_rpow {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup E]
    {f : Ω → E} {p : ℝ} (hp1 : 1 < p) (hf_sm : AEStronglyMeasurable f P)
    (hfp : Integrable (fun ω ↦ ‖f ω‖ ^ p) P) : Integrable f P := by
  refine ((integrable_const (1 : ℝ)).add hfp).mono' hf_sm (ae_of_all _ fun ω ↦ ?_)
  simp only [Pi.add_apply]
  by_cases h1 : ‖f ω‖ ≤ 1
  · linarith [Real.rpow_nonneg (norm_nonneg (f ω)) p]
  · have hle := Real.rpow_le_rpow_of_exponent_le (not_le.1 h1).le hp1.le
    rw [Real.rpow_one] at hle; linarith

private lemma integrable_rpow_of_nonneg_le_one {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → ℝ} (hW_nn : ∀ ω, 0 ≤ W ω)
    (hW_int : Integrable W P) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    Integrable (fun ω ↦ W ω ^ θ) P := by
  refine ((integrable_const (1 : ℝ)).add hW_int).mono'
    ((Real.continuous_rpow_const hθ0.le).comp_aestronglyMeasurable (m := mΩ) hW_int.1)
    (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (hW_nn ω) θ)]
  simp only [Pi.add_apply]
  by_cases h1 : W ω ≤ 1
  · linarith [Real.rpow_le_one (hW_nn ω) h1 hθ0.le, hW_nn ω]
  · linarith [Real.rpow_le_self_of_one_le (not_le.1 h1).le hθ1, hW_nn ω]

section VonBahrEsseen

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- Helper: partial sums `martingaleSum X k` of a martingale difference sequence are
`ℱ k`-strongly measurable. -/
private lemma stronglyMeasurable_martingaleSum {P : Measure Ω}
    {X : ℕ → Ω → E} {ℱ : Filtration ℕ mΩ} (hX : MeasureTheory.IsMartingaleDifference X ℱ P)
    (k : ℕ) : StronglyMeasurable[ℱ k] (MeasureTheory.martingaleSum X k) := by
  induction k with
  | zero =>
    have h0 : MeasureTheory.martingaleSum X 0 = 0 :=
      funext fun ω ↦ MeasureTheory.martingaleSum_zero X ω
    rw [h0]
    exact stronglyMeasurable_zero
  | succ j ih =>
    have h1 : StronglyMeasurable[ℱ (j + 1)] (MeasureTheory.martingaleSum X j) :=
      ih.mono (ℱ.mono (Nat.le_succ j))
    have h2 : StronglyMeasurable[ℱ (j + 1)] (X j) := hX.stronglyMeasurable_succ j
    have hsum : MeasureTheory.martingaleSum X (j + 1) = MeasureTheory.martingaleSum X j + X j :=
      funext fun ω ↦ MeasureTheory.martingaleSum_succ X j ω
    rw [hsum]
    exact h1.add h2

omit [CompleteSpace E] in
/-- Helper: `‖martingaleSum X k ω‖ ^ r` is integrable for `1 < r ≤ 2` whenever each increment
has integrable `r`-th norm moment. -/
private lemma integrable_norm_martingaleSum_rpow {P : Measure Ω}
    {X : ℕ → Ω → E} {ℱ : Filtration ℕ mΩ} (hX : MeasureTheory.IsMartingaleDifference X ℱ P)
    {r : ℝ} (hr1 : 1 < r) {T : ℕ} (hint : ∀ k < T, Integrable (fun ω ↦ ‖X k ω‖ ^ r) P) :
    Integrable (fun ω ↦ ‖MeasureTheory.martingaleSum X T ω‖ ^ r) P := by
  have hr0 : 0 < r := zero_lt_one.trans hr1
  induction T with
  | zero => simp [MeasureTheory.martingaleSum_zero, Real.zero_rpow hr0.ne']
  | succ k ih =>
    have ih' := ih fun j hj ↦ hint j (Nat.lt_succ_of_lt hj)
    have hXk := hint k (Nat.lt_succ_self k)
    have hsm : StronglyMeasurable (fun ω ↦ ‖MeasureTheory.martingaleSum X (k + 1) ω‖ ^ r) := by
      have h1 := ((stronglyMeasurable_martingaleSum hX (k + 1)).mono (ℱ.le (k + 1))).norm
      exact (Real.continuous_rpow_const hr0.le).comp_stronglyMeasurable h1
    refine ((ih'.add hXk).const_mul ((2 : ℝ) ^ (r - 1))).mono' hsm.aestronglyMeasurable ?_
    refine ae_of_all _ fun ω ↦ ?_
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) r),
      MeasureTheory.martingaleSum_succ]
    calc
      ‖MeasureTheory.martingaleSum X k ω + X k ω‖ ^ r ≤
          (‖MeasureTheory.martingaleSum X k ω‖ + ‖X k ω‖) ^ r :=
        Real.rpow_le_rpow (norm_nonneg _) (norm_add_le _ _) hr0.le
      _ ≤ (2 : ℝ) ^ (r - 1) * (‖MeasureTheory.martingaleSum X k ω‖ ^ r + ‖X k ω‖ ^ r) :=
        add_rpow_le_two_rpow_mul (norm_nonneg _) (norm_nonneg _) hr1.le

/-- Bounded case of `integral_inner_eq_zero_of_isMartingaleDifference`. -/
private lemma integral_inner_eq_zero_of_isMartingaleDifference_bdd {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → E} {ℱ : Filtration ℕ mΩ}
    (hX : MeasureTheory.IsMartingaleDifference X ℱ P) (k : ℕ) {ψ : Ω → E}
    (hψ_sm : StronglyMeasurable[ℱ k] ψ) {C : ℝ} (hC : 0 ≤ C) (hψ_bdd : ∀ ω, ‖ψ ω‖ ≤ C) :
    ∫ ω, inner ℝ (ψ ω) (X k ω) ∂P = 0 := by
  classical
  let s : ℕ → @SimpleFunc Ω (ℱ k) E := hψ_sm.approxBounded C
  have hs_lim : ∀ ω, Tendsto (fun n ↦ s n ω) atTop (𝓝 (ψ ω)) :=
    fun ω ↦ hψ_sm.tendsto_approxBounded_of_norm_le (hψ_bdd ω)
  have hs_norm : ∀ n ω, ‖s n ω‖ ≤ C := by
    intro n ω
    dsimp [s, StronglyMeasurable.approxBounded]
    set y : E := hψ_sm.approx n ω
    rw [norm_smul, Real.norm_of_nonneg (le_min zero_le_one (div_nonneg hC (norm_nonneg y)))]
    by_cases hy0 : ‖y‖ = 0
    · simp [hy0, hC]
    · have hy_pos : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg y) (Ne.symm hy0)
      calc
        min 1 (C / ‖y‖) * ‖y‖ ≤ (C / ‖y‖) * ‖y‖ :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hy_pos.le
        _ = C := div_mul_cancel₀ C hy0
  have hs_zero : ∀ n, ∫ ω, inner ℝ (s n ω) (X k ω) ∂P = 0 := by
    intro n
    let f : E → Ω → ℝ := fun c ↦ ((s n) ⁻¹' {c}).indicator (fun ω' ↦ inner ℝ c (X k ω'))
    have hf_int : ∀ c : E, Integrable (f c) P := fun c ↦ by
      have hmeas : MeasurableSet[ℱ k] (s n ⁻¹' {c}) :=
        @SimpleFunc.measurableSet_fiber Ω E (ℱ k) (s n) c
      rw [integrable_indicator_iff (ℱ.le k _ hmeas)]
      exact ((hX.integrable k).const_inner c).integrableOn
    have hsum : (fun ω ↦ inner ℝ (s n ω) (X k ω)) =
        fun ω ↦ ∑ c ∈ @SimpleFunc.range Ω E (ℱ k) (s n), f c ω := by
      ext ω
      dsimp [f]
      rw [Finset.sum_eq_single (s n ω)]
      · simp
      · intro c _ hc
        simp [Set.indicator, Ne.symm hc]
      · intro hnot
        exact absurd (@SimpleFunc.mem_range_self Ω E (ℱ k) (s n) ω) hnot
    rw [hsum, integral_finsetSum _ fun c _ ↦ hf_int c]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    dsimp [f]
    have hmeas : MeasurableSet[ℱ k] (s n ⁻¹' {c}) :=
      @SimpleFunc.measurableSet_fiber Ω E (ℱ k) (s n) c
    rw [integral_indicator (ℱ.le k _ hmeas)]
    have hlin : (fun ω' ↦ inner ℝ c (X k ω')) = fun ω' ↦ (innerSL ℝ c) (X k ω') := rfl
    rw [hlin, ContinuousLinearMap.integral_comp_comm _ (hX.integrable k).integrableOn]
    have hset : ∫ ω' in s n ⁻¹' {c}, X k ω' ∂P = 0 := by
      rw [← setIntegral_condExp (ℱ.le k) (hX.integrable k) hmeas]
      exact (setIntegral_congr_ae (ℱ.le k _ hmeas)
        ((hX.condExp_ae_eq_zero k).mono fun ω h0 _ ↦ h0)).trans (by simp)
    rw [hset, map_zero]
  have htend : Tendsto (fun n ↦ ∫ ω, inner ℝ (s n ω) (X k ω) ∂P) atTop
      (𝓝 (∫ ω, inner ℝ (ψ ω) (X k ω) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun ω ↦ C * ‖X k ω‖) ?_
      ((hX.integrable k).norm.const_mul C) ?_ ?_
    · intro n
      exact (((s n).stronglyMeasurable.mono (ℱ.le k)).inner
        ((hX.stronglyMeasurable_succ k).mono (ℱ.le (k + 1)))).aestronglyMeasurable
    · intro n
      refine ae_of_all _ fun ω ↦ ?_
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hs_norm n ω) (norm_nonneg _))
    · refine ae_of_all _ fun ω ↦ ?_
      exact (hs_lim ω).inner tendsto_const_nhds
  simp only [hs_zero] at htend
  exact tendsto_nhds_unique htend tendsto_const_nhds

/-- Helper: cross term `inner ℝ (φ ω) (X k ω)` has zero expectation when `φ` is
`ℱ k`-strongly measurable, `‖φ‖ * ‖X k‖` is integrable, and `P[X k | ℱ k] =ᵐ[P] 0`. -/
private lemma integral_inner_eq_zero_of_isMartingaleDifference {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → E} {ℱ : Filtration ℕ mΩ}
    (hX : MeasureTheory.IsMartingaleDifference X ℱ P) (k : ℕ) {φ : Ω → E}
    (hφ_sm : StronglyMeasurable[ℱ k] φ) (hint_prod : Integrable (fun ω ↦ ‖φ ω‖ * ‖X k ω‖) P) :
    ∫ ω, inner ℝ (φ ω) (X k ω) ∂P = 0 := by
  let φM : ℕ → Ω → E := fun M ω ↦ if ‖φ ω‖ ≤ (M : ℝ) then φ ω else 0
  have hφM_sm : ∀ M : ℕ, StronglyMeasurable[ℱ k] (φM M) := fun M ↦
    StronglyMeasurable.ite (hφ_sm.norm.measurable measurableSet_Iic) hφ_sm stronglyMeasurable_zero
  have hφM_bdd : ∀ M : ℕ, ∀ ω, ‖φM M ω‖ ≤ (M : ℝ) := by
    intro M ω
    dsimp [φM]
    split_ifs with h
    · exact h
    · simp
  have hφM_norm : ∀ M : ℕ, ∀ ω, ‖φM M ω‖ ≤ ‖φ ω‖ := by
    intro M ω
    dsimp [φM]
    split_ifs
    · exact le_rfl
    · simp
  have hφM_zero : ∀ M : ℕ, ∫ ω, inner ℝ (φM M ω) (X k ω) ∂P = 0 := fun M ↦
    integral_inner_eq_zero_of_isMartingaleDifference_bdd hX k (hφM_sm M)
      (Nat.cast_nonneg M) (hφM_bdd M)
  have htend : Tendsto (fun M : ℕ ↦ ∫ ω, inner ℝ (φM M ω) (X k ω) ∂P) atTop
      (𝓝 (∫ ω, inner ℝ (φ ω) (X k ω) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun ω ↦ ‖φ ω‖ * ‖X k ω‖) ?_ hint_prod ?_ ?_
    · intro M
      exact (((hφM_sm M).mono (ℱ.le k)).inner
        ((hX.stronglyMeasurable_succ k).mono (ℱ.le (k + 1)))).aestronglyMeasurable
    · intro M
      refine ae_of_all _ fun ω ↦ ?_
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hφM_norm M ω) (norm_nonneg _))
    · refine ae_of_all _ fun ω ↦ ?_
      refine Tendsto.inner ?_ tendsto_const_nhds
      refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil ‖φ ω‖) fun M hM ↦ ?_
      dsimp [φM]
      rw [ite_eq_left_iff.2 fun hnot : ¬‖φ ω‖ ≤ (M : ℝ) ↦ absurd (Nat.ceil_le.1 hM) hnot]
  simp only [hφM_zero] at htend
  exact tendsto_nhds_unique htend tendsto_const_nhds

/-- **Hilbert-space von Bahr–Esseen inequality (Lemma B.1)**:
for any discrete-time martingale difference sequence `X : ℕ → Ω → E` in a real Hilbert space `E`
and any `1 < r ≤ 2`,
`∫ ω, ‖martingaleSum X T ω‖ ^ r ∂P ≤ 2 ^ (2 - r) * ∑ k ∈ Finset.range T, ∫ ω, ‖X k ω‖ ^ r ∂P`. -/
theorem vonBahrEsseen_hilbert {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → E} {ℱ : Filtration ℕ mΩ} (hX : MeasureTheory.IsMartingaleDifference X ℱ P)
    {r : ℝ} (hr1 : 1 < r) (hr2 : r ≤ 2) {T : ℕ}
    (hint : ∀ k < T, Integrable (fun ω ↦ ‖X k ω‖ ^ r) P) :
    ∫ ω, ‖MeasureTheory.martingaleSum X T ω‖ ^ r ∂P ≤
      (2 : ℝ) ^ (2 - r) * ∑ k ∈ Finset.range T, ∫ ω, ‖X k ω‖ ^ r ∂P := by
  classical
  have hr0 : 0 < r := zero_lt_one.trans hr1
  have hr1_pos : 0 < r - 1 := sub_pos.2 hr1
  induction T with
  | zero => simp [MeasureTheory.martingaleSum_zero, Real.zero_rpow hr0.ne']
  | succ k ih =>
    have ih' := ih fun j hj ↦ hint j (Nat.lt_succ_of_lt hj)
    have hSk_int :=
      integrable_norm_martingaleSum_rpow hX hr1 fun j hj ↦ hint j (Nat.lt_succ_of_lt hj)
    have hSk1_int := integrable_norm_martingaleSum_rpow hX hr1 hint
    have hXk_int := hint k (Nat.lt_succ_self k)
    let S : Ω → E := MeasureTheory.martingaleSum X k
    let φ : Ω → E := fun ω ↦ if S ω = 0 then 0 else (r * ‖S ω‖ ^ (r - 2)) • S ω
    have hφ_sm : StronglyMeasurable[ℱ k] φ := by
      have hS_sm := stronglyMeasurable_martingaleSum hX k
      have hmeas_zero : MeasurableSet[ℱ k] {ω | S ω = 0} :=
        hS_sm.measurableSet_eq_fun stronglyMeasurable_zero
      have hcoeff : StronglyMeasurable[ℱ k] (fun ω ↦ r * ‖S ω‖ ^ (r - 2)) :=
        (measurable_const.mul (hS_sm.norm.measurable.pow_const (r - 2))).stronglyMeasurable
      exact StronglyMeasurable.ite hmeas_zero stronglyMeasurable_zero (hcoeff.smul hS_sm)
    have hφ_norm : ∀ ω, ‖φ ω‖ ≤ r * ‖S ω‖ ^ (r - 1) := by
      intro ω
      dsimp [φ]
      split_ifs with h0
      · simp [h0, Real.zero_rpow hr1_pos.ne']
      · have hSpos : 0 < ‖S ω‖ := norm_pos_iff.2 h0
        rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hr0.le (Real.rpow_nonneg hSpos.le _))]
        have hexp : ‖S ω‖ ^ (r - 2) * ‖S ω‖ = ‖S ω‖ ^ (r - 1) := by
          conv_rhs => rw [show r - 1 = (r - 2) + 1 by ring, Real.rpow_add hSpos, Real.rpow_one]
        nlinarith
    have hint_prod : Integrable (fun ω ↦ ‖φ ω‖ * ‖X k ω‖) P := by
      have hsm_prod : StronglyMeasurable (fun ω ↦ ‖φ ω‖ * ‖X k ω‖) :=
        (hφ_sm.mono (ℱ.le k)).norm.mul ((hX.stronglyMeasurable_succ k).mono (ℱ.le (k + 1))).norm
      have hdom : Integrable (fun ω ↦ (r - 1) * ‖S ω‖ ^ r + ‖X k ω‖ ^ r) P :=
        (hSk_int.const_mul (r - 1)).add hXk_int
      refine hdom.mono' hsm_prod.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      have hw1 : 0 ≤ (r - 1) / r := div_nonneg hr1_pos.le hr0.le
      have hw2 : 0 ≤ 1 / r := div_nonneg zero_le_one hr0.le
      have hwsum : (r - 1) / r + 1 / r = 1 := by field_simp [hr0.ne']; ring
      have hyoung := Real.geom_mean_le_arith_mean2_weighted hw1 hw2
        (Real.rpow_nonneg (norm_nonneg (S ω)) r) (Real.rpow_nonneg (norm_nonneg (X k ω)) r) hwsum
      rw [← Real.rpow_mul (norm_nonneg (S ω)),
        show r * ((r - 1) / r) = r - 1 by field_simp [hr0.ne'],
        ← Real.rpow_mul (norm_nonneg (X k ω)),
        show r * (1 / r) = 1 by field_simp [hr0.ne'], Real.rpow_one] at hyoung
      have hmul := mul_le_mul_of_nonneg_left hyoung hr0.le
      have hr_alg : r * ((r - 1) / r * ‖S ω‖ ^ r + 1 / r * ‖X k ω‖ ^ r) =
          (r - 1) * ‖S ω‖ ^ r + ‖X k ω‖ ^ r := by field_simp [hr0.ne']
      rw [hr_alg, ← mul_assoc] at hmul
      exact (mul_le_mul_of_nonneg_right (hφ_norm ω) (norm_nonneg _)).trans hmul
    have hcross_zero : ∫ ω, inner ℝ (φ ω) (X k ω) ∂P = 0 :=
      integral_inner_eq_zero_of_isMartingaleDifference hX k hφ_sm hint_prod
    have hinner_eq : ∀ ω,
        (if S ω = 0 then (0 : ℝ) else r * ‖S ω‖ ^ (r - 2) * inner ℝ (S ω) (X k ω)) =
          inner ℝ (φ ω) (X k ω) := by
      intro ω
      dsimp [φ]
      split_ifs with h0
      · simp
      · rw [inner_smul_left, RCLike.conj_to_real]
    have hcross_int : Integrable (fun ω ↦ inner ℝ (φ ω) (X k ω)) P := by
      refine hint_prod.mono'
        (((hφ_sm.mono (ℱ.le k)).inner
          ((hX.stronglyMeasurable_succ k).mono (ℱ.le (k + 1)))).aestronglyMeasurable)
        (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs]
      exact abs_real_inner_le_norm (φ ω) (X k ω)
    have hstep_int : ∫ ω, ‖MeasureTheory.martingaleSum X (k + 1) ω‖ ^ r ∂P ≤
        ∫ ω, ‖S ω‖ ^ r ∂P + ∫ ω, inner ℝ (φ ω) (X k ω) ∂P +
          (2 : ℝ) ^ (2 - r) * ∫ ω, ‖X k ω‖ ^ r ∂P := by
      change Integrable (fun ω ↦ ‖S ω‖ ^ r) P at hSk_int
      have h12_int : Integrable (fun ω ↦ ‖S ω‖ ^ r + inner ℝ (φ ω) (X k ω)) P :=
        hSk_int.add hcross_int
      have hmono := integral_mono hSk1_int
        (h12_int.add (hXk_int.const_mul ((2 : ℝ) ^ (2 - r)))) fun ω ↦ ?_
      · simp only [Pi.add_apply] at hmono
        rwa [integral_add h12_int (hXk_int.const_mul _),
          integral_add hSk_int hcross_int, integral_const_mul] at hmono
      · dsimp only [Pi.add_apply]
        rw [MeasureTheory.martingaleSum_succ, ← hinner_eq ω]
        exact norm_add_rpow_le_of_one_lt_le_two (S ω) (X k ω) hr1 hr2
    rw [hcross_zero, add_zero] at hstep_int
    rw [Finset.sum_range_succ, mul_add]
    linarith [hstep_int, ih']

/-- First-moment corollary of the Hilbert-space von Bahr–Esseen inequality via Jensen/concavity
`E[Y] ≤ E[Y^r]^(1/r)` for `1 < r ≤ 2`. -/
theorem integral_norm_martingaleSum_le {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → E} {ℱ : Filtration ℕ mΩ} (hX : MeasureTheory.IsMartingaleDifference X ℱ P)
    {r : ℝ} (hr1 : 1 < r) (hr2 : r ≤ 2) {T : ℕ}
    (hint : ∀ k < T, Integrable (fun ω ↦ ‖X k ω‖ ^ r) P) :
    ∫ ω, ‖MeasureTheory.martingaleSum X T ω‖ ∂P ≤
      ((2 : ℝ) ^ (2 - r) * ∑ k ∈ Finset.range T, ∫ ω, ‖X k ω‖ ^ r ∂P) ^ (1 / r) := by
  have hr0 : 0 < r := zero_lt_one.trans hr1
  have hSr_int := integrable_norm_martingaleSum_rpow hX hr1 hint
  have hS1_int : Integrable (fun ω ↦ ‖MeasureTheory.martingaleSum X T ω‖) P :=
    (integrable_of_integrable_norm_rpow hr1
      ((stronglyMeasurable_martingaleSum hX T).mono (ℱ.le T)).aestronglyMeasurable
      hSr_int).norm
  set b : ℝ := ∫ ω, ‖MeasureTheory.martingaleSum X T ω‖ ∂P
  have hb_nonneg : 0 ≤ b := integral_nonneg fun _ ↦ norm_nonneg _
  have hb_rpow : b ^ r ≤ ∫ ω, ‖MeasureTheory.martingaleSum X T ω‖ ^ r ∂P := by
    by_cases hb0 : b = 0
    · rw [hb0, Real.zero_rpow hr0.ne']
      exact integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) r
    · have hbpos : 0 < b := lt_of_le_of_ne hb_nonneg (Ne.symm hb0)
      have hbr_pos : 0 < b ^ r := Real.rpow_pos_of_pos hbpos r
      have htan : ∀ ω, ‖MeasureTheory.martingaleSum X T ω‖ ≤
          b + (1 / r) * (b ^ r) ^ (1 / r - 1) *
            (‖MeasureTheory.martingaleSum X T ω‖ ^ r - b ^ r) := by
        intro ω
        have h := rpow_le_tangent_of_pos
          (Real.rpow_nonneg (norm_nonneg (MeasureTheory.martingaleSum X T ω)) r) hbr_pos
          (inv_pos.2 hr0) (inv_le_one_of_one_le₀ hr1.le)
        rw [← Real.rpow_mul (norm_nonneg _), mul_inv_cancel₀ hr0.ne', Real.rpow_one,
          ← Real.rpow_mul hbpos.le, mul_inv_cancel₀ hr0.ne', Real.rpow_one] at h
        simpa [one_div] using h
      have hint_rhs : Integrable (fun ω ↦ b + (1 / r) * (b ^ r) ^ (1 / r - 1) *
          (‖MeasureTheory.martingaleSum X T ω‖ ^ r - b ^ r)) P :=
        (integrable_const b).add ((hSr_int.sub (integrable_const (b ^ r))).const_mul _)
      have hmono := integral_mono hS1_int hint_rhs htan
      have hrhs_eval : ∫ ω, (b + (1 / r) * (b ^ r) ^ (1 / r - 1) *
            (‖MeasureTheory.martingaleSum X T ω‖ ^ r - b ^ r)) ∂P =
          b + (1 / r) * (b ^ r) ^ (1 / r - 1) *
            ((∫ ω, ‖MeasureTheory.martingaleSum X T ω‖ ^ r ∂P) - b ^ r) := by
        rw [integral_add (f := fun _ ↦ b)
            (g := fun ω ↦ (1 / r) * (b ^ r) ^ (1 / r - 1) *
              (‖MeasureTheory.martingaleSum X T ω‖ ^ r - b ^ r))
            (integrable_const b) ((hSr_int.sub (integrable_const (b ^ r))).const_mul _),
          integral_const_mul, integral_sub hSr_int (integrable_const (b ^ r)),
          integral_const, integral_const, probReal_univ, one_smul, one_smul]
      rw [hrhs_eval] at hmono
      have hc_pos : 0 < (1 / r) * (b ^ r) ^ (1 / r - 1) :=
        mul_pos (one_div_pos.2 hr0) (Real.rpow_pos_of_pos hbr_pos _)
      nlinarith
  have hvbe := vonBahrEsseen_hilbert hX hr1 hr2 hint
  have htot := hb_rpow.trans hvbe
  have h1r : b = (b ^ r) ^ (1 / r) := by
    rw [← Real.rpow_mul hb_nonneg, mul_one_div_cancel hr0.ne', Real.rpow_one]
  rw [h1r]
  exact Real.rpow_le_rpow (Real.rpow_nonneg hb_nonneg r) htot (one_div_nonneg.2 hr0.le)

end VonBahrEsseen

/-! ### Affine noise peeling (Lemma B.2) -/

section AffineNoisePeeling

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Pointwise deterministic peeling bound for `1 ≤ p` and nonnegative scalars `c_j, σ, α, g_j`:
`(∑_{j < T} c_j^p (σ^p + α^p g_j^p))^(1/p) ≤ σ (∑_{j < T} c_j^p)^(1/p) + α ∑_{j < T} c_j g_j`. -/
theorem affine_noise_peeling_pointwise {p σ α : ℝ} (hp : 1 ≤ p) (hσ : 0 ≤ σ) (hα : 0 ≤ α)
    {T : ℕ} {c g : ℕ → ℝ} (hc : ∀ j < T, 0 ≤ c j) (hg : ∀ j < T, 0 ≤ g j) :
    (∑ j ∈ Finset.range T, c j ^ p * (σ ^ p + α ^ p * g j ^ p)) ^ (1 / p) ≤
      σ * (∑ j ∈ Finset.range T, c j ^ p) ^ (1 / p) + α * ∑ j ∈ Finset.range T, c j * g j := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have h1p0 : 0 < 1 / p := one_div_pos.2 hp0
  have h1p1 : 1 / p ≤ 1 := by rw [one_div]; exact inv_le_one_of_one_le₀ hp
  have hsplit : ∑ j ∈ Finset.range T, c j ^ p * (σ ^ p + α ^ p * g j ^ p) =
      (∑ j ∈ Finset.range T, c j ^ p) * σ ^ p + ∑ j ∈ Finset.range T, (c j * (α * g j)) ^ p := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    rw [Real.mul_rpow (hc j hj) (mul_nonneg hα (hg j hj)), Real.mul_rpow hα (hg j hj)]
    ring
  rw [hsplit]
  have hsum1_nn : 0 ≤ (∑ j ∈ Finset.range T, c j ^ p) * σ ^ p :=
    mul_nonneg (Finset.sum_nonneg fun j hj ↦
      Real.rpow_nonneg (hc j (Finset.mem_range.1 hj)) p) (Real.rpow_nonneg hσ p)
  have hsum2_nn : 0 ≤ ∑ j ∈ Finset.range T, (c j * (α * g j)) ^ p :=
    Finset.sum_nonneg fun j hj ↦
      Real.rpow_nonneg (mul_nonneg (hc j (Finset.mem_range.1 hj))
        (mul_nonneg hα (hg j (Finset.mem_range.1 hj)))) p
  have h1 := add_rpow_le_rpow_add_of_le_one hsum1_nn hsum2_nn h1p0 h1p1
  have hfirst : ((∑ j ∈ Finset.range T, c j ^ p) * σ ^ p) ^ (1 / p) =
      σ * (∑ j ∈ Finset.range T, c j ^ p) ^ (1 / p) := by
    rw [Real.mul_rpow (Finset.sum_nonneg fun j hj ↦
        Real.rpow_nonneg (hc j (Finset.mem_range.1 hj)) p) (Real.rpow_nonneg hσ p),
      ← Real.rpow_mul hσ, mul_one_div_cancel hp0.ne', Real.rpow_one, mul_comm]
  have hsecond : (∑ j ∈ Finset.range T, (c j * (α * g j)) ^ p) ^ (1 / p) ≤
      α * ∑ j ∈ Finset.range T, c j * g j := by
    have haux : ∀ m ≤ T, (∑ j ∈ Finset.range m, (c j * (α * g j)) ^ p) ^ (1 / p) ≤
        ∑ j ∈ Finset.range m, c j * (α * g j) := by
      intro m hm
      induction m with
      | zero => simp [one_div, Real.zero_rpow (inv_ne_zero hp0.ne')]
      | succ k ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        have hnn1 : 0 ≤ ∑ j ∈ Finset.range k, (c j * (α * g j)) ^ p :=
          Finset.sum_nonneg fun j hj ↦
            Real.rpow_nonneg (mul_nonneg
              (hc j ((Finset.mem_range.1 hj).trans (Nat.lt_of_succ_le hm)))
              (mul_nonneg hα (hg j ((Finset.mem_range.1 hj).trans (Nat.lt_of_succ_le hm))))) p
        have hck_nn : 0 ≤ c k * (α * g k) :=
          mul_nonneg (hc k (Nat.lt_of_succ_le hm)) (mul_nonneg hα (hg k (Nat.lt_of_succ_le hm)))
        have hstep := add_rpow_le_rpow_add_of_le_one hnn1 (Real.rpow_nonneg hck_nn p) h1p0 h1p1
        rw [← Real.rpow_mul hck_nn, mul_one_div_cancel hp0.ne', Real.rpow_one] at hstep
        linarith [ih (Nat.le_of_succ_le hm)]
    calc
      (∑ j ∈ Finset.range T, (c j * (α * g j)) ^ p) ^ (1 / p) ≤
          ∑ j ∈ Finset.range T, c j * (α * g j) := haux T le_rfl
      _ = α * ∑ j ∈ Finset.range T, c j * g j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
  linarith

/-- Helper: conditional Jensen monotonicity for `x ↦ (A + x) ^ θ` (`0 < θ ≤ 1`) when `A ≥ 0` is
`𝒢`-strongly measurable and `P[Y | 𝒢] ≤ᵐ[P] Z` with `Y, Z ≥ 0`. -/
private lemma integral_add_rpow_le_of_condExp_le {P : Measure Ω} [IsProbabilityMeasure P]
    {𝒢 : MeasurableSpace Ω} (h𝒢 : 𝒢 ≤ mΩ) {A Y Z : Ω → ℝ}
    (hA_sm : StronglyMeasurable[𝒢] A) (hZ_sm : StronglyMeasurable[𝒢] Z)
    (hA_nn : ∀ ω, 0 ≤ A ω) (hY_nn : ∀ ω, 0 ≤ Y ω) (hZ_nn : ∀ ω, 0 ≤ Z ω)
    (hY_int : Integrable Y P) (hZ_int : Integrable Z P)
    (hAY_int : Integrable (fun ω ↦ A ω + Y ω) P) (hAZ_int : Integrable (fun ω ↦ A ω + Z ω) P)
    (hYZ : P[Y | 𝒢] ≤ᵐ[P] Z) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    ∫ ω, (A ω + Y ω) ^ θ ∂P ≤ ∫ ω, (A ω + Z ω) ^ θ ∂P := by
  have h1_int := integrable_rpow_of_nonneg_le_one
    (fun ω ↦ add_nonneg (hA_nn ω) (hY_nn ω)) hAY_int hθ0 hθ1
  suffices h_eps : ∀ ε : ℝ, 0 < ε → ∫ ω, (A ω + Y ω) ^ θ ∂P ≤ ∫ ω, (A ω + Z ω + ε) ^ θ ∂P by
    have htend : Tendsto (fun n : ℕ ↦ ∫ ω, (A ω + Z ω + ((n : ℝ) + 1)⁻¹) ^ θ ∂P) atTop
        (𝓝 (∫ ω, (A ω + Z ω) ^ θ ∂P)) := by
      refine tendsto_integral_of_dominated_convergence (fun ω ↦ (A ω + Z ω + 1) ^ θ)
        (fun n ↦ (Real.continuous_rpow_const hθ0.le).comp_aestronglyMeasurable
          (hAZ_int.add (integrable_const _)).1)
        (integrable_rpow_of_nonneg_le_one
          (fun ω ↦ by simp only [Pi.add_apply]; linarith [hA_nn ω, hZ_nn ω])
          (hAZ_int.add (integrable_const 1)) hθ0 hθ1)
        (fun n ↦ ae_of_all _ fun ω ↦ by
          have hnn : 0 ≤ A ω + Z ω + ((n : ℝ) + 1)⁻¹ := by
            linarith [hA_nn ω, hZ_nn ω, inv_nonneg.2 (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
          rw [Real.norm_of_nonneg (Real.rpow_nonneg hnn θ)]
          exact Real.rpow_le_rpow hnn (by
            have hle1 : ((n : ℝ) + 1)⁻¹ ≤ 1 :=
              inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
            linarith) hθ0.le)
        (ae_of_all _ fun ω ↦ (Real.continuous_rpow_const hθ0.le).continuousAt.tendsto.comp <| by
          simpa using tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))))
    exact ge_of_tendsto' htend fun n ↦
      h_eps ((n : ℝ) + 1)⁻¹ (inv_pos.2 (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  intro ε hε
  let b : Ω → ℝ := fun ω ↦ A ω + Z ω + ε
  let w : Ω → ℝ := fun ω ↦ θ * b ω ^ (θ - 1)
  have hb_ge : ∀ ω, ε ≤ b ω := fun ω ↦ by dsimp [b]; linarith [hA_nn ω, hZ_nn ω]
  have hb_pos : ∀ ω, 0 < b ω := fun ω ↦ hε.trans_le (hb_ge ω)
  have hw_nn : ∀ ω, 0 ≤ w ω := fun ω ↦ mul_nonneg hθ0.le (Real.rpow_nonneg (hb_pos ω).le _)
  have hw_le : ∀ ω, w ω ≤ θ * ε ^ (θ - 1) := fun ω ↦ mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hε (hb_ge ω) (sub_nonpos.2 hθ1)) hθ0.le
  have hb_sm : StronglyMeasurable[𝒢] b :=
    (hA_sm.add hZ_sm).add (stronglyMeasurable_const : StronglyMeasurable[𝒢] (fun _ : Ω ↦ ε))
  have hw_sm : StronglyMeasurable[𝒢] w :=
    (measurable_const.mul (hb_sm.measurable.pow_const (θ - 1))).stronglyMeasurable
  have hwY_int : Integrable (fun ω ↦ w ω * Y ω) P :=
    (hY_int.const_mul (θ * ε ^ (θ - 1))).mono' ((hw_sm.mono h𝒢).aestronglyMeasurable.mul hY_int.1)
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (hw_nn ω) (hY_nn ω))]
        exact mul_le_mul_of_nonneg_right (hw_le ω) (hY_nn ω))
  have hwZ_int : Integrable (fun ω ↦ w ω * Z ω) P :=
    (hZ_int.const_mul (θ * ε ^ (θ - 1))).mono' ((hw_sm.mono h𝒢).aestronglyMeasurable.mul hZ_int.1)
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (hw_nn ω) (hZ_nn ω))]
        exact mul_le_mul_of_nonneg_right (hw_le ω) (hZ_nn ω))
  have hw_mono : ∫ ω, w ω * Y ω ∂P ≤ ∫ ω, w ω * Z ω ∂P := by
    have hpull := MeasureTheory.condExp_mul_of_stronglyMeasurable_left hw_sm hwY_int hY_int
    rw [← integral_condExp h𝒢]
    refine integral_mono_ae integrable_condExp hwZ_int ?_
    filter_upwards [hpull, hYZ] with ω hp hle
    change P[w * Y | 𝒢] ω ≤ w ω * Z ω
    rw [hp]; exact mul_le_mul_of_nonneg_left hle (hw_nn ω)
  have hb_rpow_int : Integrable (fun ω ↦ b ω ^ θ) P :=
    integrable_rpow_of_nonneg_le_one (fun ω ↦ (hb_pos ω).le) (hAZ_int.add (integrable_const ε))
      hθ0 hθ1
  have hw_sub_int : Integrable (fun ω ↦ w ω * (Y ω - Z ω)) P :=
    (hwY_int.sub hwZ_int).congr (ae_of_all _ fun ω ↦ by simp [mul_sub])
  have hpt : ∀ ω, (A ω + Y ω) ^ θ ≤ b ω ^ θ + w ω * (Y ω - Z ω) := fun ω ↦ by
    have htan := rpow_le_tangent_of_pos (add_nonneg (hA_nn ω) (hY_nn ω)) (hb_pos ω) hθ0 hθ1
    have hmul := mul_le_mul_of_nonneg_left (show A ω + Y ω - b ω ≤ Y ω - Z ω by dsimp [b]; linarith)
      (hw_nn ω)
    dsimp [w]; linarith
  have hmono := integral_mono h1_int (hb_rpow_int.add hw_sub_int) hpt
  simp only [Pi.add_apply] at hmono
  rw [integral_add hb_rpow_int hw_sub_int] at hmono
  have hsub_eq : ∫ ω, w ω * (Y ω - Z ω) ∂P = ∫ ω, w ω * Y ω ∂P - ∫ ω, w ω * Z ω ∂P := by
    rw [← integral_sub hwY_int hwZ_int]
    exact integral_congr_ae (ae_of_all _ fun ω ↦ by simp [mul_sub])
  rw [hsub_eq] at hmono; linarith

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
/-- **Affine Noise Peeling (Lemma B.2)**:
for `1 < p`, nonnegative weights `c_j`, and an adapted noise sequence `ξ_j` satisfying
`P[‖ξ_j‖^p | ℱ_j] ≤ᵐ[P] σ^p + α^p g_j^p` where `g_j ≥ 0` is integrable,
`∫ ω, (∑_{j < T} c_j^p ‖ξ_j ω‖^p)^(1/p) ∂P ≤
σ (∑_{j < T} c_j^p)^(1/p) + α ∑_{j < T} c_j ∫ ω, g_j ω ∂P`. -/
theorem affine_noise_peeling {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {p σ α : ℝ} (hp1 : 1 < p) (hσ : 0 ≤ σ) (hα : 0 ≤ α)
    {T : ℕ} {c : ℕ → ℝ} (hc : ∀ j < T, 0 ≤ c j)
    {ξ : ℕ → Ω → E} (hξ_sm : ∀ j < T, StronglyMeasurable[ℱ (j + 1)] (ξ j))
    (hξ_int : ∀ j < T, Integrable (fun ω ↦ ‖ξ j ω‖ ^ p) P)
    {g : ℕ → Ω → ℝ} (hg_nn : ∀ j < T, ∀ ω, 0 ≤ g j ω) (hg_int : ∀ j < T, Integrable (g j) P)
    (hcond : ∀ j < T, P[(fun ω ↦ ‖ξ j ω‖ ^ p) | ℱ j] ≤ᵐ[P] fun ω ↦ σ ^ p + α ^ p * g j ω ^ p) :
    ∫ ω, (∑ j ∈ Finset.range T, c j ^ p * ‖ξ j ω‖ ^ p) ^ (1 / p) ∂P ≤
      σ * (∑ j ∈ Finset.range T, c j ^ p) ^ (1 / p) +
        α * ∑ j ∈ Finset.range T, c j * ∫ ω, g j ω ∂P := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have h1p0 : 0 < 1 / p := one_div_pos.2 hp0
  have h1p1 : 1 / p ≤ 1 := by rw [one_div]; exact inv_le_one_of_one_le₀ hp1.le
  suffices hC : ∀ (m : ℕ), m ≤ T → ∀ (C : ℝ), 0 ≤ C →
      ∫ ω, (∑ j ∈ Finset.range m, c j ^ p * ‖ξ j ω‖ ^ p + C) ^ (1 / p) ∂P ≤
        (∑ j ∈ Finset.range m, c j ^ p * σ ^ p + C) ^ (1 / p) +
          α * ∑ j ∈ Finset.range m, c j * ∫ ω, g j ω ∂P by
    have h0 := hC T le_rfl 0 le_rfl
    simp only [add_zero, ← Finset.sum_mul] at h0
    have hfirst : ((∑ j ∈ Finset.range T, c j ^ p) * σ ^ p) ^ (1 / p) =
        σ * (∑ j ∈ Finset.range T, c j ^ p) ^ (1 / p) := by
      rw [Real.mul_rpow (Finset.sum_nonneg fun j hj ↦
          Real.rpow_nonneg (hc j (Finset.mem_range.1 hj)) p) (Real.rpow_nonneg hσ p),
        ← Real.rpow_mul hσ, mul_one_div_cancel hp0.ne', Real.rpow_one, mul_comm]
    rwa [hfirst] at h0
  intro m hm
  induction m with
  | zero => intro C _; simp
  | succ k ih =>
    intro C hC
    have hkT : k < T := Nat.lt_of_succ_le hm
    let A : Ω → ℝ := fun ω ↦ ∑ j ∈ Finset.range k, c j ^ p * ‖ξ j ω‖ ^ p + C
    let Y : Ω → ℝ := fun ω ↦ c k ^ p * ‖ξ k ω‖ ^ p
    let Z : Ω → ℝ := fun ω ↦ c k ^ p * (σ ^ p + α ^ p * g k ω ^ p)
    let W : Ω → ℝ := fun ω ↦ max 0 (P[Y | ℱ k] ω)
    have hA_sm : StronglyMeasurable[ℱ k] A := by
      have hsum_sm : StronglyMeasurable[ℱ k]
          (∑ j ∈ Finset.range k, fun ω ↦ c j ^ p * ‖ξ j ω‖ ^ p) :=
        Finset.stronglyMeasurable_sum _ fun j hj ↦ (measurable_const.mul
          (((hξ_sm j ((Finset.mem_range.1 hj).trans hkT)).mono
            (ℱ.mono (Finset.mem_range.1 hj))).norm.measurable.pow_const p)).stronglyMeasurable
      have hadd := hsum_sm.add (stronglyMeasurable_const : StronglyMeasurable[ℱ k] (fun _ : Ω ↦ C))
      rwa [show ((∑ j ∈ Finset.range k, fun ω ↦ c j ^ p * ‖ξ j ω‖ ^ p) + fun _ : Ω ↦ C) = A by
        ext ω; simp [A]] at hadd
    have hW_sm : StronglyMeasurable[ℱ k] W :=
      (continuous_const.max continuous_id).comp_stronglyMeasurable stronglyMeasurable_condExp
    have hA_nn : ∀ ω, 0 ≤ A ω := fun ω ↦ add_nonneg (Finset.sum_nonneg fun j hj ↦ mul_nonneg
      (Real.rpow_nonneg (hc j ((Finset.mem_range.1 hj).trans hkT)) p)
      (Real.rpow_nonneg (norm_nonneg _) p)) hC
    have hY_nn : ∀ ω, 0 ≤ Y ω := fun ω ↦
      mul_nonneg (Real.rpow_nonneg (hc k hkT) p) (Real.rpow_nonneg (norm_nonneg _) p)
    have hW_nn : ∀ ω, 0 ≤ W ω := fun ω ↦ le_max_left 0 _
    have hZ_nn : ∀ ω, 0 ≤ Z ω := fun ω ↦ mul_nonneg (Real.rpow_nonneg (hc k hkT) p)
      (add_nonneg (Real.rpow_nonneg hσ p)
        (mul_nonneg (Real.rpow_nonneg hα p) (Real.rpow_nonneg (hg_nn k hkT ω) p)))
    have hsum_int : Integrable (fun ω ↦ ∑ j ∈ Finset.range k, c j ^ p * ‖ξ j ω‖ ^ p) P :=
      integrable_finsetSum _ fun j hj ↦ (hξ_int j ((Finset.mem_range.1 hj).trans hkT)).const_mul _
    have hA_int : Integrable A P := hsum_int.add (integrable_const C)
    have hY_int : Integrable Y P := (hξ_int k hkT).const_mul _
    have hW_int : Integrable W P :=
      (integrable_condExp (m := ℱ k) (f := Y)).mono (hW_sm.mono (ℱ.le k)).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg (hW_nn ω), Real.norm_eq_abs]
          exact max_le (abs_nonneg _) (le_abs_self _))
    have hYZ : P[Y | ℱ k] ≤ᵐ[P] Z :=
      (MeasureTheory.condExp_smul (c k ^ p) (fun ω' ↦ ‖ξ k ω'‖ ^ p) (ℱ k)).trans_le
        ((hcond k hkT).mono fun ω hle ↦
          mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg (hc k hkT) p))
    have hjensen := integral_add_rpow_le_of_condExp_le (ℱ.le k) hA_sm hW_sm
      hA_nn hY_nn hW_nn hY_int hW_int (hA_int.add hY_int) (hA_int.add hW_int)
      (ae_of_all _ fun ω ↦ le_max_right 0 _) h1p0 h1p1
    let C' : ℝ := C + c k ^ p * σ ^ p
    have hC' : 0 ≤ C' := add_nonneg hC
      (mul_nonneg (Real.rpow_nonneg (hc k hkT) p) (Real.rpow_nonneg hσ p))
    have hpeel_pt : ∀ ω, (A ω + Z ω) ^ (1 / p) ≤
        (∑ j ∈ Finset.range k, c j ^ p * ‖ξ j ω‖ ^ p + C') ^ (1 / p) + c k * (α * g k ω) := by
      intro ω
      have hrew : A ω + Z ω =
          (∑ j ∈ Finset.range k, c j ^ p * ‖ξ j ω‖ ^ p + C') + (c k * (α * g k ω)) ^ p := by
        dsimp [A, Z, C']
        rw [Real.mul_rpow (hc k hkT) (mul_nonneg hα (hg_nn k hkT ω)),
          Real.mul_rpow hα (hg_nn k hkT ω)]; ring
      rw [hrew]
      have hnn1 : 0 ≤ ∑ j ∈ Finset.range k, c j ^ p * ‖ξ j ω‖ ^ p + C' :=
        add_nonneg (Finset.sum_nonneg fun j hj ↦
          mul_nonneg (Real.rpow_nonneg (hc j ((Finset.mem_range.1 hj).trans hkT)) p)
            (Real.rpow_nonneg (norm_nonneg _) p)) hC'
      have hck_nn : 0 ≤ c k * (α * g k ω) := mul_nonneg (hc k hkT) (mul_nonneg hα (hg_nn k hkT ω))
      have hsub := add_rpow_le_rpow_add_of_le_one hnn1 (Real.rpow_nonneg hck_nn p) h1p0 h1p1
      rwa [← Real.rpow_mul hck_nn, mul_one_div_cancel hp0.ne', Real.rpow_one] at hsub
    have hA'_int :
        Integrable (fun ω ↦ (∑ j ∈ Finset.range k, c j ^ p * ‖ξ j ω‖ ^ p + C') ^ (1 / p)) P :=
      integrable_rpow_of_nonneg_le_one (fun ω ↦ add_nonneg (Finset.sum_nonneg fun j hj ↦
        mul_nonneg (Real.rpow_nonneg (hc j ((Finset.mem_range.1 hj).trans hkT)) p)
          (Real.rpow_nonneg (norm_nonneg _) p)) hC') (hsum_int.add (integrable_const C')) h1p0 h1p1
    have hAW_rpow_int : Integrable (fun ω ↦ (A ω + W ω) ^ (1 / p)) P :=
      integrable_rpow_of_nonneg_le_one (fun ω ↦ add_nonneg (hA_nn ω) (hW_nn ω))
        (hA_int.add hW_int) h1p0 h1p1
    have hpeel_int : ∫ ω, (A ω + W ω) ^ (1 / p) ∂P ≤
        ∫ ω, ((∑ j ∈ Finset.range k, c j ^ p * ‖ξ j ω‖ ^ p + C') ^ (1 / p) +
          c k * (α * g k ω)) ∂P :=
      integral_mono_ae hAW_rpow_int (hA'_int.add ((hg_int k hkT).const_mul _ |>.const_mul _))
        (hYZ.mono fun ω hle ↦ (Real.rpow_le_rpow (add_nonneg (hA_nn ω) (hW_nn ω))
          (by linarith [max_le (hZ_nn ω) hle]) h1p0.le).trans (hpeel_pt ω))
    rw [integral_add hA'_int (((hg_int k hkT).const_mul α).const_mul (c k)),
      integral_const_mul, integral_const_mul] at hpeel_int
    have ih' := ih (Nat.le_of_succ_le hm) C' hC'
    have hsum_step : ∀ ω, ∑ j ∈ Finset.range (k + 1), c j ^ p * ‖ξ j ω‖ ^ p + C = A ω + Y ω :=
      fun ω ↦ by rw [Finset.sum_range_succ]; dsimp [A, Y]; ring
    have hsum_rhs1 : ∑ j ∈ Finset.range (k + 1), c j ^ p * σ ^ p + C =
        ∑ j ∈ Finset.range k, c j ^ p * σ ^ p + C' := by
          rw [Finset.sum_range_succ]; dsimp [C']; ring
    have hsum_rhs2 : α * ∑ j ∈ Finset.range (k + 1), c j * ∫ ω, g j ω ∂P =
        α * ∑ j ∈ Finset.range k, c j * ∫ ω, g j ω ∂P + c k * (α * ∫ ω, g k ω ∂P) := by
      rw [Finset.sum_range_succ]; ring
    simp_rw [hsum_step]; rw [hsum_rhs1, hsum_rhs2]; linarith [hjensen, hpeel_int, ih']

end AffineNoisePeeling

/-! ### Weighted martingale sum with affine conditional moments -/

section WeightedAffineMartingaleSum

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private lemma mul_norm_integral_le_of_condExp_rpow_le {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {j : ℕ} {p : ℝ} (hp1 : 1 < p)
    {Z : Ω → E} (hZ_sm : StronglyMeasurable[ℱ (j + 1)] Z)
    (hZp_int : Integrable (fun ω ↦ ‖Z ω‖ ^ p) P) (hZp_cond : P[(fun ω ↦ ‖Z ω‖ ^ p) | ℱ j] ≤ᵐ[P] 1)
    {Y : Ω → ℝ} (hY_sm : StronglyMeasurable[ℱ j] Y) (hY_nn : ∀ ω, 0 ≤ Y ω)
    (hY_int : Integrable Y P) (hYZ_int : Integrable (fun ω ↦ Y ω * ‖Z ω‖) P) :
    ∫ ω, Y ω * ‖Z ω‖ ∂P ≤ ∫ ω, Y ω ∂P := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  let YM : ℕ → Ω → ℝ := fun M ω ↦ min (Y ω) (M : ℝ)
  have hYM_sm : ∀ M, StronglyMeasurable[ℱ j] (YM M) := fun M ↦
    (hY_sm.measurable.min measurable_const).stronglyMeasurable
  have hYM_nn : ∀ M ω, 0 ≤ YM M ω := fun M ω ↦ le_min (hY_nn ω) (Nat.cast_nonneg M)
  have hYM_int : ∀ M, Integrable (YM M) P := fun M ↦
    hY_int.mono ((hYM_sm M).mono (ℱ.le j)).aestronglyMeasurable (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (hYM_nn M ω), Real.norm_of_nonneg (hY_nn ω)]; exact min_le_left _ _)
  have hYM_Z_int : ∀ M, Integrable (fun ω ↦ YM M ω * ‖Z ω‖) P := fun M ↦
    hYZ_int.mono (((hYM_sm M).mono (ℱ.le j)).aestronglyMeasurable.mul
      ((hZ_sm.mono (ℱ.le (j + 1))).norm.aestronglyMeasurable)) (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (hYM_nn M ω) (norm_nonneg _)),
        Real.norm_of_nonneg (mul_nonneg (hY_nn ω) (norm_nonneg _))]
      exact mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _))
  have hYM_Zp_int : ∀ M, Integrable (fun ω ↦ YM M ω * ‖Z ω‖ ^ p) P := fun M ↦
    (hZp_int.const_mul (M : ℝ)).mono' (((hYM_sm M).mono (ℱ.le j)).aestronglyMeasurable.mul
      hZp_int.1) (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (hYM_nn M ω) (Real.rpow_nonneg (norm_nonneg _) p))]
      exact mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg (norm_nonneg _) p))
  have hYM_Z_le : ∀ M, ∫ ω, YM M ω * ‖Z ω‖ ∂P ≤ ∫ ω, Y ω ∂P := fun M ↦ by
    have hZp_M_le : ∫ ω, YM M ω * ‖Z ω‖ ^ p ∂P ≤ ∫ ω, YM M ω ∂P := by
      have hpull := condExp_mul_of_stronglyMeasurable_left (hYM_sm M) (hYM_Zp_int M) hZp_int
      rw [← integral_condExp (ℱ.le j)]
      refine integral_mono_ae integrable_condExp (hYM_int M) ?_
      filter_upwards [hpull, hZp_cond] with ω hp hle
      change P[YM M * fun ω' ↦ ‖Z ω'‖ ^ p | ℱ j] ω ≤ YM M ω
      rw [hp]; simpa using mul_le_mul_of_nonneg_left hle (hYM_nn M ω)
    have hpt : ∀ ω, YM M ω * ‖Z ω‖ ≤ YM M ω + (1 / p) * (YM M ω * ‖Z ω‖ ^ p - YM M ω) := fun ω ↦ by
      have htan := rpow_le_tangent_of_pos (Real.rpow_nonneg (norm_nonneg (Z ω)) p) zero_lt_one
        (one_div_pos.2 hp0) ((div_le_one hp0).2 hp1.le)
      rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one,
        Real.one_rpow, Real.one_rpow, mul_one] at htan
      linarith [mul_le_mul_of_nonneg_left htan (hYM_nn M ω)]
    have hadd := integral_add (hYM_int M) (((hYM_Zp_int M).sub (hYM_int M)).const_mul (1 / p))
    simp only [Pi.sub_apply, integral_const_mul, integral_sub (hYM_Zp_int M) (hYM_int M)] at hadd
    have hmono := (integral_mono (hYM_Z_int M)
      ((hYM_int M).add (((hYM_Zp_int M).sub (hYM_int M)).const_mul (1 / p))) hpt).trans_eq hadd
    have h2 : ∫ ω, YM M ω ∂P ≤ ∫ ω, Y ω ∂P :=
      integral_mono (hYM_int M) hY_int fun ω ↦ min_le_left _ _
    nlinarith [one_div_pos.2 hp0]
  have htend : Tendsto (fun M : ℕ ↦ ∫ ω, YM M ω * ‖Z ω‖ ∂P) atTop (𝓝 (∫ ω, Y ω * ‖Z ω‖ ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun ω ↦ Y ω * ‖Z ω‖) (fun M ↦ (hYM_Z_int M).1)
      hYZ_int (fun M ↦ ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (hYM_nn M ω) (norm_nonneg _))]
        exact mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _))
      (ae_of_all _ fun ω ↦ tendsto_atTop_of_eventually_const (i₀ := Nat.ceil (Y ω))
        fun M hM ↦ by dsimp only [YM]; rw [min_eq_left (Nat.ceil_le.1 hM)])
  exact le_of_tendsto htend (Eventually.of_forall hYM_Z_le)

private lemma weighted_affine_martingale_sum_pos {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {p σ α : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hσ : 0 < σ) (hα : 0 < α)
    {T : ℕ} {c : ℕ → ℝ} (hc : ∀ j < T, 0 ≤ c j)
    {ξ : ℕ → Ω → E} (hξ_sm : ∀ j < T, StronglyMeasurable[ℱ (j + 1)] (ξ j))
    (hξ_int : ∀ j < T, Integrable (fun ω ↦ ‖ξ j ω‖ ^ p) P)
    (hξ_zero : ∀ j < T, P[ξ j | ℱ j] =ᵐ[P] 0)
    {Y : ℕ → Ω → ℝ} (hY_sm : ∀ j < T, StronglyMeasurable[ℱ j] (Y j))
    (hY_nn : ∀ j < T, ∀ ω, 0 ≤ Y j ω) (hY_int : ∀ j < T, Integrable (Y j) P)
    (hcond : ∀ j < T, P[(fun ω ↦ ‖ξ j ω‖ ^ p) | ℱ j] ≤ᵐ[P] fun ω ↦ σ ^ p + α ^ p * Y j ω ^ p) :
    ∫ ω, ‖∑ j ∈ Finset.range T, c j • ξ j ω‖ ∂P ≤
      (2 : ℝ) ^ ((2 - p) / p) * σ * (∑ j ∈ Finset.range T, c j ^ p) ^ (1 / p) +
        α * ∑ j ∈ Finset.range T, c j * ∫ ω, Y j ω ∂P := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  let d : ℕ → Ω → ℝ := fun j ω ↦ σ + α * Y j ω
  let w : ℕ → Ω → ℝ := fun j ω ↦ if j < T then (d j ω)⁻¹ else 0
  let Z : ℕ → Ω → E := fun j ω ↦ w j ω • ξ j ω
  have hd_pos : ∀ j < T, ∀ ω, σ ≤ d j ω := fun j hj ω ↦ by
    dsimp [d]; linarith [mul_nonneg hα.le (hY_nn j hj ω)]
  have hw_nn : ∀ j ω, 0 ≤ w j ω := fun j ω ↦ by
    dsimp [w]; split_ifs with hj
    · exact inv_nonneg.2 (hσ.le.trans (hd_pos j hj ω))
    · exact le_rfl
  have hw_sm : ∀ j < T, StronglyMeasurable[ℱ j] (w j) := fun j hj ↦ by
    have hd_sm : StronglyMeasurable[ℱ j] (d j) :=
      stronglyMeasurable_const.add ((hY_sm j hj).const_mul α)
    have hinv : StronglyMeasurable[ℱ j] (fun ω ↦ (d j ω)⁻¹) :=
      hd_sm.measurable.inv.stronglyMeasurable
    simpa only [w, hj, ↓reduceIte] using hinv
  have hZ_sm : ∀ j < T, StronglyMeasurable[ℱ (j + 1)] (Z j) := fun j hj ↦
    ((hw_sm j hj).mono (ℱ.mono (Nat.le_succ j))).smul (hξ_sm j hj)
  have hZp_int : ∀ j < T, Integrable (fun ω ↦ ‖Z j ω‖ ^ p) P := fun j hj ↦ by
    refine ((hξ_int j hj).const_mul (σ⁻¹ ^ p)).mono' ((Real.continuous_rpow_const
      hp0.le).comp_aestronglyMeasurable ((hZ_sm j hj).mono (ℱ.le (j +
        1))).norm.aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ ?_)
    have hw_le : w j ω ≤ σ⁻¹ := by simp only [w, hj, ↓reduceIte]; exact inv_anti₀ hσ (hd_pos j hj ω)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p),
      norm_smul, Real.norm_of_nonneg (hw_nn j ω), Real.mul_rpow (hw_nn j ω) (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (hw_nn j ω) hw_le hp0.le)
      (Real.rpow_nonneg (norm_nonneg _) p)
  have hξ_int1 : ∀ j < T, Integrable (ξ j) P := fun j hj ↦
    integrable_of_integrable_norm_rpow hp1 ((hξ_sm j hj).mono (ℱ.le (j + 1))).aestronglyMeasurable
      (hξ_int j hj)
  have hZ_int : ∀ j < T, Integrable (Z j) P := fun j hj ↦
    integrable_of_integrable_norm_rpow hp1 ((hZ_sm j hj).mono (ℱ.le (j + 1))).aestronglyMeasurable
      (hZp_int j hj)
  have hZp_cond : ∀ j < T, P[(fun ω ↦ ‖Z j ω‖ ^ p) | ℱ j] ≤ᵐ[P] 1 := fun j hj ↦ by
    have hrew : (fun ω ↦ ‖Z j ω‖ ^ p) = (fun ω ↦ w j ω ^ p) * (fun ω ↦ ‖ξ j ω‖ ^ p) := by
      ext ω; simp only [Z, Pi.mul_apply, norm_smul, Real.norm_of_nonneg (hw_nn j ω)]
      exact Real.mul_rpow (hw_nn j ω) (norm_nonneg _)
    have hpull := condExp_mul_of_stronglyMeasurable_left
      ((hw_sm j hj).measurable.pow_const p).stronglyMeasurable (hrew ▸ hZp_int j hj) (hξ_int j hj)
    rw [hrew]; filter_upwards [hpull, hcond j hj] with ω hp hle
    change P[(fun ω' ↦ w j ω' ^ p) * fun ω' ↦ ‖ξ j ω'‖ ^ p | ℱ j] ω ≤ 1
    rw [hp]
    have hsum := rpow_add_rpow_le_add_rpow hσ.le (mul_nonneg hα.le (hY_nn j hj ω)) hp1.le
    rw [Real.mul_rpow hα.le (hY_nn j hj ω)] at hsum
    have hd0 : 0 < σ + α * Y j ω := hσ.trans_le (hd_pos j hj ω)
    have hwr : w j ω ^ p * (σ ^ p + α ^ p * Y j ω ^ p) ≤ 1 := by
      simp only [w, hj, ↓reduceIte, d, Real.inv_rpow hd0.le, inv_mul_eq_div]
      exact (div_le_one (Real.rpow_pos_of_pos hd0 p)).2 hsum
    exact (mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg (hw_nn j ω) p)).trans hwr
  let X : ℕ → Ω → E := fun j ω ↦ c j • Z j ω
  have hX_md : MeasureTheory.IsMartingaleDifference X ℱ P := by
    rw [MeasureTheory.isMartingaleDifference_iff]
    refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
    · by_cases hj : j < T
      · exact (hZ_sm j hj).const_smul (c j)
      · rw [show X j = 0 by ext ω; simp [X, Z, w, hj]]; exact stronglyMeasurable_zero
    · by_cases hj : j < T
      · exact (hZ_int j hj).smul (c j)
      · rw [show X j = 0 by ext ω; simp [X, Z, w, hj]]; exact integrable_zero _ _ _
    · by_cases hj : j < T
      · have hZz : P[Z j | ℱ j] =ᵐ[P] 0 := by
          filter_upwards [condExp_smul_of_aestronglyMeasurable_left
            (hw_sm j hj).aestronglyMeasurable (hZ_int j hj) (hξ_int1 j hj),
            hξ_zero j hj] with ω hp hz
          rw [Pi.zero_apply]; change P[w j • ξ j | ℱ j] ω = 0; rw [hp, Pi.smul_apply', hz]; simp
        change P[c j • Z j | ℱ j] =ᵐ[P] 0
        filter_upwards [condExp_smul (c j) (Z j) (ℱ j), hZz] with ω hsm h0
        simp only [Pi.smul_apply, Pi.zero_apply] at hsm h0 ⊢; rw [hsm, h0, smul_zero]
      · rw [show X j = 0 by ext ω; simp [X, Z, w, hj], condExp_zero]
  have hX_rpow_eq : ∀ j < T, ∀ ω, ‖X j ω‖ ^ p = c j ^ p * ‖Z j ω‖ ^ p := fun j hj ω ↦ by
    simp only [X, norm_smul,
      Real.norm_of_nonneg (hc j hj)]; exact Real.mul_rpow (hc j hj) (norm_nonneg _)
  have hsigma_sum : ∫ ω, ‖∑ j ∈ Finset.range T, c j • Z j ω‖ ∂P ≤
      (2 : ℝ) ^ ((2 - p) / p) * (∑ j ∈ Finset.range T, c j ^ p) ^ (1 / p) := by
    have hvbe := integral_norm_martingaleSum_le hX_md hp1 hp2 fun j hj ↦ by
      simp_rw [hX_rpow_eq j hj]; exact (hZp_int j hj).const_mul _
    rw [show MeasureTheory.martingaleSum X T = fun ω ↦ ∑ j ∈ Finset.range T, c j • Z j ω from
      funext fun ω ↦ MeasureTheory.martingaleSum_def X T ω] at hvbe
    have hmom_le : ∑ j ∈ Finset.range T, ∫ ω, ‖X j ω‖ ^ p ∂P ≤ ∑ j ∈ Finset.range T, c j ^ p :=
      Finset.sum_le_sum fun j hj ↦ by
        have hjT := Finset.mem_range.1 hj
        simp_rw [hX_rpow_eq j hjT, integral_const_mul]
        have hZp_le : ∫ ω, ‖Z j ω‖ ^ p ∂P ≤ 1 := by
          rw [← integral_condExp (ℱ.le j)]
          exact (integral_mono_ae integrable_condExp (integrable_const 1)
            (hZp_cond j hjT)).trans_eq (by simp)
        simpa using mul_le_mul_of_nonneg_left hZp_le (Real.rpow_nonneg (hc j hjT) p)
    have htot := hvbe.trans (Real.rpow_le_rpow (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p))
      (mul_le_mul_of_nonneg_left hmom_le (by positivity)) (one_div_nonneg.2 hp0.le))
    rwa [Real.mul_rpow (by positivity) (Finset.sum_nonneg fun j hj ↦
        Real.rpow_nonneg (hc j (Finset.mem_range.1 hj)) p),
      ← Real.rpow_mul zero_le_two, show (2 - p) * (1 / p) = (2 - p) / p by ring] at htot
  have hYZ_int : ∀ j < T, Integrable (fun ω ↦ Y j ω * ‖Z j ω‖) P := fun j hj ↦
    ((hξ_int1 j hj).norm.const_mul α⁻¹).mono'
      ((hY_int j hj).1.mul ((hZ_sm j hj).mono (ℱ.le (j + 1))).norm.aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (hY_nn j hj ω) (norm_nonneg (Z j ω)))]
        have hd0 : 0 < d j ω := hσ.trans_le (hd_pos j hj ω)
        have hfrac : α * Y j ω / d j ω ≤ 1 := (div_le_one hd0).2 (by dsimp [d]; linarith)
        calc Y j ω * ‖Z j ω‖ = α⁻¹ * (α * Y j ω / d j ω * ‖ξ j ω‖) := by
              simp only [Z, w, hj, ↓reduceIte, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hd0.le),
                div_eq_mul_inv]; field_simp [hα.ne']
          _ ≤ α⁻¹ * (1 * ‖ξ j ω‖) := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hfrac (norm_nonneg _)) (inv_nonneg.2 hα.le)
          _ = α⁻¹ * ‖ξ j ω‖ := by rw [one_mul])
  have hterm_int : ∀ j ∈ Finset.range T, Integrable (fun ω ↦ c j * (Y j ω * ‖Z j ω‖)) P :=
    fun j hj ↦ (hYZ_int j (Finset.mem_range.1 hj)).const_mul _
  have hYZ_vec_int : Integrable (fun ω ↦ ∑ j ∈ Finset.range T, (c j * Y j ω) • Z j ω) P :=
    integrable_finsetSum _ fun j hj ↦ (hterm_int j hj).mono'
      (((stronglyMeasurable_const.mul ((hY_sm j (Finset.mem_range.1 hj)).mono (ℱ.le j))).smul
        ((hZ_sm j (Finset.mem_range.1 hj)).mono (ℱ.le (j + 1)))).aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ by
        rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (hc j (Finset.mem_range.1 hj))
          (hY_nn j (Finset.mem_range.1 hj) ω)), mul_assoc])
  have halpha_sum : ∫ ω, ‖∑ j ∈ Finset.range T, (c j * Y j ω) • Z j ω‖ ∂P ≤
      ∑ j ∈ Finset.range T, c j * ∫ ω, Y j ω ∂P := by
    have hpt : ∀ ω, ‖∑ j ∈ Finset.range T, (c j * Y j ω) • Z j ω‖ ≤
        ∑ j ∈ Finset.range T, c j * (Y j ω * ‖Z j ω‖) := fun ω ↦
      (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j hj ↦ by
        rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (hc j (Finset.mem_range.1 hj))
          (hY_nn j (Finset.mem_range.1 hj) ω)), mul_assoc])
    refine (integral_mono hYZ_vec_int.norm (integrable_finsetSum _ hterm_int) hpt).trans ?_
    rw [integral_finsetSum _ hterm_int]
    exact Finset.sum_le_sum fun j hj ↦ by
      have hjT := Finset.mem_range.1 hj; rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (mul_norm_integral_le_of_condExp_rpow_le hp1 (hZ_sm j hjT)
        (hZp_int j hjT) (hZp_cond j hjT) (hY_sm j hjT) (hY_nn j hjT) (hY_int j hjT)
        (hYZ_int j hjT)) (hc j hjT)
  have hξ_int_sum : Integrable (fun ω ↦ ‖∑ j ∈ Finset.range T, c j • ξ j ω‖) P :=
    (integrable_finsetSum _ fun j hj ↦ (hξ_int1 j (Finset.mem_range.1 hj)).smul (c j)).norm
  have hZ_sum_int : Integrable (fun ω ↦ ‖∑ j ∈ Finset.range T, c j • Z j ω‖) P :=
    (integrable_finsetSum _ fun j _ ↦ hX_md.integrable j).norm
  have hpt_split : ∀ ω, ‖∑ j ∈ Finset.range T, c j • ξ j ω‖ ≤
      σ * ‖∑ j ∈ Finset.range T, c j • Z j ω‖ +
        α * ‖∑ j ∈ Finset.range T, (c j * Y j ω) • Z j ω‖ := fun ω ↦ by
    have hsum : ∑ j ∈ Finset.range T, c j • ξ j ω = σ • (∑ j ∈ Finset.range T, c j • Z j ω) +
        α • (∑ j ∈ Finset.range T, (c j * Y j ω) • Z j ω) := by
      rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjT := Finset.mem_range.1 hj
      have hd0 : d j ω ≠ 0 := (hσ.trans_le (hd_pos j hjT ω)).ne'
      have hξ_eq : ξ j ω = d j ω • Z j ω := by
        simp only [Z, w, hjT, ↓reduceIte, smul_smul, mul_inv_cancel₀ hd0, one_smul]
      calc c j • ξ j ω = (c j * d j ω) • Z j ω := by rw [hξ_eq, smul_smul]
        _ = (σ * c j + α * (c j * Y j ω)) • Z j ω := by congr 1; dsimp only [d]; ring
        _ = σ • (c j • Z j ω) + α • ((c j * Y j ω) • Z j ω) := by rw [add_smul, mul_smul, mul_smul]
    rw [hsum]; refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hσ.le, Real.norm_of_nonneg hα.le]
  have hmono := integral_mono hξ_int_sum ((hZ_sum_int.const_mul σ).add
    (hYZ_vec_int.norm.const_mul α)) hpt_split
  simp only [Pi.add_apply] at hmono
  rw [integral_add (hZ_sum_int.const_mul σ) (hYZ_vec_int.norm.const_mul α),
    integral_const_mul, integral_const_mul] at hmono
  linarith [mul_le_mul_of_nonneg_left hsigma_sum hσ.le, mul_le_mul_of_nonneg_left halpha_sum hα.le]

/-- **Weighted Martingale Sum with Affine Conditional Moments (`\label{lem:app:affine-mds}`,
sharp `2^((2-p)/p)` form)**: for `1 < p ≤ 2`, deterministic weights `c_j ≥ 0`, martingale
differences `ξ_j` (`ℱ_{j+1}`-measurable, `P[ξ_j | ℱ_j] =ᵐ[P] 0`), and `ℱ_j`-measurable `Y_j ≥ 0`
satisfying `P[‖ξ_j‖^p | ℱ_j] ≤ᵐ[P] σ^p + α^p Y_j^p`,
`E[‖∑_{j < T} c_j ξ_j‖] ≤ 2^((2-p)/p) σ (∑_{j < T} c_j^p)^(1/p) + α ∑_{j < T} c_j E[Y_j]`. -/
theorem weighted_affine_martingale_sum_sharp {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {p σ α : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hσ : 0 ≤ σ) (hα : 0 ≤ α)
    {T : ℕ} {c : ℕ → ℝ} (hc : ∀ j < T, 0 ≤ c j)
    {ξ : ℕ → Ω → E} (hξ_sm : ∀ j < T, StronglyMeasurable[ℱ (j + 1)] (ξ j))
    (hξ_int : ∀ j < T, Integrable (fun ω ↦ ‖ξ j ω‖ ^ p) P)
    (hξ_zero : ∀ j < T, P[ξ j | ℱ j] =ᵐ[P] 0)
    {Y : ℕ → Ω → ℝ} (hY_sm : ∀ j < T, StronglyMeasurable[ℱ j] (Y j))
    (hY_nn : ∀ j < T, ∀ ω, 0 ≤ Y j ω) (hY_int : ∀ j < T, Integrable (Y j) P)
    (hcond : ∀ j < T, P[(fun ω ↦ ‖ξ j ω‖ ^ p) | ℱ j] ≤ᵐ[P] fun ω ↦ σ ^ p + α ^ p * Y j ω ^ p) :
    ∫ ω, ‖∑ j ∈ Finset.range T, c j • ξ j ω‖ ∂P ≤
      (2 : ℝ) ^ ((2 - p) / p) * σ * (∑ j ∈ Finset.range T, c j ^ p) ^ (1 / p) +
        α * ∑ j ∈ Finset.range T, c j * ∫ ω, Y j ω ∂P := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  let S : ℝ := (2 : ℝ) ^ ((2 - p) / p) * (∑ j ∈ Finset.range T, c j ^ p) ^ (1 / p)
  let A : ℝ := ∑ j ∈ Finset.range T, c j * ∫ ω, Y j ω ∂P
  have hbound : ∀ n : ℕ, ∫ ω, ‖∑ j ∈ Finset.range T, c j • ξ j ω‖ ∂P ≤
      (σ + ((n : ℝ) + 1)⁻¹) * S + (α + ((n : ℝ) + 1)⁻¹) * A := fun n ↦ by
    have hε : 0 < ((n : ℝ) + 1)⁻¹ := inv_pos.2 (by positivity)
    have hcond_n : ∀ j < T, P[(fun ω ↦ ‖ξ j ω‖ ^ p) | ℱ j] ≤ᵐ[P]
        fun ω ↦ (σ + ((n : ℝ) + 1)⁻¹) ^ p + (α + ((n : ℝ) + 1)⁻¹) ^ p * Y j ω ^ p := fun j hj ↦
      (hcond j hj).trans (ae_of_all _ fun ω ↦ add_le_add
        (Real.rpow_le_rpow hσ (by linarith) hp0.le)
        (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hα (by linarith) hp0.le)
          (Real.rpow_nonneg (hY_nn j hj ω) p)))
    linarith [weighted_affine_martingale_sum_pos hp1 hp2 (by linarith) (by linarith) hc
      hξ_sm hξ_int hξ_zero hY_sm hY_nn hY_int hcond_n]
  have htend : Tendsto (fun n : ℕ ↦ (σ + ((n : ℝ) + 1)⁻¹) * S + (α + ((n : ℝ) + 1)⁻¹) * A)
      atTop (𝓝 (σ * S + α * A)) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using ((tendsto_const_nhds.add hinv).mul_const S).add
      ((tendsto_const_nhds.add hinv).mul_const A)
  have hres := ge_of_tendsto' htend hbound
  dsimp [S, A] at hres; linarith

/-- **Weighted Martingale Sum with Affine Conditional Moments (`\label{lem:app:affine-mds}`,
eq. `\label{eq:app:affine-mds}`)**: paper statement with prefactor `2 ^ (1 / p)`
(since `C_p = 2 ^ (2 - p) ≤ 2`). -/
theorem weighted_affine_martingale_sum {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {p σ α : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hσ : 0 ≤ σ) (hα : 0 ≤ α)
    {T : ℕ} {c : ℕ → ℝ} (hc : ∀ j < T, 0 ≤ c j)
    {ξ : ℕ → Ω → E} (hξ_sm : ∀ j < T, StronglyMeasurable[ℱ (j + 1)] (ξ j))
    (hξ_int : ∀ j < T, Integrable (fun ω ↦ ‖ξ j ω‖ ^ p) P)
    (hξ_zero : ∀ j < T, P[ξ j | ℱ j] =ᵐ[P] 0)
    {Y : ℕ → Ω → ℝ} (hY_sm : ∀ j < T, StronglyMeasurable[ℱ j] (Y j))
    (hY_nn : ∀ j < T, ∀ ω, 0 ≤ Y j ω) (hY_int : ∀ j < T, Integrable (Y j) P)
    (hcond : ∀ j < T, P[(fun ω ↦ ‖ξ j ω‖ ^ p) | ℱ j] ≤ᵐ[P] fun ω ↦ σ ^ p + α ^ p * Y j ω ^ p) :
    ∫ ω, ‖∑ j ∈ Finset.range T, c j • ξ j ω‖ ∂P ≤
      (2 : ℝ) ^ (1 / p) * σ * (∑ j ∈ Finset.range T, c j ^ p) ^ (1 / p) +
        α * ∑ j ∈ Finset.range T, c j * ∫ ω, Y j ω ∂P := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have h2le : (2 : ℝ) ^ ((2 - p) / p) ≤ (2 : ℝ) ^ (1 / p) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two (div_le_div_of_nonneg_right (by linarith) hp0.le)
  have hsum_nn : 0 ≤ σ * (∑ j ∈ Finset.range T, c j ^ p) ^ (1 / p) := mul_nonneg hσ
    (Real.rpow_nonneg (Finset.sum_nonneg fun j hj ↦
      Real.rpow_nonneg (hc j (Finset.mem_range.1 hj)) p) _)
  have hmul : (2 : ℝ) ^ ((2 - p) / p) * σ * (∑ j ∈ Finset.range T, c j ^ p) ^ (1 / p) ≤
      (2 : ℝ) ^ (1 / p) * σ * (∑ j ∈ Finset.range T, c j ^ p) ^ (1 / p) := by
    rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right h2le hsum_nn
  linarith [weighted_affine_martingale_sum_sharp hp1 hp2 hσ hα hc
    hξ_sm hξ_int hξ_zero hY_sm hY_nn hY_int hcond]

end WeightedAffineMartingaleSum

/-! ### Geometric sum bound -/

section GeometricSeriesBounds

/-- Exact geometric sum evaluation `∑' k, ((1 - β) ^ r) ^ k = 1 / (1 - (1 - β) ^ r)`. -/
theorem geom_series_rpow_eq {β r : ℝ} (hβ0 : 0 < β) (hβ12 : β ≤ 1 / 2) (hr1 : 1 < r) :
    ∑' k : ℕ, ((1 - β) ^ r) ^ k = 1 / (1 - (1 - β) ^ r) := by
  have h1β_nn : 0 ≤ 1 - β := by linarith
  have hlt1 : (1 - β) ^ r < 1 := Real.rpow_lt_one h1β_nn (by linarith) (zero_lt_one.trans hr1)
  rw [tsum_geometric_of_lt_one (Real.rpow_nonneg h1β_nn r) hlt1, one_div]

/-- Reciprocal bound chain in Lemma `lem:app:geom`:
`1 / (1 - (1 - β)^r) ≤ 1 / (r β (1 - β)^(r-1)) ≤ 2^(r-1) / (r β) ≤ 2 / (r β)`. -/
theorem inv_one_sub_rpow_le_chain {β r : ℝ} (hβ0 : 0 < β) (hβ12 : β ≤ 1 / 2)
    (hr1 : 1 < r) (hr2 : r ≤ 2) :
    1 / (1 - (1 - β) ^ r) ≤ 1 / (r * β * (1 - β) ^ (r - 1)) ∧
      1 / (r * β * (1 - β) ^ (r - 1)) ≤ (2 : ℝ) ^ (r - 1) / (r * β) ∧
      (2 : ℝ) ^ (r - 1) / (r * β) ≤ 2 / (r * β) := by
  have hr0 : 0 < r := zero_lt_one.trans hr1
  have hrβ_pos : 0 < r * β := mul_pos hr0 hβ0
  let h : ℝ → ℝ := fun x ↦ 1 - (1 - x) ^ r
  have hcont : ContinuousOn h (Set.Icc 0 β) := continuousOn_const.sub
    ((continuousOn_const.sub continuousOn_id).rpow_const fun _ _ ↦ Or.inr hr0.le)
  have hderiv : ∀ x ∈ Set.Ioo 0 β, HasDerivAt h (r * (1 - x) ^ (r - 1)) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
    have h2 : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ r) (-1 * r * (1 - x) ^ (r - 1)) x :=
      h1.rpow_const (Or.inr hr1.le)
    simpa [h] using h2.const_sub (1 : ℝ)
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope h _ hβ0 hcont hderiv
  simp only [h, sub_zero, Real.one_rpow, sub_self] at hslope
  have hmvt : r * β * (1 - β) ^ (r - 1) ≤ 1 - (1 - β) ^ r := by
    have hcle := Real.rpow_le_rpow (by linarith : (0 : ℝ) ≤ 1 - β)
      (by linarith [hc.2] : 1 - β ≤ 1 - c) (sub_nonneg.2 hr1.le)
    calc r * β * (1 - β) ^ (r - 1) ≤ r * β * (1 - c) ^ (r - 1) :=
          mul_le_mul_of_nonneg_left hcle hrβ_pos.le
      _ = β * (r * (1 - c) ^ (r - 1)) := by ring
      _ = 1 - (1 - β) ^ r := by rw [hslope, mul_div_cancel₀ _ hβ0.ne']
  have hden1_pos : 0 < r * β * (1 - β) ^ (r - 1) :=
    mul_pos hrβ_pos (Real.rpow_pos_of_pos (by linarith) _)
  have hhalf_le : ((2 : ℝ) ^ (r - 1))⁻¹ ≤ (1 - β) ^ (r - 1) := by
    rw [← Real.inv_rpow zero_le_two]
    exact Real.rpow_le_rpow (by norm_num) (by linarith) (sub_nonneg.2 hr1.le)
  have h2 : 1 / (r * β * (1 - β) ^ (r - 1)) ≤ (2 : ℝ) ^ (r - 1) / (r * β) := by
    refine (one_div_le_one_div_of_le (mul_pos hrβ_pos (inv_pos.2 (Real.rpow_pos_of_pos
      zero_lt_two _))) (mul_le_mul_of_nonneg_left hhalf_le hrβ_pos.le)).trans_eq ?_
    rw [one_div, mul_inv, inv_inv, div_eq_mul_inv, mul_comm]
  have h2pow_le : (2 : ℝ) ^ (r - 1) ≤ 2 := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith : r - 1 ≤ 1)
  exact ⟨one_div_le_one_div_of_le hden1_pos hmvt, h2,
    div_le_div_of_nonneg_right h2pow_le hrβ_pos.le⟩

/-- Infinite geometric series bound `∑' k, ((1 - β) ^ r) ^ k ≤ 2 / (r * β)`. -/
theorem geom_series_rpow_tsum_le {β r : ℝ} (hβ0 : 0 < β) (hβ12 : β ≤ 1 / 2)
    (hr1 : 1 < r) (hr2 : r ≤ 2) : ∑' k : ℕ, ((1 - β) ^ r) ^ k ≤ 2 / (r * β) := by
  rw [geom_series_rpow_eq hβ0 hβ12 hr1]
  obtain ⟨h1, h2, h3⟩ := inv_one_sub_rpow_le_chain hβ0 hβ12 hr1 hr2
  exact h1.trans (h2.trans h3)

/-- Finite geometric sum bound `∑ k ∈ Finset.range n, ((1 - β) ^ r) ^ k ≤ 2 / (r * β)`. -/
theorem geom_series_rpow_le {β r : ℝ} (hβ0 : 0 < β) (hβ12 : β ≤ 1 / 2)
    (hr1 : 1 < r) (hr2 : r ≤ 2) (n : ℕ) :
    ∑ k ∈ Finset.range n, ((1 - β) ^ r) ^ k ≤ 2 / (r * β) := by
  have h1β_nn : 0 ≤ 1 - β := by linarith
  have hsum := summable_geometric_of_lt_one (Real.rpow_nonneg h1β_nn r)
    (Real.rpow_lt_one h1β_nn (by linarith : 1 - β < 1) (zero_lt_one.trans hr1))
  exact (hsum.sum_le_tsum (Finset.range n) fun k _ ↦
    pow_nonneg (Real.rpow_nonneg h1β_nn r) k).trans (geom_series_rpow_tsum_le hβ0 hβ12 hr1 hr2)

/-- Infinite `1 / r`-th root geometric series bound. -/
theorem geom_series_rpow_tsum_root_le {β r : ℝ} (hβ0 : 0 < β) (hβ12 : β ≤ 1 / 2)
    (hr1 : 1 < r) (hr2 : r ≤ 2) :
    (∑' k : ℕ, ((1 - β) ^ r) ^ k) ^ (1 / r) ≤ (2 : ℝ) ^ (1 / r) * (r * β) ^ (-(1 / r)) := by
  have hr0 : 0 < r := zero_lt_one.trans hr1
  have hrβ_pos : 0 < r * β := mul_pos hr0 hβ0
  refine (Real.rpow_le_rpow
    (tsum_nonneg fun k ↦ pow_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ 1 - β) r) k)
    (geom_series_rpow_tsum_le hβ0 hβ12 hr1 hr2) (one_div_nonneg.2 hr0.le)).trans_eq ?_
  rw [div_eq_mul_inv, Real.mul_rpow zero_le_two (inv_nonneg.2 hrβ_pos.le),
    Real.inv_rpow hrβ_pos.le, ← Real.rpow_neg hrβ_pos.le]

/-- Loose infinite `2 * (r * β) ^ (-(1 / r))` geometric series root bound. -/
theorem geom_series_rpow_tsum_root_le_two {β r : ℝ} (hβ0 : 0 < β) (hβ12 : β ≤ 1 / 2)
    (hr1 : 1 < r) (hr2 : r ≤ 2) :
    (∑' k : ℕ, ((1 - β) ^ r) ^ k) ^ (1 / r) ≤ 2 * (r * β) ^ (-(1 / r)) := by
  have hr0 : 0 < r := zero_lt_one.trans hr1
  have h2le : (2 : ℝ) ^ (1 / r) ≤ 2 := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le one_le_two ((div_le_one hr0).2 hr1.le)
  exact (geom_series_rpow_tsum_root_le hβ0 hβ12 hr1 hr2).trans
    (mul_le_mul_of_nonneg_right h2le (Real.rpow_nonneg (mul_pos hr0 hβ0).le _))

/-- Finite `1 / r`-th root geometric sum bound. -/
theorem geom_series_rpow_root_le {β r : ℝ} (hβ0 : 0 < β) (hβ12 : β ≤ 1 / 2)
    (hr1 : 1 < r) (hr2 : r ≤ 2) (n : ℕ) : (∑ k ∈ Finset.range n, ((1 - β) ^ r) ^ k) ^ (1 / r) ≤
      (2 : ℝ) ^ (1 / r) * (r * β) ^ (-(1 / r)) := by
  have hr0 : 0 < r := zero_lt_one.trans hr1
  have hrβ_pos : 0 < r * β := mul_pos hr0 hβ0
  refine (Real.rpow_le_rpow (Finset.sum_nonneg fun k _ ↦ pow_nonneg
      (Real.rpow_nonneg (by linarith : 0 ≤ 1 - β) r) k) (geom_series_rpow_le hβ0 hβ12 hr1 hr2 n)
    (one_div_nonneg.2 hr0.le)).trans_eq ?_
  rw [div_eq_mul_inv, Real.mul_rpow zero_le_two (inv_nonneg.2 hrβ_pos.le),
    Real.inv_rpow hrβ_pos.le, ← Real.rpow_neg hrβ_pos.le]

/-- Loose `2 * (r * β) ^ (-(1 / r))` geometric sum root bound. -/
theorem geom_series_rpow_root_le_two {β r : ℝ} (hβ0 : 0 < β) (hβ12 : β ≤ 1 / 2)
    (hr1 : 1 < r) (hr2 : r ≤ 2) (n : ℕ) :
    (∑ k ∈ Finset.range n, ((1 - β) ^ r) ^ k) ^ (1 / r) ≤ 2 * (r * β) ^ (-(1 / r)) := by
  have hr0 : 0 < r := zero_lt_one.trans hr1
  have h2le : (2 : ℝ) ^ (1 / r) ≤ 2 := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le one_le_two ((div_le_one hr0).2 hr1.le)
  exact (geom_series_rpow_root_le hβ0 hβ12 hr1 hr2 n).trans
    (mul_le_mul_of_nonneg_right h2le (Real.rpow_nonneg (mul_pos hr0 hβ0).le _))

end GeometricSeriesBounds

end Papers.arxiv_2602_06824
