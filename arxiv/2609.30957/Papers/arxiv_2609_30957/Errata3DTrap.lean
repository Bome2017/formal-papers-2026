module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miao Lu, Zeyu Bian, Kaiyue Wen, Beining Wu,
   Siyu Chen, Tianhao Wang, Zhiyuan Li, "Towards Understanding Momentum Acceleration in
   River-Valley Loss Landscape", arXiv:2609.30957 (v1), https://arxiv.org/abs/2609.30957.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_30957.Errata3D

import PaperLib.Analysis.ODE.AutonomousFlow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# 3D Counterexample Vector-Field Lipschitz and Flow Trapping Estimates

This module proves the quantitative difference bound for `projVecField` on `closedBall 0 2` and
the compact trapping and exponential transverse decay estimates for `projFlow` near `0` in
`landscape3D μ hμ`.
-/

public section

namespace Papers.arxiv_2609_30957

open Filter Metric Set
open scoped ContDiff RealInnerProductSpace Topology

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

private lemma abs_add4 (a b c d : ℝ) : |a + b + c + d| ≤ |a| + |b| + |c| + |d| :=
  (abs_add_le _ _).trans (add_le_add (abs_add3 _ _ _) le_rfl)

/-- Lipschitz estimate for `projVecField (landscape3D μ hμ)` and `vfE3D μ` on `closedBall 0 2`. -/
theorem projVecField3D_closedBall2_diff {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ : μ ≤ (200 : ℝ)⁻¹ ^ 40)
    {w' w : EuclideanSpace ℝ (Fin 3)}
    (hw' : w' ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2)
    (hw : w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2) :
    let R := landscape3D μ (by rwa [abs_of_nonneg hμ0] : |μ| ≤ (200 : ℝ)⁻¹ ^ 40)
    let dxy := rXY3D (w' - w); let dz := |w' 2 - w 2|; let rmax := max (rXY3D w') (rXY3D w)
    let S := dxy + rmax * dz
    |(projVecField R w' 0 + 4 * w' 0) - (projVecField R w 0 + 4 * w 0)| ≤ 45 * μ * S ∧
      |(projVecField R w' 1 + 2 * w' 1) - (projVecField R w 1 + 2 * w 1)| ≤ 45 * μ * S ∧
      |projVecField R w' 2 - projVecField R w 2| ≤ 5 * μ * rmax * S ∧
      |vfE3D μ w' - vfE3D μ w| ≤ 6000 * μ ^ 2 * rmax * S := by
  intro R dxy dz rmax S
  have hμ_abs : |μ| ≤ (200 : ℝ)⁻¹ ^ 40 := by rwa [abs_of_nonneg hμ0]
  have hμ_small := mu3D_small hμ
  have hdxy0 : 0 ≤ dxy := (rXY3D_bounds _).1; have hdz0 : 0 ≤ dz := abs_nonneg _
  have hdx := (rXY3D_bounds (w' - w)).2.1; have hdy := (rXY3D_bounds (w' - w)).2.2.1
  have hrmax0 : 0 ≤ rmax := le_max_of_le_left (rXY3D_bounds w').1
  have hrmax2 : rmax ≤ 2 := max_le
    ((rXY3D_bounds w').2.2.2.trans (by simpa [Metric.mem_closedBall, dist_zero_right] using hw'))
    ((rXY3D_bounds w).2.2.2.trans (by simpa [Metric.mem_closedBall, dist_zero_right] using hw))
  have hrmax_sq : rmax ^ 2 ≤ 4 := by nlinarith only [hrmax0, hrmax2]
  have hS : 0 ≤ S := by positivity
  have hrw'_rmax : rXY3D w' ≤ rmax := le_max_left (rXY3D w') (rXY3D w)
  have hrw_rmax : rXY3D w ≤ rmax := le_max_right (rXY3D w') (rXY3D w)
  have hx' : |w' 0| ≤ rmax := (rXY3D_bounds w').2.1.trans hrw'_rmax
  have hy' : |w' 1| ≤ rmax := (rXY3D_bounds w').2.2.1.trans hrw'_rmax
  have hx : |w 0| ≤ rmax := (rXY3D_bounds w).2.1.trans hrw_rmax
  have hy : |w 1| ≤ rmax := (rXY3D_bounds w).2.2.1.trans hrw_rmax
  have hap' := vd3D_coords_approx hμ0 hμ hw'; have hap := vd3D_coords_approx hμ0 hμ hw
  have hlip := vd3D_lip hμ0 hμ hw' hw
  have hv0' : |vd3D μ w' 0| ≤ 2 * μ * rmax :=
    ((le_add_of_nonneg_right (abs_nonneg _)).trans hap'.1).trans
      (mul_le_mul_of_nonneg_left hrw'_rmax (by positivity))
  have hv1' : |vd3D μ w' 1| ≤ 2 * μ * rmax :=
    ((le_add_of_nonneg_left (abs_nonneg _)).trans hap'.1).trans
      (mul_le_mul_of_nonneg_left hrw'_rmax (by positivity))
  have hv0 : |vd3D μ w 0| ≤ 2 * μ * rmax :=
    ((le_add_of_nonneg_right (abs_nonneg _)).trans hap.1).trans
      (mul_le_mul_of_nonneg_left hrw_rmax (by positivity))
  have hv1 : |vd3D μ w 1| ≤ 2 * μ * rmax :=
    ((le_add_of_nonneg_left (abs_nonneg _)).trans hap.1).trans
      (mul_le_mul_of_nonneg_left hrw_rmax (by positivity))
  have hdv0 : |vd3D μ w' 0 - vd3D μ w 0| ≤ 20 * μ * S :=
    (le_add_of_nonneg_right (abs_nonneg _)).trans hlip.1
  have hdv1 : |vd3D μ w' 1 - vd3D μ w 1| ≤ 20 * μ * S :=
    (le_add_of_nonneg_left (abs_nonneg _)).trans hlip.1
  have hdv2 : |vd3D μ w' 2 - vd3D μ w 2| ≤ 100 * μ ^ 2 * rmax * S := hlip.2.1
  have hv2'_bd := vd3D_coord2_le_closedBall2 hμ_abs hw'
  have hv2_bd := vd3D_coord2_le_closedBall2 hμ_abs hw
  have hv2' : |vd3D μ w' 2| ≤ 1 := abs_le.mpr ⟨hv2'_bd.2, by linarith only [hv2'_bd.1]⟩
  have hv2 : |vd3D μ w 2| ≤ 1 := abs_le.mpr ⟨hv2_bd.2, by linarith only [hv2_bd.1]⟩
  have hsin_diff := abs_x_sin_sub_le hdy hy; have hsin_diff0 := abs_x_sin_sub_le hdx hx
  obtain ⟨hg0', hg1', hg'2t, _⟩ := grad3D_bounds hμ0 hμ hrmax0 hrmax2 hx' hy'
  obtain ⟨hg0, hg1, _, hg2⟩ := grad3D_bounds hμ0 hμ hrmax0 hrmax2 hx hy
  obtain ⟨hg'0, hg'1, hg'2⟩ := grad3D_coords μ w'
  obtain ⟨hg0_eq, hg1_eq, hg2_eq⟩ := grad3D_coords μ w
  have hdg01 (c a' a b' b : ℝ) (hc : 0 < c) (hda : |a' - a| ≤ dxy)
      (hsd : |b' * Real.sin (w' 2) - b * Real.sin (w 2)| ≤ S) :
      |(c * a' + μ * b' * Real.sin (w' 2)) - (c * a + μ * b * Real.sin (w 2))| ≤ (c + 1) * S := by
    rw [show (c * a' + μ * b' * Real.sin (w' 2)) - (c * a + μ * b * Real.sin (w 2)) =
      c * (a' - a) + μ * (b' * Real.sin (w' 2) - b * Real.sin (w 2)) by ring]
    refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul, abs_of_pos hc, abs_of_nonneg hμ0]
    have h1 := mul_le_mul_of_nonneg_left
      (hda.trans (le_add_of_nonneg_right (mul_nonneg hrmax0 hdz0))) hc.le
    have h2 := mul_le_mul (hμ_small.trans (by norm_num)) hsd (abs_nonneg _) zero_le_one
    linarith only [h1, h2]
  have hdg0 : |gradient (loss3D μ) w' 0 - gradient (loss3D μ) w 0| ≤ 5 * S := by
    rw [hg'0, hg0_eq]
    exact (hdg01 4 (w' 0) (w 0) (w' 1) (w 1) (by norm_num) hdx hsin_diff).trans_eq (by ring)
  have hdg1 : |gradient (loss3D μ) w' 1 - gradient (loss3D μ) w 1| ≤ 3 * S := by
    rw [hg'1, hg1_eq]
    exact (hdg01 2 (w' 1) (w 1) (w' 0) (w 0) (by norm_num) hdy hsin_diff0).trans_eq (by ring)
  have hxycos : |w' 0 * w' 1 * Real.cos (w' 2) - w 0 * w 1 * Real.cos (w 2)| ≤ 2 * rmax * S := by
    have hxy_d : |w' 0 * w' 1 - w 0 * w 1| ≤ 2 * rmax * dxy :=
      (abs_mul_sub_mul_le hx' hdx hy hdy hrmax0).trans_eq (by ring)
    have hxy' : |w' 0 * w' 1| ≤ rmax ^ 2 := by
      rw [abs_mul]; exact (mul_le_mul hx' hy' (abs_nonneg _) hrmax0).trans_eq (sq rmax).symm
    rw [show w' 0 * w' 1 * Real.cos (w' 2) - w 0 * w 1 * Real.cos (w 2) =
      (w' 0 * w' 1) * Real.cos (w' 2) - (w 0 * w 1) * Real.cos (w 2) by ring]
    have h1 := abs_mul_sub_mul_le hxy' hxy_d (Real.abs_cos_le_one (w 2))
      (abs_cos_sub_le (w' 2) (w 2)) (sq_nonneg _)
    linarith only [h1, show rmax ^ 2 * dz + 1 * (2 * rmax * dxy) ≤ 2 * rmax * (dxy + rmax * dz) by
      nlinarith only [hrmax0, hdz0, hdxy0]]
  have hdg2 : |gradient (loss3D μ) w' 2 - gradient (loss3D μ) w 2| ≤ 2 * μ * rmax * S := by
    rw [hg'2, hg2_eq, show (-1 + μ * w' 0 * w' 1 * Real.cos (w' 2)) -
        (-1 + μ * w 0 * w 1 * Real.cos (w 2)) =
      μ * (w' 0 * w' 1 * Real.cos (w' 2) - w 0 * w 1 * Real.cos (w 2)) by ring,
      abs_mul, abs_of_nonneg hμ0]
    exact (mul_le_mul_of_nonneg_left hxycos hμ0).trans_eq (by ring)
  have hd_vg2 : |vd3D μ w' 2 * gradient (loss3D μ) w' 2 - vd3D μ w 2 * gradient (loss3D μ) w 2| ≤
      4 * μ * rmax * S := by
    have h1 := abs_mul_sub_mul_le hv2' hdv2 hg2 hdg2 zero_le_one
    have h200 : 200 * μ ≤ 2 := by linarith only [hμ_small]
    have h2 : 200 * μ * (μ * rmax * S) ≤ 2 * (μ * rmax * S) :=
      mul_le_mul_of_nonneg_right h200 (by positivity)
    linarith only [h1, h2]
  have hip_diff : |⟪vd3D μ w', gradient (loss3D μ) w'⟫ - ⟪vd3D μ w, gradient (loss3D μ) w⟫| ≤
      180 * μ * rmax * S := by
    rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial, mul_comm (gradient (loss3D μ) _ _)]
    have h1 := (abs_sub_add
      (vd3D μ w' 0 * gradient (loss3D μ) w' 0 + vd3D μ w' 1 * gradient (loss3D μ) w' 1)
      (vd3D μ w' 2 * gradient (loss3D μ) w' 2)
      (vd3D μ w 0 * gradient (loss3D μ) w 0 + vd3D μ w 1 * gradient (loss3D μ) w 1)
      (vd3D μ w 2 * gradient (loss3D μ) w 2)).trans
      (add_le_add (abs_sub_add
        (vd3D μ w' 0 * gradient (loss3D μ) w' 0) (vd3D μ w' 1 * gradient (loss3D μ) w' 1)
        (vd3D μ w 0 * gradient (loss3D μ) w 0) (vd3D μ w 1 * gradient (loss3D μ) w 1)) le_rfl)
    linarith only [h1, abs_mul_sub_mul_le hv0' hdv0 hg0 hdg0 (by positivity),
      abs_mul_sub_mul_le hv1' hdv1 hg1 hdg1 (by positivity), hd_vg2]
  have hip_bd : |⟪vd3D μ w', gradient (loss3D μ) w'⟫| ≤ 2 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]; simp only [RCLike.inner_apply, conj_trivial]
    have htri := abs_add3 (gradient (loss3D μ) w' 0 * vd3D μ w' 0)
      (gradient (loss3D μ) w' 1 * vd3D μ w' 1) (gradient (loss3D μ) w' 2 * vd3D μ w' 2)
    rw [abs_mul, abs_mul, abs_mul] at htri
    have h0' : |gradient (loss3D μ) w' 0| * |vd3D μ w' 0| ≤ (5 * rmax) * (2 * μ * rmax) := by gcongr
    have h1' : |gradient (loss3D μ) w' 1| * |vd3D μ w' 1| ≤ (3 * rmax) * (2 * μ * rmax) := by gcongr
    have h2'' : |gradient (loss3D μ) w' 2| * |vd3D μ w' 2| ≤ (1 + μ * rmax ^ 2) * 1 := by gcongr
    have h17 : 17 * μ * rmax ^ 2 ≤ 1 := by nlinarith only [hrmax_sq, hμ0, hμ_small, sq_nonneg rmax]
    linarith only [htri, h0', h1', h2'', h17, show (5 * rmax) * (2 * μ * rmax) +
      (3 * rmax) * (2 * μ * rmax) + (1 + μ * rmax ^ 2) * 1 = 1 + 17 * μ * rmax ^ 2 by ring]
  obtain ⟨hc0', hc1', _, hc3'⟩ := projVecField3D_coords hμ_abs w'
  obtain ⟨hc0, hc1, _, hc3⟩ := projVecField3D_coords hμ_abs w
  have hf_01 (v' v dv x' x : ℝ) (hv : |v| ≤ 2 * μ * rmax) (hdv : |dv| ≤ 20 * μ * S)
      (heqv : v' - v = dv) (hsd : |x' * Real.sin (w' 2) - x * Real.sin (w 2)| ≤ S) :
      |(⟪vd3D μ w', gradient (loss3D μ) w'⟫ * v' - μ * x' * Real.sin (w' 2)) -
        (⟪vd3D μ w, gradient (loss3D μ) w⟫ * v - μ * x * Real.sin (w 2))| ≤ 45 * μ * S := by
    have h1 := abs_mul_sub_mul_le hip_bd hip_diff hv (by rw [heqv]) (by norm_num)
    have h2 : |μ * x' * Real.sin (w' 2) - μ * x * Real.sin (w 2)| ≤ μ * S := by
      rw [show μ * x' * Real.sin (w' 2) - μ * x * Real.sin (w 2) =
        μ * (x' * Real.sin (w' 2) - x * Real.sin (w 2)) by ring, abs_mul, abs_of_nonneg hμ0]
      exact mul_le_mul_of_nonneg_left hsd hμ0
    have h1440 : 360 * μ * rmax ^ 2 ≤ 4 := by nlinarith only [hrmax_sq, hμ0, hμ_small]
    have h4mu : 360 * μ ^ 2 * rmax ^ 2 * S ≤ 4 * μ * S :=
      (show 360 * μ ^ 2 * rmax ^ 2 * S = (360 * μ * rmax ^ 2) * (μ * S) by ring).trans_le
        ((mul_le_mul_of_nonneg_right h1440 (by positivity : 0 ≤ μ * S)).trans_eq (by ring))
    linarith only [(abs_sub_sub _ _ _ _).trans (add_le_add h1 h2), h4mu, hdv,
      show 2 * |dv| + 2 * μ * rmax * (180 * μ * rmax * S) =
        2 * |dv| + 360 * μ ^ 2 * rmax ^ 2 * S by ring]
  have hf0 : |(projVecField R w' 0 + 4 * w' 0) - (projVecField R w 0 + 4 * w 0)| ≤ 45 * μ * S := by
    rw [hc0', hc0]; exact hf_01 _ _ _ _ _ hv0 hdv0 rfl hsin_diff
  have hf1 : |(projVecField R w' 1 + 2 * w' 1) - (projVecField R w 1 + 2 * w 1)| ≤ 45 * μ * S := by
    rw [hc1', hc1]; exact hf_01 _ _ _ _ _ hv1 hdv1 rfl hsin_diff0
  have hE : |vfE3D μ w' - vfE3D μ w| ≤ 6000 * μ ^ 2 * rmax * S := by
    have hA_d : |2 * μ * w' 0 * w' 1 * Real.cos (w' 2) * (vd3D μ w' 2 + 1) -
        2 * μ * w 0 * w 1 * Real.cos (w 2) * (vd3D μ w 2 + 1)| ≤ 10 * μ ^ 2 * rmax * S := by
      have hp' : |w' 0 * w' 1 * Real.cos (w' 2)| ≤ rmax ^ 2 := by
        rw [abs_mul, abs_mul]
        exact (mul_le_mul (mul_le_mul hx' hy' (abs_nonneg _) hrmax0) (Real.abs_cos_le_one _)
          (abs_nonneg _) (by positivity)).trans_eq (by ring)
      have hv2_p1 : |vd3D μ w 2 + 1| ≤ 4 * μ ^ 2 * rmax ^ 2 := by
        rw [abs_of_nonneg hap.2.1.1]
        exact hap.2.1.2.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (rXY3D_bounds w).1 hrw_rmax 2) (by positivity))
      have hdv2_p1 : |(vd3D μ w' 2 + 1) - (vd3D μ w 2 + 1)| ≤ 100 * μ ^ 2 * rmax * S := by
        rw [add_sub_add_right_eq_sub]; exact hdv2
      have h1 := abs_mul_sub_mul_le hp' hxycos hv2_p1 hdv2_p1 (sq_nonneg _)
      rw [show 2 * μ * w' 0 * w' 1 * Real.cos (w' 2) * (vd3D μ w' 2 + 1) -
          2 * μ * w 0 * w 1 * Real.cos (w 2) * (vd3D μ w 2 + 1) =
        (2 * μ) * ((w' 0 * w' 1 * Real.cos (w' 2)) * (vd3D μ w' 2 + 1) -
          (w 0 * w 1 * Real.cos (w 2)) * (vd3D μ w 2 + 1)) by ring,
        abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * μ)]
      have h864 : 864 * μ ≤ 10 := by linarith only [hμ_small]
      exact (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * μ)).trans <|
        (show (2 * μ) * (rmax ^ 2 * (100 * μ ^ 2 * rmax * S) +
          4 * μ ^ 2 * rmax ^ 2 * (2 * rmax * S)) = 216 * μ ^ 3 * rmax ^ 2 * (rmax * S) by
          ring).trans_le <|
        (by gcongr : 216 * μ ^ 3 * rmax ^ 2 * (rmax * S) ≤
          216 * μ ^ 3 * 4 * (rmax * S)).trans <|
        (show 216 * μ ^ 3 * 4 * (rmax * S) = (864 * μ) * (μ ^ 2 * rmax * S) by ring).trans_le <|
        (mul_le_mul_of_nonneg_right h864
          (by positivity : 0 ≤ μ ^ 2 * rmax * S)).trans_eq (by ring)
    have hsq_sin_diff (x' x : ℝ) (hx'r : |x'| ≤ rmax) (hdx' : |x' - x| ≤ dxy) (hxr : |x| ≤ rmax) :
        |x' ^ 2 * Real.sin (w' 2) * Real.cos (w' 2) - x ^ 2 * Real.sin (w 2) * Real.cos (w 2)| ≤
          2 * rmax * S := by
      have hsq_d : |x' ^ 2 - x ^ 2| ≤ 2 * rmax * dxy := by
        rw [show x' ^ 2 - x ^ 2 = (x' + x) * (x' - x) by ring, abs_mul]
        exact mul_le_mul ((abs_add_le x' x).trans (by linarith only [hx'r, hxr])) hdx'
          (abs_nonneg _) (by positivity)
      have hsc_d : |Real.sin (w' 2) * Real.cos (w' 2) - Real.sin (w 2) * Real.cos (w 2)| ≤
          2 * dz := by
        dsimp only [dz]
        linarith only [abs_mul_sub_mul_le (Real.abs_sin_le_one (w' 2))
          (abs_sin_sub_le (w' 2) (w 2)) (Real.abs_cos_le_one (w 2))
          (abs_cos_sub_le (w' 2) (w 2)) zero_le_one]
      have hsc_b : |Real.sin (w 2) * Real.cos (w 2)| ≤ 1 := by
        rw [abs_mul]
        exact (mul_le_mul (Real.abs_sin_le_one _) (Real.abs_cos_le_one _)
          (abs_nonneg _) zero_le_one).trans_eq (mul_one _)
      have hx'sq : |x' ^ 2| ≤ rmax ^ 2 := by
        rw [abs_sq, ← sq_abs x']; exact pow_le_pow_left₀ (abs_nonneg _) hx'r 2
      have h1 := abs_mul_sub_mul_le hx'sq hsq_d hsc_b hsc_d (sq_nonneg _)
      rw [show x' ^ 2 * Real.sin (w' 2) * Real.cos (w' 2) -
          x ^ 2 * Real.sin (w 2) * Real.cos (w 2) =
        x' ^ 2 * (Real.sin (w' 2) * Real.cos (w' 2)) -
          x ^ 2 * (Real.sin (w 2) * Real.cos (w 2)) by ring]
      exact h1.trans_eq (by dsimp only [S, dxy, dz]; ring)
    have hdel0' : |delta0_3D μ w'| ≤ 20 * μ ^ 2 * rmax := by
      rw [delta0_3D_def]
      exact hap'.2.2.1.trans (mul_le_mul_of_nonneg_left hrw'_rmax (by positivity))
    have hdel1' : |delta1_3D μ w'| ≤ 20 * μ ^ 2 * rmax := by
      rw [delta1_3D_def]
      exact hap'.2.2.2.trans (mul_le_mul_of_nonneg_left hrw'_rmax (by positivity))
    have hdel0_d : |delta0_3D μ w' - delta0_3D μ w| ≤ 600 * μ ^ 2 * S :=
      (le_add_of_nonneg_right (abs_nonneg _)).trans hlip.2.2
    have hdel1_d : |delta1_3D μ w' - delta1_3D μ w| ≤ 600 * μ ^ 2 * S :=
      (le_add_of_nonneg_left (abs_nonneg _)).trans hlip.2.2
    have hB2_d :
        |delta0_3D μ w' * gradient (loss3D μ) w' 0 - delta0_3D μ w * gradient (loss3D μ) w 0| ≤
          3100 * μ ^ 2 * rmax * S := by
      linarith only [abs_mul_sub_mul_le hdel0' hdel0_d hg0 hdg0 (by positivity),
        show 20 * μ ^ 2 * rmax * (5 * S) + 5 * rmax * (600 * μ ^ 2 * S) =
          3100 * μ ^ 2 * rmax * S by ring]
    have hB3_d :
        |delta1_3D μ w' * gradient (loss3D μ) w' 1 - delta1_3D μ w * gradient (loss3D μ) w 1| ≤
          1860 * μ ^ 2 * rmax * S := by
      linarith only [abs_mul_sub_mul_le hdel1' hdel1_d hg1 hdg1 (by positivity),
        show 20 * μ ^ 2 * rmax * (3 * S) + 3 * rmax * (600 * μ ^ 2 * S) =
          1860 * μ ^ 2 * rmax * S by ring]
    let B : Euc 3 → ℝ := fun x ↦
      (1 / 4 : ℝ) * μ ^ 2 * x 1 ^ 2 * Real.sin (x 2) * Real.cos (x 2) +
        (1 / 2 : ℝ) * μ ^ 2 * x 0 ^ 2 * Real.sin (x 2) * Real.cos (x 2) +
        delta0_3D μ x * gradient (loss3D μ) x 0 + delta1_3D μ x * gradient (loss3D μ) x 1
    have hB_b : |B w'| ≤ 162 * μ ^ 2 * rmax ^ 2 := by
      dsimp [B]
      have htri := abs_add4 ((1 / 4 : ℝ) * μ ^ 2 * w' 1 ^ 2 * Real.sin (w' 2) * Real.cos (w' 2))
        ((1 / 2 : ℝ) * μ ^ 2 * w' 0 ^ 2 * Real.sin (w' 2) * Real.cos (w' 2))
        (delta0_3D μ w' * gradient (loss3D μ) w' 0) (delta1_3D μ w' * gradient (loss3D μ) w' 1)
      have hsc_term (c x : ℝ) (hc0 : 0 < c) (hc1 : c ≤ 1) (hx_r : |x| ≤ rmax) :
          |c * μ ^ 2 * x ^ 2 * Real.sin (w' 2) * Real.cos (w' 2)| ≤ μ ^ 2 * rmax ^ 2 := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hc0, abs_of_nonneg (sq_nonneg _),
          abs_sq, mul_assoc]
        have hsc : |Real.sin (w' 2)| * |Real.cos (w' 2)| ≤ 1 :=
          (mul_le_mul (Real.abs_sin_le_one (w' 2)) (Real.abs_cos_le_one (w' 2))
            (abs_nonneg _) zero_le_one).trans_eq (mul_one _)
        have hx2 : x ^ 2 ≤ rmax ^ 2 := by
          rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg _) hx_r 2
        calc c * μ ^ 2 * x ^ 2 * (|Real.sin (w' 2)| * |Real.cos (w' 2)|)
            ≤ 1 * μ ^ 2 * rmax ^ 2 * 1 := by gcongr
          _ = μ ^ 2 * rmax ^ 2 := by ring
      have hb3 : |delta0_3D μ w' * gradient (loss3D μ) w' 0| ≤ 100 * μ ^ 2 * rmax ^ 2 := by
        rw [abs_mul]
        exact (mul_le_mul hdel0' hg0' (abs_nonneg _) (by positivity)).trans_eq (by ring)
      have hb4 : |delta1_3D μ w' * gradient (loss3D μ) w' 1| ≤ 60 * μ ^ 2 * rmax ^ 2 := by
        rw [abs_mul]
        exact (mul_le_mul hdel1' hg1' (abs_nonneg _) (by positivity)).trans_eq (by ring)
      linarith only [htri, hsc_term (1 / 4) (w' 1) (by norm_num) (by norm_num) hy',
        hsc_term (1 / 2) (w' 0) (by norm_num) (by norm_num) hx', hb3, hb4]
    have hB_d : |B w' - B w| ≤ 4962 * μ ^ 2 * rmax * S := by
      let b1 : Euc 3 → ℝ := fun x ↦
        (1 / 4 : ℝ) * μ ^ 2 * x 1 ^ 2 * Real.sin (x 2) * Real.cos (x 2)
      let b2 : Euc 3 → ℝ := fun x ↦
        (1 / 2 : ℝ) * μ ^ 2 * x 0 ^ 2 * Real.sin (x 2) * Real.cos (x 2)
      let b3 : Euc 3 → ℝ := fun x ↦ delta0_3D μ x * gradient (loss3D μ) x 0
      let b4 : Euc 3 → ℝ := fun x ↦ delta1_3D μ x * gradient (loss3D μ) x 1
      have htri :
          |B w' - B w| ≤ |b1 w' - b1 w| + |b2 w' - b2 w| + |b3 w' - b3 w| + |b4 w' - b4 w| := by
        change |(b1 w' + b2 w' + b3 w' + b4 w') - (b1 w + b2 w + b3 w + b4 w)| ≤ _
        exact (abs_sub_add _ _ _ _).trans (add_le_add ((abs_sub_add _ _ _ _).trans
          (add_le_add (abs_sub_add _ _ _ _) le_rfl)) le_rfl)
      have hs (c x' x : ℝ) (hc0 : 0 ≤ c) (hx'r : |x'| ≤ rmax) (hdx' : |x' - x| ≤ dxy)
          (hxr : |x| ≤ rmax) :
          |c * μ ^ 2 * x' ^ 2 * Real.sin (w' 2) * Real.cos (w' 2) -
            c * μ ^ 2 * x ^ 2 * Real.sin (w 2) * Real.cos (w 2)| ≤ 2 * c * μ ^ 2 * rmax * S := by
        rw [show c * μ ^ 2 * x' ^ 2 * Real.sin (w' 2) * Real.cos (w' 2) -
            c * μ ^ 2 * x ^ 2 * Real.sin (w 2) * Real.cos (w 2) =
          (c * μ ^ 2) * (x' ^ 2 * Real.sin (w' 2) * Real.cos (w' 2) -
            x ^ 2 * Real.sin (w 2) * Real.cos (w 2)) by ring,
          abs_mul, abs_of_nonneg (by positivity : 0 ≤ c * μ ^ 2)]
        exact (mul_le_mul_of_nonneg_left (hsq_sin_diff x' x hx'r hdx' hxr)
          (by positivity : 0 ≤ c * μ ^ 2)).trans_eq (by ring)
      linarith only [htri, hs (1 / 4) (w' 1) (w 1) (by norm_num) hy' hdy hy,
        hs (1 / 2) (w' 0) (w 0) (by norm_num) hx' hdx hx, hB2_d, hB3_d,
        show 0 ≤ μ ^ 2 * rmax * S by positivity]
    have hvB_d : |vd3D μ w' 2 * B w' - vd3D μ w 2 * B w| ≤ 5000 * μ ^ 2 * rmax * S := by
      have h1 : |vd3D μ w' 2 * B w' - vd3D μ w 2 * B w| ≤
          1 * (4962 * μ ^ 2 * rmax * S) + 162 * μ ^ 2 * rmax ^ 2 * (100 * μ ^ 2 * rmax * S) := by
        rw [show vd3D μ w' 2 * B w' - vd3D μ w 2 * B w = B w' * vd3D μ w' 2 - B w * vd3D μ w 2
          by ring]
        exact (abs_mul_sub_mul_le hB_b hB_d hv2 hdv2 (by positivity)).trans_eq (add_comm _ _)
      have h648 : 64800 * μ ^ 2 ≤ 38 := by nlinarith only [hμ0, hμ_small]
      exact h1.trans <| (show 1 * (4962 * μ ^ 2 * rmax * S) +
          162 * μ ^ 2 * rmax ^ 2 * (100 * μ ^ 2 * rmax * S) =
        4962 * μ ^ 2 * rmax * S + 16200 * μ ^ 4 * rmax ^ 2 * (rmax * S) by ring).trans_le <|
        (by gcongr : 4962 * μ ^ 2 * rmax * S + 16200 * μ ^ 4 * rmax ^ 2 * (rmax * S) ≤
          4962 * μ ^ 2 * rmax * S + 16200 * μ ^ 4 * 4 * (rmax * S)).trans <|
        (show 4962 * μ ^ 2 * rmax * S + 16200 * μ ^ 4 * 4 * (rmax * S) =
          4962 * μ ^ 2 * rmax * S + (64800 * μ ^ 2) * (μ ^ 2 * rmax * S) by ring).trans_le <|
        (show 4962 * μ ^ 2 * rmax * S + (64800 * μ ^ 2) * (μ ^ 2 * rmax * S) ≤
            5000 * μ ^ 2 * rmax * S by
          have h2 : (64800 * μ ^ 2) * (μ ^ 2 * rmax * S) ≤ 38 * (μ ^ 2 * rmax * S) :=
            mul_le_mul_of_nonneg_right h648 (by positivity)
          linarith only [h2])
    have hV' : |vd3D μ w' 0 ^ 2 + vd3D μ w' 1 ^ 2| ≤ 4 * μ ^ 2 * rmax ^ 2 := by
      rw [abs_of_nonneg (by positivity)]
      have hp := pow_le_pow_left₀ (by positivity)
        (hap'.1.trans (mul_le_mul_of_nonneg_left hrw'_rmax (by positivity))) 2
      have h01 := mul_nonneg (abs_nonneg (vd3D μ w' 0)) (abs_nonneg (vd3D μ w' 1))
      linarith only [hp, sq_abs (vd3D μ w' 0), sq_abs (vd3D μ w' 1), h01,
        show (|vd3D μ w' 0| + |vd3D μ w' 1|) ^ 2 =
          |vd3D μ w' 0| ^ 2 + |vd3D μ w' 1| ^ 2 + 2 * (|vd3D μ w' 0| * |vd3D μ w' 1|) by ring,
        show (2 * μ * rmax) ^ 2 = 4 * μ ^ 2 * rmax ^ 2 by ring]
    have hV_d : |(vd3D μ w' 0 ^ 2 + vd3D μ w' 1 ^ 2) - (vd3D μ w 0 ^ 2 + vd3D μ w 1 ^ 2)| ≤
        160 * μ ^ 2 * rmax * S := by
      rw [show (vd3D μ w' 0 ^ 2 + vd3D μ w' 1 ^ 2) - (vd3D μ w 0 ^ 2 + vd3D μ w 1 ^ 2) =
        (vd3D μ w' 0 + vd3D μ w 0) * (vd3D μ w' 0 - vd3D μ w 0) +
        (vd3D μ w' 1 + vd3D μ w 1) * (vd3D μ w' 1 - vd3D μ w 1) by ring]
      refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
      have hs0 : |vd3D μ w' 0 + vd3D μ w 0| ≤ 4 * μ * rmax :=
        (abs_add_le _ _).trans (by linarith only [hv0', hv0])
      have hs1 : |vd3D μ w' 1 + vd3D μ w 1| ≤ 4 * μ * rmax :=
        (abs_add_le _ _).trans (by linarith only [hv1', hv1])
      linarith only [mul_le_mul hs0 hdv0 (abs_nonneg _) (by positivity),
        mul_le_mul hs1 hdv1 (abs_nonneg _) (by positivity),
        show (4 * μ * rmax) * (20 * μ * S) = 80 * μ ^ 2 * rmax * S by ring]
    have hC_d : |(vd3D μ w' 0 ^ 2 + vd3D μ w' 1 ^ 2) * gradient (loss3D μ) w' 2 -
        (vd3D μ w 0 ^ 2 + vd3D μ w 1 ^ 2) * gradient (loss3D μ) w 2| ≤ 400 * μ ^ 2 * rmax * S := by
      have h1 := abs_mul_sub_mul_le hV' hV_d hg2 hdg2 (by positivity)
      have h32 : 32 * μ ≤ 80 := by linarith only [hμ_small]
      exact h1.trans <| (show 4 * μ ^ 2 * rmax ^ 2 * (2 * μ * rmax * S) +
          2 * (160 * μ ^ 2 * rmax * S) =
        8 * μ ^ 3 * rmax ^ 2 * (rmax * S) + 320 * μ ^ 2 * rmax * S by ring).trans_le <|
        (by gcongr : 8 * μ ^ 3 * rmax ^ 2 * (rmax * S) + 320 * μ ^ 2 * rmax * S ≤
          8 * μ ^ 3 * 4 * (rmax * S) + 320 * μ ^ 2 * rmax * S).trans <|
        (show 8 * μ ^ 3 * 4 * (rmax * S) + 320 * μ ^ 2 * rmax * S =
          (32 * μ) * (μ ^ 2 * rmax * S) + 320 * μ ^ 2 * rmax * S by ring).trans_le <|
        (show (32 * μ) * (μ ^ 2 * rmax * S) + 320 * μ ^ 2 * rmax * S ≤
            400 * μ ^ 2 * rmax * S by
          have h2 : (32 * μ) * (μ ^ 2 * rmax * S) ≤ 80 * (μ ^ 2 * rmax * S) :=
            mul_le_mul_of_nonneg_right h32 (by positivity)
          linarith only [h2])
    rw [vfE3D_def, vfE3D_def]
    exact ((abs_sub_sub _ _ _ _).trans (add_le_add (abs_sub_add _ _ _ _) le_rfl)).trans
      (by linarith only [hA_d, hvB_d, hC_d, show 0 ≤ μ ^ 2 * rmax * S by positivity])
  have hf2 : |projVecField R w' 2 - projVecField R w 2| ≤ 5 * μ * rmax * S := by
    rw [hc3', hc3]
    have h1 : |-2 * μ * w' 0 * w' 1 * Real.cos (w' 2) - -2 * μ * w 0 * w 1 * Real.cos (w 2)| ≤
        4 * μ * rmax * S := by
      rw [show -2 * μ * w' 0 * w' 1 * Real.cos (w' 2) - -2 * μ * w 0 * w 1 * Real.cos (w 2) =
        (-2 * μ) * (w' 0 * w' 1 * Real.cos (w' 2) - w 0 * w 1 * Real.cos (w 2)) by ring,
        abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hμ0]
      exact (mul_le_mul_of_nonneg_left hxycos (by positivity : 0 ≤ 2 * μ)).trans_eq (by ring)
    have h6000 : 6000 * μ ^ 2 * rmax * S ≤ μ * rmax * S :=
      (show 6000 * μ ^ 2 * rmax * S = (6000 * μ) * (μ * rmax * S) by ring).trans_le
        ((mul_le_mul_of_nonneg_right (by linarith only [hμ_small])
          (by positivity : 0 ≤ μ * rmax * S)).trans_eq (one_mul _))
    exact (abs_sub_add _ _ _ _).trans (by linarith only [h1, hE, h6000])
  exact ⟨hf0, hf1, hf2, hE⟩

/-- Ball of radius 8 around any point of norm `≤ 1` lies inside `valley3D`. -/
theorem ball8_subset_valley3D {w : EuclideanSpace ℝ (Fin 3)} (hw : ‖w‖ ≤ 1) :
    Metric.ball w 8 ⊆ valley3D := by
  intro y hy; rw [Metric.mem_ball, dist_eq_norm] at hy; rw [mem_valley3D_iff]
  have hyn : ‖y‖ < 9 := by linarith [norm_le_norm_sub_add y w]
  have hsq := (rXY3D_bounds y).2.2.2
  have h1 : rXY3D y ^ 2 ≤ ‖y‖ ^ 2 := pow_le_pow_left₀ (rXY3D_bounds y).1 hsq 2
  rw [rXY3D_sq] at h1; nlinarith only [h1, hyn, norm_nonneg y]

/-- Sharp projection of the gradient is strictly below `R.g_max` when `rXY3D w ≤ 1 / 5`. -/
theorem sharpProj_grad_lt_four {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ : μ ≤ (200 : ℝ)⁻¹ ^ 40)
    {w : EuclideanSpace ℝ (Fin 3)} (hw_r : rXY3D w ≤ 1 / 5) :
    let hμ_abs : |μ| ≤ (200 : ℝ)⁻¹ ^ 40 := by rwa [abs_of_nonneg hμ0]
    let R := landscape3D μ hμ_abs
    ‖sharpProj R.v_d w (gradient R.L w)‖ < R.g_max := by
  intro hμ_abs R; have hrx := (rXY3D_bounds w).2.1.trans hw_r
  have hry := (rXY3D_bounds w).2.2.1.trans hw_r
  obtain ⟨hg0, hg1, _, hg2⟩ := grad3D_bounds hμ0 hμ (by norm_num) (by norm_num) hrx hry
  have hsq : ‖gradient R.L w‖ ^ 2 ≤ 1 + 1 + 4 := by
    rw [landscape3D_L, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    rw [← sq_abs (gradient (loss3D μ) w 0), ← sq_abs (gradient (loss3D μ) w 1),
      ← sq_abs (gradient (loss3D μ) w 2)]
    nlinarith only [hg0, hg1, hg2, abs_nonneg (gradient (loss3D μ) w 0),
      abs_nonneg (gradient (loss3D μ) w 1), abs_nonneg (gradient (loss3D μ) w 2)]
  have hlt4 : ‖gradient R.L w‖ < 4 := by nlinarith [norm_nonneg (gradient R.L w)]
  simpa only [R, landscape3D_g_max] using
    (norm_sharpProj_apply_le R.v_d w (gradient R.L w)).trans_lt hlt4

/-- Forward trapping and exponential transverse decay of `projFlow` near `0` in `landscape3D`. -/
theorem projFlow3D_trap_decay {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ : μ ≤ (200 : ℝ)⁻¹ ^ 40)
    {w : EuclideanSpace ℝ (Fin 3)} (hw_r : rXY3D w ≤ 1 / 5) (hw_z : |w 2| ≤ 1 / 2) :
    let hμ_abs : |μ| ≤ (200 : ℝ)⁻¹ ^ 40 := by rwa [abs_of_nonneg hμ0]
    let R := landscape3D μ hμ_abs
    ∀ t ≥ 0, projFlow R w t ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2 ∧
      rXY3D (projFlow R w t) ≤ (1 / 5) * Real.exp (-3 / 2 * t) ∧
      |projFlow R w t 2 - w 2| ≤ μ := by
  intro hμ_abs R
  have hw_n : ‖w‖ ≤ 1 := by
    have hsq : ‖w‖ ^ 2 = rXY3D w ^ 2 + w 2 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, rXY3D_sq]
    have hr2 := pow_le_pow_left₀ (rXY3D_bounds w).1 hw_r 2
    have hz2 : w 2 ^ 2 ≤ 1 / 4 := by
      have h1 := pow_le_pow_left₀ (abs_nonneg _) hw_z 2; rw [sq_abs] at h1; linarith
    nlinarith [norm_nonneg w]
  have hwB : Metric.ball w (2 * R.g_max / R.γ) ⊆ R.U := by
    rw [landscape3D_g_max, landscape3D_γ, landscape3D_U]
    norm_num; exact ball8_subset_valley3D hw_n
  have hws := sharpProj_grad_lt_four hμ0 hμ hw_r
  let φ := projFlow R w
  have hφ_cont : ContinuousOn φ (Ici 0) := fun t ht ↦
    (hasDerivAt_projFlow R hwB hws ht).continuousAt.continuousWithinAt
  have hcoord_deriv (i : Fin 3) {t : ℝ} (ht : 0 ≤ t) :
      HasDerivAt (fun s ↦ φ s i) (projVecField R (φ t) i) t :=
    ((EuclideanSpace.proj i : Euc 3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_projFlow R hwB hws ht))
  have hbound_on : ∀ T ≥ 0, (∀ s ∈ Icc (0 : ℝ) T, φ s ∈ Metric.closedBall (0 : Euc 3) 2) →
      ∀ s ∈ Icc (0 : ℝ) T, rXY3D (φ s) ≤ (1 / 5) * Real.exp (-3 / 2 * s) ∧
        |φ s 2 - w 2| ≤ μ ∧ ‖φ s‖ ≤ 1 := by
    intro T hT hball
    let y : ℝ → ℝ := fun s ↦ Real.exp (3 * s) * (φ s 0 ^ 2 + φ s 1 ^ 2)
    have hy_deriv : ∀ s ∈ Icc (0 : ℝ) T, HasDerivWithinAt y
        (Real.exp (3 * s) * (3 * rXY3D (φ s) ^ 2 +
          (2 * φ s 0 * projVecField R (φ s) 0 + 2 * φ s 1 * projVecField R (φ s) 1)))
        (Icc 0 T) s := fun s hs ↦ by
      have hexp : HasDerivAt (fun r ↦ Real.exp (3 * r)) (Real.exp (3 * s) * 3) s :=
        ((hasDerivAt_id' s).const_mul 3).exp.congr_deriv (by simp [mul_comm])
      have hq : HasDerivAt (fun r ↦ φ r 0 ^ 2 + φ r 1 ^ 2)
          (2 * φ s 0 * projVecField R (φ s) 0 + 2 * φ s 1 * projVecField R (φ s) 1) s := by
        simpa only [pow_two] using
          (((hcoord_deriv 0 hs.1).fun_mul (hcoord_deriv 0 hs.1)).fun_add
            ((hcoord_deriv 1 hs.1).fun_mul (hcoord_deriv 1 hs.1))).congr_deriv (by ring)
      refine ((hexp.fun_mul hq).congr_deriv ?_).hasDerivWithinAt
      rw [rXY3D_sq]; ring
    have hy_anti : AntitoneOn y (Icc 0 T) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
        (fun s hs ↦ (hy_deriv s hs).continuousWithinAt)
        (fun s hs ↦ (hy_deriv s (interior_subset hs)).mono interior_subset) fun s hs ↦ by
          have hb := (projVecField3D_closedBall2_bounds hμ0 hμ (hball s (interior_subset hs))).2.2.1
          exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith only [hb])
    have hr_bd : ∀ s ∈ Icc (0 : ℝ) T, rXY3D (φ s) ≤ (1 / 5) * Real.exp (-3 / 2 * s) := fun s hs ↦ by
      have hle := hy_anti ⟨le_rfl, hT⟩ hs hs.1
      have hy0 : y 0 ≤ (1 / 5) ^ 2 := by
        dsimp [y]; simp only [φ, projFlow_zero, mul_zero, Real.exp_zero, one_mul]
        have h1 := pow_le_pow_left₀ (rXY3D_bounds w).1 hw_r 2
        rwa [rXY3D_sq] at h1
      have hsq : rXY3D (φ s) ^ 2 ≤ ((1 / 5) * Real.exp (-3 / 2 * s)) ^ 2 := by
        have hm := mul_le_mul_of_nonneg_left (hle.trans hy0) (Real.exp_pos (-3 * s)).le
        have hexp_sq : Real.exp (-3 * s) * Real.exp (3 * s) = 1 := by
          rw [← Real.exp_add, show -3 * s + 3 * s = 0 by ring, Real.exp_zero]
        have hhalf : Real.exp (-3 / 2 * s) ^ 2 = Real.exp (-3 * s) := by
          rw [← Real.exp_nat_mul]; ring_nf
        rw [rXY3D_sq]
        dsimp [y] at hm; nlinarith only [hm, hexp_sq, hhalf]
      exact (sq_le_sq₀ (rXY3D_bounds _).1 (by positivity)).mp hsq
    have hz_bd : ∀ s ∈ Icc (0 : ℝ) T, |φ s 2 - w 2| ≤ μ := fun s hs ↦ by
      have h1 := abs_sub_zero_le_exp_integral (f := fun r ↦ φ r 2)
        (f' := fun r ↦ projVecField R (φ r) 2) (C := μ) (by norm_num : (-3 : ℝ) ≠ 0) hs.1
        (fun r hr ↦ (hcoord_deriv 2 hr.1).continuousAt.continuousWithinAt)
        (fun r hr ↦ (hcoord_deriv 2 hr.1).hasDerivWithinAt) fun r hr ↦ by
          have hrI : r ∈ Icc (0 : ℝ) T := ⟨hr.1, hr.2.le.trans hs.2⟩
          have hf2 := (projVecField3D_closedBall2_bounds hμ0 hμ (hball r hrI)).2.2.2
          have hr2 : rXY3D (φ r) ^ 2 ≤ (1 / 25) * Real.exp (-3 * r) := by
            have hsq := pow_le_pow_left₀ (rXY3D_bounds _).1 (hr_bd r hrI) 2
            rw [mul_pow, ← Real.exp_nat_mul, show (2 : ℕ) * (-3 / 2 * r) = -3 * r by ring] at hsq
            linarith only [hsq]
          refine hf2.trans ((mul_le_mul_of_nonneg_left hr2 (by positivity)).trans ?_)
          linarith only [mul_nonneg hμ0 (Real.exp_pos (-3 * r)).le]
      simp only [φ, projFlow_zero] at h1
      have hneg : (-1 / 3 : ℝ) * (Real.exp (-3 * s) - 1) ≤ 1 := by
        linarith only [Real.exp_pos (-3 * s)]
      have hmul := mul_le_mul_of_nonneg_left hneg hμ0
      linarith only [h1, hmul]
    intro s hs
    refine ⟨hr_bd s hs, hz_bd s hs, ?_⟩
    have hr1 : rXY3D (φ s) ≤ 1 / 5 :=
      (hr_bd s hs).trans ((mul_le_of_le_one_right (by norm_num)
        (Real.exp_le_one_iff.mpr (by linarith only [hs.1]))))
    have hz1 : |φ s 2| ≤ 1 / 2 + μ := by
      have htri := abs_sub_le (φ s 2) (w 2) 0
      simp only [sub_zero] at htri
      linarith only [htri, hz_bd s hs, hw_z]
    have hμ_le_quarter : μ ≤ 1 / 4 := (mu3D_small hμ).trans (by norm_num)
    have hsq : ‖φ s‖ ^ 2 ≤ 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      have h1 := pow_le_pow_left₀ (rXY3D_bounds _).1 hr1 2
      rw [rXY3D_sq] at h1
      have h2 := pow_le_pow_left₀ (abs_nonneg _) hz1 2; rw [sq_abs] at h2
      nlinarith only [h1, h2, hμ0, hμ_le_quarter]
    nlinarith [norm_nonneg (φ s)]
  have hstay : ∀ t ≥ 0, φ t ∈ Metric.closedBall (0 : Euc 3) 2 := by
    by_contra hnot; push Not at hnot
    let Bad : Set ℝ := {t : ℝ | 0 ≤ t ∧ 3 / 2 ≤ ‖φ t‖}
    have hBad_ne : Bad.Nonempty := by
      obtain ⟨t, ht0, htb⟩ := hnot; refine ⟨t, ht0, ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at htb; linarith
    have hBad_closed : IsClosed (Subtype.val ⁻¹' Bad : Set (Ici (0 : ℝ))) := by
      have hsub : (Subtype.val ⁻¹' Bad : Set (Ici (0 : ℝ))) =
          (fun t : Ici (0 : ℝ) ↦ ‖φ t.1‖) ⁻¹' Ici (3 / 2) := by
        ext ⟨t, ht⟩; simp [Bad, show 0 ≤ t from ht]
      rw [hsub]
      exact isClosed_Ici.preimage ((continuousOn_iff_continuous_domRestrict.mp hφ_cont).norm)
    have hBad_bdd : BddBelow Bad := ⟨0, fun _ h ↦ h.1⟩
    set tstar := sInf Bad
    have htstar_0 : 0 ≤ tstar := le_csInf hBad_ne fun _ h ↦ h.1
    have htstar_mem : tstar ∈ Bad := by
      have hcl : (⟨tstar, htstar_0⟩ : Ici (0 : ℝ)) ∈
          closure (Subtype.val ⁻¹' Bad : Set (Ici (0 : ℝ))) := by
        rw [Metric.mem_closure_iff]; intro ε hε
        obtain ⟨b, hbBad, hlt⟩ := Real.lt_sInf_add_pos hBad_ne hε
        refine ⟨⟨b, hbBad.1⟩, hbBad, ?_⟩
        have hle : tstar ≤ b := csInf_le hBad_bdd hbBad
        have hlt' : b < tstar + ε := hlt
        simp only [Subtype.dist_eq, Real.dist_eq, abs_sub_comm tstar b,
          abs_of_nonneg (sub_nonneg.mpr hle)]
        linarith only [hlt']
      rw [hBad_closed.closure_eq] at hcl; exact hcl
    have hlt_ball : ∀ s ∈ Ico (0 : ℝ) tstar, ‖φ s‖ < 3 / 2 := fun s hs ↦ by
      by_contra hge; exact absurd (csInf_le hBad_bdd ⟨hs.1, not_lt.mp hge⟩) hs.2.not_ge
    have h0_not : (0 : ℝ) ∉ Bad := fun h ↦ by
      have h0n : ‖φ 0‖ ≤ 1 := by simpa only [φ, projFlow_zero] using hw_n
      linarith [h.2]
    have htstar_pos : 0 < tstar := lt_of_le_of_ne htstar_0 fun h ↦ h0_not (h ▸ htstar_mem)
    have hball_star : ∀ s ∈ Icc (0 : ℝ) tstar, φ s ∈ Metric.closedBall (0 : Euc 3) 2 :=
        fun s hs ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      rcases eq_or_lt_of_le hs.2 with rfl | hslt
      · have htend : Tendsto (fun r ↦ ‖φ r‖) (𝓝[<] tstar) (𝓝 ‖φ tstar‖) :=
          ((hφ_cont tstar htstar_0).continuousAt
            (Ici_mem_nhds htstar_pos)).norm.mono_left nhdsWithin_le_nhds
        have hle32 : ‖φ tstar‖ ≤ 3 / 2 := le_of_tendsto htend <|
          mem_of_superset (Ioo_mem_nhdsLT htstar_pos) fun r hr ↦ (hlt_ball r ⟨hr.1.le, hr.2⟩).le
        linarith
      · exact (hlt_ball s ⟨hs.1, hslt⟩).le.trans (by norm_num)
    have h1 := (hbound_on tstar htstar_0 hball_star tstar ⟨htstar_0, le_rfl⟩).2.2
    linarith [htstar_mem.2]
  intro t ht
  exact ⟨hstay t ht, (hbound_on t ht (fun s hs ↦ hstay s hs.1) t ⟨ht, le_rfl⟩).1,
    (hbound_on t ht (fun s hs ↦ hstay s hs.1) t ⟨ht, le_rfl⟩).2.1⟩

end Papers.arxiv_2609_30957
