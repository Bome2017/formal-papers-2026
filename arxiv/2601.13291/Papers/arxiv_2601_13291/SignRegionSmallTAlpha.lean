/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Cabada, Paula Cambeses-Franco,
   "Second order periodic boundary value problems with reflection and piecewise constant
   arguments", arXiv:2601.13291 (v1), https://arxiv.org/abs/2601.13291. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_13291.SignRegionSmallTTaylor
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Critical Negative-Sign Boundary Curve `negRegionF` and Root `negAlpha3`

Defines the lower boundary expression `negRegionF` (`L864–865`) and proves existence,
decimal bounds `-2.70 < negAlpha3 < -2.69`, transcendental root equation, and scale invariance
of the critical transition parameter `α₃` (`L878–893`) for Cabada–Cambeses-Franco
(`arXiv:2601.13291v1`, Section 5).
-/

public section

noncomputable section

open Set Filter Topology

namespace Papers.arxiv_2601_13291

/-- Lower boundary expression for the negative-sign region at `m < 0` (`L864–865`), obtained by
evaluating `H_{m, M}(T / 2, -T / 2) = 0`. -/
def negRegionF (m T : ℝ) : ℝ :=
  let v := Real.sqrt (-m) * T / 2
  m * (1 / Real.tanh v - Real.tan v) /
    (-(1 / Real.tanh v) + 1 / Real.sinh v + Real.tan v)

/-- Definitional unfolding of `negRegionF`. -/
lemma negRegionF_def (m T : ℝ) : negRegionF m T =
    m * (1 / Real.tanh (Real.sqrt (-m) * T / 2) - Real.tan (Real.sqrt (-m) * T / 2)) /
      (-(1 / Real.tanh (Real.sqrt (-m) * T / 2)) + 1 / Real.sinh (Real.sqrt (-m) * T / 2) +
        Real.tan (Real.sqrt (-m) * T / 2)) := by rw [negRegionF]

private lemma tanh_lt_self_of_pos {y : ℝ} (hy : 0 < y) : Real.tanh y < y := by
  let g : ℝ → ℝ := fun t ↦ t - Real.tanh t
  have hfun : Real.tanh = fun u ↦ Real.sinh u / Real.cosh u := funext Real.tanh_eq_sinh_div_cosh
  have hg_d : ∀ t, HasDerivAt g (1 - (Real.cosh t ^ 2)⁻¹) t := fun t ↦ by
    have h1 : HasDerivAt Real.tanh (1 / Real.cosh t ^ 2) t := by
      rw [hfun]
      exact ((Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t)
        (Real.cosh_pos t).ne').congr_deriv (by
          have hch := Real.cosh_sq_sub_sinh_sq t; field_simp [(Real.cosh_pos t).ne']; linarith)
    exact (hasDerivAt_id t).sub (by simpa [one_div] using h1)
  have hlt := (strictMonoOn_of_deriv_pos (convex_Ici 0)
    (fun x _ ↦ (hg_d x).continuousAt.continuousWithinAt) fun x hx ↦ by
    rw [interior_Ici] at hx; rw [(hg_d x).deriv]
    have hsh := Real.sinh_pos_iff.mpr hx
    linarith [inv_lt_one_of_one_lt₀
      (by nlinarith [Real.cosh_sq_sub_sinh_sq x] : 1 < Real.cosh x ^ 2)])
    (le_rfl : (0 : ℝ) ∈ Ici 0) hy.le hy
  dsimp only [g] at hlt; simp only [Real.tanh_zero, sub_zero] at hlt; linarith

private lemma self_lt_tan_of_mem_Ioo {v : ℝ} (hv0 : 0 < v) (hv : v < Real.pi / 2) :
    v < Real.tan v := by
  let g : ℝ → ℝ := fun t ↦ Real.tan t - t
  have hg_d : ∀ t ∈ Ico 0 (Real.pi / 2), HasDerivAt g (1 / Real.cos t ^ 2 - 1) t := fun t ht ↦
    (Real.hasDerivAt_tan (Real.cos_pos_of_mem_Ioo
      ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩).ne').sub (hasDerivAt_id t)
  have hlt := (strictMonoOn_of_deriv_pos (convex_Icc 0 v)
    (fun x hx ↦ (hg_d x ⟨hx.1, hx.2.trans_lt hv⟩).continuousAt.continuousWithinAt) fun x hx ↦ by
    rw [interior_Icc] at hx; rw [(hg_d x ⟨hx.1.le, hx.2.trans hv⟩).deriv]
    have hcos := Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], hx.2.trans hv⟩
    have hsin := Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, hv, Real.pi_pos])
    linarith [(one_lt_div (sq_pos_of_pos hcos)).mpr
      (by nlinarith [Real.cos_sq_add_sin_sq x] : Real.cos x ^ 2 < 1)])
    ⟨le_rfl, hv0.le⟩ ⟨hv0.le, le_rfl⟩ hv0
  dsimp only [g] at hlt; simp only [Real.tan_zero, sub_zero] at hlt; linarith

/-- Positivity of the denominator of `negRegionF` on `(0, π / 2)`. -/
lemma negRegionF_den_pos {v : ℝ} (hv0 : 0 < v) (hv : v < Real.pi / 2) :
    0 < -(1 / Real.tanh v) + 1 / Real.sinh v + Real.tan v := by
  have hsh2 := Real.sinh_pos_iff.mpr (half_pos hv0); have hch2 := Real.cosh_pos (v / 2)
  have hid : -(1 / Real.tanh v) + 1 / Real.sinh v = -Real.tanh (v / 2) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, one_div_div]
    conv_lhs => rw [show v = 2 * (v / 2) by ring, Real.cosh_two_mul, Real.sinh_two_mul]
    have hch_sq := Real.cosh_sq_sub_sinh_sq (v / 2); field_simp [hsh2.ne', hch2.ne']; nlinarith
  rw [hid]; linarith [tanh_lt_self_of_pos (half_pos hv0), self_lt_tan_of_mem_Ioo hv0 hv]

private def negAlpha3Fun (a : ℝ) : ℝ :=
  let v := Real.sqrt (-a) / 2
  1 / (Real.cosh (Real.sqrt (-a)) - 1) -
    (1 / Real.tanh v - Real.tan v) / (-(1 / Real.tanh v) + 1 / Real.sinh v + Real.tan v)

private lemma negAlpha3Fun_continuousOn :
    ContinuousOn negAlpha3Fun (Icc (-27 / 10 : ℝ) (-269 / 100)) := by
  intro a ha
  have hsq : 0 < Real.sqrt (-a) := Real.sqrt_pos.mpr (by linarith [ha.2])
  have hv0 : 0 < Real.sqrt (-a) / 2 := half_pos hsq
  have hv1 : Real.sqrt (-a) / 2 < Real.pi / 2 := by
    have : Real.sqrt (-a) < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by linarith [ha.1])
    linarith [Real.pi_gt_d2]
  have hch_ne : Real.cosh (Real.sqrt (-a)) - 1 ≠ 0 := by
    have hsh := Real.sinh_pos_iff.mpr hsq
    nlinarith [Real.cosh_sq_sub_sinh_sq (Real.sqrt (-a)), Real.cosh_pos (Real.sqrt (-a))]
  have hsh_ne := (Real.sinh_pos_iff.mpr hv0).ne'
  have hth_ne : Real.tanh (Real.sqrt (-a) / 2) ≠ 0 := by
    rw [Real.tanh_eq_sinh_div_cosh]; exact div_ne_zero hsh_ne (Real.cosh_pos _).ne'
  have hcos_ne := (Real.cos_pos_of_mem_Ioo ⟨by linarith [hv0, Real.pi_pos], hv1⟩).ne'
  have hchc : ContinuousAt (fun x : ℝ ↦ Real.cosh (Real.sqrt (-x)) - 1) a := by fun_prop
  have hvc : ContinuousAt (fun x : ℝ ↦ Real.sqrt (-x) / 2) a := by fun_prop
  have hth_cont : Continuous Real.tanh := by
    rw [show Real.tanh = fun x ↦ Real.sinh x / Real.cosh x from
      funext Real.tanh_eq_sinh_div_cosh]
    exact Real.continuous_sinh.div Real.continuous_cosh fun x ↦ (Real.cosh_pos x).ne'
  have htc := hth_cont.continuousAt.comp hvc
  have htnc : ContinuousAt (fun x : ℝ ↦ Real.tan (Real.sqrt (-x) / 2)) a :=
    ContinuousAt.comp (g := Real.tan) (Real.continuousAt_tan.mpr hcos_ne) hvc
  have hsc := Real.continuous_sinh.continuousAt.comp hvc
  exact ((continuousAt_const.div hchc hch_ne).sub
    (((continuousAt_const.div htc hth_ne).sub htnc).div
      (((continuousAt_const.div htc hth_ne).neg.add (continuousAt_const.div hsc hsh_ne)).add htnc)
      (negRegionF_den_pos hv0 hv1).ne')).continuousWithinAt

private lemma negAlpha3Fun_pos_at_left : 0 < negAlpha3Fun (-27 / 10) := by
  set v := Real.sqrt (-(-27 / 10 : ℝ)) / 2
  have ⟨hv_lo, hv_hi⟩ :=
    sqrt_div_bounds (q := -(-27 / 10 : ℝ)) (k := 2) (a := 41079 / 50000) (b := 82159 / 100000)
  change (41079 / 50000 : ℝ) ≤ v at hv_lo; change v ≤ 82159 / 100000 at hv_hi
  have htan_lo : 10751 / 10000 ≤ Real.tan v := tan_ge (41079 / 50000) hv_lo
  have hcoth_hi : 1 / Real.tanh v ≤ 2959 / 2000 := coth_le (41079 / 50000) hv_lo
  have hsh_hi : Real.sinh v ≤ 2293 / 2500 := sinh_le (82159 / 100000) hv_hi
  have hcsch_lo := one_div_le_one_div_of_le (Real.sinh_pos_iff.mpr (by linarith)) hsh_hi
  dsimp only [negAlpha3Fun]
  change 0 < 1 / (Real.cosh (Real.sqrt (-(-27 / 10 : ℝ))) - 1) -
      (1 / Real.tanh v - Real.tan v) / (-(1 / Real.tanh v) + 1 / Real.sinh v + Real.tan v)
  rw [show Real.sqrt (-(-27 / 10 : ℝ)) = 2 * v by dsimp only [v]; ring, Real.cosh_two_mul,
    show Real.cosh v ^ 2 + Real.sinh v ^ 2 - 1 = 2 * Real.sinh v ^ 2 by
      linarith [Real.cosh_sq_sub_sinh_sq v]]
  have hlhs : 1 / (2 * (2293 / 2500 : ℝ) ^ 2) ≤ 1 / (2 * Real.sinh v ^ 2) :=
    one_div_le_one_div_of_le (by positivity)
      (by nlinarith [Real.sinh_pos_iff.mpr (show 0 < v by linarith)])
  have hrhs : (1 / Real.tanh v - Real.tan v) / (-(1 / Real.tanh v) + 1 / Real.sinh v + Real.tan v) ≤
      (2959 / 2000 - 10751 / 10000) / (-(2959 / 2000) + 1 / (2293 / 2500) + 10751 / 10000) :=
    div_le_div₀ (by norm_num) (by linarith) (by norm_num) (by linarith)
  have hc : (2959 / 2000 - 10751 / 10000 : ℝ) /
      (-(2959 / 2000) + 1 / (2293 / 2500) + 10751 / 10000) <
      1 / (2 * (2293 / 2500) ^ 2) := by norm_num
  linarith

private lemma negAlpha3Fun_neg_at_right : negAlpha3Fun (-269 / 100) < 0 := by
  set v := Real.sqrt (-(-269 / 100 : ℝ)) / 2
  have ⟨hv_lo, hv_hi⟩ :=
    sqrt_div_bounds (q := -(-269 / 100 : ℝ)) (k := 2) (a := 41003 / 50000) (b := 82007 / 100000)
  change (41003 / 50000 : ℝ) ≤ v at hv_lo; change v ≤ 82007 / 100000 at hv_hi
  have htan_hi : Real.tan v ≤ 10719 / 10000 := tan_le (82007 / 100000) hv_hi
  have hcoth_lo : 3703 / 2500 ≤ 1 / Real.tanh v := coth_ge (82007 / 100000) hv_hi
  have hsh_lo : 9151 / 10000 ≤ Real.sinh v := sinh_ge (41003 / 50000) hv_lo
  have hcsch_hi := one_div_le_one_div_of_le (by norm_num) hsh_lo
  dsimp only [negAlpha3Fun]
  change 1 / (Real.cosh (Real.sqrt (-(-269 / 100 : ℝ))) - 1) -
      (1 / Real.tanh v - Real.tan v) / (-(1 / Real.tanh v) + 1 / Real.sinh v + Real.tan v) < 0
  rw [show Real.sqrt (-(-269 / 100 : ℝ)) = 2 * v by dsimp only [v]; ring, Real.cosh_two_mul,
    show Real.cosh v ^ 2 + Real.sinh v ^ 2 - 1 = 2 * Real.sinh v ^ 2 by
      linarith [Real.cosh_sq_sub_sinh_sq v]]
  have hlhs : 1 / (2 * Real.sinh v ^ 2) ≤ 1 / (2 * (9151 / 10000 : ℝ) ^ 2) :=
    one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have hden_pos := negRegionF_den_pos (v := v) (by linarith) (by linarith [Real.pi_gt_d2])
  have hrhs : (3703 / 2500 - 10719 / 10000) /
      (-(3703 / 2500) + 1 / (9151 / 10000) + 10719 / 10000) ≤
      (1 / Real.tanh v - Real.tan v) / (-(1 / Real.tanh v) + 1 / Real.sinh v + Real.tan v) :=
    div_le_div₀ (by linarith) (by linarith) hden_pos (by linarith)
  have hc : (1 : ℝ) / (2 * (9151 / 10000) ^ 2) <
      (3703 / 2500 - 10719 / 10000) /
        (-(3703 / 2500) + 1 / (9151 / 10000) + 10719 / 10000) := by norm_num
  linarith

private lemma exists_negAlpha3 :
    ∃ a ∈ Ioo (-27 / 10 : ℝ) (-269 / 100), negAlpha3Fun a = 0 := by
  obtain ⟨a, ha, heq⟩ := intermediate_value_Icc' (by norm_num : (-27 / 10 : ℝ) ≤ -269 / 100)
    negAlpha3Fun_continuousOn ⟨negAlpha3Fun_neg_at_right.le, negAlpha3Fun_pos_at_left.le⟩
  exact ⟨a, ⟨lt_of_le_of_ne ha.1 fun h ↦ negAlpha3Fun_pos_at_left.ne' (h ▸ heq),
    lt_of_le_of_ne ha.2 fun h ↦ negAlpha3Fun_neg_at_right.ne (h ▸ heq)⟩, heq⟩

/-- Critical transition parameter `α₃ ∈ (-2.70, -2.69)` (`α₃ ≈ -2.693`) for the negative-sign
region boundary (`L878–893`). -/
def negAlpha3 : ℝ := Classical.choose exists_negAlpha3

/-- Rigorous decimal bounds `-2.70 < negAlpha3 < -2.69` (`L893`). -/
theorem negAlpha3_bounds : (-2.70 : ℝ) < negAlpha3 ∧ negAlpha3 < -2.69 := by
  have h := (Classical.choose_spec exists_negAlpha3).1
  change (-27 / 10 : ℝ) < negAlpha3 ∧ negAlpha3 < -269 / 100 at h; norm_num at h ⊢; exact h

/-- Transcendental root equation satisfied by `negAlpha3` (`L878–891`). -/
theorem negAlpha3_eq :
    1 / (Real.cosh (Real.sqrt (-negAlpha3)) - 1) =
      (1 / Real.tanh (Real.sqrt (-negAlpha3) / 2) - Real.tan (Real.sqrt (-negAlpha3) / 2)) /
        (-(1 / Real.tanh (Real.sqrt (-negAlpha3) / 2)) +
          1 / Real.sinh (Real.sqrt (-negAlpha3) / 2) +
          Real.tan (Real.sqrt (-negAlpha3) / 2)) :=
  sub_eq_zero.mp (Classical.choose_spec exists_negAlpha3).2

/-- Scale-invariance of the `negAlpha3` intersection equation for every `T > 0`. -/
theorem negAlpha3_scaled_eq {T : ℝ} (hT : 0 < T) :
    negRegionF (negAlpha3 / T ^ 2) T =
      (negAlpha3 / T ^ 2) / (Real.cosh (Real.sqrt (-negAlpha3)) - 1) := by
  have hsq : Real.sqrt (-(negAlpha3 / T ^ 2)) * T = Real.sqrt (-negAlpha3) := by
    rw [show -(negAlpha3 / T ^ 2) = (-negAlpha3) / T ^ 2 by ring,
      Real.sqrt_div (by linarith [negAlpha3_bounds.2]), Real.sqrt_sq hT.le,
      div_mul_cancel₀ _ hT.ne']
  rw [negRegionF_def, hsq, mul_div_assoc, ← negAlpha3_eq, mul_one_div]

end Papers.arxiv_2601_13291
