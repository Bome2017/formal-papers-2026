module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Borichev, Gérard Fantolini,
   El-Hassan Youssfi, "Berezin Transform Commutators", arXiv:2610.33937,
   https://arxiv.org/abs/2610.33937. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_33937.KernelEstimates

/-!
# Intrinsic Metric Reproducing Kernel Decay Estimates (Lemma 3.1)

This module formalizes Lemma 3.1 (`\label{kerlem}`, lines 429–500) of Alexander Borichev, Gérard
Fantolini, and El-Hassan Youssfi, *Berezin Transform Commutators* (`arXiv:2610.33937`), expressing
the generalized Fock reproducing kernel `genFockKernel` in terms of the intrinsic scale
`intrinsicScale` (`\tau_\alpha`) and intrinsic distance `bergmanDist` (`d_\alpha`):

1. **Metric-to-Euclidean ball comparisons**:
   - `norm_sub_le_of_bergmanDist_lt`: Euclidean near-diagonal bound `‖z - w‖ ≤ R' (1 + ‖z‖)^{1-m/2}`
     on intrinsic Bergman balls `d_\alpha(z, w) < R` for `‖z‖ ≥ R₀`.
   - `norm_bergmanBall_bounded`: Euclidean boundedness of intrinsic Bergman balls centered on a
     compact disk.
2. **Lemma 3.1 (`\label{kerlem}`)**:
   - `norm_genFockKernel_le_bergman` (`\eqref{ineq:ker-est}`): global Gaussian off-diagonal decay
     with respect to `d_\alpha(z, w)`.
   (Local and diagonal estimates `\eqref{tfloc}` and `\eqref{inequ:diag-Ker-est}` are proved in
   `BergmanKernelLocal.lean`.)

## Main declarations

- `Papers.arxiv_2610_33937.norm_sub_le_of_bergmanDist_lt`
- `Papers.arxiv_2610_33937.norm_bergmanBall_bounded`
- `Papers.arxiv_2610_33937.norm_genFockKernel_le_bergman`

## Source correspondence

From `BFY2-l.tex` (`arXiv:2610.33937`):

- Lemma 3.1 (`\label{kerlem}`, lines 429–500): `\eqref{ineq:ker-est}`.
-/

namespace Papers.arxiv_2610_33937

noncomputable section

open scoped Topology
open Filter MeasureTheory Set

/-! ### 1. Intrinsic Scale and Distance Comparison Helpers -/

private lemma inv_intrinsicScale_eq {m α : ℝ} (z : ℂ) :
    (intrinsicScale m α z)⁻¹ = ((m * Real.sqrt α) / 2) * (max 1 ‖z‖) ^ (m / 2 - 1) := by
  rw [intrinsicScale_def]
  have hmax : 0 < max 1 ‖z‖ := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  rw [mul_inv, inv_div, ← Real.rpow_neg hmax.le]
  congr 2
  ring

private lemma inv_intrinsicScale_ge_const {m α : ℝ} (hm : 2 < m) (hα : 0 < α) (z : ℂ) :
    (m * Real.sqrt α) / 2 ≤ (intrinsicScale m α z)⁻¹ := by
  rw [inv_intrinsicScale_eq]
  have h1 : (1 : ℝ) ≤ (max 1 ‖z‖) ^ (m / 2 - 1) :=
    Real.one_le_rpow (le_max_left 1 _) (by linarith)
  nlinarith [show 0 < (m * Real.sqrt α) / 2 by positivity]

private lemma inv_intrinsicScale_mul_ge_sq {m α : ℝ} (hm : 2 < m) (hα : 0 < α) (z w : ℂ) :
    ((m * Real.sqrt α) / 2) ^ 2 ≤ (intrinsicScale m α z * intrinsicScale m α w)⁻¹ := by
  have hm0 : 0 < m := by linarith
  have hA : 0 < (m * Real.sqrt α) / 2 := by positivity
  rw [mul_inv, sq]
  exact mul_le_mul (inv_intrinsicScale_ge_const hm hα z) (inv_intrinsicScale_ge_const hm hα w)
    hA.le (inv_nonneg.mpr (intrinsicScale_pos hm0 hα z).le)

private lemma inv_intrinsicScale_ge_norm_rpow {m α : ℝ} (hm : 2 < m) (hα : 0 < α) (z : ℂ) :
    ((m * Real.sqrt α) / 2) * ‖z‖ ^ (m / 2 - 1) ≤ (intrinsicScale m α z)⁻¹ := by
  rw [inv_intrinsicScale_eq]
  have hrp : ‖z‖ ^ (m / 2 - 1) ≤ (max 1 ‖z‖) ^ (m / 2 - 1) :=
    Real.rpow_le_rpow (norm_nonneg z) (le_max_right 1 _) (by linarith)
  exact mul_le_mul_of_nonneg_left hrp (by positivity)

private lemma inv_intrinsicScale_le_one_add {m α : ℝ} (hm : 2 < m) (hα : 0 < α) (z : ℂ) :
    (intrinsicScale m α z)⁻¹ ≤ ((m * Real.sqrt α) / 2) * (1 + ‖z‖) ^ (m / 2 - 1) := by
  rw [inv_intrinsicScale_eq]
  have hmax : max 1 ‖z‖ ≤ 1 + ‖z‖ := max_le (by linarith [norm_nonneg z]) (by linarith)
  have hrp : (max 1 ‖z‖) ^ (m / 2 - 1) ≤ (1 + ‖z‖) ^ (m / 2 - 1) :=
    Real.rpow_le_rpow (by positivity) hmax (by linarith)
  exact mul_le_mul_of_nonneg_left hrp (by positivity)

private lemma bergmanDist_le_global_rpow {m α : ℝ} (hm : 2 < m) (hα : 0 < α) (z w : ℂ) :
    bergmanDist m α z w ≤
      ((m * Real.sqrt α) / 2) * ((max 1 ‖z‖) ^ (m / 2) + (max 1 ‖w‖) ^ (m / 2)) := by
  have hm0 : 0 < m := by linarith
  have h1 : bergmanDist m α z 0 ≤ ((m * Real.sqrt α) / 2) * (max 1 ‖z‖) ^ (m / 2) := by
    have hline := bergmanDist_line_le hm hα (z := z) (w := 0) (R := max 1 ‖z‖) (le_max_left 1 _)
      (le_max_right 1 _) (le_max_of_le_left (by simp : ‖(0 : ℂ)‖ ≤ 1))
    have hmax_pos : 0 < max 1 ‖z‖ := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
    have hsplit : (max 1 ‖z‖) ^ (m / 2 - 1) * (max 1 ‖z‖) = (max 1 ‖z‖) ^ (m / 2) := by
      conv_rhs => rw [show m / 2 = (m / 2 - 1) + 1 by ring]
      rw [Real.rpow_add hmax_pos, Real.rpow_one]
    simp only [zero_sub, norm_neg] at hline
    calc bergmanDist m α z 0
        ≤ ((m * Real.sqrt α) / 2) * (max 1 ‖z‖) ^ (m / 2 - 1) * ‖z‖ := hline
      _ ≤ ((m * Real.sqrt α) / 2) * (max 1 ‖z‖) ^ (m / 2 - 1) * max 1 ‖z‖ :=
          mul_le_mul_of_nonneg_left (le_max_right 1 _) (by positivity)
      _ = ((m * Real.sqrt α) / 2) * (max 1 ‖z‖) ^ (m / 2) := by rw [mul_assoc, hsplit]
  have h2 : bergmanDist m α 0 w ≤ ((m * Real.sqrt α) / 2) * (max 1 ‖w‖) ^ (m / 2) := by
    have hline := bergmanDist_line_le hm hα (z := 0) (w := w) (R := max 1 ‖w‖) (le_max_left 1 _)
      (le_max_of_le_left (by simp : ‖(0 : ℂ)‖ ≤ 1)) (le_max_right 1 _)
    have hmax_pos : 0 < max 1 ‖w‖ := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
    have hsplit : (max 1 ‖w‖) ^ (m / 2 - 1) * (max 1 ‖w‖) = (max 1 ‖w‖) ^ (m / 2) := by
      conv_rhs => rw [show m / 2 = (m / 2 - 1) + 1 by ring]
      rw [Real.rpow_add hmax_pos, Real.rpow_one]
    simp only [sub_zero] at hline
    calc bergmanDist m α 0 w
        ≤ ((m * Real.sqrt α) / 2) * (max 1 ‖w‖) ^ (m / 2 - 1) * ‖w‖ := hline
      _ ≤ ((m * Real.sqrt α) / 2) * (max 1 ‖w‖) ^ (m / 2 - 1) * max 1 ‖w‖ :=
          mul_le_mul_of_nonneg_left (le_max_right 1 _) (by positivity)
      _ = ((m * Real.sqrt α) / 2) * (max 1 ‖w‖) ^ (m / 2) := by rw [mul_assoc, hsplit]
  have htri := bergmanDist_triangle hm0 hα z 0 w
  linarith

private lemma bergmanDist_sq_le_of_two_lt_norm {m α : ℝ} (hm : 2 < m) (hα : 0 < α)
    {z w : ℂ} (hz : 2 < ‖z‖) (hw : 2 < ‖w‖) :
    bergmanDist m α z w ^ 2 ≤ ((m ^ 2 * α) / 2) * (‖z‖ ^ m + ‖w‖ ^ m) := by
  have hm0 : 0 < m := by linarith
  have hmax_z : max 1 ‖z‖ = ‖z‖ := max_eq_right (by linarith)
  have hmax_w : max 1 ‖w‖ = ‖w‖ := max_eq_right (by linarith)
  have hd := bergmanDist_le_global_rpow hm hα z w
  rw [hmax_z, hmax_w] at hd
  have hd_nn : 0 ≤ bergmanDist m α z w := bergmanDist_nonneg hm0 hα z w
  have hsq : bergmanDist m α z w ^ 2 ≤
      (((m * Real.sqrt α) / 2) * (‖z‖ ^ (m / 2) + ‖w‖ ^ (m / 2))) ^ 2 :=
    sq_le_sq.mpr (by rw [abs_of_nonneg hd_nn, abs_of_nonneg (by positivity)]; exact hd)
  have h2ab : (‖z‖ ^ (m / 2) + ‖w‖ ^ (m / 2)) ^ 2 ≤ 2 * (‖z‖ ^ m + ‖w‖ ^ m) := by
    have hz_sq : (‖z‖ ^ (m / 2)) ^ 2 = ‖z‖ ^ m := by
      rw [← Real.rpow_natCast (‖z‖ ^ (m / 2)) 2, ← Real.rpow_mul (norm_nonneg z), Nat.cast_ofNat]
      congr 1; ring
    have hw_sq : (‖w‖ ^ (m / 2)) ^ 2 = ‖w‖ ^ m := by
      rw [← Real.rpow_natCast (‖w‖ ^ (m / 2)) 2, ← Real.rpow_mul (norm_nonneg w), Nat.cast_ofNat]
      congr 1; ring
    nlinarith [sq_nonneg (‖z‖ ^ (m / 2) - ‖w‖ ^ (m / 2))]
  calc bergmanDist m α z w ^ 2
      ≤ (((m * Real.sqrt α) / 2) * (‖z‖ ^ (m / 2) + ‖w‖ ^ (m / 2))) ^ 2 := hsq
    _ = ((m ^ 2 * α) / 4) * (‖z‖ ^ (m / 2) + ‖w‖ ^ (m / 2)) ^ 2 := by
          rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt hα.le]; ring
    _ ≤ ((m ^ 2 * α) / 4) * (2 * (‖z‖ ^ m + ‖w‖ ^ m)) :=
          mul_le_mul_of_nonneg_left h2ab (by positivity)
    _ = ((m ^ 2 * α) / 2) * (‖z‖ ^ m + ‖w‖ ^ m) := by ring

public theorem norm_sub_le_of_bergmanDist_lt {m α R : ℝ} (hm : 2 < m) (hα : 0 < α) (hR : 0 < R) :
    ∃ R₀ ≥ (1 : ℝ), ∃ R' > 0, ∀ z w : ℂ,
      R₀ ≤ ‖z‖ → bergmanDist m α z w < R → ‖z - w‖ ≤ R' * (1 + ‖z‖) ^ (1 - m / 2) := by
  have hm0 : 0 < m := by linarith
  obtain ⟨c₁_far, _, hc₁_far, _, hfar⟩ := bergmanDist_asymp_far_shell hm hα
  obtain ⟨c₁_near, _, hc₁_near, _, hnear⟩ := bergmanDist_asymp_near_shell hm hα
  let R₀ : ℝ := max 2 (((R + m * Real.sqrt α) / c₁_far) ^ (2 / m) + 1)
  let R' : ℝ := R / c₁_near
  refine ⟨R₀, by linarith [le_max_left (2 : ℝ) (((R + m * Real.sqrt α) / c₁_far) ^ (2 / m) + 1)],
    R', div_pos hR hc₁_near, fun z w hz hd ↦ ?_⟩
  have hz2 : 2 ≤ ‖z‖ := (le_max_left 2 _).trans hz
  have hz1 : 1 ≤ ‖z‖ := by linarith
  have h1z_pos : 0 < 1 + ‖z‖ := by linarith
  have hz_rpow_gt : (R + m * Real.sqrt α) / c₁_far < ‖z‖ ^ (m / 2) := by
    have h1 : ((R + m * Real.sqrt α) / c₁_far) ^ (2 / m) < ‖z‖ := by
      have := (le_max_right (2 : ℝ) _).trans hz
      linarith
    have h2 := Real.rpow_lt_rpow (by positivity) h1 (by positivity : 0 < m / 2)
    rw [← Real.rpow_mul (by positivity),
      show (2 / m) * (m / 2) = 1 by field_simp [hm0.ne'], Real.rpow_one] at h2
    exact h2
  have hw1 : 1 ≤ ‖w‖ := by
    by_contra! hw_lt
    have hw_dist : bergmanDist m α w 1 ≤ m * Real.sqrt α := by
      have hl := bergmanDist_line_le hm hα le_rfl hw_lt.le (by norm_num : ‖(1 : ℂ)‖ ≤ 1)
      have hnorm_w1 : ‖(1 : ℂ) - w‖ ≤ 2 := by
        calc ‖(1 : ℂ) - w‖ ≤ ‖(1 : ℂ)‖ + ‖w‖ := norm_sub_le _ _
          _ ≤ 1 + 1 := by simp [hw_lt.le]
          _ = 2 := by norm_num
      have hmul : ((m * Real.sqrt α) / 2) * (1 : ℝ) ^ (m / 2 - 1) * ‖(1 : ℂ) - w‖ ≤
          ((m * Real.sqrt α) / 2) * 1 * 2 :=
        mul_le_mul (by simp) hnorm_w1 (norm_nonneg _) (by positivity)
      linarith
    have hfar1 := (hfar z 1 hz1 (by simp) (by
      simp only [norm_one]
      rw [abs_of_pos (by linarith)]
      linarith)).1
    have htri := bergmanDist_triangle hm0 hα z w 1
    have h1 : R + m * Real.sqrt α < c₁_far * (‖z‖ ^ (m / 2) + ‖(1 : ℂ)‖ ^ (m / 2)) := by
      have hgt : R + m * Real.sqrt α < c₁_far * ‖z‖ ^ (m / 2) := by
        linarith [(div_lt_iff₀ hc₁_far).mp hz_rpow_gt]
      simp only [norm_one, Real.one_rpow]
      nlinarith
    linarith
  have hshell : |‖z‖ - ‖w‖| < ‖z‖ / 2 := by
    by_contra! hfar_cond
    have hfar_w := (hfar z w hz1 hw1 hfar_cond).1
    have h1 : R < c₁_far * (‖z‖ ^ (m / 2) + ‖w‖ ^ (m / 2)) := by
      have hgt : R + m * Real.sqrt α < c₁_far * ‖z‖ ^ (m / 2) := by
        linarith [(div_lt_iff₀ hc₁_far).mp hz_rpow_gt]
      have : 0 ≤ ‖w‖ ^ (m / 2) := Real.rpow_nonneg (norm_nonneg w) _
      nlinarith [show 0 < m * Real.sqrt α by positivity]
    linarith
  have hnear_w := (hnear z w hz1 hw1 hshell).1
  have hmul : c₁_near * (‖z - w‖ * (1 + ‖z‖) ^ (m / 2 - 1)) ≤ R := by linarith
  have hdiv : ‖z - w‖ * (1 + ‖z‖) ^ (m / 2 - 1) ≤ R' := (le_div_iff₀' hc₁_near).mpr hmul
  have hsplit : (1 + ‖z‖) ^ (m / 2 - 1) * (1 + ‖z‖) ^ (1 - m / 2) = 1 := by
    rw [← Real.rpow_add h1z_pos]; ring_nf; exact Real.rpow_zero _
  calc ‖z - w‖
      = (‖z - w‖ * (1 + ‖z‖) ^ (m / 2 - 1)) * (1 + ‖z‖) ^ (1 - m / 2) := by
          rw [mul_assoc, hsplit, mul_one]
    _ ≤ R' * (1 + ‖z‖) ^ (1 - m / 2) :=
          mul_le_mul_of_nonneg_right hdiv (by positivity)

public theorem norm_bergmanBall_bounded {m α R : ℝ} (hm : 2 < m) (hα : 0 < α)
    (R₀ : ℝ) :
    ∃ Rw > 0, ∀ z w : ℂ, ‖z‖ ≤ R₀ → bergmanDist m α z w < R → ‖w‖ ≤ Rw := by
  have hm0 : 0 < m := by linarith
  obtain ⟨c₁_far, _, hc₁_far, _, hfar⟩ := bergmanDist_asymp_far_shell hm hα
  let B : ℝ := max 2 R₀
  let D_B : ℝ := ((m * Real.sqrt α) / 2) * B ^ (m / 2 - 1) * (B + 1)
  let Rw : ℝ := max (2 * B) (((R + D_B) / c₁_far) ^ (2 / m) + 1)
  refine ⟨Rw, by positivity [show 0 < B by positivity], fun z w hz hd ↦ ?_⟩
  by_cases hw2 : ‖w‖ ≤ 2 * B
  · exact hw2.trans (le_max_left _ _)
  · push Not at hw2
    have hw1 : 1 ≤ ‖w‖ := by linarith [show 2 ≤ B from le_max_left 2 R₀]
    have hline_z1 : bergmanDist m α 1 z ≤ D_B := by
      have h1B : 1 ≤ B := by linarith [show 2 ≤ B from le_max_left 2 R₀]
      have hn1B : ‖(1 : ℂ)‖ ≤ B := by simpa using h1B
      have hl := bergmanDist_line_le hm hα h1B hn1B (hz.trans (le_max_right 2 R₀))
      have hnorm : ‖z - 1‖ ≤ B + 1 := by
        calc ‖z - 1‖ ≤ ‖z‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ ≤ B + 1 := by rw [norm_one]; linarith [hz.trans (le_max_right 2 R₀)]
      dsimp only [D_B] at hl ⊢
      nlinarith [show 0 < ((m * Real.sqrt α) / 2) * B ^ (m / 2 - 1) by positivity]
    have htri : bergmanDist m α 1 w ≤ R + D_B := by
      have := bergmanDist_triangle hm0 hα 1 z w
      linarith
    have hfar1 := (hfar 1 w (by simp) hw1 (by
      simp only [norm_one]
      rw [abs_of_neg (by linarith [show 2 ≤ B from le_max_left 2 R₀]), neg_sub]
      linarith [show 2 ≤ B from le_max_left 2 R₀])).1
    have hpow : c₁_far * ‖w‖ ^ (m / 2) ≤ R + D_B := by
      have : 0 ≤ ‖(1 : ℂ)‖ ^ (m / 2) := Real.rpow_nonneg (norm_nonneg _) _
      nlinarith
    have hdiv : ‖w‖ ^ (m / 2) ≤ (R + D_B) / c₁_far := (le_div_iff₀' hc₁_far).mpr hpow
    have hrp := Real.rpow_le_rpow (by positivity) hdiv (by positivity : 0 ≤ 2 / m)
    rw [← Real.rpow_mul (norm_nonneg w),
      show (m / 2) * (2 / m) = 1 by field_simp [hm0.ne'], Real.rpow_one] at hrp
    exact le_trans (by linarith) (le_max_right _ _)

/-! ### 2. Lemma 3.1 (`\label{kerlem}`): Reproducing Kernel Estimates in the Intrinsic Metric -/

private lemma norm_genFockKernel_le_bergman_small_left {m α : ℝ} (hm : 2 < m) (hα : 0 < α) :
    ∃ C > 0, ∀ z w : ℂ, ‖z‖ ≤ 2 → 2 < ‖w‖ →
      ‖genFockKernel m α z w‖ ≤
        C * (Real.exp ((α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2) /
          (intrinsicScale m α z * intrinsicScale m α w)) *
          Real.exp (-(1 / (4 * m ^ 2)) * bergmanDist m α z w ^ 2) := by
  have hm0 : 0 < m := by linarith
  obtain ⟨C₀, hC₀, hglob⟩ := norm_genFockKernel_le_global hm hα
  let A : ℝ := (m * Real.sqrt α) / 2
  have hA : 0 < A := by positivity
  let C : ℝ := C₀ * ((2 : ℝ) ^ (m / 2 - 1) + 1) * Real.exp (α * (2 : ℝ) ^ m) / A ^ 2
  refine ⟨C, by positivity, fun z w hz hw ↦ ?_⟩
  have hdist_le : bergmanDist m α z w ≤ m * Real.sqrt α * ‖w‖ ^ (m / 2) := by
    have hz_le : ‖z‖ ≤ ‖w‖ := by linarith
    have hw_le : ‖w‖ ≤ ‖w‖ := le_rfl
    have hl := bergmanDist_line_le hm hα (by linarith : 1 ≤ ‖w‖) hz_le hw_le
    have hw_pos : 0 < ‖w‖ := by linarith
    have hnorm_zw : ‖z - w‖ ≤ 2 * ‖w‖ := by
      calc ‖z - w‖ ≤ ‖z‖ + ‖w‖ := norm_sub_le _ _
        _ ≤ ‖w‖ + ‖w‖ := by linarith
        _ = 2 * ‖w‖ := by ring
    have hsplit : ‖w‖ ^ (m / 2 - 1) * ‖w‖ = ‖w‖ ^ (m / 2) := by
      conv_rhs => rw [show m / 2 = (m / 2 - 1) + 1 by ring]
      rw [Real.rpow_add hw_pos, Real.rpow_one]
    rw [norm_sub_rev] at hl
    calc bergmanDist m α z w
        ≤ A * ‖w‖ ^ (m / 2 - 1) * ‖z - w‖ := hl
      _ ≤ A * ‖w‖ ^ (m / 2 - 1) * (2 * ‖w‖) :=
          mul_le_mul_of_nonneg_left hnorm_zw (by positivity)
      _ = m * Real.sqrt α * (‖w‖ ^ (m / 2 - 1) * ‖w‖) := by dsimp [A]; ring
      _ = m * Real.sqrt α * ‖w‖ ^ (m / 2) := by rw [hsplit]
  have hdist_sq : bergmanDist m α z w ^ 2 ≤ m ^ 2 * α * ‖w‖ ^ m := by
    have hd_nn : 0 ≤ bergmanDist m α z w := bergmanDist_nonneg hm0 hα z w
    have hsq : bergmanDist m α z w ^ 2 ≤ (m * Real.sqrt α * ‖w‖ ^ (m / 2)) ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_nonneg hd_nn, abs_of_nonneg (by positivity)]; exact hdist_le)
    have hw_sq : (‖w‖ ^ (m / 2)) ^ 2 = ‖w‖ ^ m := by
      rw [← Real.rpow_natCast (‖w‖ ^ (m / 2)) 2, ← Real.rpow_mul (norm_nonneg w), Nat.cast_ofNat]
      congr 1; ring
    calc bergmanDist m α z w ^ 2
        ≤ (m * Real.sqrt α * ‖w‖ ^ (m / 2)) ^ 2 := hsq
      _ = m ^ 2 * α * (‖w‖ ^ (m / 2)) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt hα.le]
      _ = m ^ 2 * α * ‖w‖ ^ m := by rw [hw_sq]
  have hexp_decay : Real.exp (-(α / 4) * ‖w‖ ^ m) ≤
      Real.exp (-(1 / (4 * m ^ 2)) * bergmanDist m α z w ^ 2) := by
    refine Real.exp_le_exp.mpr ?_
    have hm2 : 0 < m ^ 2 := sq_pos_of_pos hm0
    have h1 : (1 / (4 * m ^ 2)) * bergmanDist m α z w ^ 2 ≤ (α / 4) * ‖w‖ ^ m := by
      calc (1 / (4 * m ^ 2)) * bergmanDist m α z w ^ 2
          ≤ (1 / (4 * m ^ 2)) * (m ^ 2 * α * ‖w‖ ^ m) :=
            mul_le_mul_of_nonneg_left hdist_sq (by positivity)
        _ = (α / 4) * ‖w‖ ^ m := by field_simp [hm2.ne']
    linarith
  have hphase : ((z * starRingEnd ℂ w) ^ ((m / 2 : ℝ) : ℂ)).re ≤
      (2 : ℝ) ^ (m / 2) * ‖w‖ ^ (m / 2) := by
    calc ((z * starRingEnd ℂ w) ^ ((m / 2 : ℝ) : ℂ)).re
        ≤ ‖(z * starRingEnd ℂ w) ^ ((m / 2 : ℝ) : ℂ)‖ := Complex.re_le_norm _
      _ = (‖z‖ * ‖w‖) ^ (m / 2) := by
          rw [Complex.norm_cpow_real, norm_mul, Complex.norm_conj]
      _ ≤ (2 * ‖w‖) ^ (m / 2) :=
          Real.rpow_le_rpow (by positivity) (by nlinarith [norm_nonneg w]) (by positivity)
      _ = (2 : ℝ) ^ (m / 2) * ‖w‖ ^ (m / 2) := Real.mul_rpow (by norm_num) (norm_nonneg w)
  have hquad : α * ((z * starRingEnd ℂ w) ^ ((m / 2 : ℝ) : ℂ)).re ≤
      α * (2 : ℝ) ^ m + (α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2 - (α / 4) * ‖w‖ ^ m := by
    let X : ℝ := ‖w‖ ^ (m / 2)
    have hX2 : X ^ 2 = ‖w‖ ^ m := by
      dsimp only [X]
      rw [← Real.rpow_natCast (‖w‖ ^ (m / 2)) 2, ← Real.rpow_mul (norm_nonneg w), Nat.cast_ofNat]
      congr 1; ring
    have h2m : ((2 : ℝ) ^ (m / 2)) ^ 2 = (2 : ℝ) ^ m := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (m / 2)) 2, ← Real.rpow_mul (by norm_num), Nat.cast_ofNat]
      congr 1; ring
    have hsq0 : 0 ≤ (X - 2 * (2 : ℝ) ^ (m / 2)) ^ 2 := sq_nonneg _
    have hznn : 0 ≤ α * ‖z‖ ^ m := mul_nonneg hα.le (Real.rpow_nonneg (norm_nonneg z) m)
    nlinarith
  have hexp_main : Real.exp (α * ((z * starRingEnd ℂ w) ^ ((m / 2 : ℝ) : ℂ)).re) ≤
      Real.exp (α * (2 : ℝ) ^ m) * Real.exp ((α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2) *
        Real.exp (-(1 / (4 * m ^ 2)) * bergmanDist m α z w ^ 2) := by
    calc Real.exp (α * ((z * starRingEnd ℂ w) ^ ((m / 2 : ℝ) : ℂ)).re)
        ≤ Real.exp (α * (2 : ℝ) ^ m + (α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2 + (-(α / 4) * ‖w‖ ^ m)) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (α * (2 : ℝ) ^ m) * Real.exp ((α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2) *
            Real.exp (-(α / 4) * ‖w‖ ^ m) := by rw [Real.exp_add, Real.exp_add]
      _ ≤ Real.exp (α * (2 : ℝ) ^ m) * Real.exp ((α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2) *
            Real.exp (-(1 / (4 * m ^ 2)) * bergmanDist m α z w ^ 2) := by
          gcongr
  have hinv_prod : A ^ 2 * ‖w‖ ^ (m / 2 - 1) ≤
      (intrinsicScale m α z * intrinsicScale m α w)⁻¹ := by
    rw [mul_inv]
    have hz_inv := inv_intrinsicScale_ge_const hm hα z
    have hw_inv := inv_intrinsicScale_ge_norm_rpow hm hα w
    have h1 : A * (A * ‖w‖ ^ (m / 2 - 1)) ≤
        (intrinsicScale m α z)⁻¹ * (intrinsicScale m α w)⁻¹ :=
      mul_le_mul hz_inv hw_inv
        (mul_nonneg hA.le (Real.rpow_nonneg (norm_nonneg w) _))
        (inv_nonneg.mpr (intrinsicScale_pos hm0 hα z).le)
    linarith [show A * (A * ‖w‖ ^ (m / 2 - 1)) = A ^ 2 * ‖w‖ ^ (m / 2 - 1) by ring]
  have hinv_const : A ^ 2 ≤ (intrinsicScale m α z * intrinsicScale m α w)⁻¹ :=
    inv_intrinsicScale_mul_ge_sq hm hα z w
  have hw_ge1 : (1 : ℝ) ≤ ‖w‖ ^ (m / 2 - 1) :=
    Real.one_le_rpow (by linarith) (by linarith)
  have hrem_le : (1 + ‖z * w‖ ^ 2)⁻¹ ≤
      (1 / A ^ 2) * (Real.exp ((α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2) /
        (intrinsicScale m α z * intrinsicScale m α w)) *
        Real.exp (-(1 / (4 * m ^ 2)) * bergmanDist m α z w ^ 2) := by
    have h1 : (1 + ‖z * w‖ ^ 2)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg _))
    have h3 : 1 ≤ (1 / A ^ 2) * (intrinsicScale m α z * intrinsicScale m α w)⁻¹ := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ (sq_pos_of_pos hA)]
      linarith
    have h5 : 1 ≤ Real.exp ((α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2) *
        Real.exp (-(1 / (4 * m ^ 2)) * bergmanDist m α z w ^ 2) := by
      rw [← Real.exp_add]
      refine Real.one_le_exp ?_
      have hsub_ge : 0 ≤ (α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2 - (α / 4) * ‖w‖ ^ m := by
        have : 0 ≤ α * ‖z‖ ^ m := mul_nonneg hα.le (Real.rpow_nonneg (norm_nonneg z) m)
        have : 0 ≤ α * ‖w‖ ^ m := mul_nonneg hα.le (Real.rpow_nonneg (norm_nonneg w) m)
        linarith
      have hdec_ge : -(α / 4) * ‖w‖ ^ m ≤ -(1 / (4 * m ^ 2)) * bergmanDist m α z w ^ 2 :=
        Real.exp_le_exp.mp hexp_decay
      linarith
    have hprod_ge1 : 1 ≤ ((1 / A ^ 2) * (intrinsicScale m α z * intrinsicScale m α w)⁻¹) *
        (Real.exp ((α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2) *
          Real.exp (-(1 / (4 * m ^ 2)) * bergmanDist m α z w ^ 2)) := by
      calc (1 : ℝ) = 1 * 1 := (mul_one 1).symm
        _ ≤ ((1 / A ^ 2) * (intrinsicScale m α z * intrinsicScale m α w)⁻¹) *
              (Real.exp ((α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2) *
                Real.exp (-(1 / (4 * m ^ 2)) * bergmanDist m α z w ^ 2)) :=
            mul_le_mul h3 h5 zero_le_one (by linarith)
    calc (1 + ‖z * w‖ ^ 2)⁻¹ ≤ 1 := h1
      _ ≤ ((1 / A ^ 2) * (intrinsicScale m α z * intrinsicScale m α w)⁻¹) *
            (Real.exp ((α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2) *
              Real.exp (-(1 / (4 * m ^ 2)) * bergmanDist m α z w ^ 2)) := hprod_ge1
      _ = (1 / A ^ 2) * (Real.exp ((α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2) /
            (intrinsicScale m α z * intrinsicScale m α w)) *
            Real.exp (-(1 / (4 * m ^ 2)) * bergmanDist m α z w ^ 2) := by
          rw [div_eq_mul_inv]; ring
  have hprod_le : ‖z * w‖ ^ (m / 2 - 1) *
      Real.exp (α * ((z * starRingEnd ℂ w) ^ ((m / 2 : ℝ) : ℂ)).re) ≤
      ((2 : ℝ) ^ (m / 2 - 1) * Real.exp (α * (2 : ℝ) ^ m) / A ^ 2) *
        (Real.exp ((α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2) /
          (intrinsicScale m α z * intrinsicScale m α w)) *
        Real.exp (-(1 / (4 * m ^ 2)) * bergmanDist m α z w ^ 2) := by
    have hzw_rpow : ‖z * w‖ ^ (m / 2 - 1) ≤ (2 : ℝ) ^ (m / 2 - 1) * ‖w‖ ^ (m / 2 - 1) := by
      rw [norm_mul, Real.mul_rpow (norm_nonneg z) (norm_nonneg w)]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (norm_nonneg z) hz (by linarith)) (by positivity)
    have h_inv_w : ‖w‖ ^ (m / 2 - 1) ≤
        (1 / A ^ 2) * (intrinsicScale m α z * intrinsicScale m α w)⁻¹ := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ (sq_pos_of_pos hA)]
      linarith
    have h_combined : ‖z * w‖ ^ (m / 2 - 1) ≤
        ((2 : ℝ) ^ (m / 2 - 1) / A ^ 2) * (intrinsicScale m α z * intrinsicScale m α w)⁻¹ := by
      calc ‖z * w‖ ^ (m / 2 - 1)
          ≤ (2 : ℝ) ^ (m / 2 - 1) * ‖w‖ ^ (m / 2 - 1) := hzw_rpow
        _ ≤ (2 : ℝ) ^ (m / 2 - 1) *
              ((1 / A ^ 2) * (intrinsicScale m α z * intrinsicScale m α w)⁻¹) :=
            mul_le_mul_of_nonneg_left h_inv_w (by positivity)
        _ = ((2 : ℝ) ^ (m / 2 - 1) / A ^ 2) * (intrinsicScale m α z * intrinsicScale m α w)⁻¹ := by
            ring
    have hcomb_nn : 0 ≤ ((2 : ℝ) ^ (m / 2 - 1) / A ^ 2) *
        (intrinsicScale m α z * intrinsicScale m α w)⁻¹ :=
      mul_nonneg (by positivity)
        (inv_nonneg.mpr
          (mul_nonneg (intrinsicScale_pos hm0 hα z).le (intrinsicScale_pos hm0 hα w).le))
    calc ‖z * w‖ ^ (m / 2 - 1) *
          Real.exp (α * ((z * starRingEnd ℂ w) ^ ((m / 2 : ℝ) : ℂ)).re)
        ≤ (((2 : ℝ) ^ (m / 2 - 1) / A ^ 2) * (intrinsicScale m α z * intrinsicScale m α w)⁻¹) *
            (Real.exp (α * (2 : ℝ) ^ m) * Real.exp ((α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2) *
              Real.exp (-(1 / (4 * m ^ 2)) * bergmanDist m α z w ^ 2)) :=
          mul_le_mul h_combined hexp_main (Real.exp_pos _).le hcomb_nn
      _ = ((2 : ℝ) ^ (m / 2 - 1) * Real.exp (α * (2 : ℝ) ^ m) / A ^ 2) *
            (Real.exp ((α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2) /
              (intrinsicScale m α z * intrinsicScale m α w)) *
            Real.exp (-(1 / (4 * m ^ 2)) * bergmanDist m α z w ^ 2) := by
          rw [div_eq_mul_inv]; ring
  have h1_le_exp : 1 ≤ Real.exp (α * (2 : ℝ) ^ m) := Real.one_le_exp (by positivity)
  calc ‖genFockKernel m α z w‖
      ≤ C₀ * (‖z * w‖ ^ (m / 2 - 1) *
          Real.exp (α * ((z * starRingEnd ℂ w) ^ ((m / 2 : ℝ) : ℂ)).re) +
          (1 + ‖z * w‖ ^ 2)⁻¹) := hglob z w
    _ ≤ C₀ * (((2 : ℝ) ^ (m / 2 - 1) * Real.exp (α * (2 : ℝ) ^ m) / A ^ 2 +
          Real.exp (α * (2 : ℝ) ^ m) / A ^ 2) *
          (Real.exp ((α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2) /
            (intrinsicScale m α z * intrinsicScale m α w)) *
          Real.exp (-(1 / (4 * m ^ 2)) * bergmanDist m α z w ^ 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ hC₀.le
        have hrem_scaled : (1 + ‖z * w‖ ^ 2)⁻¹ ≤
            (Real.exp (α * (2 : ℝ) ^ m) / A ^ 2) *
              (Real.exp ((α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2) /
                (intrinsicScale m α z * intrinsicScale m α w)) *
              Real.exp (-(1 / (4 * m ^ 2)) * bergmanDist m α z w ^ 2) := by
          have : (1 / A ^ 2) ≤ Real.exp (α * (2 : ℝ) ^ m) / A ^ 2 :=
            div_le_div_of_nonneg_right h1_le_exp (sq_nonneg A)
          have hpos_rhs : 0 ≤ (Real.exp ((α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2) /
              (intrinsicScale m α z * intrinsicScale m α w)) *
              Real.exp (-(1 / (4 * m ^ 2)) * bergmanDist m α z w ^ 2) := by
            positivity [intrinsicScale_pos hm0 hα z, intrinsicScale_pos hm0 hα w]
          calc (1 + ‖z * w‖ ^ 2)⁻¹
              ≤ (1 / A ^ 2) * ((Real.exp ((α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2) /
                  (intrinsicScale m α z * intrinsicScale m α w)) *
                  Real.exp (-(1 / (4 * m ^ 2)) * bergmanDist m α z w ^ 2)) := by
                linarith [hrem_le]
            _ ≤ (Real.exp (α * (2 : ℝ) ^ m) / A ^ 2) *
                  ((Real.exp ((α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2) /
                    (intrinsicScale m α z * intrinsicScale m α w)) *
                    Real.exp (-(1 / (4 * m ^ 2)) * bergmanDist m α z w ^ 2)) :=
                mul_le_mul_of_nonneg_right this hpos_rhs
            _ = (Real.exp (α * (2 : ℝ) ^ m) / A ^ 2) *
                  (Real.exp ((α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2) /
                    (intrinsicScale m α z * intrinsicScale m α w)) *
                  Real.exp (-(1 / (4 * m ^ 2)) * bergmanDist m α z w ^ 2) := by ring
        linarith
    _ = C * (Real.exp ((α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2) /
          (intrinsicScale m α z * intrinsicScale m α w)) *
          Real.exp (-(1 / (4 * m ^ 2)) * bergmanDist m α z w ^ 2) := by
        dsimp only [C]; ring

private lemma norm_genFockKernel_le_bergman_box {m α : ℝ} (hm : 2 < m) (hα : 0 < α) :
    ∃ C_box > 0, ∀ z w : ℂ, ‖z‖ ≤ 2 → ‖w‖ ≤ 2 →
      ‖genFockKernel m α z w‖ ≤
        C_box * (Real.exp ((α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2) /
          (intrinsicScale m α z * intrinsicScale m α w)) *
          Real.exp (-bergmanDist m α z w ^ 2) := by
  have hm0 : 0 < m := by linarith
  obtain ⟨C₀, hC₀, hglob⟩ := norm_genFockKernel_le_global hm hα
  let A : ℝ := (m * Real.sqrt α) / 2
  have hA : 0 < A := by positivity
  let D_box : ℝ := A * (2 : ℝ) ^ (m / 2 - 1) * 4
  let C_box : ℝ := C₀ * ((4 : ℝ) ^ (m / 2 - 1) + 1) * Real.exp (D_box ^ 2) / A ^ 2
  refine ⟨C_box, by positivity, fun z w hz2 hw2 ↦ ?_⟩
  have hd_le : bergmanDist m α z w ≤ D_box := by
    have hl := bergmanDist_line_le hm hα (by norm_num : (1 : ℝ) ≤ 2) hz2 hw2
    have hnorm : ‖w - z‖ ≤ 4 := by
      calc ‖w - z‖ ≤ ‖w‖ + ‖z‖ := norm_sub_le _ _
        _ ≤ 2 + 2 := add_le_add hw2 hz2
        _ = 4 := by norm_num
    dsimp only [D_box, A] at hl ⊢
    nlinarith [show 0 < ((m * Real.sqrt α) / 2) * (2 : ℝ) ^ (m / 2 - 1) by positivity]
  have hd_nn : 0 ≤ bergmanDist m α z w := bergmanDist_nonneg hm0 hα z w
  have hd_sq : bergmanDist m α z w ^ 2 ≤ D_box ^ 2 :=
    sq_le_sq.mpr (by rw [abs_of_nonneg hd_nn, abs_of_nonneg (by positivity)]; exact hd_le)
  have hdecay_ge : Real.exp (-(D_box ^ 2)) ≤ Real.exp (-bergmanDist m α z w ^ 2) :=
    Real.exp_le_exp.mpr (by linarith)
  have hzw_le : ‖z * w‖ ^ (m / 2 - 1) ≤ (4 : ℝ) ^ (m / 2 - 1) := by
    rw [norm_mul]
    exact Real.rpow_le_rpow (by positivity) (by nlinarith [norm_nonneg z, norm_nonneg w])
      (by linarith)
  have hexp_le : Real.exp (α * ((z * starRingEnd ℂ w) ^ ((m / 2 : ℝ) : ℂ)).re) ≤
      Real.exp ((α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2) := by
    refine Real.exp_le_exp.mpr ?_
    have htwo := two_re_cpow_half_le_sum_rpow hm0 z w
    calc α * ((z * starRingEnd ℂ w) ^ ((m / 2 : ℝ) : ℂ)).re
        = (α / 2) * (2 * ((z * starRingEnd ℂ w) ^ ((m / 2 : ℝ) : ℂ)).re) := by ring
      _ ≤ (α / 2) * (‖z‖ ^ m + ‖w‖ ^ m) :=
          mul_le_mul_of_nonneg_left htwo (by positivity)
      _ = (α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2 := by ring
  have hexp_ge1 : 1 ≤ Real.exp ((α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2) :=
    Real.one_le_exp (by
      positivity [Real.rpow_nonneg (norm_nonneg z) m, Real.rpow_nonneg (norm_nonneg w) m])
  have hrem_le1 : (1 + ‖z * w‖ ^ 2)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg _))
  have hinv_const : A ^ 2 ≤ (intrinsicScale m α z * intrinsicScale m α w)⁻¹ :=
    inv_intrinsicScale_mul_ge_sq hm hα z w
  have h1 : (1 : ℝ) ≤ (1 / A ^ 2) * (intrinsicScale m α z * intrinsicScale m α w)⁻¹ := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ (sq_pos_of_pos hA)]; linarith
  have h2 : (1 : ℝ) ≤ Real.exp (D_box ^ 2) * Real.exp (-bergmanDist m α z w ^ 2) := by
    calc (1 : ℝ) = Real.exp (D_box ^ 2) * Real.exp (-(D_box ^ 2)) := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      _ ≤ Real.exp (D_box ^ 2) * Real.exp (-bergmanDist m α z w ^ 2) :=
          mul_le_mul_of_nonneg_left hdecay_ge (Real.exp_pos _).le
  have hC_eq : C_box =
      C₀ * ((4 : ℝ) ^ (m / 2 - 1) + 1) * (1 / A ^ 2) * Real.exp (D_box ^ 2) := by
    dsimp only [C_box]; ring
  have hpos1 : 0 ≤ C₀ * ((4 : ℝ) ^ (m / 2 - 1) + 1) *
      Real.exp ((α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2) := by positivity
  calc ‖genFockKernel m α z w‖
      ≤ C₀ * (‖z * w‖ ^ (m / 2 - 1) *
          Real.exp (α * ((z * starRingEnd ℂ w) ^ ((m / 2 : ℝ) : ℂ)).re) +
          (1 + ‖z * w‖ ^ 2)⁻¹) := hglob z w
    _ ≤ C₀ * (((4 : ℝ) ^ (m / 2 - 1) + 1) *
          Real.exp ((α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ hC₀.le
        have h1' : ‖z * w‖ ^ (m / 2 - 1) *
            Real.exp (α * ((z * starRingEnd ℂ w) ^ ((m / 2 : ℝ) : ℂ)).re) ≤
            (4 : ℝ) ^ (m / 2 - 1) * Real.exp ((α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2) :=
          mul_le_mul hzw_le hexp_le (Real.exp_pos _).le (by positivity)
        linarith
    _ = (C₀ * ((4 : ℝ) ^ (m / 2 - 1) + 1) *
          Real.exp ((α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2)) * 1 * 1 := by ring
    _ ≤ (C₀ * ((4 : ℝ) ^ (m / 2 - 1) + 1) *
          Real.exp ((α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2)) *
          ((1 / A ^ 2) * (intrinsicScale m α z * intrinsicScale m α w)⁻¹) *
          (Real.exp (D_box ^ 2) * Real.exp (-bergmanDist m α z w ^ 2)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 hpos1) h2 zero_le_one (by positivity)
    _ = C_box * (Real.exp ((α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2) /
          (intrinsicScale m α z * intrinsicScale m α w)) *
          Real.exp (-bergmanDist m α z w ^ 2) := by
        rw [hC_eq, div_eq_mul_inv]; ring

private lemma norm_genFockKernel_le_bergman_backward {m α c : ℝ} (hm : 2 < m) (hα : 0 < α)
    (hc_le : c ≤ α / (m ^ 2 * α)) :
    ∃ C_back > 0, ∀ z w : ℂ, 2 < ‖z‖ → 2 < ‖w‖ →
      (3 * Real.pi / 4) * (2 / m) < |(z * starRingEnd ℂ w).arg| →
      ‖genFockKernel m α z w‖ ≤
        C_back * (Real.exp ((α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2) /
          (intrinsicScale m α z * intrinsicScale m α w)) *
          Real.exp (-c * bergmanDist m α z w ^ 2) := by
  have hm0 : 0 < m := by linarith
  have ha0 : 0 < 2 / m := div_pos two_pos hm0
  have ha1 : 2 / m < 1 := (div_lt_one hm0).mpr hm
  let r_sec : ℝ := (3 * Real.pi / 4) * (2 / m)
  have hr_sec_pos : Real.pi * (2 / m) / 2 < r_sec := by
    dsimp only [r_sec]; nlinarith [Real.pi_pos, show 0 < 2 / m from ha0]
  have hr_sec_lt : r_sec < min Real.pi (Real.pi * (2 / m)) := by
    refine lt_min ?_ ?_
    · dsimp only [r_sec]; nlinarith [Real.pi_pos, show 2 / m < 1 from ha1]
    · dsimp only [r_sec]; nlinarith [Real.pi_pos, show 0 < 2 / m from ha0]
  obtain ⟨C_ml, hC_ml, hml_back⟩ :=
    Complex.exists_norm_mittagLeffler_le_div_one_add_norm ha0 ((2 / m : ℝ) : ℂ) hr_sec_pos hr_sec_lt
  let A : ℝ := (m * Real.sqrt α) / 2
  have hA : 0 < A := by positivity
  have hG : 0 < Real.Gamma (2 / m) := Real.Gamma_pos_of_pos ha0
  refine ⟨Real.Gamma (2 / m) * C_ml / A ^ 2, by positivity, fun z w hz2 hw2 hsec ↦ ?_⟩
  let u : ℂ := ((α ^ (2 / m) : ℝ) : ℂ) * (z * starRingEnd ℂ w)
  have hu_arg : r_sec < |u.arg| := by
    dsimp only [u, r_sec]; rwa [Complex.arg_real_mul _ (Real.rpow_pos_of_pos hα _)]
  have hml_u : ‖Complex.mittagLeffler ((2 / m : ℝ) : ℂ) ((2 / m : ℝ) : ℂ) u‖ ≤ C_ml :=
    (hml_back u hu_arg.le).trans (div_le_self hC_ml.le (by linarith [norm_nonneg u]))
  have hd_glob := bergmanDist_sq_le_of_two_lt_norm hm hα hz2 hw2
  have hexp_ge1 : 1 ≤ Real.exp ((α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2) *
      Real.exp (-c * bergmanDist m α z w ^ 2) := by
    rw [← Real.exp_add]
    refine Real.one_le_exp ?_
    have hm2a : 0 < m ^ 2 * α := by positivity
    have h1 : c * bergmanDist m α z w ^ 2 ≤ (α / 2) * (‖z‖ ^ m + ‖w‖ ^ m) := by
      calc c * bergmanDist m α z w ^ 2
          ≤ (α / (m ^ 2 * α)) * (((m ^ 2 * α) / 2) * (‖z‖ ^ m + ‖w‖ ^ m)) :=
            mul_le_mul hc_le hd_glob (sq_nonneg _) (by positivity)
        _ = (α / 2) * (‖z‖ ^ m + ‖w‖ ^ m) := by field_simp [hm2a.ne']
    have : 0 ≤ α * ‖z‖ ^ m := mul_nonneg hα.le (Real.rpow_nonneg (norm_nonneg z) m)
    have : 0 ≤ α * ‖w‖ ^ m := mul_nonneg hα.le (Real.rpow_nonneg (norm_nonneg w) m)
    linarith
  have hinv_const : A ^ 2 ≤ (intrinsicScale m α z * intrinsicScale m α w)⁻¹ :=
    inv_intrinsicScale_mul_ge_sq hm hα z w
  have h1 : (1 : ℝ) ≤ (1 / A ^ 2) * (intrinsicScale m α z * intrinsicScale m α w)⁻¹ := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ (sq_pos_of_pos hA)]; linarith
  rw [genFockKernel_def, norm_mul, Complex.norm_real, Real.norm_of_nonneg hG.le]
  calc Real.Gamma (2 / m) *
        ‖Complex.mittagLeffler ((2 / m : ℝ) : ℂ) ((2 / m : ℝ) : ℂ) u‖
      ≤ Real.Gamma (2 / m) * C_ml := mul_le_mul_of_nonneg_left hml_u hG.le
    _ = (Real.Gamma (2 / m) * C_ml) * 1 * 1 := by ring
    _ ≤ (Real.Gamma (2 / m) * C_ml) *
          ((1 / A ^ 2) * (intrinsicScale m α z * intrinsicScale m α w)⁻¹) *
          (Real.exp ((α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2) *
            Real.exp (-c * bergmanDist m α z w ^ 2)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity))
          hexp_ge1 zero_le_one (by positivity)
    _ = (Real.Gamma (2 / m) * C_ml / A ^ 2) *
          (Real.exp ((α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2) /
            (intrinsicScale m α z * intrinsicScale m α w)) *
          Real.exp (-c * bergmanDist m α z w ^ 2) := by
        rw [div_eq_mul_inv]; ring

private lemma norm_genFockKernel_le_of_phase_bd {m α C₀ C c : ℝ} (hm : 2 < m) (hα : 0 < α)
    (hC₀ : 0 < C₀) (hC_large1 : C₀ * (1 / ((m * Real.sqrt α) / 2) ^ 2 +
      1 / ((m * Real.sqrt α) / 2) ^ 2) ≤ C)
    (hglob : ∀ z w : ℂ, ‖genFockKernel m α z w‖ ≤
      C₀ * (‖z * w‖ ^ (m / 2 - 1) *
        Real.exp (α * ((z * starRingEnd ℂ w) ^ ((m / 2 : ℝ) : ℂ)).re) +
        (1 + ‖z * w‖ ^ 2)⁻¹))
    (z w : ℂ)
    (hphase_bd : α * ((z * starRingEnd ℂ w) ^ ((m / 2 : ℝ) : ℂ)).re ≤
      (α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2 - c * bergmanDist m α z w ^ 2)
    (hexp_ge1 : 1 ≤ Real.exp ((α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2) *
      Real.exp (-c * bergmanDist m α z w ^ 2)) :
    ‖genFockKernel m α z w‖ ≤
      C * (Real.exp ((α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2) /
        (intrinsicScale m α z * intrinsicScale m α w)) *
        Real.exp (-c * bergmanDist m α z w ^ 2) := by
  have hm0 : 0 < m := by linarith
  let A : ℝ := (m * Real.sqrt α) / 2
  have hA : 0 < A := by positivity
  have hratio_nn : 0 ≤ Real.exp ((α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2) /
      (intrinsicScale m α z * intrinsicScale m α w) := by
    positivity [intrinsicScale_pos hm0 hα z, intrinsicScale_pos hm0 hα w]
  have hinv_const : A ^ 2 ≤ (intrinsicScale m α z * intrinsicScale m α w)⁻¹ :=
    inv_intrinsicScale_mul_ge_sq hm hα z w
  have hinv_prod : A ^ 2 * ‖z * w‖ ^ (m / 2 - 1) ≤
      (intrinsicScale m α z * intrinsicScale m α w)⁻¹ := by
    rw [mul_inv, norm_mul, Real.mul_rpow (norm_nonneg z) (norm_nonneg w)]
    have hz_inv := inv_intrinsicScale_ge_norm_rpow hm hα z
    have hw_inv := inv_intrinsicScale_ge_norm_rpow hm hα w
    have h1 := mul_le_mul hz_inv hw_inv
      (mul_nonneg hA.le (Real.rpow_nonneg (norm_nonneg w) _))
      (inv_nonneg.mpr (intrinsicScale_pos hm0 hα z).le)
    calc A ^ 2 * (‖z‖ ^ (m / 2 - 1) * ‖w‖ ^ (m / 2 - 1))
        = (A * ‖z‖ ^ (m / 2 - 1)) * (A * ‖w‖ ^ (m / 2 - 1)) := by ring
      _ ≤ (intrinsicScale m α z)⁻¹ * (intrinsicScale m α w)⁻¹ := h1
  have hrem_le1 : (1 + ‖z * w‖ ^ 2)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg _))
  have h1_const : (1 : ℝ) ≤ (1 / A ^ 2) * (intrinsicScale m α z * intrinsicScale m α w)⁻¹ := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ (sq_pos_of_pos hA)]; linarith
  have hzw_inv : ‖z * w‖ ^ (m / 2 - 1) ≤
      (1 / A ^ 2) * (intrinsicScale m α z * intrinsicScale m α w)⁻¹ := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ (sq_pos_of_pos hA)]; linarith
  have hexp_le : Real.exp (α * ((z * starRingEnd ℂ w) ^ ((m / 2 : ℝ) : ℂ)).re) ≤
      Real.exp ((α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2) *
        Real.exp (-c * bergmanDist m α z w ^ 2) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  have hterm1 : ‖z * w‖ ^ (m / 2 - 1) *
      Real.exp (α * ((z * starRingEnd ℂ w) ^ ((m / 2 : ℝ) : ℂ)).re) ≤
      ((1 / A ^ 2) * (intrinsicScale m α z * intrinsicScale m α w)⁻¹) *
        (Real.exp ((α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2) *
          Real.exp (-c * bergmanDist m α z w ^ 2)) :=
    mul_le_mul hzw_inv hexp_le (Real.exp_pos _).le
      (by positivity [intrinsicScale_pos hm0 hα z, intrinsicScale_pos hm0 hα w])
  have hterm2 : (1 + ‖z * w‖ ^ 2)⁻¹ ≤
      ((1 / A ^ 2) * (intrinsicScale m α z * intrinsicScale m α w)⁻¹) *
        (Real.exp ((α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2) *
          Real.exp (-c * bergmanDist m α z w ^ 2)) := by
    calc (1 + ‖z * w‖ ^ 2)⁻¹ ≤ 1 * 1 := by simpa using hrem_le1
      _ ≤ ((1 / A ^ 2) * (intrinsicScale m α z * intrinsicScale m α w)⁻¹) *
            (Real.exp ((α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2) *
              Real.exp (-c * bergmanDist m α z w ^ 2)) :=
          mul_le_mul h1_const hexp_ge1 zero_le_one (by positivity)
  calc ‖genFockKernel m α z w‖
      ≤ C₀ * (‖z * w‖ ^ (m / 2 - 1) *
          Real.exp (α * ((z * starRingEnd ℂ w) ^ ((m / 2 : ℝ) : ℂ)).re) +
          (1 + ‖z * w‖ ^ 2)⁻¹) := hglob z w
    _ ≤ C₀ * (((1 / A ^ 2) * (intrinsicScale m α z * intrinsicScale m α w)⁻¹) *
          (Real.exp ((α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2) *
            Real.exp (-c * bergmanDist m α z w ^ 2)) +
          ((1 / A ^ 2) * (intrinsicScale m α z * intrinsicScale m α w)⁻¹) *
            (Real.exp ((α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2) *
              Real.exp (-c * bergmanDist m α z w ^ 2))) :=
        mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) hC₀.le
    _ = C₀ * (1 / A ^ 2 + 1 / A ^ 2) *
          (Real.exp ((α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2) /
            (intrinsicScale m α z * intrinsicScale m α w)) *
          Real.exp (-c * bergmanDist m α z w ^ 2) := by
        rw [div_eq_mul_inv]; ring
    _ ≤ C * (Real.exp ((α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2) /
          (intrinsicScale m α z * intrinsicScale m α w)) *
          Real.exp (-c * bergmanDist m α z w ^ 2) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hC_large1 hratio_nn) (Real.exp_pos _).le

public section

/-- **Lemma 3.1 (`\label{kerlem}`, `\eqref{ineq:ker-est}`)**: global Gaussian off-diagonal decay of
the generalized Fock reproducing kernel in the intrinsic Bergman metric: for `2 < m` and `0 < α`,
there exist `C > 0` and `c > 0` such that
`‖K_α(z, w)‖ ≤ C * (exp((α * ‖z‖^m + α * ‖w‖^m) / 2) / (τ_α(z) * τ_α(w))) * exp(-c * d_α(z, w)^2)`
for all `z, w : ℂ`. -/
theorem norm_genFockKernel_le_bergman {m α : ℝ} (hm : 2 < m) (hα : 0 < α) :
    ∃ C > 0, ∃ c > 0, ∀ z w : ℂ,
      ‖genFockKernel m α z w‖ ≤
        C * (Real.exp ((α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2) /
          (intrinsicScale m α z * intrinsicScale m α w)) *
          Real.exp (-c * bergmanDist m α z w ^ 2) := by
  have hm0 : 0 < m := by linarith
  obtain ⟨C₀, hC₀, hglob⟩ := norm_genFockKernel_le_global hm hα
  obtain ⟨C_box, hC_box, hbox⟩ := norm_genFockKernel_le_bergman_box hm hα
  obtain ⟨C_sl, hC_sl, hsl⟩ := norm_genFockKernel_le_bergman_small_left hm hα
  obtain ⟨c₁_near, c₂_near, hc₁_near, hle_near, hnear⟩ := bergmanDist_asymp_near_shell hm hα
  have hc₂_near_pos : 0 < c₂_near := lt_of_lt_of_le hc₁_near hle_near
  let r_sec : ℝ := (3 * Real.pi / 4) * (2 / m)
  let A : ℝ := (m * Real.sqrt α) / 2
  have hA : 0 < A := by positivity
  let K_near : ℝ :=
    ((2 / m) * (1 / 2 : ℝ) ^ (1 - m / 2) * (Real.cos (Real.pi / 4)) ^ (2 / m - 1))⁻¹
  let D_near : ℝ := c₂_near * (3 : ℝ) ^ (m / 2 - 1)
  have hK_near : 0 < K_near := by
    have hcos : 0 < Real.cos (Real.pi / 4) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    dsimp only [K_near]; positivity
  have hD_near : 0 < D_near := by dsimp only [D_near]; positivity
  let c_near : ℝ := min (1 / 2) (min (α / (2 * D_near ^ 2)) ((α / 2) * K_near ^ 2 / D_near ^ 2))
  let γ_ang : ℝ := 1 - Real.cos (min (m * Real.pi / 40) (Real.pi / 4))
  have hγ_ang : 0 < γ_ang := by
    dsimp only [γ_ang]
    have h1 : 0 < min (m * Real.pi / 40) (Real.pi / 4) := lt_min (by positivity) (by positivity)
    have h2 : min (m * Real.pi / 40) (Real.pi / 4) ≤ Real.pi :=
      (min_le_right _ _).trans (by linarith [Real.pi_pos])
    have hcos_lt : Real.cos (min (m * Real.pi / 40) (Real.pi / 4)) < 1 := by
      simpa using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl h2 h1
    linarith
  let ρ_rad : ℝ := (8 / 9 : ℝ) ^ (m / 2)
  have hρ_rad_lt : ρ_rad < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
  let γ_rad : ℝ := 1 - 2 * ρ_rad / (1 + ρ_rad ^ 2)
  have hγ_rad : 0 < γ_rad := by
    dsimp only [γ_rad]
    have h1 : 2 * ρ_rad / (1 + ρ_rad ^ 2) < 1 := by
      rw [div_lt_one (by positivity)]
      nlinarith [sq_pos_of_pos (sub_pos.mpr hρ_rad_lt)]
    linarith
  let γ : ℝ := min γ_ang γ_rad
  have hγ : 0 < γ := lt_min hγ_ang hγ_rad
  let c_far : ℝ := min (1 / (4 * m ^ 2)) ((α * γ) / (m ^ 2 * α))
  let c : ℝ := min c_near c_far
  have hc_pos : 0 < c := by
    dsimp only [c, c_near, c_far]; positivity
  have hc_le_back : c ≤ α / (m ^ 2 * α) := by
    have hγ_le1 : γ ≤ 1 := (min_le_right γ_ang γ_rad).trans (by
      dsimp only [γ_rad]; linarith [show 0 ≤ 2 * ρ_rad / (1 + ρ_rad ^ 2) by positivity])
    have hαγ : α * γ ≤ α := by nlinarith
    calc c ≤ c_far := min_le_right _ _
      _ ≤ (α * γ) / (m ^ 2 * α) := min_le_right _ _
      _ ≤ α / (m ^ 2 * α) := div_le_div_of_nonneg_right hαγ (by positivity)
  obtain ⟨C_back, hC_back, hback⟩ := norm_genFockKernel_le_bergman_backward hm hα hc_le_back
  let C_large : ℝ := max (C₀ * (1 / A ^ 2 + 1 / A ^ 2)) C_back
  let C : ℝ := max (max C_box C_sl) C_large
  refine ⟨C, by positivity, c, hc_pos, fun z w ↦ ?_⟩
  have hC_box_le : C_box ≤ C := (le_max_left C_box C_sl).trans (le_max_left _ C_large)
  have hC_sl_le : C_sl ≤ C := (le_max_right C_box C_sl).trans (le_max_left _ C_large)
  have hC_large1 : C₀ * (1 / A ^ 2 + 1 / A ^ 2) ≤ C :=
    (le_max_left _ _).trans (le_max_right _ C_large)
  have hC_back_le : C_back ≤ C := (le_max_right _ _).trans (le_max_right _ C_large)
  clear_value C_large C
  have hratio_nn : 0 ≤ Real.exp ((α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2) /
      (intrinsicScale m α z * intrinsicScale m α w) := by
    positivity [intrinsicScale_pos hm0 hα z, intrinsicScale_pos hm0 hα w]
  by_cases hz2 : ‖z‖ ≤ 2
  · by_cases hw2 : ‖w‖ ≤ 2
    · -- Regime 1: ‖z‖ ≤ 2 and ‖w‖ ≤ 2
      have hc_le1 : c ≤ 1 := by
        have h1 : c ≤ c_near := min_le_left _ _
        have h2 : c_near ≤ 1 / 2 := min_le_left _ _
        linarith
      have hdecay_ge : Real.exp (-bergmanDist m α z w ^ 2) ≤
          Real.exp (-c * bergmanDist m α z w ^ 2) := by
        refine Real.exp_le_exp.mpr ?_
        have h1 := mul_le_mul_of_nonneg_right (neg_le_neg hc_le1) (sq_nonneg (bergmanDist m α z w))
        simpa using h1
      have hfac_nn : 0 ≤ C_box * (Real.exp ((α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2) /
          (intrinsicScale m α z * intrinsicScale m α w)) := by
        positivity [intrinsicScale_pos hm0 hα z, intrinsicScale_pos hm0 hα w]
      calc ‖genFockKernel m α z w‖
          ≤ C_box * (Real.exp ((α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2) /
              (intrinsicScale m α z * intrinsicScale m α w)) *
              Real.exp (-bergmanDist m α z w ^ 2) := hbox z w hz2 hw2
        _ ≤ C_box * (Real.exp ((α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2) /
              (intrinsicScale m α z * intrinsicScale m α w)) *
              Real.exp (-c * bergmanDist m α z w ^ 2) :=
            mul_le_mul_of_nonneg_left hdecay_ge hfac_nn
        _ ≤ C * (Real.exp ((α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2) /
              (intrinsicScale m α z * intrinsicScale m α w)) *
              Real.exp (-c * bergmanDist m α z w ^ 2) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hC_box_le hratio_nn) (Real.exp_pos _).le
    · -- Regime 2: ‖z‖ ≤ 2 and 2 < ‖w‖
      push Not at hw2
      have hc_le : c ≤ 1 / (4 * m ^ 2) := (min_le_right _ _).trans (min_le_left _ _)
      have hdecay : Real.exp (-(1 / (4 * m ^ 2)) * bergmanDist m α z w ^ 2) ≤
          Real.exp (-c * bergmanDist m α z w ^ 2) := by
        refine Real.exp_le_exp.mpr ?_
        exact mul_le_mul_of_nonneg_right (neg_le_neg hc_le) (sq_nonneg _)
      have hfac_nn : 0 ≤ C_sl * (Real.exp ((α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2) /
          (intrinsicScale m α z * intrinsicScale m α w)) := by
        positivity [intrinsicScale_pos hm0 hα z, intrinsicScale_pos hm0 hα w]
      calc ‖genFockKernel m α z w‖
          ≤ C_sl * (Real.exp ((α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2) /
              (intrinsicScale m α z * intrinsicScale m α w)) *
              Real.exp (-(1 / (4 * m ^ 2)) * bergmanDist m α z w ^ 2) := hsl z w hz2 hw2
        _ ≤ C_sl * (Real.exp ((α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2) /
              (intrinsicScale m α z * intrinsicScale m α w)) *
              Real.exp (-c * bergmanDist m α z w ^ 2) :=
            mul_le_mul_of_nonneg_left hdecay hfac_nn
        _ ≤ C * (Real.exp ((α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2) /
              (intrinsicScale m α z * intrinsicScale m α w)) *
              Real.exp (-c * bergmanDist m α z w ^ 2) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hC_sl_le hratio_nn) (Real.exp_pos _).le
  · push Not at hz2
    by_cases hw2 : ‖w‖ ≤ 2
    · -- Regime 3: 2 < ‖z‖ and ‖w‖ ≤ 2 (by symmetry from Regime 2)
      have hsymm_k : ‖genFockKernel m α z w‖ = ‖genFockKernel m α w z‖ := by
        have hconj_k : starRingEnd ℂ (genFockKernel m α z w) = genFockKernel m α w z := by
          rw [genFockKernel_eq_tsum hm0 hα z w, genFockKernel_eq_tsum hm0 hα w z,
            map_mul, Complex.conj_ofReal]
          congr 1
          rw [Complex.conj_tsum]
          refine tsum_congr fun n ↦ ?_
          simp [mul_comm w (starRingEnd ℂ z)]
        rw [← hconj_k, Complex.norm_conj]
      have hc_le : c ≤ 1 / (4 * m ^ 2) := (min_le_right _ _).trans (min_le_left _ _)
      have hdecay : Real.exp (-(1 / (4 * m ^ 2)) * bergmanDist m α w z ^ 2) ≤
          Real.exp (-c * bergmanDist m α z w ^ 2) := by
        rw [bergmanDist_symm m α w z]
        refine Real.exp_le_exp.mpr ?_
        exact mul_le_mul_of_nonneg_right (neg_le_neg hc_le) (sq_nonneg _)
      have hfac_nn : 0 ≤ C_sl * (Real.exp ((α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2) /
          (intrinsicScale m α z * intrinsicScale m α w)) := by
        positivity [intrinsicScale_pos hm0 hα z, intrinsicScale_pos hm0 hα w]
      rw [hsymm_k]
      calc ‖genFockKernel m α w z‖
          ≤ C_sl * (Real.exp ((α * ‖w‖ ^ m + α * ‖z‖ ^ m) / 2) /
              (intrinsicScale m α w * intrinsicScale m α z)) *
              Real.exp (-(1 / (4 * m ^ 2)) * bergmanDist m α w z ^ 2) := hsl w z hw2 hz2
        _ = C_sl * (Real.exp ((α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2) /
              (intrinsicScale m α z * intrinsicScale m α w)) *
              Real.exp (-(1 / (4 * m ^ 2)) * bergmanDist m α w z ^ 2) := by
            rw [add_comm (α * ‖w‖ ^ m), mul_comm (intrinsicScale m α w)]
        _ ≤ C_sl * (Real.exp ((α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2) /
              (intrinsicScale m α z * intrinsicScale m α w)) *
              Real.exp (-c * bergmanDist m α z w ^ 2) :=
            mul_le_mul_of_nonneg_left hdecay hfac_nn
        _ ≤ C * (Real.exp ((α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2) /
              (intrinsicScale m α z * intrinsicScale m α w)) *
              Real.exp (-c * bergmanDist m α z w ^ 2) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hC_sl_le hratio_nn) (Real.exp_pos _).le
    · -- Now 2 < ‖z‖ and 2 < ‖w‖
      push Not at hw2
      have hz1 : 1 ≤ ‖z‖ := by linarith
      have hw1 : 1 ≤ ‖w‖ := by linarith
      have hz_pos : 0 < ‖z‖ := by linarith
      have hw_pos : 0 < ‖w‖ := by linarith
      by_cases hclose : ‖z - w‖ < ‖z‖ / 2
      · -- Regime 4: 2 < ‖z‖, 2 < ‖w‖, and ‖z - w‖ < ‖z‖ / 2
        have hshell : |‖z‖ - ‖w‖| < ‖z‖ / 2 :=
          lt_of_le_of_lt (abs_norm_sub_norm_le z w) hclose
        have hnear_d := (hnear z w hz1 hw1 hshell).2
        have hd_le : bergmanDist m α z w ≤ D_near * (‖z - w‖ * ‖z‖ ^ (m / 2 - 1)) := by
          have h1z : 1 + ‖z‖ ≤ 3 * ‖z‖ := by linarith
          have hrp : (1 + ‖z‖) ^ (m / 2 - 1) ≤ (3 : ℝ) ^ (m / 2 - 1) * ‖z‖ ^ (m / 2 - 1) := by
            calc (1 + ‖z‖) ^ (m / 2 - 1)
                ≤ (3 * ‖z‖) ^ (m / 2 - 1) :=
                  Real.rpow_le_rpow (by positivity) h1z (by linarith)
              _ = (3 : ℝ) ^ (m / 2 - 1) * ‖z‖ ^ (m / 2 - 1) :=
                  Real.mul_rpow (by norm_num) hz_pos.le
          dsimp only [D_near]
          calc bergmanDist m α z w
              ≤ c₂_near * (‖z - w‖ * (1 + ‖z‖) ^ (m / 2 - 1)) := hnear_d
            _ ≤ c₂_near * (‖z - w‖ * ((3 : ℝ) ^ (m / 2 - 1) * ‖z‖ ^ (m / 2 - 1))) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hrp (norm_nonneg _)) hc₂_near_pos.le
            _ = c₂_near * (3 : ℝ) ^ (m / 2 - 1) * (‖z - w‖ * ‖z‖ ^ (m / 2 - 1)) := by ring
        have hd_sq : bergmanDist m α z w ^ 2 ≤ D_near ^ 2 * (‖z‖ ^ (m - 2) * ‖z - w‖ ^ 2) := by
          have hd_nn : 0 ≤ bergmanDist m α z w := bergmanDist_nonneg hm0 hα z w
          have hsq : bergmanDist m α z w ^ 2 ≤ (D_near * (‖z - w‖ * ‖z‖ ^ (m / 2 - 1))) ^ 2 :=
            sq_le_sq.mpr (by rw [abs_of_nonneg hd_nn, abs_of_nonneg (by positivity)]; exact hd_le)
          have hz_pow : (‖z‖ ^ (m / 2 - 1)) ^ 2 = ‖z‖ ^ (m - 2) := by
            rw [← Real.rpow_natCast (‖z‖ ^ (m / 2 - 1)) 2, ← Real.rpow_mul hz_pos.le,
              Nat.cast_ofNat]
            congr 1; ring
          calc bergmanDist m α z w ^ 2
              ≤ (D_near * (‖z - w‖ * ‖z‖ ^ (m / 2 - 1))) ^ 2 := hsq
            _ = D_near ^ 2 * ((‖z‖ ^ (m / 2 - 1)) ^ 2 * ‖z - w‖ ^ 2) := by ring
            _ = D_near ^ 2 * (‖z‖ ^ (m - 2) * ‖z - w‖ ^ 2) := by rw [hz_pow]
        have hd_z_sq : bergmanDist m α z w ^ 2 ≤ (D_near ^ 2 / 4) * ‖z‖ ^ m := by
          have hzw_sq : ‖z - w‖ ^ 2 ≤ (‖z‖ / 2) ^ 2 :=
            sq_le_sq.mpr (by rw [abs_norm, abs_of_pos (by positivity)]; exact hclose.le)
          have hz_split : ‖z‖ ^ (m - 2) * ‖z‖ ^ 2 = ‖z‖ ^ m := by
            rw [← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_add hz_pos, Nat.cast_ofNat]
            congr 1; ring
          calc bergmanDist m α z w ^ 2
              ≤ D_near ^ 2 * (‖z‖ ^ (m - 2) * ‖z - w‖ ^ 2) := hd_sq
            _ ≤ D_near ^ 2 * (‖z‖ ^ (m - 2) * (‖z‖ / 2) ^ 2) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hzw_sq (Real.rpow_nonneg hz_pos.le (m - 2)))
                  (sq_nonneg D_near)
            _ = (D_near ^ 2 / 4) * (‖z‖ ^ (m - 2) * ‖z‖ ^ 2) := by ring
            _ = (D_near ^ 2 / 4) * ‖z‖ ^ m := by rw [hz_split]
        by_cases harg : |(z * starRingEnd ℂ w).arg| ≤ Real.pi / (2 * m)
        · -- Subcase 4a: small phase angle |(z * \bar{w}).arg| ≤ π / (2m)
          have hquad := le_two_re_cpow_half_sub_rpow_of_near hm hz_pos hclose.le harg
          have hc_le1 : c ≤ α / (2 * D_near ^ 2) :=
            (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
          have hc_le2 : c ≤ (α / 2) * K_near ^ 2 / D_near ^ 2 :=
            (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
          clear_value c_near c_far c γ_ang ρ_rad γ_rad γ
          have hphase_bd : α * ((z * starRingEnd ℂ w) ^ ((m / 2 : ℝ) : ℂ)).re ≤
              (α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2 - c * bergmanDist m α z w ^ 2 := by
            have h1 : c * bergmanDist m α z w ^ 2 ≤
                ((α / 2) * K_near ^ 2) * (‖z‖ ^ (m - 2) * ‖z - w‖ ^ 2) := by
              calc c * bergmanDist m α z w ^ 2
                  ≤ ((α / 2) * K_near ^ 2 / D_near ^ 2) *
                      (D_near ^ 2 * (‖z‖ ^ (m - 2) * ‖z - w‖ ^ 2)) :=
                    mul_le_mul hc_le2 hd_sq (sq_nonneg _) (by positivity)
                _ = ((α / 2) * K_near ^ 2) * (‖z‖ ^ (m - 2) * ‖z - w‖ ^ 2) := by
                    field_simp [hD_near.ne']
            have h2 : α * ((z * starRingEnd ℂ w) ^ ((m / 2 : ℝ) : ℂ)).re ≤
                (α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2 -
                  (α / 2) * K_near ^ 2 * (‖z‖ ^ (m - 2) * ‖z - w‖ ^ 2) := by
              have hq := mul_le_mul_of_nonneg_left hquad (show 0 ≤ α / 2 by positivity)
              dsimp only [K_near] at hq ⊢
              linarith
            linarith
          have hexp_pos_arg : 0 ≤
              (α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2 - c * bergmanDist m α z w ^ 2 := by
            have h1 : c * bergmanDist m α z w ^ 2 ≤ (α / 8) * ‖z‖ ^ m := by
              calc c * bergmanDist m α z w ^ 2
                  ≤ (α / (2 * D_near ^ 2)) * ((D_near ^ 2 / 4) * ‖z‖ ^ m) :=
                    mul_le_mul hc_le1 hd_z_sq (sq_nonneg _) (by positivity)
                _ = (α / 8) * ‖z‖ ^ m := by field_simp [hD_near.ne']; ring
            have : 0 ≤ α * ‖z‖ ^ m := mul_nonneg hα.le (Real.rpow_nonneg hz_pos.le m)
            have : 0 ≤ α * ‖w‖ ^ m := mul_nonneg hα.le (Real.rpow_nonneg hw_pos.le m)
            linarith
          have hexp_ge1 : 1 ≤ Real.exp ((α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2) *
              Real.exp (-c * bergmanDist m α z w ^ 2) := by
            rw [← Real.exp_add]
            exact Real.one_le_exp (by linarith)
          exact norm_genFockKernel_le_of_phase_bd hm hα hC₀ hC_large1 hglob z w hphase_bd hexp_ge1
        · -- Subcase 4b: large phase angle π / (2m) < |(z * \bar{w}).arg|
          push Not at harg
          let ζ : ℂ := z * starRingEnd ℂ w
          by_cases hsec : |ζ.arg| ≤ r_sec
          · -- Forward sector π / (2m) < |ζ.arg| ≤ (3π / 4) * (2 / m): cosine gap
            have hθ_lo : Real.pi / 4 < (m / 2) * |ζ.arg| := by
              have h1 : (m / 2) * (Real.pi / (2 * m)) < (m / 2) * |ζ.arg| :=
                mul_lt_mul_of_pos_left harg (by positivity)
              have h2 : (m / 2) * (Real.pi / (2 * m)) = Real.pi / 4 := by
                field_simp [hm0.ne']; ring
              linarith
            have hθ_hi : (m / 2) * |ζ.arg| ≤ 3 * Real.pi / 4 := by
              have h1 : (m / 2) * |ζ.arg| ≤ (m / 2) * r_sec :=
                mul_le_mul_of_nonneg_left hsec (by positivity)
              have h2 : (m / 2) * r_sec = 3 * Real.pi / 4 := by
                dsimp only [r_sec]; field_simp [hm0.ne']
              linarith
            have hζ0 : ζ ≠ 0 := by
              dsimp only [ζ]; exact mul_ne_zero (norm_pos_iff.mp hz_pos)
                (star_ne_zero.mpr (norm_pos_iff.mp hw_pos))
            have hpol : (ζ ^ ((m / 2 : ℝ) : ℂ)).re =
                ‖ζ‖ ^ (m / 2) * Real.cos ((m / 2) * ζ.arg) := by
              rw [Complex.cpow_def_of_ne_zero hζ0, Complex.exp_re, Complex.mul_re,
                Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.log_re,
                Complex.log_im, Real.rpow_def_of_pos (norm_pos_iff.mpr hζ0)]
              ring_nf
            have hcos_le : Real.cos ((m / 2) * ζ.arg) ≤ Real.cos (Real.pi / 4) := by
              rw [← Real.cos_abs ((m / 2) * ζ.arg), abs_mul, abs_of_pos (by positivity : 0 < m / 2)]
              exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
                hθ_lo.le
            have hcos_gap : Real.cos (Real.pi / 4) ≤ 1 - γ := by
              have h1 : γ ≤ γ_ang := min_le_left _ _
              have h2 : min (m * Real.pi / 40) (Real.pi / 4) ≤ Real.pi / 4 :=
                (min_le_right _ _).trans (by linarith [Real.pi_pos])
              have h3 : Real.cos (Real.pi / 4) ≤
                  Real.cos (min (m * Real.pi / 40) (Real.pi / 4)) :=
                Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]) h2
              dsimp only [γ_ang] at h1
              linarith
            have hamgm : ‖ζ‖ ^ (m / 2) ≤ (‖z‖ ^ m + ‖w‖ ^ m) / 2 := by
              have hnorm_ζ : ‖ζ‖ ^ (m / 2) = ‖z‖ ^ (m / 2) * ‖w‖ ^ (m / 2) := by
                dsimp only [ζ]
                rw [norm_mul, Complex.norm_conj, Real.mul_rpow hz_pos.le hw_pos.le]
              have hz_sq : (‖z‖ ^ (m / 2)) ^ 2 = ‖z‖ ^ m := by
                rw [← Real.rpow_natCast (‖z‖ ^ (m / 2)) 2, ← Real.rpow_mul hz_pos.le,
                  Nat.cast_ofNat]
                congr 1; ring
              have hw_sq : (‖w‖ ^ (m / 2)) ^ 2 = ‖w‖ ^ m := by
                rw [← Real.rpow_natCast (‖w‖ ^ (m / 2)) 2, ← Real.rpow_mul hw_pos.le,
                  Nat.cast_ofNat]
                congr 1; ring
              have hsq := sq_nonneg (‖z‖ ^ (m / 2) - ‖w‖ ^ (m / 2))
              have hid : (‖z‖ ^ (m / 2) - ‖w‖ ^ (m / 2)) ^ 2 =
                  ‖z‖ ^ m + ‖w‖ ^ m - 2 * ‖ζ‖ ^ (m / 2) := by
                calc (‖z‖ ^ (m / 2) - ‖w‖ ^ (m / 2)) ^ 2
                    = (‖z‖ ^ (m / 2)) ^ 2 + (‖w‖ ^ (m / 2)) ^ 2 -
                        2 * (‖z‖ ^ (m / 2) * ‖w‖ ^ (m / 2)) := by ring
                  _ = ‖z‖ ^ m + ‖w‖ ^ m - 2 * ‖ζ‖ ^ (m / 2) := by rw [hz_sq, hw_sq, hnorm_ζ]
              linarith
            have hc_le : c ≤ α * γ / (m ^ 2 * α) :=
              (min_le_right _ _).trans (min_le_right _ _)
            have hd_glob := bergmanDist_sq_le_of_two_lt_norm hm hα hz2 hw2
            have hphase_bd : α * (ζ ^ ((m / 2 : ℝ) : ℂ)).re ≤
                (α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2 - c * bergmanDist m α z w ^ 2 := by
              have hγ_le1 : γ ≤ 1 := (min_le_right γ_ang γ_rad).trans (by
                dsimp only [γ_rad]; linarith [show 0 ≤ 2 * ρ_rad / (1 + ρ_rad ^ 2) by positivity])
              have h1 : (ζ ^ ((m / 2 : ℝ) : ℂ)).re ≤ (1 - γ) * ((‖z‖ ^ m + ‖w‖ ^ m) / 2) := by
                rw [hpol]
                calc ‖ζ‖ ^ (m / 2) * Real.cos ((m / 2) * ζ.arg)
                    ≤ ‖ζ‖ ^ (m / 2) * (1 - γ) :=
                      mul_le_mul_of_nonneg_left (hcos_le.trans hcos_gap) (by positivity)
                  _ ≤ ((‖z‖ ^ m + ‖w‖ ^ m) / 2) * (1 - γ) :=
                      mul_le_mul_of_nonneg_right hamgm (by linarith)
                  _ = (1 - γ) * ((‖z‖ ^ m + ‖w‖ ^ m) / 2) := by ring
              have h2 : c * bergmanDist m α z w ^ 2 ≤ ((α * γ) / 2) * (‖z‖ ^ m + ‖w‖ ^ m) := by
                have hm2a : 0 < m ^ 2 * α := by positivity
                calc c * bergmanDist m α z w ^ 2
                    ≤ (α * γ / (m ^ 2 * α)) * (((m ^ 2 * α) / 2) * (‖z‖ ^ m + ‖w‖ ^ m)) :=
                      mul_le_mul hc_le hd_glob (sq_nonneg _) (by positivity)
                  _ = ((α * γ) / 2) * (‖z‖ ^ m + ‖w‖ ^ m) := by field_simp [hm2a.ne']
              have h1' := mul_le_mul_of_nonneg_left h1 hα.le
              linarith
            have hexp_ge1 : 1 ≤ Real.exp ((α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2) *
                Real.exp (-c * bergmanDist m α z w ^ 2) := by
              rw [← Real.exp_add]
              refine Real.one_le_exp ?_
              have h1 : c * bergmanDist m α z w ^ 2 ≤ ((α * γ) / 2) * (‖z‖ ^ m + ‖w‖ ^ m) := by
                have hm2a : 0 < m ^ 2 * α := by positivity
                calc c * bergmanDist m α z w ^ 2
                    ≤ (α * γ / (m ^ 2 * α)) * (((m ^ 2 * α) / 2) * (‖z‖ ^ m + ‖w‖ ^ m)) :=
                      mul_le_mul hc_le hd_glob (sq_nonneg _) (by positivity)
                  _ = ((α * γ) / 2) * (‖z‖ ^ m + ‖w‖ ^ m) := by field_simp [hm2a.ne']
              have hγ_le1 : γ ≤ 1 := (min_le_right γ_ang γ_rad).trans (by
                dsimp only [γ_rad]; linarith [show 0 ≤ 2 * ρ_rad / (1 + ρ_rad ^ 2) by positivity])
              have h_nonneg : 0 ≤ (α / 2) * (1 - γ) * (‖z‖ ^ m + ‖w‖ ^ m) :=
                mul_nonneg (mul_nonneg (by positivity) (by linarith))
                  (by positivity [Real.rpow_nonneg hz_pos.le m, Real.rpow_nonneg hw_pos.le m])
              linarith
            exact norm_genFockKernel_le_of_phase_bd hm hα hC₀ hC_large1 hglob z w hphase_bd hexp_ge1
          · -- Backward sector r_sec < |ζ.arg|
            push Not at hsec
            exact (hback z w hz2 hw2 hsec).trans
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hC_back_le hratio_nn) (Real.exp_pos _).le)
      · -- Regimes 5 & 6: 2 < ‖z‖, 2 < ‖w‖, and ‖z‖ / 2 < ‖z - w‖
        push Not at hclose
        let ζ : ℂ := z * starRingEnd ℂ w
        have hd_glob := bergmanDist_sq_le_of_two_lt_norm hm hα hz2 hw2
        by_cases hrad_gap : ‖z‖ / 8 < |‖z‖ - ‖w‖|
        · -- Regime 5: |‖z‖ - ‖w‖| > ‖z‖ / 8
          have hamgm_gap : ‖ζ‖ ^ (m / 2) ≤ (1 - γ) * ((‖z‖ ^ m + ‖w‖ ^ m) / 2) := by
            let s : ℝ := ‖z‖ ^ (m / 2)
            let t : ℝ := ‖w‖ ^ (m / 2)
            have hs_pos : 0 < s := Real.rpow_pos_of_pos hz_pos _
            have ht_pos : 0 < t := Real.rpow_pos_of_pos hw_pos _
            have hs_sq : s ^ 2 = ‖z‖ ^ m := by
              dsimp only [s]
              rw [← Real.rpow_natCast (‖z‖ ^ (m / 2)) 2, ← Real.rpow_mul hz_pos.le,
                Nat.cast_ofNat]
              congr 1; ring
            have ht_sq : t ^ 2 = ‖w‖ ^ m := by
              dsimp only [t]
              rw [← Real.rpow_natCast (‖w‖ ^ (m / 2)) 2, ← Real.rpow_mul hw_pos.le,
                Nat.cast_ofNat]
              congr 1; ring
            have hnorm_ζ : ‖ζ‖ ^ (m / 2) = s * t := by
              dsimp only [ζ, s, t]
              rw [norm_mul, Complex.norm_conj, Real.mul_rpow hz_pos.le hw_pos.le]
            have hratio : s ≤ ρ_rad * t ∨ t ≤ ρ_rad * s := by
              rcases abs_cases (‖z‖ - ‖w‖) with ⟨hpos, _⟩ | ⟨hneg, _⟩
              · right
                rw [hpos] at hrad_gap
                have hw_lt : ‖w‖ ≤ (8 / 9 : ℝ) * ‖z‖ := by linarith only [hrad_gap, hz_pos]
                dsimp only [t, s, ρ_rad]
                calc ‖w‖ ^ (m / 2)
                    ≤ ((8 / 9 : ℝ) * ‖z‖) ^ (m / 2) :=
                      Real.rpow_le_rpow hw_pos.le hw_lt (by positivity)
                  _ = (8 / 9 : ℝ) ^ (m / 2) * ‖z‖ ^ (m / 2) :=
                      Real.mul_rpow (by norm_num) hz_pos.le
              · left
                rw [hneg] at hrad_gap
                have hz_lt : ‖z‖ ≤ (8 / 9 : ℝ) * ‖w‖ := by linarith only [hrad_gap, hz_pos]
                dsimp only [s, t, ρ_rad]
                calc ‖z‖ ^ (m / 2)
                    ≤ ((8 / 9 : ℝ) * ‖w‖) ^ (m / 2) :=
                      Real.rpow_le_rpow hz_pos.le hz_lt (by positivity)
                  _ = (8 / 9 : ℝ) ^ (m / 2) * ‖w‖ ^ (m / 2) :=
                      Real.mul_rpow (by norm_num) hw_pos.le
            have hst_bound : 2 * (s * t) ≤ (1 - γ_rad) * (s ^ 2 + t ^ 2) := by
              have h1 : 1 - γ_rad = 2 * ρ_rad / (1 + ρ_rad ^ 2) := by dsimp only [γ_rad]; ring
              rw [h1, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
              have hρ_nn : 0 ≤ ρ_rad := by dsimp only [ρ_rad]; positivity
              rcases hratio with h | h
              · have h2 : ρ_rad * s ≤ t := by
                  calc ρ_rad * s ≤ ρ_rad * (ρ_rad * t) := mul_le_mul_of_nonneg_left h hρ_nn
                    _ ≤ 1 * (1 * t) :=
                        mul_le_mul hρ_rad_lt.le
                          (mul_le_mul_of_nonneg_right hρ_rad_lt.le ht_pos.le)
                          (by positivity) zero_le_one
                    _ = t := by ring
                have hprod : 0 ≤ 2 * ((ρ_rad * t - s) * (t - ρ_rad * s)) :=
                  mul_nonneg (by positivity) (mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h2))
                have hid : (2 * ρ_rad) * (s ^ 2 + t ^ 2) - 2 * (s * t) * (1 + ρ_rad ^ 2) =
                    2 * ((ρ_rad * t - s) * (t - ρ_rad * s)) := by ring
                linarith only [hprod, hid]
              · have h2 : ρ_rad * t ≤ s := by
                  calc ρ_rad * t ≤ ρ_rad * (ρ_rad * s) := mul_le_mul_of_nonneg_left h hρ_nn
                    _ ≤ 1 * (1 * s) :=
                        mul_le_mul hρ_rad_lt.le
                          (mul_le_mul_of_nonneg_right hρ_rad_lt.le hs_pos.le)
                          (by positivity) zero_le_one
                    _ = s := by ring
                have hprod : 0 ≤ 2 * ((ρ_rad * s - t) * (s - ρ_rad * t)) :=
                  mul_nonneg (by positivity) (mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h2))
                have hid : (2 * ρ_rad) * (s ^ 2 + t ^ 2) - 2 * (s * t) * (1 + ρ_rad ^ 2) =
                    2 * ((ρ_rad * s - t) * (s - ρ_rad * t)) := by ring
                linarith only [hprod, hid]
            have hγ_le : γ ≤ γ_rad := min_le_right _ _
            rw [hnorm_ζ, ← hs_sq, ← ht_sq]
            have h_nonneg : 0 ≤ (γ_rad - γ) * (s ^ 2 + t ^ 2) :=
              mul_nonneg (by linarith) (by positivity)
            linarith
          have hc_le : c ≤ α * γ / (m ^ 2 * α) :=
            (min_le_right _ _).trans (min_le_right _ _)
          have hre_le : (ζ ^ ((m / 2 : ℝ) : ℂ)).re ≤ ‖ζ‖ ^ (m / 2) := by
            calc (ζ ^ ((m / 2 : ℝ) : ℂ)).re ≤ ‖ζ ^ ((m / 2 : ℝ) : ℂ)‖ := Complex.re_le_norm _
              _ = ‖ζ‖ ^ (m / 2) := Complex.norm_cpow_real ζ (m / 2)
          have hγ_le1 : γ ≤ 1 := (min_le_right γ_ang γ_rad).trans (by
            dsimp only [γ_rad]; linarith [show 0 ≤ 2 * ρ_rad / (1 + ρ_rad ^ 2) by positivity])
          have hphase_bd : α * (ζ ^ ((m / 2 : ℝ) : ℂ)).re ≤
              (α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2 - c * bergmanDist m α z w ^ 2 := by
            have hm2a : 0 < m ^ 2 * α := by positivity
            have h1 : c * bergmanDist m α z w ^ 2 ≤ ((α * γ) / 2) * (‖z‖ ^ m + ‖w‖ ^ m) := by
              calc c * bergmanDist m α z w ^ 2
                  ≤ (α * γ / (m ^ 2 * α)) * (((m ^ 2 * α) / 2) * (‖z‖ ^ m + ‖w‖ ^ m)) :=
                    mul_le_mul hc_le hd_glob (sq_nonneg _) (by positivity)
                _ = ((α * γ) / 2) * (‖z‖ ^ m + ‖w‖ ^ m) := by field_simp [hm2a.ne']
            have hre_mul := mul_le_mul_of_nonneg_left (hre_le.trans hamgm_gap) hα.le
            linarith
          have hexp_ge1 : 1 ≤ Real.exp ((α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2) *
              Real.exp (-c * bergmanDist m α z w ^ 2) := by
            rw [← Real.exp_add]
            refine Real.one_le_exp ?_
            have hm2a : 0 < m ^ 2 * α := by positivity
            have h1 : c * bergmanDist m α z w ^ 2 ≤ ((α * γ) / 2) * (‖z‖ ^ m + ‖w‖ ^ m) := by
              calc c * bergmanDist m α z w ^ 2
                  ≤ (α * γ / (m ^ 2 * α)) * (((m ^ 2 * α) / 2) * (‖z‖ ^ m + ‖w‖ ^ m)) :=
                    mul_le_mul hc_le hd_glob (sq_nonneg _) (by positivity)
                _ = ((α * γ) / 2) * (‖z‖ ^ m + ‖w‖ ^ m) := by field_simp [hm2a.ne']
            have h_nonneg : 0 ≤ (α / 2) * (1 - γ) * (‖z‖ ^ m + ‖w‖ ^ m) :=
              mul_nonneg (mul_nonneg (by positivity) (by linarith))
                (by positivity [Real.rpow_nonneg hz_pos.le m, Real.rpow_nonneg hw_pos.le m])
            linarith
          exact norm_genFockKernel_le_of_phase_bd hm hα hC₀ hC_large1 hglob z w hphase_bd hexp_ge1
        · -- Regime 6: |‖z‖ - ‖w‖| ≤ ‖z‖ / 8 and ‖z - w‖ > ‖z‖ / 2 ⇒ |arg(z * \bar{w})| > π / 20
          push Not at hrad_gap
          have harg_large : Real.pi / 20 < |ζ.arg| := by
            by_contra! harg_le
            have hzne : z ≠ 0 := norm_pos_iff.mp hz_pos
            let ω : ℂ := (‖z‖ : ℂ) / z
            have hω : ‖ω‖ = 1 := by simp [ω, hz_pos.ne']
            let z' : ℂ := ω * z
            let w' : ℂ := ω * w
            have hz' : z' = (‖z‖ : ℂ) := by dsimp [z', ω]; exact div_mul_cancel₀ _ hzne
            have harg_eq : z' * starRingEnd ℂ w' = ζ := by
              dsimp only [z', w', ζ]
              have hmul : ω * starRingEnd ℂ ω = 1 := by rw [Complex.mul_conj', hω]; norm_num
              calc ω * z * starRingEnd ℂ (ω * w) =
                    (ω * starRingEnd ℂ ω) * (z * starRingEnd ℂ w) := by rw [map_mul]; ring
                _ = z * starRingEnd ℂ w := by rw [hmul, one_mul]
            have hw'_ge : (7 / 8 : ℝ) * ‖z‖ ≤ ‖w'‖ := by
              have : ‖w'‖ = ‖w‖ := by simp [w', hω]
              linarith [(abs_le.mp hrad_gap).2]
            have hw'_pos : 0 < ‖w'‖ := by linarith
            have harg_w' : |w'.arg| ≤ Real.pi / 20 := by
              have h1 : (z' * starRingEnd ℂ w').arg = -w'.arg := by
                rw [hz', Complex.arg_real_mul _ hz_pos, Complex.arg_conj]
                split_ifs with hpi
                · exfalso
                  have hre_neg : ((‖z‖ : ℂ) * starRingEnd ℂ w').re < 0 := by
                    simpa [Complex.re_ofReal_mul] using
                      mul_neg_of_pos_of_neg hz_pos (Complex.arg_eq_pi_iff.mp hpi).1
                  have him_zero : ((‖z‖ : ℂ) * starRingEnd ℂ w').im = 0 := by
                    simpa [Complex.im_ofReal_mul] using Or.inr (Complex.arg_eq_pi_iff.mp hpi).2
                  have harg_pi : ((‖z‖ : ℂ) * starRingEnd ℂ w').arg = Real.pi :=
                    Complex.arg_eq_pi_iff.mpr ⟨hre_neg, him_zero⟩
                  rw [← harg_eq, hz', harg_pi, abs_of_pos Real.pi_pos] at harg_le
                  linarith [Real.pi_pos]
                · rfl
              rw [← harg_eq, h1, abs_neg] at harg_le
              exact harg_le
            have hw'_diff : ‖w' - z'‖ < ‖z‖ / 2 := by
              have hpol : w' = (‖w'‖ : ℂ) * Complex.exp ((w'.arg : ℂ) * Complex.I) :=
                (Complex.norm_mul_exp_arg_mul_I w').symm
              have hdiff_split : w' - z' =
                  (((‖w'‖ - ‖z‖ : ℝ) : ℂ)) +
                    (‖w'‖ : ℂ) * (Complex.exp ((w'.arg : ℂ) * Complex.I) - 1) := by
                conv_lhs => rw [hpol, hz']
                push_cast; ring
              have h1 : ‖(((‖w'‖ - ‖z‖ : ℝ) : ℂ))‖ ≤ ‖z‖ / 8 := by
                rw [Complex.norm_real, Real.norm_eq_abs, show ‖w'‖ = ‖w‖ by simp [w', hω],
                  abs_sub_comm]
                exact hrad_gap
              have h2 : ‖Complex.exp ((w'.arg : ℂ) * Complex.I) - 1‖ ≤ |w'.arg| := by
                set θ : ℝ := w'.arg
                have hnsq : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2 =
                    4 * Real.sin (θ / 2) ^ 2 := by
                  rw [Complex.sq_norm]
                  have h1' : Complex.normSq (Complex.exp ((θ : ℂ) * Complex.I) - 1) =
                      (Real.cos θ - 1) ^ 2 + Real.sin θ ^ 2 := by
                    simp [Complex.normSq_apply, Complex.exp_ofReal_mul_I_re,
                      Complex.exp_ofReal_mul_I_im]
                    ring
                  have hcos2 : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
                    have h := Real.cos_two_mul (θ / 2)
                    have hsc := Real.sin_sq_add_cos_sq (θ / 2)
                    have h2t : 2 * (θ / 2) = θ := by ring
                    rw [h2t] at h
                    linarith
                  have hsc1 := Real.sin_sq_add_cos_sq θ
                  have hsq_eq : (Real.cos θ - 1) ^ 2 + Real.sin θ ^ 2 =
                      4 * Real.sin (θ / 2) ^ 2 := by
                    linear_combination hsc1 + (-2) * hcos2
                  rw [h1', hsq_eq]
                have hsin : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
                have hsq_le : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2 ≤ |θ| ^ 2 := by
                  have hsin_sq : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
                    have h1'' : |Real.sin (θ / 2)| ^ 2 ≤ |θ / 2| ^ 2 :=
                      sq_le_sq.mpr (by rwa [abs_abs, abs_abs])
                    simpa [sq_abs] using h1''
                  rw [hnsq, sq_abs]
                  linarith
                have habs := sq_le_sq.mp (by simpa [sq_abs] using hsq_le)
                rwa [abs_norm] at habs
              have hw'_le : ‖w'‖ ≤ (9 / 8 : ℝ) * ‖z‖ := by
                have : ‖w'‖ = ‖w‖ := by simp [w', hω]
                linarith [(abs_le.mp hrad_gap).1]
              have hpi_le : Real.pi / 20 ≤ 1 / 4 := by linarith [Real.pi_le_four]
              calc ‖w' - z'‖
                  ≤ ‖(((‖w'‖ - ‖z‖ : ℝ) : ℂ))‖ +
                      ‖(‖w'‖ : ℂ) * (Complex.exp ((w'.arg : ℂ) * Complex.I) - 1)‖ := by
                    rw [hdiff_split]; exact norm_add_le _ _
                _ ≤ ‖z‖ / 8 + ‖w'‖ * |w'.arg| :=
                    add_le_add h1 (by
                      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
                      exact mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
                _ ≤ ‖z‖ / 8 + ((9 / 8 : ℝ) * ‖z‖) * (1 / 4) := by
                    gcongr; exact harg_w'.trans hpi_le
                _ < ‖z‖ / 2 := by linarith only [hz_pos]
            have hdiff_eq : ‖w' - z'‖ = ‖z - w‖ := by
              have : w' - z' = ω * (w - z) := by dsimp [w', z']; ring
              rw [this, norm_mul, hω, one_mul, norm_sub_rev]
            linarith only [hclose, hw'_diff, hdiff_eq]
          by_cases hsec : |ζ.arg| ≤ r_sec
          · -- Forward sector π / 20 < |ζ.arg| ≤ r_sec: cosine gap
            have hθ_lo : min (m * Real.pi / 40) (Real.pi / 4) ≤ (m / 2) * |ζ.arg| := by
              have h1 : (m / 2) * (Real.pi / 20) ≤ (m / 2) * |ζ.arg| :=
                mul_le_mul_of_nonneg_left harg_large.le (by positivity)
              have h2 : (m / 2) * (Real.pi / 20) = m * Real.pi / 40 := by ring
              exact (min_le_left _ _).trans (by linarith)
            have hθ_hi : (m / 2) * |ζ.arg| ≤ 3 * Real.pi / 4 := by
              have h1 : (m / 2) * |ζ.arg| ≤ (m / 2) * r_sec :=
                mul_le_mul_of_nonneg_left hsec (by positivity)
              have h2 : (m / 2) * r_sec = 3 * Real.pi / 4 := by
                dsimp only [r_sec]; field_simp [hm0.ne']
              linarith
            have hζ0 : ζ ≠ 0 := by
              dsimp only [ζ]; exact mul_ne_zero (norm_pos_iff.mp hz_pos)
                (star_ne_zero.mpr (norm_pos_iff.mp hw_pos))
            have hpol : (ζ ^ ((m / 2 : ℝ) : ℂ)).re =
                ‖ζ‖ ^ (m / 2) * Real.cos ((m / 2) * ζ.arg) := by
              rw [Complex.cpow_def_of_ne_zero hζ0, Complex.exp_re, Complex.mul_re,
                Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.log_re,
                Complex.log_im, Real.rpow_def_of_pos (norm_pos_iff.mpr hζ0)]
              ring_nf
            have hcos_le : Real.cos ((m / 2) * ζ.arg) ≤ 1 - γ := by
              rw [← Real.cos_abs ((m / 2) * ζ.arg), abs_mul, abs_of_pos (by positivity : 0 < m / 2)]
              have h1 := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
                (by linarith [Real.pi_pos]) hθ_lo
              have h2 : γ ≤ γ_ang := min_le_left _ _
              dsimp only [γ_ang] at h2
              linarith
            have hamgm : ‖ζ‖ ^ (m / 2) ≤ (‖z‖ ^ m + ‖w‖ ^ m) / 2 := by
              have hnorm_ζ : ‖ζ‖ ^ (m / 2) = ‖z‖ ^ (m / 2) * ‖w‖ ^ (m / 2) := by
                dsimp only [ζ]
                rw [norm_mul, Complex.norm_conj, Real.mul_rpow hz_pos.le hw_pos.le]
              have hz_sq : (‖z‖ ^ (m / 2)) ^ 2 = ‖z‖ ^ m := by
                rw [← Real.rpow_natCast (‖z‖ ^ (m / 2)) 2, ← Real.rpow_mul hz_pos.le,
                  Nat.cast_ofNat]
                congr 1; ring
              have hw_sq : (‖w‖ ^ (m / 2)) ^ 2 = ‖w‖ ^ m := by
                rw [← Real.rpow_natCast (‖w‖ ^ (m / 2)) 2, ← Real.rpow_mul hw_pos.le,
                  Nat.cast_ofNat]
                congr 1; ring
              have hsq := sq_nonneg (‖z‖ ^ (m / 2) - ‖w‖ ^ (m / 2))
              have hid : (‖z‖ ^ (m / 2) - ‖w‖ ^ (m / 2)) ^ 2 =
                  ‖z‖ ^ m + ‖w‖ ^ m - 2 * ‖ζ‖ ^ (m / 2) := by
                calc (‖z‖ ^ (m / 2) - ‖w‖ ^ (m / 2)) ^ 2
                    = (‖z‖ ^ (m / 2)) ^ 2 + (‖w‖ ^ (m / 2)) ^ 2 -
                        2 * (‖z‖ ^ (m / 2) * ‖w‖ ^ (m / 2)) := by ring
                  _ = ‖z‖ ^ m + ‖w‖ ^ m - 2 * ‖ζ‖ ^ (m / 2) := by rw [hz_sq, hw_sq, hnorm_ζ]
              linarith
            have hc_le : c ≤ α * γ / (m ^ 2 * α) :=
              (min_le_right _ _).trans (min_le_right _ _)
            have hγ_le1 : γ ≤ 1 := (min_le_right γ_ang γ_rad).trans (by
              dsimp only [γ_rad]; linarith [show 0 ≤ 2 * ρ_rad / (1 + ρ_rad ^ 2) by positivity])
            have hphase_bd : α * (ζ ^ ((m / 2 : ℝ) : ℂ)).re ≤
                (α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2 - c * bergmanDist m α z w ^ 2 := by
              have hm2a : 0 < m ^ 2 * α := by positivity
              have h1 : (ζ ^ ((m / 2 : ℝ) : ℂ)).re ≤ (1 - γ) * ((‖z‖ ^ m + ‖w‖ ^ m) / 2) := by
                rw [hpol]
                calc ‖ζ‖ ^ (m / 2) * Real.cos ((m / 2) * ζ.arg)
                    ≤ ‖ζ‖ ^ (m / 2) * (1 - γ) :=
                      mul_le_mul_of_nonneg_left hcos_le (by positivity)
                  _ ≤ ((‖z‖ ^ m + ‖w‖ ^ m) / 2) * (1 - γ) :=
                      mul_le_mul_of_nonneg_right hamgm (by linarith)
                  _ = (1 - γ) * ((‖z‖ ^ m + ‖w‖ ^ m) / 2) := by ring
              have h2 : c * bergmanDist m α z w ^ 2 ≤ ((α * γ) / 2) * (‖z‖ ^ m + ‖w‖ ^ m) := by
                calc c * bergmanDist m α z w ^ 2
                    ≤ (α * γ / (m ^ 2 * α)) * (((m ^ 2 * α) / 2) * (‖z‖ ^ m + ‖w‖ ^ m)) :=
                      mul_le_mul hc_le hd_glob (sq_nonneg _) (by positivity)
                  _ = ((α * γ) / 2) * (‖z‖ ^ m + ‖w‖ ^ m) := by field_simp [hm2a.ne']
              have h1' := mul_le_mul_of_nonneg_left h1 hα.le
              linarith
            have hexp_ge1 : 1 ≤ Real.exp ((α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2) *
                Real.exp (-c * bergmanDist m α z w ^ 2) := by
              rw [← Real.exp_add]
              refine Real.one_le_exp ?_
              have hm2a : 0 < m ^ 2 * α := by positivity
              have h1 : c * bergmanDist m α z w ^ 2 ≤ ((α * γ) / 2) * (‖z‖ ^ m + ‖w‖ ^ m) := by
                calc c * bergmanDist m α z w ^ 2
                    ≤ (α * γ / (m ^ 2 * α)) * (((m ^ 2 * α) / 2) * (‖z‖ ^ m + ‖w‖ ^ m)) :=
                      mul_le_mul hc_le hd_glob (sq_nonneg _) (by positivity)
                  _ = ((α * γ) / 2) * (‖z‖ ^ m + ‖w‖ ^ m) := by field_simp [hm2a.ne']
              have h_nonneg : 0 ≤ (α / 2) * (1 - γ) * (‖z‖ ^ m + ‖w‖ ^ m) :=
                mul_nonneg (mul_nonneg (by positivity) (by linarith))
                  (by positivity [Real.rpow_nonneg hz_pos.le m, Real.rpow_nonneg hw_pos.le m])
              linarith
            exact norm_genFockKernel_le_of_phase_bd hm hα hC₀ hC_large1 hglob z w hphase_bd hexp_ge1
          · -- Backward sector r_sec < |ζ.arg|
            push Not at hsec
            exact (hback z w hz2 hw2 hsec).trans
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hC_back_le hratio_nn) (Real.exp_pos _).le)

end

end

end Papers.arxiv_2610_33937
