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

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Papers.arxiv_2610_33937.BerezinKernelDecay
public import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Basic

import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Normed.Operator.Compact.Basic

/-!
# Boundedness and Non-Compactness of the Berezin Transform (Section 4)

This module formalizes Section 4 (lines 637–781) of Alexander Borichev, Gérard Fantolini, and
El-Hassan Youssfi, *Berezin Transform Commutators* (`arXiv:2610.33937`):

1. **Berezin transform (`\eqref{berez}`, lines 621–626)**:
   `berezinTransform m α f z = ∫ w : ℂ, (berezinKernel m α z w : ℂ) * f w ∂volume`.
2. **Lemma 4.1 (`\label{lemij}`, lines 656–696)**:
   - `sup_integral_gaussian_bergman_lt_top`: uniform Schur-type integral bound for
     `exp(-c * d_α(z, w)^2) / (τ_α(z) * τ_α(w))` via intrinsic Bergman annuli `E_j(z)`.
   - `exists_integral_gaussian_bergman_tail_le`: uniform tail decay on `{w | M < d_α(z, w)}`
     as `M → ∞`.
3. **Proposition 4.1 (`\label{bdd:Ber}`, lines 641–699)**:
   - `berezinTransformCLM`, `coeFn_berezinTransformCLM`, `norm_berezinTransformCLM_le`:
     boundedness of the Berezin transform on `L²(ℂ, dA)` for `2 ≤ m` and `0 < α` via Schur's test.
4. **Berezin commutator & Proposition 4.2 (lines 703–781)**:
   - `berezinCommutator`: `B_α B_β - B_β B_α` on `L²(ℂ, dA)`.
   - `not_isCompactOperator_berezinTransformCLM`: non-compactness of `B_α` on `L²(ℂ, dA)` for
     `2 < m` and `0 < α`, proved via normalized indicators of disjoint Bergman balls
     `D_α(a_n, 1/2)`.

## Main declarations

- `Papers.arxiv_2610_33937.berezinTransform`
- `Papers.arxiv_2610_33937.berezinTransform_def`
- `Papers.arxiv_2610_33937.sup_integral_gaussian_bergman_lt_top`
- `Papers.arxiv_2610_33937.exists_integral_gaussian_bergman_tail_le`
- `Papers.arxiv_2610_33937.berezinTransformCLM`
- `Papers.arxiv_2610_33937.coeFn_berezinTransformCLM`
- `Papers.arxiv_2610_33937.norm_berezinTransformCLM_le`
- `Papers.arxiv_2610_33937.berezinCommutator`
- `Papers.arxiv_2610_33937.berezinCommutator_def`
- `Papers.arxiv_2610_33937.not_isCompactOperator_berezinTransformCLM`

## Source correspondence

From `BFY2-l.tex` (`arXiv:2610.33937`):

- Lemma 4.1 (`\label{lemij}`, lines 656–696): `sup_integral_gaussian_bergman_lt_top`,
  `exists_integral_gaussian_bergman_tail_le`.
- Proposition 4.1 (`\label{bdd:Ber}`, lines 641–699): `berezinTransformCLM`,
  `coeFn_berezinTransformCLM`, `norm_berezinTransformCLM_le`.
- Proposition 4.2 (lines 703–781): `not_isCompactOperator_berezinTransformCLM`.
-/

namespace Papers.arxiv_2610_33937

noncomputable section

open scoped Topology ENNReal NNReal
open Filter Function MeasureTheory Set

/-! ### 1. Berezin Transform Definition -/

public section

/-- The Berezin transform `(ℬ_α f)(z) = ∫_ℂ B_α(z, w) f(w) dA(w)` acting on `f : ℂ → ℂ`. -/
def berezinTransform (m α : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∫ w : ℂ, (berezinKernel m α z w : ℂ) * f w ∂volume

/-- Definitional unfolding of `berezinTransform`. -/
theorem berezinTransform_def (m α : ℝ) (f : ℂ → ℂ) (z : ℂ) :
    berezinTransform m α f z = ∫ w : ℂ, (berezinKernel m α z w : ℂ) * f w ∂volume := by
  rw [berezinTransform]

end

/-! ### 2. Lemma 4.1 (`\label{lemij}`): Intrinsic Annulus Kernel Bounds -/

private lemma inv_intrinsicScale_eq (m α : ℝ) (z : ℂ) :
    (intrinsicScale m α z)⁻¹ = ((m * Real.sqrt α) / 2) * (max 1 ‖z‖) ^ (m / 2 - 1) := by
  rw [intrinsicScale_def]
  have hmax : 0 < max 1 ‖z‖ := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  rw [mul_inv, inv_div, ← Real.rpow_neg hmax.le]
  congr 2; ring

private lemma inv_intrinsicScale_of_one_le (m α : ℝ) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    (intrinsicScale m α z)⁻¹ = ((m * Real.sqrt α) / 2) * ‖z‖ ^ (m / 2 - 1) := by
  rw [inv_intrinsicScale_eq, max_eq_right hz]

private def gaussianBergmanKernel (m α c : ℝ) (z w : ℂ) : ℝ :=
  Real.exp (-c * bergmanDist m α z w ^ 2) / (intrinsicScale m α z * intrinsicScale m α w)

private lemma gaussianBergmanKernel_symm (m α c : ℝ) (z w : ℂ) :
    gaussianBergmanKernel m α c z w = gaussianBergmanKernel m α c w z := by
  unfold gaussianBergmanKernel
  rw [bergmanDist_symm, mul_comm (intrinsicScale m α z)]

private lemma gaussianBergmanKernel_nonneg {m α c : ℝ} (hm : 0 < m) (hα : 0 < α) (z w : ℂ) :
    0 ≤ gaussianBergmanKernel m α c z w := by
  unfold gaussianBergmanKernel
  positivity [intrinsicScale_pos hm hα z, intrinsicScale_pos hm hα w]

private lemma continuous_gaussianBergmanKernel {m α : ℝ} (hm : 2 < m) (hα : 0 < α) (c : ℝ)
    (z : ℂ) : Continuous (gaussianBergmanKernel m α c z) := by
  unfold gaussianBergmanKernel
  have hd : Continuous (fun w : ℂ ↦ bergmanDist m α z w) :=
    (bergmanDist_continuous hm hα).comp (continuous_const.prodMk continuous_id)
  have hs : Continuous (intrinsicScale m α) :=
    continuous_const.mul ((continuous_const.max continuous_norm).rpow_const fun _ ↦
      Or.inl (lt_of_lt_of_le zero_lt_one (le_max_left 1 _)).ne')
  have hden_ne : ∀ w : ℂ, intrinsicScale m α z * intrinsicScale m α w ≠ 0 := fun w ↦
    (mul_pos (intrinsicScale_pos (by linarith) hα z) (intrinsicScale_pos (by linarith) hα w)).ne'
  exact (Real.continuous_exp.comp (continuous_const.mul (hd.pow 2))).div
    (continuous_const.mul hs) hden_ne

private lemma bergmanDist_one_le_of_norm_le_one {m α : ℝ} (hm : 2 < m) (hα : 0 < α)
    {z : ℂ} (hz : ‖z‖ ≤ 1) : bergmanDist m α 1 z ≤ m * Real.sqrt α := by
  have hl := bergmanDist_line_le hm hα le_rfl (by norm_num : ‖(1 : ℂ)‖ ≤ 1) hz
  have hnorm : ‖z - 1‖ ≤ 2 := by
    calc ‖z - 1‖ ≤ ‖z‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := by simp [hz]
      _ = 2 := by norm_num
  have hA : 0 < (m * Real.sqrt α) / 2 := by positivity
  rw [Real.one_rpow, mul_one] at hl
  nlinarith [mul_le_mul_of_nonneg_left hnorm hA.le]

private def bergmanAnnulus (m α : ℝ) (z : ℂ) (j : ℕ) : Set ℂ :=
  {w : ℂ | (j : ℝ) ≤ bergmanDist m α z w ∧ bergmanDist m α z w < (j : ℝ) + 1}

private lemma measurableSet_bergmanAnnulus {m α : ℝ} (hm : 2 < m) (hα : 0 < α) (z : ℂ) (j : ℕ) :
    MeasurableSet (bergmanAnnulus m α z j) := by
  have hd : Continuous (fun w : ℂ ↦ bergmanDist m α z w) :=
    (bergmanDist_continuous hm hα).comp (continuous_const.prodMk continuous_id)
  exact (isClosed_le continuous_const hd).measurableSet.inter
    (isOpen_lt hd continuous_const).measurableSet

private lemma pairwise_disjoint_bergmanAnnulus (m α : ℝ) (z : ℂ) :
    Pairwise (Disjoint on bergmanAnnulus m α z) := by
  intro i j hij
  change Disjoint (bergmanAnnulus m α z i) (bergmanAnnulus m α z j)
  rw [Set.disjoint_left]
  intro w hwi hwj
  rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
  · have hle : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    linarith [hwi.2, hwj.1]
  · have hle : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
    linarith [hwj.2, hwi.1]

private lemma setOf_le_bergmanDist_eq_iUnion {m α : ℝ} (hm : 0 < m) (hα : 0 < α) (z : ℂ) (N : ℕ) :
    {w : ℂ | (N : ℝ) ≤ bergmanDist m α z w} = ⋃ k : ℕ, bergmanAnnulus m α z (N + k) := by
  ext w
  simp only [mem_ofPred_eq, mem_iUnion, bergmanAnnulus]
  constructor
  · intro hN
    have hd_nn : 0 ≤ bergmanDist m α z w := bergmanDist_nonneg hm hα z w
    let j : ℕ := Nat.floor (bergmanDist m α z w)
    have hNj : N ≤ j := Nat.le_floor hN
    refine ⟨j - N, ?_, ?_⟩
    · rw [Nat.add_sub_of_le hNj]; exact Nat.floor_le hd_nn
    · rw [Nat.add_sub_of_le hNj]; exact Nat.lt_floor_add_one (bergmanDist m α z w)
  · rintro ⟨k, hk1, _⟩
    have hle : (N : ℝ) ≤ ((N + k : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right N k
    linarith

private lemma bergmanBall_ne_top_of_one_le {m α : ℝ} (hm : 2 < m) (hα : 0 < α)
    {z : ℂ} (hz : 1 ≤ ‖z‖) {r : ℝ} (hr : 1 ≤ r) :
    volume (bergmanBall m α z r) ≠ ⊤ := by
  by_contra htop
  have hzero : volume.real (bergmanBall m α z r) = 0 := by simp [Measure.real, htop]
  have hmin_pos : 0 < min (‖z‖ ^ (2 - m) * r ^ 2) (r ^ (4 / m)) := by
    positivity [show 0 < ‖z‖ by linarith]
  obtain ⟨c₁_b, _, hc₁_b, _, hvol⟩ := volume_real_bergmanBall_asymp hm hα
  have hpos := (hvol z r hz hr).1
  nlinarith

private lemma bergmanAnnulus_volume_le {m α : ℝ} (hm : 2 < m) (hα : 0 < α) (c₂ : ℝ)
    (hvol : ∀ (z : ℂ) (r : ℝ), 1 ≤ ‖z‖ → 1 ≤ r →
      volume.real (bergmanBall m α z r) ≤ c₂ * min (‖z‖ ^ (2 - m) * r ^ 2) (r ^ (4 / m)))
    {z : ℂ} (hz : 1 ≤ ‖z‖) (j : ℕ) :
    volume.real (bergmanAnnulus m α z j) ≤
      c₂ * min (‖z‖ ^ (2 - m) * ((j : ℝ) + 1) ^ 2) (((j : ℝ) + 1) ^ (4 / m)) := by
  have hr : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have hsub : bergmanAnnulus m α z j ⊆ bergmanBall m α z ((j : ℝ) + 1) := by
    intro _ hw; rw [mem_bergmanBall_iff]; exact hw.2
  exact (measureReal_mono hsub (bergmanBall_ne_top_of_one_le hm hα hz hr)).trans
    (hvol z ((j : ℝ) + 1) hz hr)

private lemma exists_annulus_bound_of_one_le {m α c : ℝ} (hm : 2 < m) (hα : 0 < α) (hc : 0 < c) :
    ∃ (C_g r_g : ℝ), 0 < C_g ∧ 0 < r_g ∧ r_g < 1 ∧
      ∀ (z : ℂ) (N : ℕ), 1 ≤ ‖z‖ →
        ∫⁻ w in {w | (N : ℝ) ≤ bergmanDist m α z w},
          ENNReal.ofReal (gaussianBergmanKernel m α c z w) ∂volume ≤
            ENNReal.ofReal (C_g * r_g ^ N / (1 - r_g)) := by
  have hm0 : 0 < m := by linarith
  have hm2_nn : 0 ≤ m / 2 - 1 := by linarith
  obtain ⟨c₁_far, _, hc₁_far, _, hfar⟩ := bergmanDist_asymp_far_shell hm hα
  obtain ⟨c₁_b, c₂_ball, hc₁_b, hc₁₂, hvol⟩ := volume_real_bergmanBall_asymp hm hα
  have hc₂_ball : 0 < c₂_ball := lt_of_lt_of_le hc₁_b hc₁₂
  let A : ℝ := (m * Real.sqrt α) / 2
  have hA : 0 < A := by positivity
  let δ : ℝ := c₁_far / 4
  have hδ : 0 < δ := by positivity
  let K_norm : ℝ := max 2 ((1 / c₁_far) ^ (2 / m))
  have hK_norm : 1 ≤ K_norm := le_trans one_le_two (le_max_left 2 _)
  let K_far : ℝ := max ((2 : ℝ) ^ (m / 2 - 1) / δ) (1 / c₁_far)
  have hK_far : 0 < K_far := by positivity
  let C₁ : ℝ := A ^ 2 * K_norm ^ (m / 2 - 1) * c₂_ball
  let C₂ : ℝ := (A ^ 2 / δ) * K_far * c₂_ball
  let C₀ : ℝ := max C₁ C₂
  let p : ℝ := 2 + 4 / m
  have hp : 0 < p := by positivity
  have hC₁ : 0 < C₁ :=
    mul_pos (mul_pos (sq_pos_of_pos hA) (Real.rpow_pos_of_pos (by linarith) _)) hc₂_ball
  have hC₂ : 0 < C₂ := mul_pos (mul_pos (div_pos (sq_pos_of_pos hA) hδ) hK_far) hc₂_ball
  have hC₀ : 0 < C₀ := lt_of_lt_of_le hC₁ (le_max_left C₁ C₂)
  have hann : ∀ (z : ℂ) (j : ℕ), 1 ≤ ‖z‖ →
      ∫⁻ w in bergmanAnnulus m α z j, ENNReal.ofReal (gaussianBergmanKernel m α c z w) ∂volume ≤
        ENNReal.ofReal (C₀ * Real.exp (-c * (j : ℝ) ^ 2) * ((j : ℝ) + 1) ^ p) := by
    intro z j hz
    have hj_nn : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hj1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith
    have hz_pos : 0 < ‖z‖ := by linarith
    have hvol_j := bergmanAnnulus_volume_le hm hα c₂_ball
      (fun z' r hz' hr ↦ (hvol z' r hz' hr).2) hz j
    have hinv_z : (intrinsicScale m α z)⁻¹ = A * ‖z‖ ^ (m / 2 - 1) :=
      inv_intrinsicScale_of_one_le m α hz
    have hinv_z_nn : 0 ≤ (intrinsicScale m α z)⁻¹ :=
      inv_nonneg.mpr (intrinsicScale_pos hm0 hα z).le
    have hrpow_le : ∀ q : ℝ, q ≤ p → ((j : ℝ) + 1) ^ q ≤ ((j : ℝ) + 1) ^ p := fun _ hq ↦
      Real.rpow_le_rpow_of_exponent_le hj1 hq
    have hpt : ∀ w ∈ bergmanAnnulus m α z j,
        gaussianBergmanKernel m α c z w * volume.real (bergmanAnnulus m α z j) ≤
          C₀ * Real.exp (-c * (j : ℝ) ^ 2) * ((j : ℝ) + 1) ^ p := by
      intro w hw
      have hinv_w_nn : 0 ≤ (intrinsicScale m α w)⁻¹ :=
        inv_nonneg.mpr (intrinsicScale_pos hm0 hα w).le
      have hexp_j : Real.exp (-c * bergmanDist m α z w ^ 2) ≤ Real.exp (-c * (j : ℝ) ^ 2) := by
        refine Real.exp_le_exp.mpr ?_
        have hsq : (j : ℝ) ^ 2 ≤ bergmanDist m α z w ^ 2 :=
          sq_le_sq.mpr (by
            rw [abs_of_nonneg hj_nn, abs_of_nonneg (bergmanDist_nonneg hm0 hα z w)]; exact hw.1)
        nlinarith
      by_cases hnear : (j : ℝ) ≤ δ * ‖z‖ ^ (m / 2)
      · have hw_le : ‖w‖ ≤ K_norm * ‖z‖ := by
          by_cases hw2 : ‖w‖ ≤ 2 * ‖z‖
          · exact hw2.trans (mul_le_mul_of_nonneg_right (le_max_left 2 _) hz_pos.le)
          · push Not at hw2
            have hw1 : 1 ≤ ‖w‖ := by linarith
            have hfar_w := (hfar z w hz hw1 (by
              rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith)).1
            rcases eq_or_ne j 0 with rfl | hj0
            · have hw_lt1 : bergmanDist m α z w < 1 := by
                have h2 := hw.2; rw [Nat.cast_zero, zero_add] at h2; exact h2
              have hwm : ‖w‖ ^ (m / 2) < 1 / c₁_far := by
                rw [lt_div_iff₀' hc₁_far]
                have : 0 ≤ ‖z‖ ^ (m / 2) := by positivity
                nlinarith
              have hwm2 : ‖w‖ ≤ (1 / c₁_far) ^ (2 / m) := by
                have h1 := Real.rpow_le_rpow (by positivity) hwm.le (by positivity : 0 ≤ 2 / m)
                rw [← Real.rpow_mul (norm_nonneg w),
                  show (m / 2) * (2 / m) = 1 by field_simp [hm0.ne'], Real.rpow_one] at h1
                exact h1
              calc ‖w‖ ≤ (1 / c₁_far) ^ (2 / m) := hwm2
                _ ≤ K_norm * 1 := by rw [mul_one]; exact le_max_right _ _
                _ ≤ K_norm * ‖z‖ := mul_le_mul_of_nonneg_left hz (by positivity)
            · have hj_ge1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj0
              have : 0 < ‖z‖ ^ (m / 2) := by positivity
              have : 0 ≤ ‖w‖ ^ (m / 2) := by positivity
              dsimp only [δ] at hnear; nlinarith [hw.2]
        have hinv_w : (intrinsicScale m α w)⁻¹ ≤
            K_norm ^ (m / 2 - 1) * (intrinsicScale m α z)⁻¹ := by
          rw [inv_intrinsicScale_eq, hinv_z]
          have hmax_pos : 0 < max 1 ‖w‖ := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
          have hrp : (max 1 ‖w‖) ^ (m / 2 - 1) ≤ (K_norm * ‖z‖) ^ (m / 2 - 1) :=
            Real.rpow_le_rpow hmax_pos.le
              (max_le (one_le_mul_of_one_le_of_one_le hK_norm hz) hw_le) hm2_nn
          rw [Real.mul_rpow (by positivity) hz_pos.le] at hrp
          calc A * (max 1 ‖w‖) ^ (m / 2 - 1)
              ≤ A * (K_norm ^ (m / 2 - 1) * ‖z‖ ^ (m / 2 - 1)) :=
                mul_le_mul_of_nonneg_left hrp hA.le
            _ = K_norm ^ (m / 2 - 1) * (A * ‖z‖ ^ (m / 2 - 1)) := by ring
        have hvol_near : volume.real (bergmanAnnulus m α z j) ≤
            c₂_ball * (‖z‖ ^ (2 - m) * ((j : ℝ) + 1) ^ 2) :=
          hvol_j.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hc₂_ball.le)
        have hz_cancel : ‖z‖ ^ (m / 2 - 1) * ‖z‖ ^ (m / 2 - 1) * ‖z‖ ^ (2 - m) = 1 := by
          rw [← Real.rpow_add hz_pos, ← Real.rpow_add hz_pos]
          convert Real.rpow_zero ‖z‖ using 2; ring
        have hker_le : gaussianBergmanKernel m α c z w ≤
            Real.exp (-c * (j : ℝ) ^ 2) * (A ^ 2 * K_norm ^ (m / 2 - 1) *
              (‖z‖ ^ (m / 2 - 1) * ‖z‖ ^ (m / 2 - 1))) := by
          unfold gaussianBergmanKernel
          rw [div_eq_mul_inv, mul_inv]
          have h1 : (intrinsicScale m α z)⁻¹ * (intrinsicScale m α w)⁻¹ ≤
              A ^ 2 * K_norm ^ (m / 2 - 1) * (‖z‖ ^ (m / 2 - 1) * ‖z‖ ^ (m / 2 - 1)) := by
            calc (intrinsicScale m α z)⁻¹ * (intrinsicScale m α w)⁻¹
                ≤ (intrinsicScale m α z)⁻¹ * (K_norm ^ (m / 2 - 1) * (intrinsicScale m α z)⁻¹) :=
                  mul_le_mul_of_nonneg_left hinv_w hinv_z_nn
              _ = A ^ 2 * K_norm ^ (m / 2 - 1) * (‖z‖ ^ (m / 2 - 1) * ‖z‖ ^ (m / 2 - 1)) := by
                  rw [hinv_z]; ring
          exact mul_le_mul hexp_j h1 (mul_nonneg hinv_z_nn hinv_w_nn) (Real.exp_pos _).le
        calc gaussianBergmanKernel m α c z w * volume.real (bergmanAnnulus m α z j)
            ≤ (Real.exp (-c * (j : ℝ) ^ 2) * (A ^ 2 * K_norm ^ (m / 2 - 1) *
                (‖z‖ ^ (m / 2 - 1) * ‖z‖ ^ (m / 2 - 1)))) *
                (c₂_ball * (‖z‖ ^ (2 - m) * ((j : ℝ) + 1) ^ 2)) :=
              mul_le_mul hker_le hvol_near measureReal_nonneg (by positivity)
          _ = C₁ * Real.exp (-c * (j : ℝ) ^ 2) * ((j : ℝ) + 1) ^ (2 : ℝ) *
                (‖z‖ ^ (m / 2 - 1) * ‖z‖ ^ (m / 2 - 1) * ‖z‖ ^ (2 - m)) := by
              dsimp only [C₁]; rw [Real.rpow_two]; ring
          _ ≤ C₀ * Real.exp (-c * (j : ℝ) ^ 2) * ((j : ℝ) + 1) ^ p := by
              rw [hz_cancel, mul_one]
              exact mul_le_mul
                (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) (Real.exp_pos _).le)
                (hrpow_le 2 (by dsimp only [p]; linarith [show 0 < 4 / m by positivity]))
                (Real.rpow_nonneg (by positivity) _) (mul_nonneg hC₀.le (Real.exp_pos _).le)
      · push Not at hnear
        have hinv_z_le : (intrinsicScale m α z)⁻¹ ≤ (A / δ) * ((j : ℝ) + 1) := by
          have hz_lt : ‖z‖ ^ (m / 2 - 1) ≤ (j : ℝ) / δ :=
            (Real.rpow_le_rpow_of_exponent_le hz (by linarith)).trans
              ((lt_div_iff₀' hδ).mpr hnear).le
          rw [hinv_z]
          calc A * ‖z‖ ^ (m / 2 - 1) ≤ A * ((j : ℝ) / δ) := mul_le_mul_of_nonneg_left hz_lt hA.le
            _ = (A / δ) * (j : ℝ) := by ring
            _ ≤ (A / δ) * ((j : ℝ) + 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have hinv_w_le : (intrinsicScale m α w)⁻¹ ≤ A * K_far * ((j : ℝ) + 1) := by
          rw [inv_intrinsicScale_eq]
          have hmax_pos : 0 < max 1 ‖w‖ := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
          have hmax_rp : (max 1 ‖w‖) ^ (m / 2 - 1) ≤ K_far * ((j : ℝ) + 1) := by
            by_cases hw2 : ‖w‖ ≤ 2 * ‖z‖
            · have h1 : (max 1 ‖w‖) ^ (m / 2 - 1) ≤ (2 : ℝ) ^ (m / 2 - 1) * ‖z‖ ^ (m / 2) := by
                calc (max 1 ‖w‖) ^ (m / 2 - 1) ≤ (2 * ‖z‖) ^ (m / 2 - 1) :=
                      Real.rpow_le_rpow hmax_pos.le (max_le (by linarith) hw2) hm2_nn
                  _ = (2 : ℝ) ^ (m / 2 - 1) * ‖z‖ ^ (m / 2 - 1) :=
                      Real.mul_rpow (by norm_num) hz_pos.le
                  _ ≤ (2 : ℝ) ^ (m / 2 - 1) * ‖z‖ ^ (m / 2) :=
                      mul_le_mul_of_nonneg_left
                        (Real.rpow_le_rpow_of_exponent_le hz (by linarith)) (by positivity)
              have h2 : ‖z‖ ^ (m / 2) ≤ ((j : ℝ) + 1) / δ :=
                ((lt_div_iff₀' hδ).mpr hnear).le.trans
                  (div_le_div_of_nonneg_right (by linarith) hδ.le)
              calc (max 1 ‖w‖) ^ (m / 2 - 1)
                  ≤ (2 : ℝ) ^ (m / 2 - 1) * (((j : ℝ) + 1) / δ) :=
                    h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
                _ = ((2 : ℝ) ^ (m / 2 - 1) / δ) * ((j : ℝ) + 1) := by ring
                _ ≤ K_far * ((j : ℝ) + 1) :=
                    mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
            · push Not at hw2
              have hw1 : 1 ≤ ‖w‖ := by linarith
              have hfar_w := (hfar z w hz hw1 (by
                rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith)).1
              have hwm : ‖w‖ ^ (m / 2) ≤ ((j : ℝ) + 1) / c₁_far := by
                rw [le_div_iff₀' hc₁_far]
                have : 0 ≤ ‖z‖ ^ (m / 2) := by positivity
                nlinarith [hw.2]
              calc (max 1 ‖w‖) ^ (m / 2 - 1) = ‖w‖ ^ (m / 2 - 1) := by rw [max_eq_right hw1]
                _ ≤ ‖w‖ ^ (m / 2) := Real.rpow_le_rpow_of_exponent_le hw1 (by linarith)
                _ ≤ ((j : ℝ) + 1) / c₁_far := hwm
                _ = (1 / c₁_far) * ((j : ℝ) + 1) := by ring
                _ ≤ K_far * ((j : ℝ) + 1) :=
                    mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
          calc A * (max 1 ‖w‖) ^ (m / 2 - 1) ≤ A * (K_far * ((j : ℝ) + 1)) :=
                mul_le_mul_of_nonneg_left hmax_rp hA.le
            _ = A * K_far * ((j : ℝ) + 1) := by ring
        have hvol_far : volume.real (bergmanAnnulus m α z j) ≤ c₂_ball * ((j : ℝ) + 1) ^ (4 / m) :=
          hvol_j.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hc₂_ball.le)
        have hker_le : gaussianBergmanKernel m α c z w ≤
            Real.exp (-c * (j : ℝ) ^ 2) * ((A ^ 2 / δ) * K_far * ((j : ℝ) + 1) ^ 2) := by
          unfold gaussianBergmanKernel
          rw [div_eq_mul_inv, mul_inv]
          have h1 : (intrinsicScale m α z)⁻¹ * (intrinsicScale m α w)⁻¹ ≤
              (A ^ 2 / δ) * K_far * ((j : ℝ) + 1) ^ 2 := by
            calc (intrinsicScale m α z)⁻¹ * (intrinsicScale m α w)⁻¹
                ≤ ((A / δ) * ((j : ℝ) + 1)) * (A * K_far * ((j : ℝ) + 1)) :=
                  mul_le_mul hinv_z_le hinv_w_le hinv_w_nn (by positivity)
              _ = (A ^ 2 / δ) * K_far * ((j : ℝ) + 1) ^ 2 := by ring
          exact mul_le_mul hexp_j h1 (mul_nonneg hinv_z_nn hinv_w_nn) (Real.exp_pos _).le
        have hrp_sum : ((j : ℝ) + 1) ^ 2 * ((j : ℝ) + 1) ^ (4 / m) = ((j : ℝ) + 1) ^ p := by
          rw [← Real.rpow_natCast ((j : ℝ) + 1) 2, ← Real.rpow_add (by positivity)]
          dsimp only [p]; congr 1
        calc gaussianBergmanKernel m α c z w * volume.real (bergmanAnnulus m α z j)
            ≤ (Real.exp (-c * (j : ℝ) ^ 2) * ((A ^ 2 / δ) * K_far * ((j : ℝ) + 1) ^ 2)) *
                (c₂_ball * ((j : ℝ) + 1) ^ (4 / m)) :=
              mul_le_mul hker_le hvol_far measureReal_nonneg (by positivity)
          _ = C₂ * Real.exp (-c * (j : ℝ) ^ 2) * (((j : ℝ) + 1) ^ 2 * ((j : ℝ) + 1) ^ (4 / m)) := by
              dsimp only [C₂]; ring
          _ ≤ C₀ * Real.exp (-c * (j : ℝ) ^ 2) * ((j : ℝ) + 1) ^ p := by
              rw [hrp_sum]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) (Real.exp_pos _).le)
                (Real.rpow_nonneg (by positivity) _)
    let M_j : ℝ := C₀ * Real.exp (-c * (j : ℝ) ^ 2) * ((j : ℝ) + 1) ^ p /
      volume.real (bergmanAnnulus m α z j)
    by_cases hv0 : volume.real (bergmanAnnulus m α z j) = 0
    · have hv_eq : volume (bergmanAnnulus m α z j) = 0 := by
        have hfin : volume (bergmanAnnulus m α z j) ≠ ⊤ :=
          ne_top_of_le_ne_top (bergmanBall_ne_top_of_one_le hm hα hz hj1)
            (measure_mono fun _ hw ↦ by rw [mem_bergmanBall_iff]; exact hw.2)
        exact ((ENNReal.toReal_eq_zero_iff _).mp hv0).resolve_right hfin
      rw [Measure.restrict_eq_zero.mpr hv_eq, lintegral_zero_measure]
      exact zero_le
    · have hv_pos : 0 < volume.real (bergmanAnnulus m α z j) :=
        lt_of_le_of_ne measureReal_nonneg (Ne.symm hv0)
      have hv_ne_top : volume (bergmanAnnulus m α z j) ≠ ⊤ := by
        intro htop; simp [Measure.real, htop] at hv0
      have hMj_nn : 0 ≤ M_j :=
        div_nonneg (mul_nonneg (mul_nonneg hC₀.le (Real.exp_pos _).le)
          (Real.rpow_nonneg (by positivity) _)) hv_pos.le
      calc ∫⁻ w in bergmanAnnulus m α z j,
              ENNReal.ofReal (gaussianBergmanKernel m α c z w) ∂volume
          ≤ ∫⁻ _ in bergmanAnnulus m α z j, ENNReal.ofReal M_j ∂volume :=
            setLIntegral_mono' (measurableSet_bergmanAnnulus hm hα z j) fun w hw ↦
              ENNReal.ofReal_le_ofReal ((le_div_iff₀ hv_pos).mpr (hpt w hw))
        _ = ENNReal.ofReal M_j * volume (bergmanAnnulus m α z j) := by simp
        _ = ENNReal.ofReal (M_j * volume.real (bergmanAnnulus m α z j)) := by
            rw [Measure.real, ENNReal.ofReal_mul hMj_nn, ENNReal.ofReal_toReal hv_ne_top]
        _ = ENNReal.ofReal (C₀ * Real.exp (-c * (j : ℝ) ^ 2) * ((j : ℝ) + 1) ^ p) := by
            dsimp only [M_j]; rw [div_mul_cancel₀ _ hv0]
  let K_p : ℝ := (p + c / 2) ^ 2 / (4 * c)
  let C_g : ℝ := C₀ * Real.exp K_p
  let r_g : ℝ := Real.exp (-c / 2)
  refine ⟨C_g, r_g, by positivity, Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith), ?_⟩
  intro z N hz
  have hgeom_term : ∀ j : ℕ,
      ENNReal.ofReal (C₀ * Real.exp (-c * (j : ℝ) ^ 2) * ((j : ℝ) + 1) ^ p) ≤
        ENNReal.ofReal C_g * (ENNReal.ofReal r_g) ^ j := by
    intro j
    rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    let x : ℝ := (j : ℝ)
    have hx_nn : 0 ≤ x := Nat.cast_nonneg j
    have hxp : (x + 1) ^ p ≤ Real.exp (p * x) :=
      (Real.rpow_le_rpow (x := x + 1) (y := Real.exp x) (by linarith)
        (by linarith [Real.add_one_le_exp x]) hp.le).trans_eq
        (by rw [← Real.exp_mul, mul_comm])
    have hquad : -c * x ^ 2 + p * x ≤ -(c / 2) * x + K_p := by
      have hsq : 0 ≤ c * (x - (p + c / 2) / (2 * c)) ^ 2 := by positivity
      have hid : c * (x - (p + c / 2) / (2 * c)) ^ 2 =
          (-(c / 2) * x + K_p) - (-c * x ^ 2 + p * x) := by
        dsimp only [K_p]; field_simp [hc.ne']; ring
      linarith
    have hr_pow : r_g ^ j = Real.exp (-(c / 2) * x) := by
      dsimp only [r_g, x]; rw [← Real.exp_nat_mul]; congr 1; ring
    calc C₀ * Real.exp (-c * x ^ 2) * (x + 1) ^ p
        ≤ C₀ * Real.exp (-c * x ^ 2) * Real.exp (p * x) :=
          mul_le_mul_of_nonneg_left hxp (by positivity)
      _ = C₀ * Real.exp (-c * x ^ 2 + p * x) := by rw [mul_assoc, ← Real.exp_add]
      _ ≤ C₀ * Real.exp (-(c / 2) * x + K_p) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hquad) hC₀.le
      _ = C_g * r_g ^ j := by rw [hr_pow, Real.exp_add]; dsimp only [C_g]; ring
  have hsum_enn :
      (∑' k : ℕ, ENNReal.ofReal C_g * (ENNReal.ofReal r_g) ^ (N + k)) =
        ENNReal.ofReal (C_g * r_g ^ N / (1 - r_g)) := by
    have hr_nn : 0 ≤ r_g := Real.exp_pos _ |>.le
    have hr_lt1 : r_g < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    calc (∑' k : ℕ, ENNReal.ofReal C_g * (ENNReal.ofReal r_g) ^ (N + k))
        = (ENNReal.ofReal C_g * (ENNReal.ofReal r_g) ^ N) * ∑' k : ℕ, (ENNReal.ofReal r_g) ^ k := by
          rw [← ENNReal.tsum_mul_left]; congr 1; ext k; rw [pow_add, mul_assoc]
      _ = (ENNReal.ofReal C_g * (ENNReal.ofReal r_g) ^ N) * (1 - ENNReal.ofReal r_g)⁻¹ := by
          rw [ENNReal.tsum_geometric]
      _ = ENNReal.ofReal (C_g * r_g ^ N / (1 - r_g)) := by
          rw [← ENNReal.ofReal_pow hr_nn, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hr_nn,
            ← ENNReal.ofReal_inv_of_pos (show 0 < 1 - r_g by linarith),
            ← ENNReal.ofReal_mul (by positivity), div_eq_mul_inv]
  rw [setOf_le_bergmanDist_eq_iUnion hm0 hα z N,
    lintegral_iUnion (fun k ↦ measurableSet_bergmanAnnulus hm hα z (N + k))
      (fun i j hij ↦ pairwise_disjoint_bergmanAnnulus m α z (by omega : N + i ≠ N + j))]
  calc (∑' k : ℕ, ∫⁻ w in bergmanAnnulus m α z (N + k),
          ENNReal.ofReal (gaussianBergmanKernel m α c z w) ∂volume)
      ≤ ∑' k : ℕ, ENNReal.ofReal (C₀ * Real.exp (-c * ((N + k : ℕ) : ℝ) ^ 2) *
          (((N + k : ℕ) : ℝ) + 1) ^ p) :=
        tsum_le_tsum fun k ↦ hann z (N + k) hz
    _ ≤ ∑' k : ℕ, ENNReal.ofReal C_g * (ENNReal.ofReal r_g) ^ (N + k) :=
        tsum_le_tsum fun k ↦ hgeom_term (N + k)
    _ = ENNReal.ofReal (C_g * r_g ^ N / (1 - r_g)) := hsum_enn

private lemma exists_annulus_bound_all {m α c : ℝ} (hm : 2 < m) (hα : 0 < α) (hc : 0 < c) :
    ∃ (C_all r_all : ℝ), 0 < C_all ∧ 0 < r_all ∧ r_all < 1 ∧
      ∀ (z : ℂ) (N : ℕ),
        ∫⁻ w in {w | (N : ℝ) ≤ bergmanDist m α z w},
          ENNReal.ofReal (gaussianBergmanKernel m α c z w) ∂volume ≤
            ENNReal.ofReal (C_all * r_all ^ N / (1 - r_all)) := by
  have hm0 : 0 < m := by linarith
  obtain ⟨C_half, r_half, hC_half, hr_pos, hr_lt1, hhalf⟩ :=
    exists_annulus_bound_of_one_le hm hα (half_pos hc)
  let B₀ : ℝ := m * Real.sqrt α
  let K₀ : ℕ := Nat.ceil B₀
  have hB₀_K₀ : B₀ ≤ (K₀ : ℝ) := Nat.le_ceil B₀
  let C_shift : ℝ := C_half * Real.exp (c * B₀ ^ 2)
  let C_all : ℝ := C_shift * r_half ^ (-(K₀ : ℝ))
  have hC_shift : 0 < C_shift := by positivity
  have hC_all : 0 < C_all := by positivity
  refine ⟨C_all, r_half, hC_all, hr_pos, hr_lt1, fun z N ↦ ?_⟩
  have h1r : 0 < 1 - r_half := by linarith
  let z₁ : ℂ := if 1 ≤ ‖z‖ then z else 1
  have hz₁ : 1 ≤ ‖z₁‖ := by
    dsimp only [z₁]; split_ifs with hz
    · exact hz
    · norm_num
  have hd_z1 : bergmanDist m α z₁ z ≤ B₀ := by
    dsimp only [z₁]; split_ifs with hz
    · rw [bergmanDist_self hm0 hα]; positivity
    · exact bergmanDist_one_le_of_norm_le_one hm hα (not_le.mp hz).le
  have hsc_eq : intrinsicScale m α z = intrinsicScale m α z₁ := by
    dsimp only [z₁]; split_ifs with hz
    · rfl
    · rw [intrinsicScale_def, intrinsicScale_def,
        max_eq_left (not_le.mp hz).le, max_eq_left (by norm_num)]
  have hker : ∀ w : ℂ, gaussianBergmanKernel m α c z w ≤
      Real.exp (c * B₀ ^ 2) * gaussianBergmanKernel m α (c / 2) z₁ w := by
    intro w
    have hd1 : bergmanDist m α z₁ w ≤ bergmanDist m α z w + B₀ := by
      have htri := bergmanDist_triangle hm0 hα z₁ z w; linarith
    have hsq1 : bergmanDist m α z₁ w ^ 2 ≤ 2 * bergmanDist m α z w ^ 2 + 2 * B₀ ^ 2 := by
      calc bergmanDist m α z₁ w ^ 2 ≤ (bergmanDist m α z w + B₀) ^ 2 :=
            sq_le_sq.mpr (by rw [abs_of_nonneg (bergmanDist_nonneg hm0 hα z₁ w),
              abs_of_nonneg (by positivity [bergmanDist_nonneg hm0 hα z w])]; exact hd1)
        _ ≤ 2 * bergmanDist m α z w ^ 2 + 2 * B₀ ^ 2 := by
            nlinarith [sq_nonneg (bergmanDist m α z w - B₀)]
    have hexp : Real.exp (-c * bergmanDist m α z w ^ 2) ≤
        Real.exp (c * B₀ ^ 2) * Real.exp (-(c / 2) * bergmanDist m α z₁ w ^ 2) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
    unfold gaussianBergmanKernel
    rw [hsc_eq, mul_div_assoc']
    exact div_le_div_of_nonneg_right hexp
      (mul_pos (intrinsicScale_pos hm0 hα z₁) (intrinsicScale_pos hm0 hα w)).le
  have hsub : {w : ℂ | (N : ℝ) ≤ bergmanDist m α z w} ⊆
      {w : ℂ | ((N - K₀ : ℕ) : ℝ) ≤ bergmanDist m α z₁ w} := by
    intro w hw
    have hw' : (N : ℝ) ≤ bergmanDist m α z w := hw
    change ((N - K₀ : ℕ) : ℝ) ≤ bergmanDist m α z₁ w
    by_cases hNK : K₀ ≤ N
    · have htri := bergmanDist_triangle hm0 hα z z₁ w
      rw [bergmanDist_symm m α z z₁] at htri
      rw [Nat.cast_sub hNK]; linarith
    · push Not at hNK
      rw [Nat.sub_eq_zero_of_le hNK.le, Nat.cast_zero]
      exact bergmanDist_nonneg hm0 hα z₁ w
  have hmeas_rhs : Measurable (fun w ↦
      ENNReal.ofReal (Real.exp (c * B₀ ^ 2) * gaussianBergmanKernel m α (c / 2) z₁ w)) :=
    (continuous_const.mul
      (continuous_gaussianBergmanKernel hm hα (c / 2) z₁)).measurable.ennreal_ofReal
  have hr_pow_le : r_half ^ (N - K₀) ≤ r_half ^ (-(K₀ : ℝ)) * r_half ^ N := by
    by_cases hNK : K₀ ≤ N
    · rw [← Real.rpow_natCast r_half (N - K₀), ← Real.rpow_natCast r_half N,
        ← Real.rpow_add hr_pos, Nat.cast_sub hNK]
      exact le_of_eq (by congr 1; ring)
    · push Not at hNK
      rw [Nat.sub_eq_zero_of_le hNK.le, pow_zero, ← Real.rpow_natCast r_half N,
        ← Real.rpow_add hr_pos]
      exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr_pos hr_lt1.le
        (by have : (N : ℝ) ≤ (K₀ : ℝ) := Nat.cast_le.mpr hNK.le; linarith)
  calc ∫⁻ w in {w | (N : ℝ) ≤ bergmanDist m α z w},
          ENNReal.ofReal (gaussianBergmanKernel m α c z w) ∂volume
      ≤ ∫⁻ w in {w | ((N - K₀ : ℕ) : ℝ) ≤ bergmanDist m α z₁ w},
          ENNReal.ofReal (Real.exp (c * B₀ ^ 2) *
            gaussianBergmanKernel m α (c / 2) z₁ w) ∂volume :=
        (lintegral_mono_set hsub).trans
          (setLIntegral_mono hmeas_rhs fun w _ ↦ ENNReal.ofReal_le_ofReal (hker w))
    _ = ENNReal.ofReal (Real.exp (c * B₀ ^ 2)) *
          ∫⁻ w in {w | ((N - K₀ : ℕ) : ℝ) ≤ bergmanDist m α z₁ w},
            ENNReal.ofReal (gaussianBergmanKernel m α (c / 2) z₁ w) ∂volume := by
        simp_rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
        exact lintegral_const_mul _
          (continuous_gaussianBergmanKernel hm hα (c / 2) z₁).measurable.ennreal_ofReal
    _ ≤ ENNReal.ofReal (Real.exp (c * B₀ ^ 2)) *
          ENNReal.ofReal (C_half * r_half ^ (N - K₀) / (1 - r_half)) :=
        mul_le_mul_of_nonneg_left (hhalf z₁ (N - K₀) hz₁) (by positivity)
    _ = ENNReal.ofReal (C_shift * r_half ^ (N - K₀) / (1 - r_half)) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]; dsimp only [C_shift]; ring_nf
    _ ≤ ENNReal.ofReal (C_all * r_half ^ N / (1 - r_half)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        calc C_shift * r_half ^ (N - K₀) / (1 - r_half)
            = (C_shift / (1 - r_half)) * r_half ^ (N - K₀) := by ring
          _ ≤ (C_shift / (1 - r_half)) * (r_half ^ (-(K₀ : ℝ)) * r_half ^ N) :=
              mul_le_mul_of_nonneg_left hr_pow_le (by positivity)
          _ = C_all * r_half ^ N / (1 - r_half) := by dsimp only [C_all]; ring

private lemma integrable_gaussianBergmanKernel {m α c : ℝ} (hm : 2 < m) (hα : 0 < α) (hc : 0 < c)
    (z : ℂ) : Integrable (gaussianBergmanKernel m α c z) volume := by
  have hm0 : 0 < m := by linarith
  obtain ⟨C_all, r_all, hC_all, hr_pos, hr_lt1, hall⟩ := exists_annulus_bound_all hm hα hc
  have huniv : {w : ℂ | ((0 : ℕ) : ℝ) ≤ bergmanDist m α z w} = Set.univ := by
    ext w; simp [bergmanDist_nonneg hm0 hα z w]
  have h0 := hall z 0
  rw [huniv, setLIntegral_univ] at h0
  refine ⟨(continuous_gaussianBergmanKernel hm hα c z).aestronglyMeasurable, ?_⟩
  have hnorm : (fun w ↦ ‖gaussianBergmanKernel m α c z w‖ₑ) =
      fun w ↦ ENNReal.ofReal (gaussianBergmanKernel m α c z w) := by
    ext w; rw [Real.eNorm_eq_ofReal (gaussianBergmanKernel_nonneg hm0 hα z w)]
  rw [hasFiniteIntegral_iff_eNorm, hnorm]
  exact h0.trans_lt ENNReal.ofReal_lt_top

public section

/-- **Lemma 4.1 (`\label{lemij}`)**: uniform Schur-type integral bound
`sup_{z ∈ ℂ} ∫_ℂ exp(-c d_α(z, w)^2) / (τ_α(z) τ_α(w)) dA(w) < ∞`
for `2 < m`, `0 < α`, and `0 < c`. -/
theorem sup_integral_gaussian_bergman_lt_top {m α c : ℝ} (hm : 2 < m) (hα : 0 < α) (hc : 0 < c) :
    ∃ C > 0, ∀ z : ℂ,
      ∫ w : ℂ, Real.exp (-c * bergmanDist m α z w ^ 2) /
        (intrinsicScale m α z * intrinsicScale m α w) ∂volume ≤ C := by
  have hm0 : 0 < m := by linarith
  obtain ⟨C_all, r_all, hC_all, hr_pos, hr_lt1, hall⟩ := exists_annulus_bound_all hm hα hc
  have h1r : 0 < 1 - r_all := by linarith
  refine ⟨C_all / (1 - r_all), by positivity, fun z ↦ ?_⟩
  change ∫ w : ℂ, gaussianBergmanKernel m α c z w ∂volume ≤ C_all / (1 - r_all)
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
    ofReal_integral_eq_lintegral_ofReal (integrable_gaussianBergmanKernel hm hα hc z)
      (ae_of_all _ fun w ↦ gaussianBergmanKernel_nonneg hm0 hα z w)]
  have huniv : {w : ℂ | ((0 : ℕ) : ℝ) ≤ bergmanDist m α z w} = Set.univ := by
    ext w; simp [bergmanDist_nonneg hm0 hα z w]
  have h0 := hall z 0
  rw [huniv, setLIntegral_univ, pow_zero, mul_one] at h0
  exact h0

/-- Uniform outer-annulus tail decay for the Gaussian Bergman kernel: for every `ε > 0`, there
exists `M₀ > 0` such that `∫_{d_α(z, w) > M} exp(-c d_α(z, w)^2) / (τ_α(z) τ_α(w)) dA(w) ≤ ε`
uniformly for all `M ≥ M₀` and all `z : ℂ`. -/
theorem exists_integral_gaussian_bergman_tail_le {m α c : ℝ} (hm : 2 < m) (hα : 0 < α)
    (hc : 0 < c) : ∀ ε > 0, ∃ M₀ > 0, ∀ M ≥ M₀, ∀ z : ℂ,
      ∫ w : ℂ, Set.indicator {w | M < bergmanDist m α z w}
        (fun w ↦ Real.exp (-c * bergmanDist m α z w ^ 2) /
          (intrinsicScale m α z * intrinsicScale m α w)) w ∂volume ≤ ε := by
  have hm0 : 0 < m := by linarith
  obtain ⟨C_all, r_all, hC_all, hr_pos, hr_lt1, hall⟩ := exists_annulus_bound_all hm hα hc
  intro ε hε
  have h1r : 0 < 1 - r_all := by linarith
  have htend : Tendsto (fun N : ℕ ↦ C_all * r_all ^ N / (1 - r_all)) atTop (𝓝 0) := by
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_lt1
    simpa only [mul_zero, zero_div] using ((tendsto_const_nhds (x := C_all)).mul hpow).div_const _
  obtain ⟨N, hN⟩ := eventually_atTop.mp (htend.eventually (ge_mem_nhds hε))
  let M₀ : ℝ := (N : ℝ) + 1
  refine ⟨M₀, by dsimp only [M₀]; positivity, fun M hM z ↦ ?_⟩
  let S : Set ℂ := {w : ℂ | M < bergmanDist m α z w}
  have hS_meas : MeasurableSet S := by
    have hd : Continuous (fun w : ℂ ↦ bergmanDist m α z w) :=
      (bergmanDist_continuous hm hα).comp (continuous_const.prodMk continuous_id)
    exact (isOpen_lt continuous_const hd).measurableSet
  have hsub : S ⊆ {w : ℂ | (N : ℝ) ≤ bergmanDist m α z w} := fun w hw ↦ by
    change M < bergmanDist m α z w at hw
    change (N : ℝ) ≤ bergmanDist m α z w
    dsimp only [M₀] at hM; linarith
  change ∫ w : ℂ, S.indicator (gaussianBergmanKernel m α c z) w ∂volume ≤ ε
  rw [← ENNReal.ofReal_le_ofReal_iff hε.le,
    ofReal_integral_eq_lintegral_ofReal
      ((integrable_gaussianBergmanKernel hm hα hc z).indicator hS_meas)
      (ae_of_all _ fun w ↦ indicator_nonneg (fun w _ ↦ gaussianBergmanKernel_nonneg hm0 hα z w) w)]
  have hind_eq : (fun w ↦ ENNReal.ofReal (S.indicator (gaussianBergmanKernel m α c z) w)) =
      S.indicator (fun w ↦ ENNReal.ofReal (gaussianBergmanKernel m α c z w)) := by
    ext w; by_cases hw : w ∈ S <;> simp [hw]
  rw [hind_eq, lintegral_indicator hS_meas]
  exact ((lintegral_mono_set hsub).trans (hall z N)).trans (ENNReal.ofReal_le_ofReal (hN N le_rfl))

end

/-! ### 3. Proposition 4.1 (`\label{bdd:Ber}`): Boundedness on `L²(ℂ, dA)` -/

private def berezinOperatorKernel (m α : ℝ) (z w : ℂ) : ℂ →L[ℂ] ℂ :=
  (berezinKernel m α z w : ℂ) • ContinuousLinearMap.id ℂ ℂ

private lemma aestronglyMeasurable_berezinOperatorKernel {m α : ℝ} (hm : 0 < m) (hα : 0 < α) :
    AEStronglyMeasurable (Function.uncurry (berezinOperatorKernel m α)) (volume.prod volume) := by
  have hcont : Continuous (Function.uncurry (berezinOperatorKernel m α)) :=
    (Complex.continuous_ofReal.comp (berezinKernel_continuous hm hα)).smul continuous_const
  exact hcont.aestronglyMeasurable

private lemma enorm_berezinOperatorKernel {m α : ℝ} (hm : 0 < m) (hα : 0 < α) (z w : ℂ) :
    ‖berezinOperatorKernel m α z w‖ₑ = ENNReal.ofReal (berezinKernel m α z w) := by
  rw [berezinOperatorKernel, eNorm_eq_nnNorm, nnNorm_smul, ContinuousLinearMap.nnNorm_id,
    mul_one, Complex.nnNorm_real, Real.nnNorm_of_nonneg (berezinKernel_nonneg hm hα z w),
    ENNReal.ofReal_eq_coe_nnreal (berezinKernel_nonneg hm hα z w)]

private lemma exists_berezinKernel_row_col_bound {m α : ℝ} (hm : 2 ≤ m) (hα : 0 < α) :
    ∃ C : ℝ≥0, 0 < C ∧
      (∀ z : ℂ, ∫⁻ w : ℂ, ‖berezinOperatorKernel m α z w‖ₑ ∂volume ≤ C) ∧
      (∀ w : ℂ, ∫⁻ z : ℂ, ‖berezinOperatorKernel m α z w‖ₑ ∂volume ≤ C) := by
  have hm0 : 0 < m := by linarith
  rcases eq_or_lt_of_le hm with rfl | hm2
  · refine ⟨1, zero_lt_one, fun z ↦ ?_, fun w ↦ ?_⟩
    · simp_rw [enorm_berezinOperatorKernel hm0 hα]
      rw [← ofReal_integral_eq_lintegral_ofReal (integrable_berezinKernel_right hm0 hα z)
        (ae_of_all _ fun w ↦ berezinKernel_nonneg hm0 hα z w),
        integral_berezinKernel_right hm0 hα z, ENNReal.ofReal_one, ENNReal.coe_one]
    · simp_rw [enorm_berezinOperatorKernel hm0 hα]
      have hsymm : (∫⁻ z : ℂ, ENNReal.ofReal (berezinKernel 2 α z w) ∂volume) =
          ∫⁻ z : ℂ, ENNReal.ofReal (berezinKernel 2 α w z) ∂volume := by
        congr 1 with z; rw [berezinKernel_two hα, berezinKernel_two hα, norm_sub_rev]
      rw [hsymm, ← ofReal_integral_eq_lintegral_ofReal (integrable_berezinKernel_right hm0 hα w)
        (ae_of_all _ fun z ↦ berezinKernel_nonneg hm0 hα w z),
        integral_berezinKernel_right hm0 hα w, ENNReal.ofReal_one, ENNReal.coe_one]
  · obtain ⟨C_k, hC_k, c_k, hc_k, hgauss⟩ := berezinKernel_le_gaussian hm2 hα
    obtain ⟨C_i, hC_i, hint_sup⟩ := sup_integral_gaussian_bergman_lt_top hm2 hα hc_k
    let C : ℝ≥0 := Real.toNNReal (C_k * C_i)
    have hgauss_int : ∀ x : ℂ,
        ∫⁻ y : ℂ, ENNReal.ofReal (C_k * gaussianBergmanKernel m α c_k x y) ∂volume ≤ C := by
      intro x
      calc ∫⁻ y : ℂ, ENNReal.ofReal (C_k * gaussianBergmanKernel m α c_k x y) ∂volume
          = ENNReal.ofReal (∫ y : ℂ, C_k * gaussianBergmanKernel m α c_k x y ∂volume) :=
            (ofReal_integral_eq_lintegral_ofReal
              ((integrable_gaussianBergmanKernel hm2 hα hc_k x).const_mul C_k)
              (ae_of_all _ fun y ↦ mul_nonneg hC_k.le
                (gaussianBergmanKernel_nonneg hm0 hα x y))).symm
        _ ≤ ENNReal.ofReal (C_k * C_i) := by
            rw [integral_const_mul]
            exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hint_sup x) hC_k.le)
        _ = C := by
            rw [← Real.coe_toNNReal (C_k * C_i) (by positivity), ENNReal.ofReal_coe_nnreal]
    refine ⟨C, Real.toNNReal_pos.mpr (mul_pos hC_k hC_i), fun z ↦ ?_, fun w ↦ ?_⟩
    · simp_rw [enorm_berezinOperatorKernel hm0 hα]
      exact (lintegral_mono fun w ↦ ENNReal.ofReal_le_ofReal (hgauss z w)).trans (hgauss_int z)
    · simp_rw [enorm_berezinOperatorKernel hm0 hα]
      refine (lintegral_mono fun z ↦ ENNReal.ofReal_le_ofReal ?_).trans (hgauss_int w)
      rw [gaussianBergmanKernel_symm]; exact hgauss z w

public section

/-- **Proposition 4.1 (`\label{bdd:Ber}`)**: the Berezin transform `ℬ_α` as a bounded linear
operator on `L²(ℂ, dA)` for `2 ≤ m` and `0 < α`. -/
def berezinTransformCLM (m α : ℝ) (hm : 2 ≤ m) (hα : 0 < α) :
    MeasureTheory.Lp ℂ 2 (volume : Measure ℂ) →L[ℂ]
      MeasureTheory.Lp ℂ 2 (volume : Measure ℂ) :=
  TauCeti.integralOperatorLp (berezinOperatorKernel m α) 2
    (aestronglyMeasurable_berezinOperatorKernel (by linarith) hα)
    (ae_of_all _ (exists_berezinKernel_row_col_bound hm hα).choose_spec.2.1)
    (ae_of_all _ (exists_berezinKernel_row_col_bound hm hα).choose_spec.2.2)

/-- Almost-everywhere evaluation of `berezinTransformCLM` agrees with the integral formula
`berezinTransform`. -/
theorem coeFn_berezinTransformCLM (m α : ℝ) (hm : 2 ≤ m) (hα : 0 < α)
    (u : MeasureTheory.Lp ℂ 2 (volume : Measure ℂ)) :
    berezinTransformCLM m α hm hα u =ᵐ[volume] berezinTransform m α u := by
  dsimp only [berezinTransformCLM]
  filter_upwards [TauCeti.coeFn_integralOperatorLp (K := berezinOperatorKernel m α) u] with z hz
  rw [hz, berezinTransform_def]
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
  simp [berezinOperatorKernel]

/-- **Proposition 4.1 (`\label{bdd:Ber}`)**: explicit Schur-test operator norm bound for
`berezinTransformCLM`. -/
theorem norm_berezinTransformCLM_le (m α : ℝ) (hm : 2 ≤ m) (hα : 0 < α) :
    ∃ C > 0, ‖berezinTransformCLM m α hm hα‖ ≤ C := by
  refine ⟨((exists_berezinKernel_row_col_bound hm hα).choose : ℝ),
    NNReal.coe_pos.mpr (exists_berezinKernel_row_col_bound hm hα).choose_spec.1, ?_⟩
  dsimp only [berezinTransformCLM]
  have h := TauCeti.norm_integralOperatorLp_le_max (p := (2 : ℝ≥0∞))
    (hK := aestronglyMeasurable_berezinOperatorKernel (by linarith) hα)
    (hA := ae_of_all _ (exists_berezinKernel_row_col_bound hm hα).choose_spec.2.1)
    (hB := ae_of_all _ (exists_berezinKernel_row_col_bound hm hα).choose_spec.2.2)
  simpa only [max_self] using h

/-! ### 4. Berezin Commutator & Proposition 4.2 (Non-Compactness) -/

/-- The Berezin transform commutator `𝒞_{α,β} = ℬ_α ℬ_β - ℬ_β ℬ_α` on `L²(ℂ, dA)`. -/
def berezinCommutator (m α β : ℝ) (hm : 2 ≤ m) (hα : 0 < α) (hβ : 0 < β) :
    MeasureTheory.Lp ℂ 2 (volume : Measure ℂ) →L[ℂ]
      MeasureTheory.Lp ℂ 2 (volume : Measure ℂ) :=
  (berezinTransformCLM m α hm hα).comp (berezinTransformCLM m β hm hβ) -
    (berezinTransformCLM m β hm hβ).comp (berezinTransformCLM m α hm hα)

/-- Definitional unfolding of `berezinCommutator`. -/
theorem berezinCommutator_def (m α β : ℝ) (hm : 2 ≤ m) (hα : 0 < α) (hβ : 0 < β) :
    berezinCommutator m α β hm hα hβ =
      (berezinTransformCLM m α hm hα).comp (berezinTransformCLM m β hm hβ) -
        (berezinTransformCLM m β hm hβ).comp (berezinTransformCLM m α hm hα) := by
  rw [berezinCommutator]

end

private lemma volume_real_bergmanBall_half_asymp {m α : ℝ} (hm : 2 < m) (hα : 0 < α) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ z : ℂ, 1 ≤ ‖z‖ →
        c₁ * ‖z‖ ^ (2 - m) ≤ volume.real (bergmanBall m α z (1 / 2)) ∧
          volume.real (bergmanBall m α z (1 / 2)) ≤ c₂ * ‖z‖ ^ (2 - m) := by
  obtain ⟨c₁_b, c₂_b, hc₁_b, hc₁₂, hvol⟩ := volume_real_bergmanBall_asymp hm hα
  have hc₂_pos : 0 < c₂_b := lt_of_lt_of_le hc₁_b hc₁₂
  let A : ℝ := (m * Real.sqrt α) / 2
  have hA : 0 < A := by positivity
  let η : ℝ := min (1 / 2 : ℝ) (1 / (4 * A * (3 / 2 : ℝ) ^ (m / 2 - 1)))
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  let c₁ : ℝ := Real.pi * η ^ 2
  let c₂ : ℝ := max c₁ c₂_b
  refine ⟨c₁, c₂, by positivity, le_max_left _ _, fun z hz ↦ ⟨?_, ?_⟩⟩
  · have hz_pos : 0 < ‖z‖ := by linarith
    let ρ : ℝ := η * ‖z‖ ^ (1 - m / 2)
    have hρ : 0 < ρ := by positivity
    have hsub : Metric.ball z ρ ⊆ bergmanBall m α z (1 / 2) := by
      intro w hw
      rw [Metric.mem_ball, dist_eq_norm] at hw; rw [mem_bergmanBall_iff]
      have hρ_le : ρ ≤ (1 / 2) * ‖z‖ := by
        have h1 : ‖z‖ ^ (1 - m / 2) ≤ ‖z‖ :=
          (Real.rpow_le_rpow_of_exponent_le hz (by linarith : 1 - m / 2 ≤ 1)).trans_eq
            (Real.rpow_one ‖z‖)
        have h2 : η ≤ 1 / 2 := min_le_left _ _
        dsimp only [ρ]; nlinarith
      have hw_norm : ‖w‖ ≤ (3 / 2 : ℝ) * ‖z‖ := by
        have htri : ‖w‖ ≤ ‖z‖ + ‖w - z‖ := by simpa using norm_add_le z (w - z)
        linarith
      have hline := bergmanDist_line_le hm hα (by linarith : 1 ≤ (3 / 2 : ℝ) * ‖z‖)
        (by linarith : ‖z‖ ≤ (3 / 2 : ℝ) * ‖z‖) hw_norm
      rw [Real.mul_rpow (by norm_num) hz_pos.le] at hline
      have hzinv : ‖z‖ ^ (m / 2 - 1) * ‖z‖ ^ (1 - m / 2) = 1 := by
        rw [← Real.rpow_add hz_pos]; ring_nf; exact Real.rpow_zero _
      have hη_prod : A * (3 / 2 : ℝ) ^ (m / 2 - 1) * η ≤ 1 / 4 := by
        have hden : 0 < 4 * A * (3 / 2 : ℝ) ^ (m / 2 - 1) := by positivity
        calc A * (3 / 2 : ℝ) ^ (m / 2 - 1) * η
            ≤ A * (3 / 2 : ℝ) ^ (m / 2 - 1) * (1 / (4 * A * (3 / 2 : ℝ) ^ (m / 2 - 1))) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
          _ = 1 / 4 := by field_simp [hden.ne']
      calc bergmanDist m α z w
          ≤ A * ((3 / 2 : ℝ) ^ (m / 2 - 1) * ‖z‖ ^ (m / 2 - 1)) * ‖w - z‖ := hline
        _ < A * ((3 / 2 : ℝ) ^ (m / 2 - 1) * ‖z‖ ^ (m / 2 - 1)) * ρ :=
            mul_lt_mul_of_pos_left hw (by positivity)
        _ = (A * (3 / 2 : ℝ) ^ (m / 2 - 1) * η) * (‖z‖ ^ (m / 2 - 1) * ‖z‖ ^ (1 - m / 2)) := by
            dsimp only [ρ]; ring
        _ ≤ (1 / 4) * 1 := by rw [hzinv]; exact mul_le_mul_of_nonneg_right hη_prod zero_le_one
        _ < 1 / 2 := by norm_num
    have hfin_ball : volume (bergmanBall m α z (1 / 2)) ≠ ⊤ :=
      ne_top_of_le_ne_top (bergmanBall_ne_top_of_one_le hm hα hz le_rfl)
        (measure_mono fun _ hw ↦ by rw [mem_bergmanBall_iff] at hw ⊢; linarith)
    have hm1 := measureReal_mono hsub hfin_ball
    rw [Measure.real, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hρ.le, ENNReal.coe_toReal, NNReal.coe_real_pi, mul_comm] at hm1
    have hρ_sq : ρ ^ 2 = η ^ 2 * ‖z‖ ^ (2 - m) := by
      dsimp only [ρ]
      rw [mul_pow, ← Real.rpow_natCast (‖z‖ ^ (1 - m / 2)) 2, ← Real.rpow_mul hz_pos.le,
        Nat.cast_ofNat]
      congr 2; ring
    rw [hρ_sq] at hm1
    calc c₁ * ‖z‖ ^ (2 - m) = Real.pi * (η ^ 2 * ‖z‖ ^ (2 - m)) := by dsimp only [c₁]; ring
      _ ≤ volume.real (bergmanBall m α z (1 / 2)) := hm1
  · have hsub : bergmanBall m α z (1 / 2) ⊆ bergmanBall m α z 1 := fun _ hw ↦ by
      rw [mem_bergmanBall_iff] at hw ⊢; linarith
    have hm2 := (measureReal_mono hsub (bergmanBall_ne_top_of_one_le hm hα hz le_rfl)).trans
      ((hvol z 1 hz le_rfl).2)
    have hmin_le : min (‖z‖ ^ (2 - m) * (1 : ℝ) ^ 2) ((1 : ℝ) ^ (4 / m)) ≤ ‖z‖ ^ (2 - m) :=
      (min_le_left _ _).trans_eq (by ring)
    calc volume.real (bergmanBall m α z (1 / 2))
        ≤ c₂_b * min (‖z‖ ^ (2 - m) * (1 : ℝ) ^ 2) ((1 : ℝ) ^ (4 / m)) := hm2
      _ ≤ c₂_b * ‖z‖ ^ (2 - m) := mul_le_mul_of_nonneg_left hmin_le hc₂_pos.le
      _ ≤ c₂ * ‖z‖ ^ (2 - m) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

private lemma toReal_eLpNorm_restrict_ge_of_ae_bound {D : Set ℂ} (hD : MeasurableSet D)
    {c : ℝ} (hc : 0 ≤ c) (f : MeasureTheory.Lp ℂ 2 (volume : Measure ℂ))
    (hf : ∀ᵐ z ∂volume, z ∈ D → c ≤ ‖f z‖) :
    c * volume.real D ^ (1 / 2 : ℝ) ≤ (eLpNorm f 2 (volume.restrict D)).toReal := by
  have he : eLpNorm (D.indicator (fun _ : ℂ ↦ (c : ℝ))) 2 volume ≤
      eLpNorm f 2 (volume.restrict D) := by
    rw [← eLpNorm_indicator_eq_eLpNorm_restrict hD.nullMeasurableSet]
    refine eLpNorm_mono_ae (p := 2) (μ := volume) (aestronglyMeasurable_const.indicator hD) ?_
    filter_upwards [hf] with z hz
    by_cases hmem : z ∈ D
    · simp [hmem, abs_of_nonneg hc, hz hmem]
    · simp [hmem]
  rw [eLpNorm_indicator_const hD.nullMeasurableSet (by norm_num) (by norm_num),
    Real.eNorm_eq_ofReal hc] at he
  have hfin_rhs : eLpNorm f 2 (volume.restrict D) ≠ ⊤ :=
    ne_of_lt ((eLpNorm_restrict_le _ _ _ _).trans_lt (Lp.eLpNorm_lt_top f))
  have htoReal := ENNReal.toReal_mono hfin_rhs he
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofNat] at htoReal
  simpa only [Measure.real, one_div] using htoReal

private lemma toReal_eLpNorm_restrict_le_of_ae_bound {D : Set ℂ} (hD : MeasurableSet D)
    (hfin : volume D ≠ ⊤) {c : ℝ} (hc : 0 ≤ c)
    (f : MeasureTheory.Lp ℂ 2 (volume : Measure ℂ))
    (hf : ∀ᵐ z ∂volume, z ∈ D → ‖f z‖ ≤ c) :
    (eLpNorm f 2 (volume.restrict D)).toReal ≤ c * volume.real D ^ (1 / 2 : ℝ) := by
  have he : eLpNorm f 2 (volume.restrict D) ≤
      eLpNorm (D.indicator (fun _ : ℂ ↦ (c : ℝ))) 2 volume := by
    rw [← eLpNorm_indicator_eq_eLpNorm_restrict hD.nullMeasurableSet]
    refine eLpNorm_mono_ae (p := 2) (μ := volume) ((Lp.aestronglyMeasurable f).indicator hD) ?_
    filter_upwards [hf] with z hz
    by_cases hmem : z ∈ D
    · simp [hmem, abs_of_nonneg hc, hz hmem]
    · simp [hmem]
  rw [eLpNorm_indicator_const hD.nullMeasurableSet (by norm_num) (by norm_num),
    Real.eNorm_eq_ofReal hc, one_div] at he
  have hfin_rhs : ENNReal.ofReal c * volume D ^ ((2 : ℝ≥0∞).toReal⁻¹) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hfin)
  have htoReal := ENNReal.toReal_mono hfin_rhs he
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofNat] at htoReal
  simpa only [Measure.real, one_div] using htoReal

private lemma toReal_eLpNorm_restrict_le_norm_sub_add (D : Set ℂ)
    (f g : MeasureTheory.Lp ℂ 2 (volume : Measure ℂ)) :
    (eLpNorm f 2 (volume.restrict D)).toReal ≤
      ‖f - g‖ + (eLpNorm g 2 (volume.restrict D)).toReal := by
  have htri : eLpNorm f 2 (volume.restrict D) ≤
      eLpNorm (f - g) 2 (volume.restrict D) + eLpNorm g 2 (volume.restrict D) := by
    have hae : (f : ℂ → ℂ) =ᵐ[volume.restrict D]
        (fun z ↦ (f - g : MeasureTheory.Lp ℂ 2 _) z + g z) := by
      refine ae_restrict_of_ae ?_
      filter_upwards [Lp.coeFn_sub f g] with z hz
      rw [hz, Pi.sub_apply, sub_add_cancel]
    calc eLpNorm f 2 (volume.restrict D)
        = eLpNorm (fun z ↦ (f - g : MeasureTheory.Lp ℂ 2 _) z + g z) 2 (volume.restrict D) :=
          eLpNorm_congr_ae hae
      _ ≤ eLpNorm (f - g) 2 (volume.restrict D) + eLpNorm g 2 (volume.restrict D) :=
          eLpNorm_add_le one_le_two
  have hle : eLpNorm f 2 (volume.restrict D) ≤
      eLpNorm (f - g) 2 volume + eLpNorm g 2 (volume.restrict D) :=
    htri.trans (add_le_add_left (eLpNorm_restrict_le _ _ _ _) _)
  have hfin_g : eLpNorm g 2 (volume.restrict D) ≠ ⊤ :=
    ne_of_lt ((eLpNorm_restrict_le _ _ _ _).trans_lt (Lp.eLpNorm_lt_top g))
  have hfin_rhs : eLpNorm (f - g) 2 volume + eLpNorm g 2 (volume.restrict D) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨Lp.eLpNorm_ne_top (f - g), hfin_g⟩
  have htoReal := ENNReal.toReal_mono hfin_rhs hle
  rwa [ENNReal.toReal_add (Lp.eLpNorm_ne_top (f - g)) hfin_g, ← Lp.norm_def] at htoReal

private lemma bergmanBall_half_shell_bounds {m α c₁_far : ℝ} (hm : 2 < m) (hα : 0 < α)
    (hc₁_far : 0 < c₁_far)
    (hdist_far : ∀ z w : ℂ, 1 ≤ ‖z‖ → 1 ≤ ‖w‖ → ‖z‖ / 2 ≤ |‖z‖ - ‖w‖| →
      c₁_far * (‖z‖ ^ (m / 2) + ‖w‖ ^ (m / 2)) ≤ bergmanDist m α z w)
    {z₀ w : ℂ} (hz₀ : 2 ≤ ‖z₀‖)
    (hfar_ge : 2 + m * Real.sqrt α ≤ c₁_far * ‖z₀‖ ^ (m / 2))
    (hw : w ∈ bergmanBall m α z₀ (1 / 2)) :
    ‖z₀‖ / 2 ≤ ‖w‖ ∧ ‖w‖ ≤ 2 * ‖z₀‖ := by
  have hm0 : 0 < m := by linarith
  have hz₀_ge1 : 1 ≤ ‖z₀‖ := by linarith
  rw [mem_bergmanBall_iff] at hw
  have h1 : ‖z₀‖ / 2 ≤ ‖w‖ := by
    by_contra hlt
    push Not at hlt
    by_cases hw1 : 1 ≤ ‖w‖
    · have hf := hdist_far z₀ w hz₀_ge1 hw1 (by rw [abs_of_nonneg (by linarith)]; linarith)
      have : 0 ≤ ‖w‖ ^ (m / 2) := by positivity
      have : 0 < m * Real.sqrt α := by positivity
      nlinarith
    · push Not at hw1
      have hd_w1 : bergmanDist m α w 1 ≤ m * Real.sqrt α := by
        rw [bergmanDist_symm]; exact bergmanDist_one_le_of_norm_le_one hm hα hw1.le
      have hf := hdist_far z₀ 1 hz₀_ge1 (by norm_num) (by
        rw [norm_one, abs_of_nonneg (by linarith)]; linarith)
      have htri := bergmanDist_triangle hm0 hα z₀ w 1
      have : 0 ≤ ‖(1 : ℂ)‖ ^ (m / 2) := by positivity
      nlinarith
  have h2 : ‖w‖ ≤ 2 * ‖z₀‖ := by
    by_contra hgt
    push Not at hgt
    have hw1 : 1 ≤ ‖w‖ := by linarith
    have hf := hdist_far z₀ w hz₀_ge1 hw1 (by
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith)
    have : 0 ≤ ‖w‖ ^ (m / 2) := by positivity
    have : 0 < m * Real.sqrt α := by positivity
    nlinarith
  exact ⟨h1, h2⟩

private lemma exists_bergmanShell_centers {m α c₁_near c₁_far : ℝ} (hm : 2 < m)
    (hc₁_near : 0 < c₁_near) (hc₁_far : 0 < c₁_far)
    (hdist_near : ∀ z w : ℂ, 1 ≤ ‖z‖ → 1 ≤ ‖w‖ → |‖z‖ - ‖w‖| < ‖z‖ / 2 →
      c₁_near * (‖z - w‖ * (1 + ‖z‖) ^ (m / 2 - 1)) ≤ bergmanDist m α z w)
    (hdist_far : ∀ z w : ℂ, 1 ≤ ‖z‖ → 1 ≤ ‖w‖ → ‖z‖ / 2 ≤ |‖z‖ - ‖w‖| →
      c₁_far * (‖z‖ ^ (m / 2) + ‖w‖ ^ (m / 2)) ≤ bergmanDist m α z w)
    {R₀ : ℝ} (hR₀ : 1 ≤ R₀) :
    ∃ a : ℕ → ℂ,
      (∀ n : ℕ, 2 * R₀ + 2 ≤ ‖a n‖) ∧
      (∀ n : ℕ, 2 ≤ ‖a n‖) ∧
      (∀ n : ℕ, 2 + m * Real.sqrt α ≤ c₁_far * ‖a n‖ ^ (m / 2)) ∧
      (∀ {n k : ℕ}, n < k → 2 * ((k - n : ℕ) : ℝ) ≤ bergmanDist m α (a n) (a k)) := by
  let S : ℝ := max 1 (max (2 / c₁_near) (2 / c₁_far))
  have hS : 1 ≤ S := le_max_left 1 _
  let N₀ : ℝ := max (2 * R₀ + 2) ((2 + m * Real.sqrt α) / c₁_far + 2)
  have hN₀_nn : 0 ≤ N₀ := le_trans (by positivity) (le_max_left _ _)
  let r : ℕ → ℝ := fun n ↦ ((n + 1 : ℕ) : ℝ) * S + N₀
  let a : ℕ → ℂ := fun n ↦ (r n : ℂ)
  have ha_norm : ∀ n : ℕ, ‖a n‖ = r n := fun n ↦ by
    dsimp only [a, r]; rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have ha_ge : ∀ n : ℕ, 2 * R₀ + 2 ≤ ‖a n‖ := fun n ↦ by
    rw [ha_norm]; dsimp only [r]
    have : 2 * R₀ + 2 ≤ N₀ := le_max_left _ _
    nlinarith [Nat.cast_nonneg (α := ℝ) (n + 1)]
  have ha_ge2 : ∀ n : ℕ, 2 ≤ ‖a n‖ := fun n ↦ by linarith [ha_ge n]
  have ha_ge1 : ∀ n : ℕ, 1 ≤ ‖a n‖ := fun n ↦ by linarith [ha_ge n]
  refine ⟨a, ha_ge, ha_ge2, ?_, ?_⟩
  · intro n
    have h1 : (2 + m * Real.sqrt α) / c₁_far + 2 ≤ ‖a n‖ := by
      rw [ha_norm]; dsimp only [r]
      have : (2 + m * Real.sqrt α) / c₁_far + 2 ≤ N₀ := le_max_right _ _
      nlinarith [Nat.cast_nonneg (α := ℝ) (n + 1)]
    have h2 : ‖a n‖ ≤ ‖a n‖ ^ (m / 2) :=
      (Real.rpow_one _).symm.trans_le
        (Real.rpow_le_rpow_of_exponent_le (ha_ge1 n) (by linarith : (1 : ℝ) ≤ m / 2))
    have h3 : (2 + m * Real.sqrt α) / c₁_far ≤ ‖a n‖ ^ (m / 2) := by linarith
    rw [div_le_iff₀' hc₁_far] at h3
    linarith
  · intro n k hnk
    have hdiff : r k - r n = ((k - n : ℕ) : ℝ) * S := by
      dsimp only [r]
      have hk_eq : ((k + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ) = ((k - n : ℕ) : ℝ) := by
        rw [← Nat.cast_sub (by omega : n + 1 ≤ k + 1), show (k + 1) - (n + 1) = k - n by omega]
      linear_combination S * hk_eq
    have hdiff_pos : 0 < r k - r n := by
      rw [hdiff]; have : (1 : ℝ) ≤ ((k - n : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hnk
      positivity
    have habs_norm : |‖a n‖ - ‖a k‖| = r k - r n := by
      rw [ha_norm, ha_norm, abs_sub_comm, abs_of_pos hdiff_pos]
    by_cases hnear : |‖a n‖ - ‖a k‖| < ‖a n‖ / 2
    · have hn := hdist_near (a n) (a k) (ha_ge1 n) (ha_ge1 k) hnear
      have h1z : 1 ≤ (1 + ‖a n‖) ^ (m / 2 - 1) :=
        Real.one_le_rpow (by linarith [ha_ge1 n]) (by linarith)
      have hnorm_sub : r k - r n ≤ ‖a n - a k‖ := by
        have := abs_norm_sub_norm_le (a n) (a k); linarith
      have hS_near : 2 ≤ c₁_near * S :=
        (div_le_iff₀' hc₁_near).mp (le_trans (le_max_left _ _) (le_max_right 1 _))
      have h1 : 2 * ((k - n : ℕ) : ℝ) ≤ c₁_near * (r k - r n) := by
        rw [hdiff]
        calc 2 * ((k - n : ℕ) : ℝ) = ((k - n : ℕ) : ℝ) * 2 := by ring
          _ ≤ ((k - n : ℕ) : ℝ) * (c₁_near * S) :=
              mul_le_mul_of_nonneg_left hS_near (Nat.cast_nonneg _)
          _ = c₁_near * (((k - n : ℕ) : ℝ) * S) := by ring
      have h2 : r k - r n ≤ ‖a n - a k‖ * (1 + ‖a n‖) ^ (m / 2 - 1) := by
        nlinarith [norm_nonneg (a n - a k)]
      nlinarith
    · push Not at hnear
      have hf := hdist_far (a n) (a k) (ha_ge1 n) (ha_ge1 k) hnear
      have hrk : r k ≤ ‖a k‖ ^ (m / 2) := by
        conv_lhs => rw [← ha_norm]
        exact (Real.rpow_one _).symm.trans_le
          (Real.rpow_le_rpow_of_exponent_le (ha_ge1 k) (by linarith : (1 : ℝ) ≤ m / 2))
      have hdiff_le : ((k - n : ℕ) : ℝ) * S ≤ ‖a k‖ ^ (m / 2) := by
        have : 0 ≤ r n := by rw [← ha_norm]; exact norm_nonneg _
        linarith
      have hS_far : 2 ≤ c₁_far * S :=
        (div_le_iff₀' hc₁_far).mp (le_trans (le_max_right _ _) (le_max_right 1 _))
      have : 0 ≤ ‖a n‖ ^ (m / 2) := by positivity
      have h1 : 2 * ((k - n : ℕ) : ℝ) ≤ c₁_far * ‖a k‖ ^ (m / 2) := by
        calc 2 * ((k - n : ℕ) : ℝ) = ((k - n : ℕ) : ℝ) * 2 := by ring
          _ ≤ ((k - n : ℕ) : ℝ) * (c₁_far * S) :=
              mul_le_mul_of_nonneg_left hS_far (Nat.cast_nonneg _)
          _ = c₁_far * (((k - n : ℕ) : ℝ) * S) := by ring
          _ ≤ c₁_far * ‖a k‖ ^ (m / 2) := mul_le_mul_of_nonneg_left hdiff_le hc₁_far.le
      nlinarith

private lemma bergmanBall_half_ne_top {m α : ℝ} (hm : 2 < m) (hα : 0 < α)
    {z : ℂ} (hz : 1 ≤ ‖z‖) : volume (bergmanBall m α z (1 / 2)) ≠ ⊤ :=
  ne_top_of_le_ne_top (bergmanBall_ne_top_of_one_le hm hα hz le_rfl)
    (measure_mono fun _ hw ↦ by rw [mem_bergmanBall_iff] at hw ⊢; linarith)

private noncomputable def bergmanNormalizedIndicator {m α : ℝ} (hm : 2 < m) (hα : 0 < α)
    {z : ℂ} (hz : 1 ≤ ‖z‖) : MeasureTheory.Lp ℂ 2 (volume : Measure ℂ) :=
  (volume.real (bergmanBall m α z (1 / 2)) ^ (-(1 / 2 : ℝ))) •
    indicatorConstLp 2 (measurableSet_bergmanBall hm hα z (1 / 2))
      (bergmanBall_half_ne_top hm hα hz) (1 : ℂ)

private lemma norm_bergmanNormalizedIndicator_le_one {m α : ℝ} (hm : 2 < m) (hα : 0 < α)
    {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ‖bergmanNormalizedIndicator hm hα hz‖ ≤ 1 := by
  obtain ⟨c₁_vol, _, hc₁_vol, _, hvol_half⟩ := volume_real_bergmanBall_half_asymp hm hα
  have hvol_pos : 0 < volume.real (bergmanBall m α z (1 / 2)) :=
    lt_of_lt_of_le (mul_pos hc₁_vol (Real.rpow_pos_of_pos (by linarith) _)) (hvol_half z hz).1
  unfold bergmanNormalizedIndicator
  rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hvol_pos.le _),
    norm_indicatorConstLp (by norm_num) (by norm_num), norm_one, one_mul,
    ENNReal.toReal_ofNat, ← Real.rpow_add hvol_pos]
  norm_num

private lemma ae_apply_berezin_bergmanNormalizedIndicator {m α : ℝ} (hm : 2 < m) (hα : 0 < α)
    {z₀ : ℂ} (hz₀ : 1 ≤ ‖z₀‖) :
    ∀ᵐ z ∂volume,
      (berezinTransformCLM m α hm.le hα (bergmanNormalizedIndicator hm hα hz₀)) z =
        ((volume.real (bergmanBall m α z₀ (1 / 2)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          ∫ w in bergmanBall m α z₀ (1 / 2), (berezinKernel m α z w : ℂ) := by
  let D := bergmanBall m α z₀ (1 / 2)
  have hD_meas : MeasurableSet D := measurableSet_bergmanBall hm hα z₀ (1 / 2)
  have hD_fin : volume D ≠ ⊤ := bergmanBall_half_ne_top hm hα hz₀
  filter_upwards [coeFn_berezinTransformCLM m α hm.le hα (bergmanNormalizedIndicator hm hα hz₀)]
    with z hz
  rw [hz, berezinTransform_def]
  have hae : (fun w : ℂ ↦ (berezinKernel m α z w : ℂ) *
      (bergmanNormalizedIndicator hm hα hz₀) w) =ᵐ[volume]
      D.indicator (fun w : ℂ ↦ ((volume.real D ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        (berezinKernel m α z w : ℂ)) := by
    have hcoe : (bergmanNormalizedIndicator hm hα hz₀ : ℂ → ℂ) =ᵐ[volume]
        fun w : ℂ ↦ (volume.real D ^ (-(1 / 2 : ℝ))) •
          (indicatorConstLp 2 hD_meas hD_fin (1 : ℂ)) w :=
      Lp.coeFn_smul _ _
    filter_upwards [hcoe, indicatorConstLp_coeFn (p := 2) (hs := hD_meas) (hμs := hD_fin)
      (c := (1 : ℂ))] with w hw1 hw2
    rw [hw1, hw2]
    by_cases hmem : w ∈ D
    · simp [hmem, Complex.real_smul]; ring
    · simp [hmem]
  rw [integral_congr_ae hae, integral_indicator hD_meas, integral_const_mul]

private lemma berezin_normalizedIndicator_diag_ge {m α R₀ c₁_ker c₁_vol c₂_vol : ℝ}
    (hm : 2 < m) (hα : 0 < α) (hR₀ : 1 ≤ R₀) (hc₁_ker : 0 < c₁_ker)
    (hc₁_vol : 0 < c₁_vol) (hc₂_vol : 0 < c₂_vol)
    (hker_near : ∀ z w : ℂ, R₀ ≤ ‖z‖ → bergmanDist m α z w < 1 →
      c₁_ker / (intrinsicScale m α z) ^ 2 ≤ berezinKernel m α z w)
    {z₀ : ℂ} (hz₀ : 1 ≤ ‖z₀‖) (hz₀_R₀ : 2 * R₀ ≤ ‖z₀‖)
    (hV_lb : c₁_vol * ‖z₀‖ ^ (2 - m) ≤ volume.real (bergmanBall m α z₀ (1 / 2)))
    (hV_ub : volume.real (bergmanBall m α z₀ (1 / 2)) ≤ c₂_vol * ‖z₀‖ ^ (2 - m))
    (hshell : ∀ w ∈ bergmanBall m α z₀ (1 / 2), ‖z₀‖ / 2 ≤ ‖w‖ ∧ ‖w‖ ≤ 2 * ‖z₀‖) :
    (c₁_ker * ((m * Real.sqrt α) / 2) ^ 2 * (1 / 2 : ℝ) ^ (m - 2) * c₁_vol) *
        (c₂_vol ^ (-(1 / 2 : ℝ))) * (c₁_vol ^ (1 / 2 : ℝ)) ≤
      (eLpNorm (berezinTransformCLM m α hm.le hα (bergmanNormalizedIndicator hm hα hz₀)) 2
        (volume.restrict (bergmanBall m α z₀ (1 / 2)))).toReal := by
  have hm0 : 0 < m := by linarith
  have hz₀_pos : 0 < ‖z₀‖ := by linarith
  let A : ℝ := (m * Real.sqrt α) / 2
  have hA : 0 < A := by positivity
  let D := bergmanBall m α z₀ (1 / 2)
  have hD_meas : MeasurableSet D := measurableSet_bergmanBall hm hα z₀ (1 / 2)
  have hD_fin : volume D ≠ ⊤ := bergmanBall_half_ne_top hm hα hz₀
  have hD_vol_pos : 0 < volume.real D :=
    lt_of_lt_of_le (mul_pos hc₁_vol (Real.rpow_pos_of_pos hz₀_pos _)) hV_lb
  let c₂_ker : ℝ := c₁_ker * A ^ 2 * (1 / 2 : ℝ) ^ (m - 2)
  have hc₂_ker : 0 < c₂_ker := by dsimp only [c₂_ker]; positivity
  have hpt : ∀ z ∈ D, (c₂_ker * c₁_vol) * volume.real D ^ (-(1 / 2 : ℝ)) ≤
      ‖((volume.real D ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        ∫ w in D, (berezinKernel m α z w : ℂ)‖ := by
    intro z hz
    have hz_shell := hshell z hz
    have hz_R0 : R₀ ≤ ‖z‖ := by linarith [hz_shell.1]
    have hz_ge1 : 1 ≤ ‖z‖ := le_trans hR₀ hz_R0
    have hker_on : ∀ w ∈ D, c₂_ker * ‖z₀‖ ^ (m - 2) ≤ berezinKernel m α z w := by
      intro w hw
      have hd_zw : bergmanDist m α z w < 1 := by
        rw [mem_bergmanBall_iff] at hz hw
        have htri := bergmanDist_triangle hm0 hα z z₀ w
        rw [bergmanDist_symm m α z z₀] at htri; linarith
      have hkl := hker_near z w hz_R0 hd_zw
      have hinv_z : ((intrinsicScale m α z) ^ 2)⁻¹ = A ^ 2 * ‖z‖ ^ (m - 2) := by
        rw [← inv_pow, inv_intrinsicScale_of_one_le m α hz_ge1, mul_pow,
          ← Real.rpow_natCast (‖z‖ ^ _) 2, ← Real.rpow_mul (by linarith), Nat.cast_ofNat]
        dsimp only [A]; congr 2; ring
      have hz_pow : (1 / 2 : ℝ) ^ (m - 2) * ‖z₀‖ ^ (m - 2) ≤ ‖z‖ ^ (m - 2) :=
        (Real.mul_rpow (by norm_num) hz₀_pos.le).symm.trans_le
          (Real.rpow_le_rpow (by positivity) (by linarith [hz_shell.1]) (by linarith))
      rw [div_eq_mul_inv, hinv_z] at hkl; dsimp only [c₂_ker]
      calc c₁_ker * A ^ 2 * (1 / 2 : ℝ) ^ (m - 2) * ‖z₀‖ ^ (m - 2)
          = c₁_ker * (A ^ 2 * ((1 / 2 : ℝ) ^ (m - 2) * ‖z₀‖ ^ (m - 2))) := by ring
        _ ≤ c₁_ker * (A ^ 2 * ‖z‖ ^ (m - 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz_pow (by positivity)) hc₁_ker.le
        _ ≤ berezinKernel m α z w := hkl
    have hint_re : ∫ w in D, (berezinKernel m α z w : ℂ) =
        ((∫ w in D, berezinKernel m α z w : ℝ) : ℂ) := integral_ofReal
    rw [hint_re, ← Complex.ofReal_mul, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hD_vol_pos.le _)
        (setIntegral_nonneg hD_meas fun w _ ↦ berezinKernel_nonneg hm0 hα z w))]
    have hset_ge : (c₂_ker * ‖z₀‖ ^ (m - 2)) * volume.real D ≤
        ∫ w in D, berezinKernel m α z w := by
      have hconst := setIntegral_const (c := c₂_ker * ‖z₀‖ ^ (m - 2)) (μ := volume) (s := D)
      rw [smul_eq_mul] at hconst
      calc (c₂_ker * ‖z₀‖ ^ (m - 2)) * volume.real D
          = ∫ _ in D, c₂_ker * ‖z₀‖ ^ (m - 2) := by rw [hconst]; ring
        _ ≤ ∫ w in D, berezinKernel m α z w :=
            setIntegral_mono_on (integrableOn_const (hs := hD_fin))
              (integrable_berezinKernel_right hm0 hα z).integrableOn hD_meas hker_on
    have hcancel : ‖z₀‖ ^ (m - 2) * ‖z₀‖ ^ (2 - m) = 1 := by
      rw [← Real.rpow_add hz₀_pos]; convert Real.rpow_zero ‖z₀‖ using 2; ring
    have hprod1 : c₂_ker * c₁_vol ≤ ∫ w in D, berezinKernel m α z w := by
      calc c₂_ker * c₁_vol
          = (c₂_ker * c₁_vol) * (‖z₀‖ ^ (m - 2) * ‖z₀‖ ^ (2 - m)) := by rw [hcancel, mul_one]
        _ = (c₂_ker * ‖z₀‖ ^ (m - 2)) * (c₁_vol * ‖z₀‖ ^ (2 - m)) := by ring
        _ ≤ (c₂_ker * ‖z₀‖ ^ (m - 2)) * volume.real D :=
            mul_le_mul_of_nonneg_left hV_lb (by positivity)
        _ ≤ ∫ w in D, berezinKernel m α z w := hset_ge
    rw [mul_comm (c₂_ker * c₁_vol)]
    exact mul_le_mul_of_nonneg_left hprod1 (Real.rpow_nonneg hD_vol_pos.le _)
  have hae_bd : ∀ᵐ z ∂volume, z ∈ D →
      (c₂_ker * c₁_vol) * volume.real D ^ (-(1 / 2 : ℝ)) ≤
        ‖(berezinTransformCLM m α hm.le hα (bergmanNormalizedIndicator hm hα hz₀)) z‖ := by
    filter_upwards [ae_apply_berezin_bergmanNormalizedIndicator hm hα hz₀] with z hz hmem
    rw [hz]; exact hpt z hmem
  have hnorm_ge := toReal_eLpNorm_restrict_ge_of_ae_bound hD_meas
    (mul_nonneg (by positivity) (Real.rpow_nonneg hD_vol_pos.le _)) _ hae_bd
  have hV_neg_ge : c₂_vol ^ (-(1 / 2 : ℝ)) * ‖z₀‖ ^ ((m - 2) / 2) ≤
      volume.real D ^ (-(1 / 2 : ℝ)) := by
    have heq : c₂_vol ^ (-(1 / 2 : ℝ)) * ‖z₀‖ ^ ((m - 2) / 2) =
        (c₂_vol * ‖z₀‖ ^ (2 - m)) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.mul_rpow hc₂_vol.le (by positivity), ← Real.rpow_mul hz₀_pos.le]; congr 2; ring
    rw [heq]; exact Real.rpow_le_rpow_of_nonpos hD_vol_pos hV_ub (by norm_num)
  have hV_pos_ge : c₁_vol ^ (1 / 2 : ℝ) * ‖z₀‖ ^ ((2 - m) / 2) ≤
      volume.real D ^ (1 / 2 : ℝ) := by
    have heq : c₁_vol ^ (1 / 2 : ℝ) * ‖z₀‖ ^ ((2 - m) / 2) =
        (c₁_vol * ‖z₀‖ ^ (2 - m)) ^ (1 / 2 : ℝ) := by
      rw [Real.mul_rpow hc₁_vol.le (by positivity), ← Real.rpow_mul hz₀_pos.le]; congr 2; ring
    rw [heq]; exact Real.rpow_le_rpow (by positivity) hV_lb (by norm_num)
  have ha_cancel2 : ‖z₀‖ ^ ((m - 2) / 2) * ‖z₀‖ ^ ((2 - m) / 2) = 1 := by
    rw [← Real.rpow_add hz₀_pos]; convert Real.rpow_zero ‖z₀‖ using 2; ring
  have hc₀_le : (c₂_ker * c₁_vol) * (c₂_vol ^ (-(1 / 2 : ℝ))) * (c₁_vol ^ (1 / 2 : ℝ)) ≤
      (c₂_ker * c₁_vol) * volume.real D ^ (-(1 / 2 : ℝ)) * volume.real D ^ (1 / 2 : ℝ) := by
    calc (c₂_ker * c₁_vol) * (c₂_vol ^ (-(1 / 2 : ℝ))) * (c₁_vol ^ (1 / 2 : ℝ))
        = ((c₂_ker * c₁_vol) * c₂_vol ^ (-(1 / 2 : ℝ)) * c₁_vol ^ (1 / 2 : ℝ)) *
            (‖z₀‖ ^ ((m - 2) / 2) * ‖z₀‖ ^ ((2 - m) / 2)) := by rw [ha_cancel2, mul_one]
      _ = (c₂_ker * c₁_vol) * (c₂_vol ^ (-(1 / 2 : ℝ)) * ‖z₀‖ ^ ((m - 2) / 2)) *
            (c₁_vol ^ (1 / 2 : ℝ) * ‖z₀‖ ^ ((2 - m) / 2)) := by ring
      _ ≤ (c₂_ker * c₁_vol) * volume.real D ^ (-(1 / 2 : ℝ)) * volume.real D ^ (1 / 2 : ℝ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hV_neg_ge (by positivity)) hV_pos_ge
            (by positivity) (by positivity)
  exact hc₀_le.trans hnorm_ge

private lemma berezin_normalizedIndicator_offDiag_le {m α C_g c_g c₁_vol c₂_vol d : ℝ}
    (hm : 2 < m) (hα : 0 < α) (hC_g : 0 < C_g) (hc_g : 0 < c_g)
    (hc₁_vol : 0 < c₁_vol) (hc₂_vol : 0 < c₂_vol) (hd : 1 ≤ d)
    (hker_gauss : ∀ z w : ℂ, berezinKernel m α z w ≤
      C_g * (Real.exp (-c_g * bergmanDist m α z w ^ 2) /
        (intrinsicScale m α z * intrinsicScale m α w)))
    {z₁ z₂ : ℂ} (hz₁ : 1 ≤ ‖z₁‖) (hz₂ : 1 ≤ ‖z₂‖)
    (hdist : 2 * d ≤ bergmanDist m α z₁ z₂)
    (hV₁_ub : volume.real (bergmanBall m α z₁ (1 / 2)) ≤ c₂_vol * ‖z₁‖ ^ (2 - m))
    (hV₂_lb : c₁_vol * ‖z₂‖ ^ (2 - m) ≤ volume.real (bergmanBall m α z₂ (1 / 2)))
    (hV₂_ub : volume.real (bergmanBall m α z₂ (1 / 2)) ≤ c₂_vol * ‖z₂‖ ^ (2 - m))
    (hshell₁ : ∀ w ∈ bergmanBall m α z₁ (1 / 2), ‖z₁‖ / 2 ≤ ‖w‖ ∧ ‖w‖ ≤ 2 * ‖z₁‖)
    (hshell₂ : ∀ w ∈ bergmanBall m α z₂ (1 / 2), ‖z₂‖ / 2 ≤ ‖w‖ ∧ ‖w‖ ≤ 2 * ‖z₂‖) :
    (eLpNorm (berezinTransformCLM m α hm.le hα (bergmanNormalizedIndicator hm hα hz₂)) 2
      (volume.restrict (bergmanBall m α z₁ (1 / 2)))).toReal ≤
      (C_g * ((m * Real.sqrt α) / 2) ^ 2 * (2 : ℝ) ^ (m - 2) *
        (c₂_vol ^ (1 / 2 : ℝ)) * (c₂_vol ^ (1 / 2 : ℝ))) * Real.exp (-c_g * d ^ 2) := by
  have hm0 : 0 < m := by linarith
  have hm2_nn : 0 ≤ m / 2 - 1 := by linarith
  have hz₁_pos : 0 < ‖z₁‖ := by linarith
  have hz₂_pos : 0 < ‖z₂‖ := by linarith
  let A : ℝ := (m * Real.sqrt α) / 2
  have hA : 0 < A := by positivity
  let D₁ := bergmanBall m α z₁ (1 / 2)
  let D₂ := bergmanBall m α z₂ (1 / 2)
  have hD₁_meas : MeasurableSet D₁ := measurableSet_bergmanBall hm hα z₁ (1 / 2)
  have hD₂_meas : MeasurableSet D₂ := measurableSet_bergmanBall hm hα z₂ (1 / 2)
  have hD₁_fin : volume D₁ ≠ ⊤ := bergmanBall_half_ne_top hm hα hz₁
  have hD₂_fin : volume D₂ ≠ ⊤ := bergmanBall_half_ne_top hm hα hz₂
  have hD₂_vol_pos : 0 < volume.real D₂ :=
    lt_of_lt_of_le (mul_pos hc₁_vol (Real.rpow_pos_of_pos hz₂_pos _)) hV₂_lb
  let M : ℝ := C_g * A ^ 2 * (2 : ℝ) ^ (m - 2) * Real.exp (-c_g * d ^ 2) *
    ‖z₁‖ ^ (m / 2 - 1) * ‖z₂‖ ^ (m / 2 - 1)
  have hM_nn : 0 ≤ M := by dsimp only [M]; positivity
  have hpt : ∀ z ∈ D₁,
      ‖((volume.real D₂ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        ∫ w in D₂, (berezinKernel m α z w : ℂ)‖ ≤ M * volume.real D₂ ^ (1 / 2 : ℝ) := by
    intro z hz
    have hz_shell := hshell₁ z hz
    have hker_on : ∀ w ∈ D₂, berezinKernel m α z w ≤ M := by
      intro w hw
      have hw_shell := hshell₂ w hw
      have hinv_z_nn : 0 ≤ (intrinsicScale m α z)⁻¹ :=
        inv_nonneg.mpr (intrinsicScale_pos hm0 hα z).le
      have hinv_w_nn : 0 ≤ (intrinsicScale m α w)⁻¹ :=
        inv_nonneg.mpr (intrinsicScale_pos hm0 hα w).le
      have hd_zw : d ≤ bergmanDist m α z w := by
        rw [mem_bergmanBall_iff] at hz hw
        have t1 := bergmanDist_triangle hm0 hα z₁ z z₂
        have t2 := bergmanDist_triangle hm0 hα z w z₂
        rw [bergmanDist_symm m α z₂ w] at hw
        linarith
      have hexp_le : Real.exp (-c_g * bergmanDist m α z w ^ 2) ≤ Real.exp (-c_g * d ^ 2) := by
        refine Real.exp_le_exp.mpr ?_
        have hsq : d ^ 2 ≤ bergmanDist m α z w ^ 2 :=
          sq_le_sq.mpr (by rw [abs_of_nonneg (by linarith),
            abs_of_nonneg (bergmanDist_nonneg hm0 hα z w)]; exact hd_zw)
        nlinarith
      have hinv_z : (intrinsicScale m α z)⁻¹ ≤ A * (2 : ℝ) ^ (m / 2 - 1) * ‖z₁‖ ^ (m / 2 - 1) := by
        rw [inv_intrinsicScale_eq]
        have hmax_pos : 0 < max 1 ‖z‖ := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
        have hrp : (max 1 ‖z‖) ^ (m / 2 - 1) ≤ (2 : ℝ) ^ (m / 2 - 1) * ‖z₁‖ ^ (m / 2 - 1) :=
          (Real.rpow_le_rpow hmax_pos.le (max_le (by linarith) hz_shell.2) hm2_nn).trans_eq
            (Real.mul_rpow zero_le_two hz₁_pos.le)
        dsimp only [A]; nlinarith [show 0 < (m * Real.sqrt α) / 2 by positivity]
      have hinv_w : (intrinsicScale m α w)⁻¹ ≤ A * (2 : ℝ) ^ (m / 2 - 1) * ‖z₂‖ ^ (m / 2 - 1) := by
        rw [inv_intrinsicScale_eq]
        have hmax_pos : 0 < max 1 ‖w‖ := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
        have hrp : (max 1 ‖w‖) ^ (m / 2 - 1) ≤ (2 : ℝ) ^ (m / 2 - 1) * ‖z₂‖ ^ (m / 2 - 1) :=
          (Real.rpow_le_rpow hmax_pos.le (max_le (by linarith) hw_shell.2) hm2_nn).trans_eq
            (Real.mul_rpow zero_le_two hz₂_pos.le)
        dsimp only [A]; nlinarith [show 0 < (m * Real.sqrt α) / 2 by positivity]
      have h2_sq : (2 : ℝ) ^ (m / 2 - 1) * (2 : ℝ) ^ (m / 2 - 1) = (2 : ℝ) ^ (m - 2) := by
        rw [← Real.rpow_add two_pos]; congr 1; ring
      calc berezinKernel m α z w
          ≤ C_g * (Real.exp (-c_g * bergmanDist m α z w ^ 2) /
              (intrinsicScale m α z * intrinsicScale m α w)) := hker_gauss z w
        _ = C_g * (Real.exp (-c_g * bergmanDist m α z w ^ 2) *
              ((intrinsicScale m α z)⁻¹ * (intrinsicScale m α w)⁻¹)) := by
            rw [div_eq_mul_inv, mul_inv]
        _ ≤ C_g * (Real.exp (-c_g * d ^ 2) *
              ((A * (2 : ℝ) ^ (m / 2 - 1) * ‖z₁‖ ^ (m / 2 - 1)) *
                (A * (2 : ℝ) ^ (m / 2 - 1) * ‖z₂‖ ^ (m / 2 - 1)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hexp_le
              (mul_le_mul hinv_z hinv_w hinv_w_nn (by positivity))
              (mul_nonneg hinv_z_nn hinv_w_nn) (Real.exp_pos _).le) hC_g.le
        _ = M := by
            dsimp only [M]
            calc C_g * (Real.exp (-c_g * d ^ 2) *
                  ((A * (2 : ℝ) ^ (m / 2 - 1) * ‖z₁‖ ^ (m / 2 - 1)) *
                    (A * (2 : ℝ) ^ (m / 2 - 1) * ‖z₂‖ ^ (m / 2 - 1))))
                = C_g * A ^ 2 * ((2 : ℝ) ^ (m / 2 - 1) * (2 : ℝ) ^ (m / 2 - 1)) *
                    Real.exp (-c_g * d ^ 2) * ‖z₁‖ ^ (m / 2 - 1) * ‖z₂‖ ^ (m / 2 - 1) := by ring
              _ = C_g * A ^ 2 * (2 : ℝ) ^ (m - 2) * Real.exp (-c_g * d ^ 2) *
                    ‖z₁‖ ^ (m / 2 - 1) * ‖z₂‖ ^ (m / 2 - 1) := by rw [h2_sq]
    have hint_re : ∫ w in D₂, (berezinKernel m α z w : ℂ) =
        ((∫ w in D₂, berezinKernel m α z w : ℝ) : ℂ) := integral_ofReal
    rw [hint_re, ← Complex.ofReal_mul, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hD₂_vol_pos.le _)
        (setIntegral_nonneg hD₂_meas fun w _ ↦ berezinKernel_nonneg hm0 hα z w))]
    have hset_le : ∫ w in D₂, berezinKernel m α z w ≤ M * volume.real D₂ := by
      have hconst := setIntegral_const (c := M) (μ := volume) (s := D₂)
      rw [smul_eq_mul, mul_comm] at hconst; rw [← hconst]
      exact setIntegral_mono_on (integrable_berezinKernel_right hm0 hα z).integrableOn
        (integrableOn_const (hs := hD₂_fin)) hD₂_meas hker_on
    have hV_split : volume.real D₂ ^ (-(1 / 2 : ℝ)) * volume.real D₂ =
        volume.real D₂ ^ (1 / 2 : ℝ) := by
      conv_lhs => arg 2; rw [← Real.rpow_one (volume.real D₂)]
      rw [← Real.rpow_add hD₂_vol_pos]; congr 1; norm_num
    calc volume.real D₂ ^ (-(1 / 2 : ℝ)) * ∫ w in D₂, berezinKernel m α z w
        ≤ volume.real D₂ ^ (-(1 / 2 : ℝ)) * (M * volume.real D₂) :=
          mul_le_mul_of_nonneg_left hset_le (Real.rpow_nonneg hD₂_vol_pos.le _)
      _ = M * (volume.real D₂ ^ (-(1 / 2 : ℝ)) * volume.real D₂) := by ring
      _ = M * volume.real D₂ ^ (1 / 2 : ℝ) := by rw [hV_split]
  have hae_bd : ∀ᵐ z ∂volume, z ∈ D₁ →
      ‖(berezinTransformCLM m α hm.le hα (bergmanNormalizedIndicator hm hα hz₂)) z‖ ≤
        M * volume.real D₂ ^ (1 / 2 : ℝ) := by
    filter_upwards [ae_apply_berezin_bergmanNormalizedIndicator hm hα hz₂] with z hz hmem
    rw [hz]; exact hpt z hmem
  have hnorm_le := toReal_eLpNorm_restrict_le_of_ae_bound hD₁_meas hD₁_fin
    (mul_nonneg hM_nn (Real.rpow_nonneg hD₂_vol_pos.le _)) _ hae_bd
  have hV₂_half : volume.real D₂ ^ (1 / 2 : ℝ) ≤ c₂_vol ^ (1 / 2 : ℝ) * ‖z₂‖ ^ ((2 - m) / 2) :=
    (Real.rpow_le_rpow measureReal_nonneg hV₂_ub (by norm_num)).trans_eq
      (by rw [Real.mul_rpow hc₂_vol.le (by positivity), ← Real.rpow_mul hz₂_pos.le]; congr 2; ring)
  have hV₁_half : volume.real D₁ ^ (1 / 2 : ℝ) ≤ c₂_vol ^ (1 / 2 : ℝ) * ‖z₁‖ ^ ((2 - m) / 2) :=
    (Real.rpow_le_rpow measureReal_nonneg hV₁_ub (by norm_num)).trans_eq
      (by rw [Real.mul_rpow hc₂_vol.le (by positivity), ← Real.rpow_mul hz₁_pos.le]; congr 2; ring)
  have hcancel₁ : ‖z₁‖ ^ (m / 2 - 1) * ‖z₁‖ ^ ((2 - m) / 2) = 1 := by
    rw [← Real.rpow_add hz₁_pos]; convert Real.rpow_zero ‖z₁‖ using 2; ring
  have hcancel₂ : ‖z₂‖ ^ (m / 2 - 1) * ‖z₂‖ ^ ((2 - m) / 2) = 1 := by
    rw [← Real.rpow_add hz₂_pos]; convert Real.rpow_zero ‖z₂‖ using 2; ring
  calc (eLpNorm (berezinTransformCLM m α hm.le hα (bergmanNormalizedIndicator hm hα hz₂)) 2
        (volume.restrict D₁)).toReal
      ≤ (M * volume.real D₂ ^ (1 / 2 : ℝ)) * volume.real D₁ ^ (1 / 2 : ℝ) := hnorm_le
    _ ≤ (M * (c₂_vol ^ (1 / 2 : ℝ) * ‖z₂‖ ^ ((2 - m) / 2))) *
          (c₂_vol ^ (1 / 2 : ℝ) * ‖z₁‖ ^ ((2 - m) / 2)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hV₂_half hM_nn) hV₁_half
          (by positivity) (by positivity)
    _ = (C_g * A ^ 2 * (2 : ℝ) ^ (m - 2) * (c₂_vol ^ (1 / 2 : ℝ)) * (c₂_vol ^ (1 / 2 : ℝ))) *
          Real.exp (-c_g * d ^ 2) *
          ((‖z₁‖ ^ (m / 2 - 1) * ‖z₁‖ ^ ((2 - m) / 2)) *
            (‖z₂‖ ^ (m / 2 - 1) * ‖z₂‖ ^ ((2 - m) / 2))) := by
        dsimp only [M]; ring
    _ = (C_g * A ^ 2 * (2 : ℝ) ^ (m - 2) * (c₂_vol ^ (1 / 2 : ℝ)) * (c₂_vol ^ (1 / 2 : ℝ))) *
          Real.exp (-c_g * d ^ 2) := by
        rw [hcancel₁, hcancel₂, mul_one, mul_one]

public section

/-- **Proposition 4.2 (lines 703–781)**: the Berezin transform `ℬ_α` is not a compact operator on
`L²(ℂ, dA)` for `2 < m` and `0 < α`. -/
theorem not_isCompactOperator_berezinTransformCLM {m α : ℝ} (hm : 2 < m) (hα : 0 < α) :
    ¬ IsCompactOperator (berezinTransformCLM m α hm.le hα) := by
  intro hcomp
  obtain ⟨R₀, hR₀, c₁_ker, _, hc₁_ker, _, hker_near⟩ :=
    berezinKernel_asymp_of_bergmanDist_lt hm hα zero_lt_one
  obtain ⟨C_g, hC_g, c_g, hc_g, hker_gauss⟩ := berezinKernel_le_gaussian hm hα
  obtain ⟨c₁_near, _, hc₁_near, _, hdist_near⟩ := bergmanDist_asymp_near_shell hm hα
  obtain ⟨c₁_far, _, hc₁_far, _, hdist_far⟩ := bergmanDist_asymp_far_shell hm hα
  obtain ⟨c₁_vol, c₂_vol, hc₁_vol, hc₁₂_vol, hvol_half⟩ := volume_real_bergmanBall_half_asymp hm hα
  have hc₂_vol : 0 < c₂_vol := lt_of_lt_of_le hc₁_vol hc₁₂_vol
  obtain ⟨a, ha_ge, ha_ge2, ha_far_ge, hdist_centers⟩ :=
    exists_bergmanShell_centers hm hc₁_near hc₁_far
      (fun z w hz hw hn ↦ (hdist_near z w hz hw hn).1)
      (fun z w hz hw hf ↦ (hdist_far z w hz hw hf).1) hR₀
  have ha_ge1 : ∀ n : ℕ, 1 ≤ ‖a n‖ := fun n ↦ by linarith [ha_ge2 n]
  have hshell : ∀ (n : ℕ) (w : ℂ), w ∈ bergmanBall m α (a n) (1 / 2) →
      ‖a n‖ / 2 ≤ ‖w‖ ∧ ‖w‖ ≤ 2 * ‖a n‖ := fun n w hw ↦
    bergmanBall_half_shell_bounds hm hα hc₁_far (fun z w hz hw hf ↦ (hdist_far z w hz hw hf).1)
      (ha_ge2 n) (ha_far_ge n) hw
  let A : ℝ := (m * Real.sqrt α) / 2
  have hA : 0 < A := by positivity
  let c₀ : ℝ := (c₁_ker * A ^ 2 * (1 / 2 : ℝ) ^ (m - 2) * c₁_vol) *
    (c₂_vol ^ (-(1 / 2 : ℝ))) * (c₁_vol ^ (1 / 2 : ℝ))
  have hc₀ : 0 < c₀ := by dsimp only [c₀]; positivity
  let C_off : ℝ := C_g * A ^ 2 * (2 : ℝ) ^ (m - 2) *
    (c₂_vol ^ (1 / 2 : ℝ)) * (c₂_vol ^ (1 / 2 : ℝ))
  have hC_off : 0 < C_off := by dsimp only [C_off]; positivity
  let φ : ℕ → MeasureTheory.Lp ℂ 2 (volume : Measure ℂ) := fun n ↦
    bergmanNormalizedIndicator hm hα (ha_ge1 n)
  let T := berezinTransformCLM m α hm.le hα
  have htend : Tendsto (fun d : ℕ ↦ C_off * Real.exp (-c_g * (d : ℝ) ^ 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun d : ℕ ↦ -c_g * (d : ℝ) ^ 2) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by linarith)
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop)
    have h2 : Tendsto (fun d : ℕ ↦ Real.exp (-c_g * (d : ℝ) ^ 2)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp h1
    simpa only [mul_zero] using (tendsto_const_nhds (x := C_off)).mul h2
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (htend.eventually (ge_mem_nhds (half_pos hc₀)))
  let K : ℕ := max K₀ 1
  have hK : 1 ≤ K := le_max_right K₀ 1
  let u : ℕ → MeasureTheory.Lp ℂ 2 (volume : Measure ℂ) := fun j ↦ φ (j * K)
  have hu_norm : ∀ j : ℕ, ‖u j‖ ≤ 1 := fun j ↦ norm_bergmanNormalizedIndicator_le_one hm hα _
  obtain ⟨i, j, hij, hdist_lt⟩ := hcomp.exists_dist_lt_of_norm_le (R := 1) hu_norm (half_pos hc₀)
  have hnk : i * K < j * K := Nat.mul_lt_mul_of_pos_right hij (by omega)
  have hdiff_ge : K ≤ j * K - i * K := by
    have : j * K - i * K = (j - i) * K := (Nat.sub_mul j i K).symm
    rw [this]; exact Nat.le_mul_of_pos_left K (Nat.sub_pos_of_lt hij)
  have hd_ge1 : (1 : ℝ) ≤ ((j * K - i * K : ℕ) : ℝ) := by exact_mod_cast le_trans hK hdiff_ge
  have hdiag_i : c₀ ≤
      (eLpNorm (T (u i)) 2 (volume.restrict (bergmanBall m α (a (i * K)) (1 / 2)))).toReal :=
    berezin_normalizedIndicator_diag_ge hm hα hR₀ hc₁_ker hc₁_vol hc₂_vol
      (fun z w hz hd ↦ (hker_near z w hz hd).1) (ha_ge1 (i * K)) (by linarith [ha_ge (i * K)])
      (hvol_half (a (i * K)) (ha_ge1 (i * K))).1 (hvol_half (a (i * K)) (ha_ge1 (i * K))).2
      (hshell (i * K))
  have hoff_ij :
      (eLpNorm (T (u j)) 2 (volume.restrict (bergmanBall m α (a (i * K)) (1 / 2)))).toReal ≤
        c₀ / 2 := by
    have h1 := berezin_normalizedIndicator_offDiag_le hm hα hC_g hc_g hc₁_vol hc₂_vol hd_ge1
      hker_gauss (ha_ge1 (i * K)) (ha_ge1 (j * K)) (hdist_centers hnk)
      (hvol_half (a (i * K)) (ha_ge1 (i * K))).2
      (hvol_half (a (j * K)) (ha_ge1 (j * K))).1
      (hvol_half (a (j * K)) (ha_ge1 (j * K))).2
      (hshell (i * K)) (hshell (j * K))
    have hd_ge : (K : ℝ) ≤ ((j * K - i * K : ℕ) : ℝ) := by exact_mod_cast hdiff_ge
    have hexp : Real.exp (-c_g * ((j * K - i * K : ℕ) : ℝ) ^ 2) ≤
        Real.exp (-c_g * (K : ℝ) ^ 2) := by
      refine Real.exp_le_exp.mpr ?_
      have hsq : (K : ℝ) ^ 2 ≤ ((j * K - i * K : ℕ) : ℝ) ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_nonneg (Nat.cast_nonneg _),
          abs_of_nonneg (Nat.cast_nonneg _)]; exact hd_ge)
      nlinarith
    calc (eLpNorm (T (u j)) 2 (volume.restrict (bergmanBall m α (a (i * K)) (1 / 2)))).toReal
        ≤ C_off * Real.exp (-c_g * ((j * K - i * K : ℕ) : ℝ) ^ 2) := h1
      _ ≤ C_off * Real.exp (-c_g * (K : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hexp hC_off.le
      _ ≤ c₀ / 2 := hK₀ K (le_max_left K₀ 1)
  have htri_ij := toReal_eLpNorm_restrict_le_norm_sub_add
    (bergmanBall m α (a (i * K)) (1 / 2)) (T (u i)) (T (u j))
  rw [dist_eq_norm] at hdist_lt
  change ‖T (u i) - T (u j)‖ < c₀ / 2 at hdist_lt
  linarith

end

end

end Papers.arxiv_2610_33937
