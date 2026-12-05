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

public import Papers.arxiv_2610_33937.BerezinKernelDecay

/-!
# Commutator Difference Kernel Estimates (Lemma 3.3)

This module formalizes Lemma 3.3 (`\label{stronglem}`, lines 556–593) of Alexander Borichev,
Gérard Fantolini, and El-Hassan Youssfi, *Berezin Transform Commutators* (`arXiv:2610.33937`):

- `commutatorKernelDiff`: `G_{\alpha,\beta}(z, u, w) = B_\alpha(z, u) B_\beta(u, w) -`
  `B_\beta(z, u) B_\alpha(u, w)`.
- `abs_commutatorKernelDiff_le` (`\eqref{l32}`): global Gaussian off-diagonal bound on
  `|G_{\alpha,\beta}(z, u, w)|`.
- `exists_commutatorKernelDiff_sub_le` (`\eqref{t5}`): Gaussian asymptotic expansion of
  `G_{\alpha,\beta}(z, u, w)` for all `z ∈ ℂ` and `u, w ∈ D_\alpha(z, R)`.

## Main declarations

- `Papers.«arxiv-2610.33937».commutatorKernelDiff`
- `Papers.«arxiv-2610.33937».commutatorKernelDiff_def`
- `Papers.«arxiv-2610.33937».abs_commutatorKernelDiff_le`
- `Papers.«arxiv-2610.33937».exists_commutatorKernelDiff_sub_le`

## Source correspondence

From `BFY2-l.tex` (`arXiv:2610.33937`):

- Lemma 3.3 (`\label{stronglem}`, lines 556–593): `G_{\alpha,\beta}`, `\eqref{l32}`, `\eqref{t5}`.
-/

namespace Papers.arxiv_2610_33937

noncomputable section

open scoped Topology
open Filter MeasureTheory Set

private lemma inv_intrinsicScale_eq' {m α : ℝ} (z : ℂ) :
    (intrinsicScale m α z)⁻¹ = ((m * Real.sqrt α) / 2) * (max 1 ‖z‖) ^ (m / 2 - 1) := by
  rw [intrinsicScale_def]
  have hmax : 0 < max 1 ‖z‖ := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  rw [mul_inv, inv_div, ← Real.rpow_neg hmax.le]
  congr 2; ring

private lemma rpow_le_div_mul_exp {m k x : ℝ} (_hm : 2 < m) (hk : 0 < k) (hx : 1 ≤ x) :
    x ^ (m - 2) ≤ (1 / k) * Real.exp (k * x ^ m) := by
  have hm2 : x ^ (m - 2) ≤ x ^ m := Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  have hlin : k * x ^ m ≤ Real.exp (k * x ^ m) := by linarith [Real.add_one_le_exp (k * x ^ m)]
  have hmul : k * x ^ (m - 2) ≤ Real.exp (k * x ^ m) :=
    (mul_le_mul_of_nonneg_left hm2 hk.le).trans hlin
  calc x ^ (m - 2) = (1 / k) * (k * x ^ (m - 2)) := by field_simp [hk.ne']
    _ ≤ (1 / k) * Real.exp (k * x ^ m) := mul_le_mul_of_nonneg_left hmul (by positivity)

private def bergmanPhaseDiff (m : ℝ) (x y : ℂ) : ℝ :=
  ‖x‖ ^ m + ‖y‖ ^ m - 2 * ((x * starRingEnd ℂ y) ^ ((m / 2 : ℝ) : ℂ)).re

private lemma bergmanPhaseDiff_nonneg {m : ℝ} (hm0 : 0 < m) (x y : ℂ) :
    0 ≤ bergmanPhaseDiff m x y := by
  rw [bergmanPhaseDiff]
  linarith [two_re_cpow_half_le_sum_rpow hm0 x y]

private def berezinModelKernel (m γ : ℝ) (x y : ℂ) : ℝ :=
  ((m ^ 2 / (4 * Real.pi)) * γ) * ‖y‖ ^ (m - 2) * Real.exp (-γ * bergmanPhaseDiff m x y)

private lemma berezinModelKernel_nonneg {m γ : ℝ} (hγ : 0 < γ) (x y : ℂ) :
    0 ≤ berezinModelKernel m γ x y := by
  rw [berezinModelKernel]
  positivity

private lemma berezinModelKernel_le {m α β γ : ℝ} (hm : 2 < m) (hα : 0 < α)
    (hγ : 0 < γ) (hγ_max : γ ≤ max α β) {z : ℂ} (hz_pos : 0 < ‖z‖)
    (x y : ℂ) (hy : ‖y‖ ≤ (3 / 2 : ℝ) * ‖z‖) :
    berezinModelKernel m γ x y ≤
      (m ^ 2 / (4 * Real.pi)) * max α β * (3 / 2 : ℝ) ^ (m - 2) * ‖z‖ ^ (m - 2) := by
  rw [berezinModelKernel]
  have hm0 : 0 < m := by linarith
  have hk₀ : 0 ≤ m ^ 2 / (4 * Real.pi) := by positivity
  have hexp1 : Real.exp (-γ * bergmanPhaseDiff m x y) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_mul]
    exact neg_nonpos.mpr (mul_nonneg hγ.le (bergmanPhaseDiff_nonneg hm0 x y))
  have hy_pow : ‖y‖ ^ (m - 2) ≤ (3 / 2 : ℝ) ^ (m - 2) * ‖z‖ ^ (m - 2) := by
    calc ‖y‖ ^ (m - 2) ≤ ((3 / 2 : ℝ) * ‖z‖) ^ (m - 2) :=
          Real.rpow_le_rpow (norm_nonneg y) hy (by linarith only [hm])
      _ = (3 / 2 : ℝ) ^ (m - 2) * ‖z‖ ^ (m - 2) := Real.mul_rpow (by norm_num) hz_pos.le
  have hmax_nn : 0 ≤ max α β := le_trans hα.le (le_max_left α β)
  have h1 : (m ^ 2 / (4 * Real.pi)) * γ * ‖y‖ ^ (m - 2) ≤
      (m ^ 2 / (4 * Real.pi)) * max α β * ((3 / 2 : ℝ) ^ (m - 2) * ‖z‖ ^ (m - 2)) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hγ_max hk₀) hy_pow
      (Real.rpow_nonneg (norm_nonneg y) _) (mul_nonneg hk₀ hmax_nn)
  have hrhs_nn : 0 ≤ (m ^ 2 / (4 * Real.pi)) * max α β *
      ((3 / 2 : ℝ) ^ (m - 2) * ‖z‖ ^ (m - 2)) :=
    mul_nonneg (mul_nonneg hk₀ hmax_nn)
      (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hz_pos.le _))
  calc (m ^ 2 / (4 * Real.pi)) * γ * ‖y‖ ^ (m - 2) * Real.exp (-γ * bergmanPhaseDiff m x y)
      ≤ ((m ^ 2 / (4 * Real.pi)) * max α β * ((3 / 2 : ℝ) ^ (m - 2) * ‖z‖ ^ (m - 2))) * 1 :=
        mul_le_mul h1 hexp1 (Real.exp_pos _).le hrhs_nn
    _ = (m ^ 2 / (4 * Real.pi)) * max α β * (3 / 2 : ℝ) ^ (m - 2) * ‖z‖ ^ (m - 2) := by
        rw [mul_one, ← mul_assoc]

private lemma commutatorKernelDiff_poly_absorb {m A C_max c_raw c : ℝ}
    (hm : 2 < m) (hA : 0 ≤ A) (hC_max : 0 < C_max) (hc : 0 < c) (hc_eq : c_raw = 2 * c)
    {z : ℂ} (hz1 : 1 ≤ ‖z‖) :
    (A * ‖z‖ ^ (m - 2) + (1 + C_max)) * Real.exp (-c_raw * ‖z‖ ^ m) ≤
      (A * (2 / c) + (1 + C_max)) * Real.exp (-c * ‖z‖ ^ m) := by
  have hz_rpow : ‖z‖ ^ (m - 2) ≤ (1 / c) * Real.exp (c * ‖z‖ ^ m) :=
    rpow_le_div_mul_exp hm hc hz1
  have hexp_split : Real.exp (-c_raw * ‖z‖ ^ m) =
      Real.exp (-c * ‖z‖ ^ m) * Real.exp (-c * ‖z‖ ^ m) := by
    rw [← Real.exp_add]; congr 1; rw [hc_eq]; ring
  have hexp_prod : Real.exp (c * ‖z‖ ^ m) * Real.exp (-c * ‖z‖ ^ m) = 1 := by
    rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero]
  have hzm_nn : 0 ≤ ‖z‖ ^ m := Real.rpow_nonneg (norm_nonneg z) m
  have hexp_le1 : Real.exp (-c * ‖z‖ ^ m) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_mul]
    exact neg_nonpos.mpr (mul_nonneg hc.le hzm_nn)
  have hexp_sq_nn : 0 ≤ Real.exp (-c * ‖z‖ ^ m) * Real.exp (-c * ‖z‖ ^ m) :=
    mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  rw [hexp_split]
  calc (A * ‖z‖ ^ (m - 2) + (1 + C_max)) *
        (Real.exp (-c * ‖z‖ ^ m) * Real.exp (-c * ‖z‖ ^ m))
      ≤ (A * ((1 / c) * Real.exp (c * ‖z‖ ^ m)) + (1 + C_max)) *
          (Real.exp (-c * ‖z‖ ^ m) * Real.exp (-c * ‖z‖ ^ m)) :=
        mul_le_mul_of_nonneg_right
          (add_le_add_left (mul_le_mul_of_nonneg_left hz_rpow hA) _) hexp_sq_nn
    _ = (A * (1 / c) * (Real.exp (c * ‖z‖ ^ m) * Real.exp (-c * ‖z‖ ^ m)) +
          (1 + C_max) * Real.exp (-c * ‖z‖ ^ m)) * Real.exp (-c * ‖z‖ ^ m) := by ring
    _ ≤ (A * (2 / c) + (1 + C_max)) * Real.exp (-c * ‖z‖ ^ m) := by
        rw [hexp_prod, mul_one]
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        have h1c_le : 1 / c ≤ 2 / c := div_le_div_of_nonneg_right (by norm_num) hc.le
        have hterm1 : A * (1 / c) ≤ A * (2 / c) := mul_le_mul_of_nonneg_left h1c_le hA
        have hterm2 : (1 + C_max) * Real.exp (-c * ‖z‖ ^ m) ≤ 1 + C_max := by
          simpa using mul_le_mul_of_nonneg_left hexp_le1 (by linarith only [hC_max])
        linarith only [hterm1, hterm2]

private lemma berezinModelKernel_diff_id (m α β : ℝ) (z u w : ℂ) :
    berezinModelKernel m α z u * berezinModelKernel m β u w -
      berezinModelKernel m β z u * berezinModelKernel m α u w =
      ((m ^ 2 / (4 * Real.pi)) ^ 2 * α * β) * ‖u * w‖ ^ (m - 2) *
        (Real.exp (-α * bergmanPhaseDiff m z u - β * bergmanPhaseDiff m u w) -
          Real.exp (-β * bergmanPhaseDiff m z u - α * bergmanPhaseDiff m u w)) := by
  simp only [berezinModelKernel]
  rw [norm_mul, Real.mul_rpow (norm_nonneg u) (norm_nonneg w)]
  have hexp1 : Real.exp (-α * bergmanPhaseDiff m z u) * Real.exp (-β * bergmanPhaseDiff m u w) =
      Real.exp (-α * bergmanPhaseDiff m z u - β * bergmanPhaseDiff m u w) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp2 : Real.exp (-β * bergmanPhaseDiff m z u) * Real.exp (-α * bergmanPhaseDiff m u w) =
      Real.exp (-β * bergmanPhaseDiff m z u - α * bergmanPhaseDiff m u w) := by
    rw [← Real.exp_add]; congr 1; ring
  calc (((m ^ 2 / (4 * Real.pi)) * α) * ‖u‖ ^ (m - 2) * Real.exp (-α * bergmanPhaseDiff m z u)) *
        (((m ^ 2 / (4 * Real.pi)) * β) * ‖w‖ ^ (m - 2) * Real.exp (-β * bergmanPhaseDiff m u w)) -
      (((m ^ 2 / (4 * Real.pi)) * β) * ‖u‖ ^ (m - 2) * Real.exp (-β * bergmanPhaseDiff m z u)) *
        (((m ^ 2 / (4 * Real.pi)) * α) * ‖w‖ ^ (m - 2) * Real.exp (-α * bergmanPhaseDiff m u w))
      = ((m ^ 2 / (4 * Real.pi)) ^ 2 * α * β) * (‖u‖ ^ (m - 2) * ‖w‖ ^ (m - 2)) *
          (Real.exp (-α * bergmanPhaseDiff m z u) * Real.exp (-β * bergmanPhaseDiff m u w) -
            Real.exp (-β * bergmanPhaseDiff m z u) * Real.exp (-α * bergmanPhaseDiff m u w)) := by
          ring
    _ = ((m ^ 2 / (4 * Real.pi)) ^ 2 * α * β) * (‖u‖ ^ (m - 2) * ‖w‖ ^ (m - 2)) *
          (Real.exp (-α * bergmanPhaseDiff m z u - β * bergmanPhaseDiff m u w) -
            Real.exp (-β * bergmanPhaseDiff m z u - α * bergmanPhaseDiff m u w)) := by
          rw [hexp1, hexp2]

public section

/-- The commutator difference kernel
`G_{\alpha,\beta}(z, u, w) = B_\alpha(z, u) B_\beta(u, w) - B_\beta(z, u) B_\alpha(u, w)`
from Section 3 (line 558) of `arXiv:2610.33937`. -/
def commutatorKernelDiff (m α β : ℝ) (z u w : ℂ) : ℝ :=
  berezinKernel m α z u * berezinKernel m β u w - berezinKernel m β z u * berezinKernel m α u w

/-- Definitional unfolding of `commutatorKernelDiff`. -/
theorem commutatorKernelDiff_def (m α β : ℝ) (z u w : ℂ) :
    commutatorKernelDiff m α β z u w =
      berezinKernel m α z u * berezinKernel m β u w -
        berezinKernel m β z u * berezinKernel m α u w := by
  rw [commutatorKernelDiff]

/-- **Lemma 3.3 (`\label{stronglem}`, `\eqref{l32}`)**: global Gaussian off-diagonal bound on
`|G_{\alpha,\beta}(z, u, w)|` in the intrinsic Bergman metric `d_\alpha` and scale `\tau_\alpha`. -/
theorem abs_commutatorKernelDiff_le {m α β : ℝ} (hm : 2 < m) (hα : 0 < α) (hβ : 0 < β) :
    ∃ C > 0, ∃ c > 0, ∀ z u w : ℂ,
      |commutatorKernelDiff m α β z u w| ≤
        C * (Real.exp (-c * (bergmanDist m α z u ^ 2 + bergmanDist m α u w ^ 2)) /
          (intrinsicScale m α z * intrinsicScale m α w * (intrinsicScale m α u) ^ 2)) := by
  have hm0 : 0 < m := by linarith
  obtain ⟨C_α, hC_α, c_α, hc_α, hB_α⟩ := berezinKernel_le_gaussian hm hα
  obtain ⟨C_β, hC_β, c_β, hc_β, hB_β⟩ := berezinKernel_le_gaussian hm hβ
  let r : ℝ := Real.sqrt (β / α)
  have hr_pos : 0 < r := Real.sqrt_pos.2 (div_pos hβ hα)
  let r_inv : ℝ := Real.sqrt (α / β)
  have hr_inv_pos : 0 < r_inv := Real.sqrt_pos.2 (div_pos hα hβ)
  have hB_β_in_α : ∀ x y : ℂ,
      berezinKernel m β x y ≤
        (C_β / r_inv ^ 2) * (Real.exp (-(c_β * r ^ 2) * bergmanDist m α x y ^ 2) /
          (intrinsicScale m α x * intrinsicScale m α y)) := by
    intro x y
    have h1 := hB_β x y
    rw [bergmanDist_param_eq hm0 hα hβ x y,
      intrinsicScale_param_eq m hα hβ x, intrinsicScale_param_eq m hα hβ y] at h1
    dsimp only [r, r_inv]
    have hx_ne : intrinsicScale m α x ≠ 0 := (intrinsicScale_pos hm0 hα x).ne'
    have hy_ne : intrinsicScale m α y ≠ 0 := (intrinsicScale_pos hm0 hα y).ne'
    have hmul_pow : (Real.sqrt (β / α) * bergmanDist m α x y) ^ 2 =
        Real.sqrt (β / α) ^ 2 * bergmanDist m α x y ^ 2 := mul_pow _ _ 2
    rw [hmul_pow] at h1
    calc berezinKernel m β x y
        ≤ C_β * (Real.exp (-c_β * (Real.sqrt (β / α) ^ 2 * bergmanDist m α x y ^ 2)) /
            ((Real.sqrt (α / β) * intrinsicScale m α x) *
              (Real.sqrt (α / β) * intrinsicScale m α y))) := h1
      _ = (C_β / Real.sqrt (α / β) ^ 2) *
            (Real.exp (-(c_β * Real.sqrt (β / α) ^ 2) * bergmanDist m α x y ^ 2) /
              (intrinsicScale m α x * intrinsicScale m α y)) := by
          have hr_inv_ne : Real.sqrt (α / β) ≠ 0 := hr_inv_pos.ne'
          field_simp [hr_inv_ne, hx_ne, hy_ne]
  let C : ℝ := 2 * C_α * (C_β / r_inv ^ 2)
  let c : ℝ := min c_α (c_β * r ^ 2)
  refine ⟨C, by positivity, c, by positivity, fun z u w ↦ ?_⟩
  have hprod_bound :
      berezinKernel m α z u * berezinKernel m β u w ≤
        (C_α * (C_β / r_inv ^ 2)) *
          (Real.exp (-c * (bergmanDist m α z u ^ 2 + bergmanDist m α u w ^ 2)) /
            (intrinsicScale m α z * intrinsicScale m α w * (intrinsicScale m α u) ^ 2)) := by
    have h1 := hB_α z u
    have h2 := hB_β_in_α u w
    have hexp1 : Real.exp (-c_α * bergmanDist m α z u ^ 2) ≤
        Real.exp (-c * bergmanDist m α z u ^ 2) := by
      refine Real.exp_le_exp.mpr ?_
      have : c ≤ c_α := min_le_left _ _
      nlinarith [sq_nonneg (bergmanDist m α z u)]
    have hexp2 : Real.exp (-(c_β * r ^ 2) * bergmanDist m α u w ^ 2) ≤
        Real.exp (-c * bergmanDist m α u w ^ 2) := by
      refine Real.exp_le_exp.mpr ?_
      have : c ≤ c_β * r ^ 2 := min_le_right _ _
      nlinarith [sq_nonneg (bergmanDist m α u w)]
    have hden_eq : (intrinsicScale m α z * intrinsicScale m α u) *
        (intrinsicScale m α u * intrinsicScale m α w) =
        intrinsicScale m α z * intrinsicScale m α w * (intrinsicScale m α u) ^ 2 := by ring
    have hpos_zu : 0 < intrinsicScale m α z * intrinsicScale m α u :=
      mul_pos (intrinsicScale_pos hm0 hα z) (intrinsicScale_pos hm0 hα u)
    have hpos_uw : 0 < intrinsicScale m α u * intrinsicScale m α w :=
      mul_pos (intrinsicScale_pos hm0 hα u) (intrinsicScale_pos hm0 hα w)
    calc berezinKernel m α z u * berezinKernel m β u w
        ≤ (C_α * (Real.exp (-c_α * bergmanDist m α z u ^ 2) /
            (intrinsicScale m α z * intrinsicScale m α u))) *
          ((C_β / r_inv ^ 2) * (Real.exp (-(c_β * r ^ 2) * bergmanDist m α u w ^ 2) /
            (intrinsicScale m α u * intrinsicScale m α w))) :=
          mul_le_mul h1 h2 (berezinKernel_nonneg hm0 hβ u w) (by positivity)
      _ ≤ (C_α * (Real.exp (-c * bergmanDist m α z u ^ 2) /
            (intrinsicScale m α z * intrinsicScale m α u))) *
          ((C_β / r_inv ^ 2) * (Real.exp (-c * bergmanDist m α u w ^ 2) /
            (intrinsicScale m α u * intrinsicScale m α w))) :=
          mul_le_mul
            (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hexp1 hpos_zu.le) hC_α.le)
            (mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right hexp2 hpos_uw.le) (by positivity))
            (by positivity) (by positivity)
      _ = (C_α * (C_β / r_inv ^ 2)) *
            ((Real.exp (-c * bergmanDist m α z u ^ 2) *
                Real.exp (-c * bergmanDist m α u w ^ 2)) /
              ((intrinsicScale m α z * intrinsicScale m α u) *
                (intrinsicScale m α u * intrinsicScale m α w))) := by ring
      _ = (C_α * (C_β / r_inv ^ 2)) *
            (Real.exp (-c * (bergmanDist m α z u ^ 2 + bergmanDist m α u w ^ 2)) /
              (intrinsicScale m α z * intrinsicScale m α w * (intrinsicScale m α u) ^ 2)) := by
          rw [← Real.exp_add, hden_eq]
          congr 3; ring
  have hprod_bound2 :
      berezinKernel m β z u * berezinKernel m α u w ≤
        (C_α * (C_β / r_inv ^ 2)) *
          (Real.exp (-c * (bergmanDist m α z u ^ 2 + bergmanDist m α u w ^ 2)) /
            (intrinsicScale m α z * intrinsicScale m α w * (intrinsicScale m α u) ^ 2)) := by
    have h1 := hB_β_in_α z u
    have h2 := hB_α u w
    have hexp1 : Real.exp (-(c_β * r ^ 2) * bergmanDist m α z u ^ 2) ≤
        Real.exp (-c * bergmanDist m α z u ^ 2) := by
      refine Real.exp_le_exp.mpr ?_
      have : c ≤ c_β * r ^ 2 := min_le_right _ _
      nlinarith [sq_nonneg (bergmanDist m α z u)]
    have hexp2 : Real.exp (-c_α * bergmanDist m α u w ^ 2) ≤
        Real.exp (-c * bergmanDist m α u w ^ 2) := by
      refine Real.exp_le_exp.mpr ?_
      have : c ≤ c_α := min_le_left _ _
      nlinarith [sq_nonneg (bergmanDist m α u w)]
    have hden_eq : (intrinsicScale m α z * intrinsicScale m α u) *
        (intrinsicScale m α u * intrinsicScale m α w) =
        intrinsicScale m α z * intrinsicScale m α w * (intrinsicScale m α u) ^ 2 := by ring
    have hpos_zu : 0 < intrinsicScale m α z * intrinsicScale m α u :=
      mul_pos (intrinsicScale_pos hm0 hα z) (intrinsicScale_pos hm0 hα u)
    have hpos_uw : 0 < intrinsicScale m α u * intrinsicScale m α w :=
      mul_pos (intrinsicScale_pos hm0 hα u) (intrinsicScale_pos hm0 hα w)
    calc berezinKernel m β z u * berezinKernel m α u w
        ≤ ((C_β / r_inv ^ 2) * (Real.exp (-(c_β * r ^ 2) * bergmanDist m α z u ^ 2) /
            (intrinsicScale m α z * intrinsicScale m α u))) *
          (C_α * (Real.exp (-c_α * bergmanDist m α u w ^ 2) /
            (intrinsicScale m α u * intrinsicScale m α w))) :=
          mul_le_mul h1 h2 (berezinKernel_nonneg hm0 hα u w) (by positivity)
      _ ≤ ((C_β / r_inv ^ 2) * (Real.exp (-c * bergmanDist m α z u ^ 2) /
            (intrinsicScale m α z * intrinsicScale m α u))) *
          (C_α * (Real.exp (-c * bergmanDist m α u w ^ 2) /
            (intrinsicScale m α u * intrinsicScale m α w))) :=
          mul_le_mul
            (mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right hexp1 hpos_zu.le) (by positivity))
            (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hexp2 hpos_uw.le) hC_α.le)
            (by positivity) (by positivity)
      _ = (C_α * (C_β / r_inv ^ 2)) *
            ((Real.exp (-c * bergmanDist m α z u ^ 2) *
                Real.exp (-c * bergmanDist m α u w ^ 2)) /
              ((intrinsicScale m α z * intrinsicScale m α u) *
                (intrinsicScale m α u * intrinsicScale m α w))) := by ring
      _ = (C_α * (C_β / r_inv ^ 2)) *
            (Real.exp (-c * (bergmanDist m α z u ^ 2 + bergmanDist m α u w ^ 2)) /
              (intrinsicScale m α z * intrinsicScale m α w * (intrinsicScale m α u) ^ 2)) := by
          rw [← Real.exp_add, hden_eq]
          congr 3; ring
  have hnn1 : 0 ≤ berezinKernel m α z u * berezinKernel m β u w :=
    mul_nonneg (berezinKernel_nonneg hm0 hα z u) (berezinKernel_nonneg hm0 hβ u w)
  have hnn2 : 0 ≤ berezinKernel m β z u * berezinKernel m α u w :=
    mul_nonneg (berezinKernel_nonneg hm0 hβ z u) (berezinKernel_nonneg hm0 hα u w)
  rw [commutatorKernelDiff_def, abs_le]
  dsimp only [C]
  constructor <;> linarith

end

private lemma commutatorKernelDiff_far_bound {m α β R : ℝ}
    (hm : 2 < m) (hα : 0 < α) (hβ : 0 < β) (hR : 0 < R) :
    ∃ R₀ ≥ (1 : ℝ), ∃ C_far > 0, ∃ c > 0, ∀ z u w : ℂ,
      R₀ ≤ ‖z‖ → u ∈ bergmanBall m α z R → w ∈ bergmanBall m α z R →
      |commutatorKernelDiff m α β z u w -
        ((m ^ 2 / (4 * Real.pi)) ^ 2 * α * β) *
          ‖u * w‖ ^ (m - 2) *
          (Real.exp (-α * (‖z‖ ^ m + ‖u‖ ^ m -
                2 * ((z * starRingEnd ℂ u) ^ ((m / 2 : ℝ) : ℂ)).re) -
              β * (‖u‖ ^ m + ‖w‖ ^ m -
                2 * ((u * starRingEnd ℂ w) ^ ((m / 2 : ℝ) : ℂ)).re)) -
            Real.exp (-β * (‖z‖ ^ m + ‖u‖ ^ m -
                2 * ((z * starRingEnd ℂ u) ^ ((m / 2 : ℝ) : ℂ)).re) -
              α * (‖u‖ ^ m + ‖w‖ ^ m -
                2 * ((u * starRingEnd ℂ w) ^ ((m / 2 : ℝ) : ℂ)).re)))| ≤
        C_far * Real.exp (-c * ‖z‖ ^ m) := by
  have hm0 : 0 < m := by linarith
  obtain ⟨R₁, hR₁, R', hR', hsub_bd⟩ := norm_sub_le_of_bergmanDist_lt hm hα hR
  obtain ⟨ε_α, hε_α, R_α, hR_α, C_α, hC_α, c_α, hc_α, hB_α⟩ :=
    exists_berezinKernel_sub_exp_le hm hα
  obtain ⟨ε_β, hε_β, R_β, hR_β, C_β, hC_β, c_β, hc_β, hB_β⟩ :=
    exists_berezinKernel_sub_exp_le hm hβ
  let ε : ℝ := min (min ε_α ε_β) (Real.pi / 4)
  have hε_pos : 0 < ε := lt_min (lt_min hε_α hε_β) (by positivity)
  have hε_le : ε ≤ Real.pi / 4 := min_le_right _ _
  let θ : ℝ := ε / 2
  have hθ_pos : 0 < θ := by positivity
  have hθ_lt_pi2 : θ < Real.pi / 2 := by
    have h1 : θ ≤ Real.pi / 8 := by dsimp only [θ]; linarith only [hε_le]
    linarith only [h1, Real.pi_pos]
  have hsin_pos : 0 < Real.sin θ :=
    Real.sin_pos_of_mem_Ioo ⟨hθ_pos, by linarith only [hθ_lt_pi2, Real.pi_pos]⟩
  have hsin_lt1 : Real.sin θ < 1 := by
    have hmem1 : θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith only [hθ_pos, Real.pi_pos], hθ_lt_pi2.le⟩
    have hmem2 : Real.pi / 2 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith only [Real.pi_pos], le_rfl⟩
    simpa [Real.sin_pi_div_two] using Real.strictMonoOn_sin hmem1 hmem2 hθ_lt_pi2
  let R₀ : ℝ := max (max R₁ (2 * max R_α R_β)) ((4 * R' / Real.sin θ) ^ (2 / m))
  have hR₀1 : 1 ≤ R₀ := le_trans hR₁ ((le_max_left R₁ _).trans (le_max_left _ _))
  let A_pref : ℝ := (m ^ 2 / (4 * Real.pi)) * max α β * (3 / 2 : ℝ) ^ (m - 2)
  have hA_pref : 0 ≤ A_pref := by dsimp only [A_pref]; positivity
  let c_raw : ℝ := (1 / 2 : ℝ) ^ m * min c_α c_β
  have hc_raw : 0 < c_raw := by dsimp only [c_raw]; positivity
  let c : ℝ := c_raw / 2
  have hc_pos : 0 < c := by positivity
  have hc_eq : c_raw = 2 * c := by dsimp only [c]; ring
  let C_max : ℝ := max C_α C_β
  have hC_max : 0 < C_max := lt_of_lt_of_le hC_α (le_max_left _ _)
  let K_poly : ℝ := A_pref * (2 / c) + (1 + C_max)
  let C_far : ℝ := 4 * C_max * K_poly
  have hC_far_pos : 0 < C_far := by dsimp only [C_far, K_poly]; positivity
  refine ⟨R₀, hR₀1, C_far, hC_far_pos, c, hc_pos, fun z u w hz hu hw ↦ ?_⟩
  rw [mem_bergmanBall_iff] at hu hw
  have hz_R₁ : R₁ ≤ ‖z‖ := (le_max_left R₁ _).trans ((le_max_left _ _).trans hz)
  have hz1 : 1 ≤ ‖z‖ := le_trans hR₁ hz_R₁
  have hz_pos : 0 < ‖z‖ := by linarith
  have hrp_1z : (1 + ‖z‖) ^ (1 - m / 2) ≤ ‖z‖ ^ (1 - m / 2) :=
    Real.rpow_le_rpow_of_nonpos hz_pos (by linarith) (by linarith)
  have hzu : ‖z - u‖ ≤ R' * ‖z‖ ^ (1 - m / 2) :=
    (hsub_bd z u hz_R₁ hu).trans (mul_le_mul_of_nonneg_left hrp_1z hR'.le)
  have hzw : ‖z - w‖ ≤ R' * ‖z‖ ^ (1 - m / 2) :=
    (hsub_bd z w hz_R₁ hw).trans (mul_le_mul_of_nonneg_left hrp_1z hR'.le)
  have hR'_sin : R' * ‖z‖ ^ (1 - m / 2) ≤ (Real.sin θ / 4) * ‖z‖ := by
    have h1 : (4 * R' / Real.sin θ) ^ (2 / m) ≤ ‖z‖ := (le_max_right _ _).trans hz
    have h2 : ((4 * R' / Real.sin θ) ^ (2 / m)) ^ (m / 2) ≤ ‖z‖ ^ (m / 2) :=
      Real.rpow_le_rpow (by positivity) h1 (by positivity)
    rw [← Real.rpow_mul (by positivity),
      show (2 / m) * (m / 2) = 1 by field_simp [hm0.ne'], Real.rpow_one] at h2
    have h3 : R' ≤ (Real.sin θ / 4) * ‖z‖ ^ (m / 2) := by
      rw [div_le_iff₀ hsin_pos] at h2; linarith
    have hsplit : ‖z‖ ^ (m / 2) * ‖z‖ ^ (1 - m / 2) = ‖z‖ := by
      rw [← Real.rpow_add hz_pos]; ring_nf; exact Real.rpow_one ‖z‖
    calc R' * ‖z‖ ^ (1 - m / 2)
        ≤ ((Real.sin θ / 4) * ‖z‖ ^ (m / 2)) * ‖z‖ ^ (1 - m / 2) :=
          mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = (Real.sin θ / 4) * ‖z‖ := by rw [mul_assoc, hsplit]
  have hzu_sin : ‖z - u‖ ≤ Real.sin θ * ‖z‖ := by
    have hsin_prod : 0 ≤ Real.sin θ * ‖z‖ := mul_nonneg hsin_pos.le hz_pos.le
    linarith only [hzu, hR'_sin, hsin_prod]
  have hzu_half : ‖z - u‖ ≤ ‖z‖ / 2 := by
    calc ‖z - u‖ ≤ (Real.sin θ / 4) * ‖z‖ := hzu.trans hR'_sin
      _ ≤ (1 / 4 : ℝ) * ‖z‖ :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hsin_lt1.le (by norm_num))
            hz_pos.le
      _ ≤ ‖z‖ / 2 := by linarith only [hz_pos]
  have hzw_half : ‖z - w‖ ≤ ‖z‖ / 2 := by
    calc ‖z - w‖ ≤ (Real.sin θ / 4) * ‖z‖ := hzw.trans hR'_sin
      _ ≤ (1 / 4 : ℝ) * ‖z‖ :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hsin_lt1.le (by norm_num))
            hz_pos.le
      _ ≤ ‖z‖ / 2 := by linarith only [hz_pos]
  have hu_ge : (1 / 2 : ℝ) * ‖z‖ ≤ ‖u‖ := by
    have := norm_sub_norm_le z u; linarith only [this, hzu_half]
  have hw_ge : (1 / 2 : ℝ) * ‖z‖ ≤ ‖w‖ := by
    have := norm_sub_norm_le z w; linarith only [this, hzw_half]
  have hu_le : ‖u‖ ≤ (3 / 2 : ℝ) * ‖z‖ := by
    have := norm_sub_norm_le u z; rw [norm_sub_rev] at this; linarith only [this, hzu_half]
  have hw_le : ‖w‖ ≤ (3 / 2 : ℝ) * ‖z‖ := by
    have := norm_sub_norm_le w z; rw [norm_sub_rev] at this; linarith only [this, hzw_half]
  have hu_pos : 0 < ‖u‖ := by linarith only [hz_pos, hu_ge]
  have huw_sin : ‖u - w‖ ≤ Real.sin θ * ‖u‖ := by
    have htri : ‖u - w‖ ≤ ‖z - u‖ + ‖z - w‖ := by
      have : u - w = (z - w) - (z - u) := by ring
      rw [this, add_comm]; exact norm_sub_le _ _
    calc ‖u - w‖ ≤ ‖z - u‖ + ‖z - w‖ := htri
      _ ≤ (Real.sin θ / 4) * ‖z‖ + (Real.sin θ / 4) * ‖z‖ :=
          add_le_add (hzu.trans hR'_sin) (hzw.trans hR'_sin)
      _ = Real.sin θ * ((1 / 2 : ℝ) * ‖z‖) := by ring
      _ ≤ Real.sin θ * ‖u‖ := mul_le_mul_of_nonneg_left hu_ge hsin_pos.le
  have harg_of_sub : ∀ {x y : ℂ}, 0 < ‖x‖ → ‖x - y‖ ≤ Real.sin θ * ‖x‖ →
      |(x * starRingEnd ℂ y).arg| < ε := by
    intro x y hx hxy
    have hdiff : ‖x * starRingEnd ℂ y - ((‖x‖ ^ 2 : ℝ) : ℂ)‖ ≤ Real.sin θ * ‖x‖ ^ 2 := by
      have hmul_conj : x * starRingEnd ℂ x = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hsub : x * starRingEnd ℂ y - ((‖x‖ ^ 2 : ℝ) : ℂ) =
          x * starRingEnd ℂ (y - x) := by
        rw [← hmul_conj, map_sub, mul_sub]
      rw [hsub, norm_mul, Complex.norm_conj, norm_sub_rev]
      calc ‖x‖ * ‖x - y‖ ≤ ‖x‖ * (Real.sin θ * ‖x‖) :=
            mul_le_mul_of_nonneg_left hxy hx.le
        _ = Real.sin θ * ‖x‖ ^ 2 := by ring
    have hle : |(x * starRingEnd ℂ y).arg| ≤ θ :=
      abs_arg_le_of_norm_sub_ofReal_le (sq_pos_of_pos hx) hsin_pos.le hsin_lt1
        hθ_pos hθ_lt_pi2 le_rfl hdiff
    dsimp only [θ] at hle; linarith
  have harg_zu : |(z * starRingEnd ℂ u).arg| < ε := harg_of_sub hz_pos hzu_sin
  have harg_uw : |(u * starRingEnd ℂ w).arg| < ε := harg_of_sub hu_pos huw_sin
  have hz_2R : 2 * max R_α R_β ≤ ‖z‖ := (le_max_right R₁ _).trans ((le_max_left _ _).trans hz)
  have hz_α : R_α ≤ ‖z‖ := by linarith [le_max_left R_α R_β, hR_α]
  have hz_β : R_β ≤ ‖z‖ := by linarith [le_max_right R_α R_β, hR_β]
  have hu_α : R_α ≤ ‖u‖ := by linarith [le_max_left R_α R_β]
  have hu_β : R_β ≤ ‖u‖ := by linarith [le_max_right R_α R_β]
  have hw_α : R_α ≤ ‖w‖ := by linarith [le_max_left R_α R_β]
  have hw_β : R_β ≤ ‖w‖ := by linarith [le_max_right R_α R_β]
  have hhalf_le1 : (1 / 2 : ℝ) ^ m ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) hm0.le
  have hmin_c_pos : 0 < min c_α c_β := lt_min hc_α hc_β
  have hdecay_zu : ∀ {c' : ℝ}, min c_α c_β ≤ c' →
      Real.exp (-c' * (‖z‖ ^ m + ‖u‖ ^ m)) ≤ Real.exp (-c_raw * ‖z‖ ^ m) := by
    intro c' hc'
    refine Real.exp_le_exp.mpr ?_
    have hc_le : c_raw ≤ c' := (mul_le_of_le_one_left hmin_c_pos.le hhalf_le1).trans hc'
    have hzm_nn : 0 ≤ ‖z‖ ^ m := Real.rpow_nonneg (norm_nonneg z) m
    have hum_nn : 0 ≤ ‖u‖ ^ m := Real.rpow_nonneg (norm_nonneg u) m
    have hc'_nn : 0 ≤ c' := le_trans hc_raw.le hc_le
    have h1 : c_raw * ‖z‖ ^ m ≤ c' * (‖z‖ ^ m + ‖u‖ ^ m) := by
      calc c_raw * ‖z‖ ^ m ≤ c' * ‖z‖ ^ m := mul_le_mul_of_nonneg_right hc_le hzm_nn
        _ ≤ c' * (‖z‖ ^ m + ‖u‖ ^ m) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hum_nn) hc'_nn
    linarith only [h1]
  have hdecay_uw : ∀ {c' : ℝ}, min c_α c_β ≤ c' →
      Real.exp (-c' * (‖u‖ ^ m + ‖w‖ ^ m)) ≤ Real.exp (-c_raw * ‖z‖ ^ m) := by
    intro c' hc'
    refine Real.exp_le_exp.mpr ?_
    have hu_m : (1 / 2 : ℝ) ^ m * ‖z‖ ^ m ≤ ‖u‖ ^ m := by
      calc (1 / 2 : ℝ) ^ m * ‖z‖ ^ m = ((1 / 2 : ℝ) * ‖z‖) ^ m :=
            (Real.mul_rpow (by norm_num) hz_pos.le).symm
        _ ≤ ‖u‖ ^ m := Real.rpow_le_rpow (by norm_num) hu_ge hm0.le
    have hum_nn : 0 ≤ ‖u‖ ^ m := Real.rpow_nonneg (norm_nonneg u) m
    have hwm_nn : 0 ≤ ‖w‖ ^ m := Real.rpow_nonneg (norm_nonneg w) m
    have hc'_nn : 0 ≤ c' := le_trans hmin_c_pos.le hc'
    have h1 : c_raw * ‖z‖ ^ m ≤ c' * (‖u‖ ^ m + ‖w‖ ^ m) := by
      calc c_raw * ‖z‖ ^ m = min c_α c_β * ((1 / 2 : ℝ) ^ m * ‖z‖ ^ m) := by
            dsimp only [c_raw]; ring
        _ ≤ min c_α c_β * ‖u‖ ^ m := mul_le_mul_of_nonneg_left hu_m hmin_c_pos.le
        _ ≤ c' * ‖u‖ ^ m := mul_le_mul_of_nonneg_right hc' hum_nn
        _ ≤ c' * (‖u‖ ^ m + ‖w‖ ^ m) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hwm_nn) hc'_nn
    linarith only [h1]
  have hε_α_le : ε ≤ ε_α := (min_le_left _ _).trans (min_le_left _ _)
  have hε_β_le : ε ≤ ε_β := (min_le_left _ _).trans (min_le_right _ _)
  have herr_α1 : |berezinKernel m α z u - berezinModelKernel m α z u| ≤
      C_max * Real.exp (-c_raw * ‖z‖ ^ m) := by
    have hraw := hB_α z u hz_α hu_α (harg_zu.trans_le hε_α_le)
    simp only [berezinModelKernel, bergmanPhaseDiff]
    exact hraw.trans (mul_le_mul (le_max_left _ _) (hdecay_zu (min_le_left _ _))
      (Real.exp_pos _).le hC_max.le)
  have herr_β1 : |berezinKernel m β z u - berezinModelKernel m β z u| ≤
      C_max * Real.exp (-c_raw * ‖z‖ ^ m) := by
    have hraw := hB_β z u hz_β hu_β (harg_zu.trans_le hε_β_le)
    simp only [berezinModelKernel, bergmanPhaseDiff]
    exact hraw.trans (mul_le_mul (le_max_right _ _) (hdecay_zu (min_le_right _ _))
      (Real.exp_pos _).le hC_max.le)
  have herr_α2 : |berezinKernel m α u w - berezinModelKernel m α u w| ≤
      C_max * Real.exp (-c_raw * ‖z‖ ^ m) := by
    have hraw := hB_α u w hu_α hw_α (harg_uw.trans_le hε_α_le)
    simp only [berezinModelKernel, bergmanPhaseDiff]
    exact hraw.trans (mul_le_mul (le_max_left _ _) (hdecay_uw (min_le_left _ _))
      (Real.exp_pos _).le hC_max.le)
  have herr_β2 : |berezinKernel m β u w - berezinModelKernel m β u w| ≤
      C_max * Real.exp (-c_raw * ‖z‖ ^ m) := by
    have hraw := hB_β u w hu_β hw_β (harg_uw.trans_le hε_β_le)
    simp only [berezinModelKernel, bergmanPhaseDiff]
    exact hraw.trans (mul_le_mul (le_max_right _ _) (hdecay_uw (min_le_right _ _))
      (Real.exp_pos _).le hC_max.le)
  have hpoly_absorb :
      (A_pref * ‖z‖ ^ (m - 2) + (1 + C_max)) * Real.exp (-c_raw * ‖z‖ ^ m) ≤
        K_poly * Real.exp (-c * ‖z‖ ^ m) :=
    commutatorKernelDiff_poly_absorb hm hA_pref hC_max hc_pos hc_eq hz1
  have hprod_err : ∀ (γ₁ γ₂ : ℝ) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
      (hγ₁_max : γ₁ ≤ max α β) (hγ₂_max : γ₂ ≤ max α β)
      (h1 : |berezinKernel m γ₁ z u - berezinModelKernel m γ₁ z u| ≤
        C_max * Real.exp (-c_raw * ‖z‖ ^ m))
      (h2 : |berezinKernel m γ₂ u w - berezinModelKernel m γ₂ u w| ≤
        C_max * Real.exp (-c_raw * ‖z‖ ^ m)),
      |berezinKernel m γ₁ z u * berezinKernel m γ₂ u w -
        berezinModelKernel m γ₁ z u * berezinModelKernel m γ₂ u w| ≤
        2 * C_max * K_poly * Real.exp (-c * ‖z‖ ^ m) := by
    intro γ₁ γ₂ hγ₁ hγ₂ hγ₁_max hγ₂_max h1 h2
    have hsplit : berezinKernel m γ₁ z u * berezinKernel m γ₂ u w -
        berezinModelKernel m γ₁ z u * berezinModelKernel m γ₂ u w =
        (berezinKernel m γ₁ z u - berezinModelKernel m γ₁ z u) * berezinKernel m γ₂ u w +
          berezinModelKernel m γ₁ z u * (berezinKernel m γ₂ u w - berezinModelKernel m γ₂ u w) := by
      ring
    have hzm_nn : 0 ≤ ‖z‖ ^ m := Real.rpow_nonneg (norm_nonneg z) m
    have hexp_le1 : Real.exp (-c_raw * ‖z‖ ^ m) ≤ 1 := by
      rw [Real.exp_le_one_iff, neg_mul]
      exact neg_nonpos.mpr (mul_nonneg hc_raw.le hzm_nn)
    have hB2_le : berezinKernel m γ₂ u w ≤ A_pref * ‖z‖ ^ (m - 2) + (1 + C_max) := by
      have hM2 := berezinModelKernel_le hm hα hγ₂ hγ₂_max hz_pos u w hw_le
      have h2_ub := (abs_le.mp h2).2
      have h2_le : C_max * Real.exp (-c_raw * ‖z‖ ^ m) ≤ C_max := by
        simpa using mul_le_mul_of_nonneg_left hexp_le1 hC_max.le
      change berezinModelKernel m γ₂ u w ≤ A_pref * ‖z‖ ^ (m - 2) at hM2
      linarith only [hM2, h2_ub, h2_le]
    have hM1_le : berezinModelKernel m γ₁ z u ≤ A_pref * ‖z‖ ^ (m - 2) + (1 + C_max) := by
      have hM1 := berezinModelKernel_le hm hα hγ₁ hγ₁_max hz_pos z u hu_le
      change berezinModelKernel m γ₁ z u ≤ A_pref * ‖z‖ ^ (m - 2) at hM1
      linarith only [hM1, hC_max]
    have hB2_nn : 0 ≤ berezinKernel m γ₂ u w := berezinKernel_nonneg hm0 hγ₂ u w
    have hM1_nn : 0 ≤ berezinModelKernel m γ₁ z u := berezinModelKernel_nonneg hγ₁ z u
    have htri : |berezinKernel m γ₁ z u * berezinKernel m γ₂ u w -
        berezinModelKernel m γ₁ z u * berezinModelKernel m γ₂ u w| ≤
        |berezinKernel m γ₁ z u - berezinModelKernel m γ₁ z u| * berezinKernel m γ₂ u w +
          berezinModelKernel m γ₁ z u * |berezinKernel m γ₂ u w - berezinModelKernel m γ₂ u w| := by
      rw [hsplit]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg hB2_nn]
      · rw [abs_mul, abs_of_nonneg hM1_nn]
    have hsum_nn : 0 ≤ A_pref * ‖z‖ ^ (m - 2) + (1 + C_max) :=
      add_nonneg (mul_nonneg hA_pref (Real.rpow_nonneg hz_pos.le _)) (by linarith only [hC_max])
    calc |berezinKernel m γ₁ z u * berezinKernel m γ₂ u w -
            berezinModelKernel m γ₁ z u * berezinModelKernel m γ₂ u w|
        ≤ (C_max * Real.exp (-c_raw * ‖z‖ ^ m)) * (A_pref * ‖z‖ ^ (m - 2) + (1 + C_max)) +
          (A_pref * ‖z‖ ^ (m - 2) + (1 + C_max)) * (C_max * Real.exp (-c_raw * ‖z‖ ^ m)) :=
          htri.trans (add_le_add
            (mul_le_mul h1 hB2_le hB2_nn (mul_nonneg hC_max.le (Real.exp_pos _).le))
            (mul_le_mul hM1_le h2 (abs_nonneg _) hsum_nn))
      _ = (2 * C_max) *
            ((A_pref * ‖z‖ ^ (m - 2) + (1 + C_max)) * Real.exp (-c_raw * ‖z‖ ^ m)) := by ring
      _ ≤ (2 * C_max) * (K_poly * Real.exp (-c * ‖z‖ ^ m)) :=
          mul_le_mul_of_nonneg_left hpoly_absorb (by linarith only [hC_max])
      _ = 2 * C_max * K_poly * Real.exp (-c * ‖z‖ ^ m) := by ring
  have h1 := hprod_err α β hα hβ (le_max_left α β) (le_max_right α β) herr_α1 herr_β2
  have h2 := hprod_err β α hβ hα (le_max_right α β) (le_max_left α β) herr_β1 herr_α2
  have hrearr : (berezinKernel m α z u * berezinKernel m β u w -
        berezinKernel m β z u * berezinKernel m α u w) -
      (berezinModelKernel m α z u * berezinModelKernel m β u w -
        berezinModelKernel m β z u * berezinModelKernel m α u w) =
      (berezinKernel m α z u * berezinKernel m β u w -
        berezinModelKernel m α z u * berezinModelKernel m β u w) -
      (berezinKernel m β z u * berezinKernel m α u w -
        berezinModelKernel m β z u * berezinModelKernel m α u w) := by ring
  change |commutatorKernelDiff m α β z u w -
    ((m ^ 2 / (4 * Real.pi)) ^ 2 * α * β) * ‖u * w‖ ^ (m - 2) *
      (Real.exp (-α * bergmanPhaseDiff m z u - β * bergmanPhaseDiff m u w) -
        Real.exp (-β * bergmanPhaseDiff m z u - α * bergmanPhaseDiff m u w))| ≤
    C_far * Real.exp (-c * ‖z‖ ^ m)
  rw [commutatorKernelDiff_def, ← berezinModelKernel_diff_id, hrearr]
  calc |(berezinKernel m α z u * berezinKernel m β u w -
          berezinModelKernel m α z u * berezinModelKernel m β u w) -
        (berezinKernel m β z u * berezinKernel m α u w -
          berezinModelKernel m β z u * berezinModelKernel m α u w)|
      ≤ |berezinKernel m α z u * berezinKernel m β u w -
          berezinModelKernel m α z u * berezinModelKernel m β u w| +
        |berezinKernel m β z u * berezinKernel m α u w -
          berezinModelKernel m β z u * berezinModelKernel m α u w| := abs_sub _ _
    _ ≤ 2 * C_max * K_poly * Real.exp (-c * ‖z‖ ^ m) +
          2 * C_max * K_poly * Real.exp (-c * ‖z‖ ^ m) := add_le_add h1 h2
    _ = C_far * Real.exp (-c * ‖z‖ ^ m) := by dsimp only [C_far]; ring

public section

/-- **Lemma 3.3 (`\label{stronglem}`, `\eqref{t5}`)**: near-diagonal Gaussian expansion of the
commutator difference kernel `G_{\alpha,\beta}(z, u, w)` for all `z ∈ ℂ` and
`u, w ∈ D_\alpha(z, R)`:
`|G_{\alpha,\beta}(z, u, w) - (m^2 / (4 * π))^2 * α * β * ‖u * w‖ ^ (m - 2) *`
`(exp(-α * E(z, u) - β * E(u, w)) - exp(-β * E(z, u) - α * E(u, w)))| ≤ C * exp(-c * ‖z‖^m)`,
where `E(x, y) = ‖x‖^m + ‖y‖^m - 2 * Re((x * conj y)^(m/2))` is the rotation-invariant form of
`‖\tilde x - \tilde y‖^2`. -/
theorem exists_commutatorKernelDiff_sub_le {m α β R : ℝ}
    (hm : 2 < m) (hα : 0 < α) (hβ : 0 < β) (hR : 0 < R) :
    ∃ C > 0, ∃ c > 0, ∀ z u w : ℂ,
      u ∈ bergmanBall m α z R → w ∈ bergmanBall m α z R →
      |commutatorKernelDiff m α β z u w -
        ((m ^ 2 / (4 * Real.pi)) ^ 2 * α * β) *
          ‖u * w‖ ^ (m - 2) *
          (Real.exp (-α * (‖z‖ ^ m + ‖u‖ ^ m -
                2 * ((z * starRingEnd ℂ u) ^ ((m / 2 : ℝ) : ℂ)).re) -
              β * (‖u‖ ^ m + ‖w‖ ^ m -
                2 * ((u * starRingEnd ℂ w) ^ ((m / 2 : ℝ) : ℂ)).re)) -
            Real.exp (-β * (‖z‖ ^ m + ‖u‖ ^ m -
                2 * ((z * starRingEnd ℂ u) ^ ((m / 2 : ℝ) : ℂ)).re) -
              α * (‖u‖ ^ m + ‖w‖ ^ m -
                2 * ((u * starRingEnd ℂ w) ^ ((m / 2 : ℝ) : ℂ)).re)))| ≤
        C * Real.exp (-c * ‖z‖ ^ m) := by
  have hm0 : 0 < m := by linarith
  obtain ⟨R₀, hR₀, C_far, hC_far, c, hc_pos, hfar⟩ :=
    commutatorKernelDiff_far_bound hm hα hβ hR
  obtain ⟨Rw, hRw, hball_bd⟩ := norm_bergmanBall_bounded (R := R) hm hα R₀
  obtain ⟨C_glob, hC_glob, c_glob, hc_glob, hglob⟩ := abs_commutatorKernelDiff_le hm hα hβ
  let B_rad : ℝ := max 1 (max R₀ Rw)
  let S_rad : ℝ := ((m * Real.sqrt α) / 2) * B_rad ^ (m / 2 - 1)
  let k₀ : ℝ := m ^ 2 / (4 * Real.pi)
  let K_near : ℝ := C_glob * S_rad ^ 4 + 2 * (k₀ ^ 2 * α * β) * (Rw * Rw) ^ (m - 2)
  let C : ℝ := max C_far (K_near * Real.exp (c * R₀ ^ m))
  refine ⟨C, lt_of_lt_of_le hC_far (le_max_left _ _), c, hc_pos, fun z u w hu hw ↦ ?_⟩
  by_cases hz : R₀ ≤ ‖z‖
  · exact (hfar z u w hz hu hw).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · push Not at hz
    rw [mem_bergmanBall_iff] at hu hw
    have hu_Rw : ‖u‖ ≤ Rw := hball_bd z u hz.le hu
    have hw_Rw : ‖w‖ ≤ Rw := hball_bd z w hz.le hw
    have hinv_le : ∀ x : ℂ, ‖x‖ ≤ B_rad → (intrinsicScale m α x)⁻¹ ≤ S_rad := by
      intro x hx
      rw [inv_intrinsicScale_eq']
      dsimp only [S_rad]
      have hB1 : 1 ≤ B_rad := le_max_left 1 _
      have hmx : max 1 ‖x‖ ≤ B_rad := max_le hB1 hx
      have hpow : (max 1 ‖x‖) ^ (m / 2 - 1) ≤ B_rad ^ (m / 2 - 1) :=
        Real.rpow_le_rpow (by positivity) hmx (by linarith only [hm])
      exact mul_le_mul_of_nonneg_left hpow (by positivity)
    have hz_B : ‖z‖ ≤ B_rad := hz.le.trans ((le_max_left R₀ Rw).trans (le_max_right 1 _))
    have hu_B : ‖u‖ ≤ B_rad := hu_Rw.trans ((le_max_right R₀ Rw).trans (le_max_right 1 _))
    have hw_B : ‖w‖ ≤ B_rad := hw_Rw.trans ((le_max_right R₀ Rw).trans (le_max_right 1 _))
    have hS_nn : 0 ≤ S_rad := by
      have : 0 < B_rad := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
      dsimp only [S_rad]; positivity
    have hG_bd : |commutatorKernelDiff m α β z u w| ≤ C_glob * S_rad ^ 4 := by
      have h1 := hglob z u w
      have hexp1 :
          Real.exp (-c_glob * (bergmanDist m α z u ^ 2 + bergmanDist m α u w ^ 2)) ≤ 1 := by
        rw [Real.exp_le_one_iff, neg_mul]
        exact neg_nonpos.mpr (mul_nonneg hc_glob.le (add_nonneg (sq_nonneg _) (sq_nonneg _)))
      have hden_pos :
          0 < intrinsicScale m α z * intrinsicScale m α w * (intrinsicScale m α u) ^ 2 :=
        mul_pos (mul_pos (intrinsicScale_pos hm0 hα z) (intrinsicScale_pos hm0 hα w))
          (sq_pos_of_pos (intrinsicScale_pos hm0 hα u))
      have hinv_prod :
          (intrinsicScale m α z * intrinsicScale m α w * (intrinsicScale m α u) ^ 2)⁻¹ ≤
            S_rad ^ 4 := by
        rw [mul_inv, mul_inv, ← inv_pow]
        have hiz := hinv_le z hz_B
        have hiw := hinv_le w hw_B
        have hiu := hinv_le u hu_B
        have hiz_nn : 0 ≤ (intrinsicScale m α z)⁻¹ :=
          inv_nonneg.mpr (intrinsicScale_pos hm0 hα z).le
        have hiw_nn : 0 ≤ (intrinsicScale m α w)⁻¹ :=
          inv_nonneg.mpr (intrinsicScale_pos hm0 hα w).le
        have hiu_nn : 0 ≤ (intrinsicScale m α u)⁻¹ :=
          inv_nonneg.mpr (intrinsicScale_pos hm0 hα u).le
        have hiu2 : ((intrinsicScale m α u)⁻¹) ^ 2 ≤ S_rad ^ 2 := by
          simpa only [sq] using mul_le_mul hiu hiu hiu_nn hS_nn
        calc (intrinsicScale m α z)⁻¹ * (intrinsicScale m α w)⁻¹ * ((intrinsicScale m α u)⁻¹) ^ 2
            ≤ (S_rad * S_rad) * S_rad ^ 2 :=
              mul_le_mul (mul_le_mul hiz hiw hiw_nn hS_nn) hiu2 (sq_nonneg _)
                (mul_nonneg hS_nn hS_nn)
          _ = S_rad ^ 4 := by ring
      calc |commutatorKernelDiff m α β z u w|
          ≤ C_glob * (Real.exp (-c_glob * (bergmanDist m α z u ^ 2 + bergmanDist m α u w ^ 2)) /
              (intrinsicScale m α z * intrinsicScale m α w * (intrinsicScale m α u) ^ 2)) := h1
        _ ≤ C_glob * (1 / (intrinsicScale m α z * intrinsicScale m α w *
              (intrinsicScale m α u) ^ 2)) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right hexp1 hden_pos.le) hC_glob.le
        _ = C_glob * (intrinsicScale m α z * intrinsicScale m α w *
              (intrinsicScale m α u) ^ 2)⁻¹ := by rw [one_div]
        _ ≤ C_glob * S_rad ^ 4 := mul_le_mul_of_nonneg_left hinv_prod hC_glob.le
    have hE_zu : 0 ≤ bergmanPhaseDiff m z u := bergmanPhaseDiff_nonneg hm0 z u
    have hE_uw : 0 ≤ bergmanPhaseDiff m u w := bergmanPhaseDiff_nonneg hm0 u w
    have hmod_bd : |((m ^ 2 / (4 * Real.pi)) ^ 2 * α * β) * ‖u * w‖ ^ (m - 2) *
          (Real.exp (-α * bergmanPhaseDiff m z u - β * bergmanPhaseDiff m u w) -
            Real.exp (-β * bergmanPhaseDiff m z u - α * bergmanPhaseDiff m u w))| ≤
        2 * (k₀ ^ 2 * α * β) * (Rw * Rw) ^ (m - 2) := by
      have he1 : Real.exp (-α * bergmanPhaseDiff m z u - β * bergmanPhaseDiff m u w) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        linarith only [mul_nonneg hα.le hE_zu, mul_nonneg hβ.le hE_uw]
      have he2 : Real.exp (-β * bergmanPhaseDiff m z u - α * bergmanPhaseDiff m u w) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        linarith only [mul_nonneg hβ.le hE_zu, mul_nonneg hα.le hE_uw]
      have hdiff_exp :
          |Real.exp (-α * bergmanPhaseDiff m z u - β * bergmanPhaseDiff m u w) -
            Real.exp (-β * bergmanPhaseDiff m z u - α * bergmanPhaseDiff m u w)| ≤ 2 := by
        calc |Real.exp (-α * bergmanPhaseDiff m z u - β * bergmanPhaseDiff m u w) -
              Real.exp (-β * bergmanPhaseDiff m z u - α * bergmanPhaseDiff m u w)|
            ≤ |Real.exp (-α * bergmanPhaseDiff m z u - β * bergmanPhaseDiff m u w)| +
              |Real.exp (-β * bergmanPhaseDiff m z u - α * bergmanPhaseDiff m u w)| :=
              abs_sub _ _
          _ = Real.exp (-α * bergmanPhaseDiff m z u - β * bergmanPhaseDiff m u w) +
              Real.exp (-β * bergmanPhaseDiff m z u - α * bergmanPhaseDiff m u w) := by
              rw [abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
          _ ≤ 1 + 1 := add_le_add he1 he2
          _ = 2 := by norm_num
      have huw_pow : ‖u * w‖ ^ (m - 2) ≤ (Rw * Rw) ^ (m - 2) := by
        rw [norm_mul]
        exact Real.rpow_le_rpow (mul_nonneg (norm_nonneg u) (norm_nonneg w))
          (mul_le_mul hu_Rw hw_Rw (norm_nonneg w) hRw.le) (by linarith only [hm])
      have hpre_pos : 0 < (m ^ 2 / (4 * Real.pi)) ^ 2 * α * β := by positivity
      rw [abs_mul, abs_mul, abs_of_pos hpre_pos,
        abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      dsimp only [k₀]
      calc ((m ^ 2 / (4 * Real.pi)) ^ 2 * α * β) * ‖u * w‖ ^ (m - 2) *
            |Real.exp (-α * bergmanPhaseDiff m z u - β * bergmanPhaseDiff m u w) -
              Real.exp (-β * bergmanPhaseDiff m z u - α * bergmanPhaseDiff m u w)|
          ≤ ((m ^ 2 / (4 * Real.pi)) ^ 2 * α * β) * (Rw * Rw) ^ (m - 2) * 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_left huw_pow hpre_pos.le) hdiff_exp
              (abs_nonneg _)
              (mul_nonneg hpre_pos.le (Real.rpow_nonneg (mul_nonneg hRw.le hRw.le) _))
        _ = 2 * ((m ^ 2 / (4 * Real.pi)) ^ 2 * α * β) * (Rw * Rw) ^ (m - 2) := by ring
    have hexp_near : 1 ≤ Real.exp (c * R₀ ^ m) * Real.exp (-c * ‖z‖ ^ m) := by
      rw [← Real.exp_add]
      refine Real.one_le_exp ?_
      have hpow : ‖z‖ ^ m ≤ R₀ ^ m := Real.rpow_le_rpow (norm_nonneg z) hz.le hm0.le
      have hmul := mul_le_mul_of_nonneg_left hpow hc_pos.le
      linarith only [hmul]
    have hK_nn : 0 ≤ K_near :=
      add_nonneg (mul_nonneg hC_glob.le (pow_nonneg hS_nn 4))
        (mul_nonneg (mul_nonneg zero_le_two
            (mul_nonneg (mul_nonneg (sq_nonneg k₀) hα.le) hβ.le))
          (Real.rpow_nonneg (mul_nonneg hRw.le hRw.le) _))
    change |commutatorKernelDiff m α β z u w -
      ((m ^ 2 / (4 * Real.pi)) ^ 2 * α * β) * ‖u * w‖ ^ (m - 2) *
        (Real.exp (-α * bergmanPhaseDiff m z u - β * bergmanPhaseDiff m u w) -
          Real.exp (-β * bergmanPhaseDiff m z u - α * bergmanPhaseDiff m u w))| ≤
      C * Real.exp (-c * ‖z‖ ^ m)
    calc |commutatorKernelDiff m α β z u w -
            ((m ^ 2 / (4 * Real.pi)) ^ 2 * α * β) * ‖u * w‖ ^ (m - 2) *
              (Real.exp (-α * bergmanPhaseDiff m z u - β * bergmanPhaseDiff m u w) -
                Real.exp (-β * bergmanPhaseDiff m z u - α * bergmanPhaseDiff m u w))|
        ≤ |commutatorKernelDiff m α β z u w| +
            |((m ^ 2 / (4 * Real.pi)) ^ 2 * α * β) * ‖u * w‖ ^ (m - 2) *
              (Real.exp (-α * bergmanPhaseDiff m z u - β * bergmanPhaseDiff m u w) -
                Real.exp (-β * bergmanPhaseDiff m z u - α * bergmanPhaseDiff m u w))| :=
          abs_sub _ _
      _ ≤ K_near := add_le_add hG_bd hmod_bd
      _ ≤ K_near * (Real.exp (c * R₀ ^ m) * Real.exp (-c * ‖z‖ ^ m)) := by
          simpa using mul_le_mul_of_nonneg_left hexp_near hK_nn
      _ = (K_near * Real.exp (c * R₀ ^ m)) * Real.exp (-c * ‖z‖ ^ m) := by ring
      _ ≤ C * Real.exp (-c * ‖z‖ ^ m) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

end

end

end Papers.arxiv_2610_33937
