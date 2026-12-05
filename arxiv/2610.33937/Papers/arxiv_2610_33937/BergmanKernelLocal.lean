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

public import Papers.arxiv_2610_33937.BergmanKernelDecay

import PaperLib.Analysis.Complex.HadamardOrderTwo
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Local and Diagonal Reproducing Kernel Bounds in the Intrinsic Metric (Lemma 3.1)

This module formalizes the near-diagonal and diagonal parts of Lemma 3.1 (`\label{kerlem}`, lines
436–441 and 499) of Alexander Borichev, Gérard Fantolini, and El-Hassan Youssfi, *Berezin Transform
Commutators* (`arXiv:2610.33937`), together with a counterexample showing that the unrestricted
lower bounds in `\eqref{k3}`, `\eqref{tfloc}`, and `\eqref{kk2}` require a large-`|z|` threshold
`R₀ ≤ ‖z‖`:

- `norm_genFockKernel_le_of_bergmanDist_lt` and `norm_genFockKernel_asymp_of_bergmanDist_lt`
  (`\eqref{tfloc}`): near-diagonal bounds on intrinsic Bergman balls `d_\alpha(z, w) < R`.
- `genFockKernel_diag_asymp` (`\eqref{inequ:diag-Ker-est}`): two-sided diagonal bound
  `K_\alpha(z, z) \asymp \tau_\alpha(z)⁻² e^{\alpha ‖z‖^m}`.
- `exists_mittagLeffler_half_eq_zero`, `exists_genFockKernel_eq_zero_of_four`,
  `not_genFockKernel_asymp_unrestricted`, `not_berezinKernel_asymp_unrestricted`, and
  `not_genFockKernel_near_lower_unrestricted`: standard-Lean-axioms counterexample at `m = 4`
  for every `α > 0`.

## Main declarations

- `Papers.«arxiv-2610.33937».norm_genFockKernel_le_of_bergmanDist_lt`
- `Papers.«arxiv-2610.33937».norm_genFockKernel_asymp_of_bergmanDist_lt`
- `Papers.«arxiv-2610.33937».genFockKernel_diag_asymp`
- `Papers.«arxiv-2610.33937».exists_mittagLeffler_half_eq_zero`
- `Papers.«arxiv-2610.33937».exists_genFockKernel_eq_zero_of_four`
- `Papers.«arxiv-2610.33937».not_genFockKernel_asymp_unrestricted`
- `Papers.«arxiv-2610.33937».not_berezinKernel_asymp_unrestricted`
- `Papers.«arxiv-2610.33937».not_genFockKernel_near_lower_unrestricted`

## Source correspondence

From `BFY2-l.tex` (`arXiv:2610.33937`):

- Lemma 3.1 (`\label{kerlem}`, lines 436–441): `\eqref{tfloc}`, `\eqref{inequ:diag-Ker-est}`.
- Section 3 (`\eqref{k3}`, lines 419–421) and Lemma 3.2 (`\eqref{kk2}`, lines 517–520):
  counterexample to unrestricted lower bounds (`not_genFockKernel_near_lower_unrestricted`,
  `not_genFockKernel_asymp_unrestricted`, `not_berezinKernel_asymp_unrestricted`).

## Formalization notes

In Section 3 (`BFY2-l.tex`, lines 419–421 `\eqref{k3}`, lines 436–439 `\eqref{tfloc}`, and
lines 517–520 `\eqref{kk2}`, `arXiv:2610.33937`), the two-sided lower bounds are stated for all
`z, w ∈ ℂ` (without a large-`|z|` threshold `R₀ ≤ ‖z‖`). Because `E_{1/2, 1/2}` has a complex
zero (`exists_mittagLeffler_half_eq_zero`), at `m = 4` and any `α > 0` there exist `z ≠ 0` and `w`
with `K_α(z, w) = 0` and `B_α(z, w) = 0`, refuting all three unrestricted lower bounds for
sufficiently large `R`. Adding the large-`|z|` threshold `R₀ ≤ ‖z‖` repairs `\eqref{k3}`,
`\eqref{tfloc}`, and `\eqref{kk2}` while preserving every downstream result. See
`Papers/arxiv-2610.33937/README.md` (`## Formalization Notes`).
-/

namespace Papers.arxiv_2610_33937

noncomputable section

open scoped Topology
open Filter MeasureTheory Set

private lemma inv_intrinsicScale_eq_loc {m α : ℝ} (z : ℂ) :
    (intrinsicScale m α z)⁻¹ = ((m * Real.sqrt α) / 2) * (max 1 ‖z‖) ^ (m / 2 - 1) := by
  rw [intrinsicScale_def]
  have hmax : 0 < max 1 ‖z‖ := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  rw [mul_inv, inv_div, ← Real.rpow_neg hmax.le]
  congr 2; ring

private lemma inv_intrinsicScale_sq_eq {m α : ℝ} (z : ℂ) :
    ((intrinsicScale m α z) ^ 2)⁻¹ =
      (((m * Real.sqrt α) / 2) ^ 2) * (max 1 ‖z‖) ^ (m - 2) := by
  rw [← inv_pow, inv_intrinsicScale_eq_loc, mul_pow]
  have hmax : 0 < max 1 ‖z‖ := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  have hp : ((max 1 ‖z‖) ^ (m / 2 - 1)) ^ 2 = (max 1 ‖z‖) ^ (m - 2) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hmax.le, Nat.cast_ofNat]
    congr 1; ring
  rw [hp]

private lemma one_add_rpow_le_inv_intrinsicScale_sq {m α : ℝ} (hm : 2 < m) (hα : 0 < α) (z : ℂ) :
    (1 + ‖z‖) ^ (m - 2) ≤
      ((2 : ℝ) ^ (m - 2) / ((m * Real.sqrt α) / 2) ^ 2) * ((intrinsicScale m α z) ^ 2)⁻¹ := by
  let A : ℝ := (m * Real.sqrt α) / 2
  have hA : 0 < A := by positivity
  rw [inv_intrinsicScale_sq_eq]
  have h1z : 1 + ‖z‖ ≤ 2 * max 1 ‖z‖ := by
    have h1 : (1 : ℝ) ≤ max 1 ‖z‖ := le_max_left 1 _
    have h2 : ‖z‖ ≤ max 1 ‖z‖ := le_max_right 1 _
    linarith
  have hrp : (1 + ‖z‖) ^ (m - 2) ≤ (2 : ℝ) ^ (m - 2) * (max 1 ‖z‖) ^ (m - 2) := by
    calc (1 + ‖z‖) ^ (m - 2)
        ≤ (2 * max 1 ‖z‖) ^ (m - 2) := Real.rpow_le_rpow (by positivity) h1z (by linarith)
      _ = (2 : ℝ) ^ (m - 2) * (max 1 ‖z‖) ^ (m - 2) := Real.mul_rpow (by norm_num) (by positivity)
  have hA2 : 0 < A ^ 2 := sq_pos_of_pos hA
  calc (1 + ‖z‖) ^ (m - 2)
      ≤ (2 : ℝ) ^ (m - 2) * (max 1 ‖z‖) ^ (m - 2) := hrp
    _ = ((2 : ℝ) ^ (m - 2) / A ^ 2) * (A ^ 2 * (max 1 ‖z‖) ^ (m - 2)) := by
          field_simp [hA2.ne']

private lemma inv_intrinsicScale_sq_le_one_add_rpow {m α : ℝ} (hm : 2 < m) (hα : 0 < α) (z : ℂ) :
    ((intrinsicScale m α z) ^ 2)⁻¹ ≤ (((m * Real.sqrt α) / 2) ^ 2) * (1 + ‖z‖) ^ (m - 2) := by
  rw [inv_intrinsicScale_sq_eq]
  have hmax : max 1 ‖z‖ ≤ 1 + ‖z‖ := max_le (by linarith [norm_nonneg z]) (by linarith)
  have hrp : (max 1 ‖z‖) ^ (m - 2) ≤ (1 + ‖z‖) ^ (m - 2) :=
    Real.rpow_le_rpow (by positivity) hmax (by linarith)
  exact mul_le_mul_of_nonneg_left hrp (by positivity)

public section

/-- **Lemma 3.1 (`\label{kerlem}`, `\eqref{tfloc}`, upper bound)**: for `2 < m`, `0 < α`, and
`0 < R`, there exists `c₂ > 0` such that
`‖K_α(z, w)‖ ≤ c₂ * (exp((α * ‖z‖^m + α * ‖w‖^m) / 2) / τ_α(z)^2)`
whenever `bergmanDist m α z w < R`. -/
theorem norm_genFockKernel_le_of_bergmanDist_lt {m α R : ℝ}
    (hm : 2 < m) (hα : 0 < α) (hR : 0 < R) :
    ∃ c₂ > 0, ∀ z w : ℂ, bergmanDist m α z w < R →
      ‖genFockKernel m α z w‖ ≤
        c₂ * (Real.exp ((α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2) / (intrinsicScale m α z) ^ 2) := by
  have hm0 : 0 < m := by linarith
  obtain ⟨R₀, _, R', hR', hsub_bd⟩ := norm_sub_le_of_bergmanDist_lt hm hα hR
  obtain ⟨c₂_near, hc₂_near, hnear⟩ := norm_genFockKernel_le_of_near hm hα hR'
  obtain ⟨Rw, hRw, hball⟩ := norm_bergmanBall_bounded (R := R) hm hα R₀
  obtain ⟨C_glob, hC_glob, hglob⟩ := norm_genFockKernel_le_global hm hα
  let A : ℝ := (m * Real.sqrt α) / 2
  have hA : 0 < A := by positivity
  let c₂_far : ℝ := c₂_near * ((2 : ℝ) ^ (m - 2) / A ^ 2)
  let c₂_cpt : ℝ := C_glob * ((R₀ * Rw) ^ (m / 2 - 1) + 1) / A ^ 2
  refine ⟨max c₂_far c₂_cpt, by positivity, fun z w hd ↦ ?_⟩
  have hbase_nn : 0 ≤ Real.exp ((α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2) / (intrinsicScale m α z) ^ 2 := by
    positivity [intrinsicScale_pos hm0 hα z]
  have hexp_eq : (α / 2) * (‖z‖ ^ m + ‖w‖ ^ m) = (α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2 := by ring
  by_cases hz : R₀ ≤ ‖z‖
  · have hzw := hsub_bd z w hz hd
    have h1 := hnear z w hzw
    rw [hexp_eq] at h1
    have hinv_z := one_add_rpow_le_inv_intrinsicScale_sq hm hα z
    have hexp_nn : 0 ≤ Real.exp ((α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2) := (Real.exp_pos _).le
    calc ‖genFockKernel m α z w‖
        ≤ c₂_near * ((1 + ‖z‖) ^ (m - 2) * Real.exp ((α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2)) := h1
      _ ≤ c₂_near * (((2 : ℝ) ^ (m - 2) / A ^ 2) * ((intrinsicScale m α z) ^ 2)⁻¹ *
            Real.exp ((α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2)) := by
          gcongr
      _ = c₂_far * (Real.exp ((α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2) / (intrinsicScale m α z) ^ 2) := by
          dsimp only [c₂_far, A]; rw [div_eq_mul_inv]; ring
      _ ≤ max c₂_far c₂_cpt *
            (Real.exp ((α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2) / (intrinsicScale m α z) ^ 2) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hbase_nn
  · push Not at hz
    have hw := hball z w hz.le hd
    have hzw_le : ‖z * w‖ ^ (m / 2 - 1) ≤ (R₀ * Rw) ^ (m / 2 - 1) := by
      rw [norm_mul]
      exact Real.rpow_le_rpow (by positivity)
        (mul_le_mul hz.le hw (norm_nonneg w) (by positivity)) (by linarith)
    have hexp_le : Real.exp (α * ((z * starRingEnd ℂ w) ^ ((m / 2 : ℝ) : ℂ)).re) ≤
        Real.exp ((α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2) := by
      refine Real.exp_le_exp.mpr ?_
      have htwo := two_re_cpow_half_le_sum_rpow hm0 z w
      nlinarith
    have hexp_ge1 : 1 ≤ Real.exp ((α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2) :=
      Real.one_le_exp (by
        positivity [Real.rpow_nonneg (norm_nonneg z) m, Real.rpow_nonneg (norm_nonneg w) m])
    have hrem_le1 : (1 + ‖z * w‖ ^ 2)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by nlinarith [norm_nonneg (z * w)])
    have hinv_z : (1 : ℝ) ≤ (1 / A ^ 2) * ((intrinsicScale m α z) ^ 2)⁻¹ := by
      rw [inv_intrinsicScale_sq_eq, one_div, inv_mul_eq_div, le_div_iff₀ (sq_pos_of_pos hA)]
      have h1 : (1 : ℝ) ≤ (max 1 ‖z‖) ^ (m - 2) :=
        Real.one_le_rpow (le_max_left 1 _) (by linarith)
      dsimp only [A]; nlinarith [sq_pos_of_pos hA]
    calc ‖genFockKernel m α z w‖
        ≤ C_glob * (‖z * w‖ ^ (m / 2 - 1) *
            Real.exp (α * ((z * starRingEnd ℂ w) ^ ((m / 2 : ℝ) : ℂ)).re) +
            (1 + ‖z * w‖ ^ 2)⁻¹) := hglob z w
      _ ≤ C_glob * (((R₀ * Rw) ^ (m / 2 - 1) + 1) *
            Real.exp ((α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2)) := by
          refine mul_le_mul_of_nonneg_left ?_ hC_glob.le
          have h1 : ‖z * w‖ ^ (m / 2 - 1) *
              Real.exp (α * ((z * starRingEnd ℂ w) ^ ((m / 2 : ℝ) : ℂ)).re) ≤
              (R₀ * Rw) ^ (m / 2 - 1) * Real.exp ((α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2) :=
            mul_le_mul hzw_le hexp_le (Real.exp_pos _).le (by positivity)
          linarith
      _ ≤ c₂_cpt * (Real.exp ((α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2) / (intrinsicScale m α z) ^ 2) := by
          dsimp only [c₂_cpt]; rw [div_eq_mul_inv]
          have hpos : 0 ≤ C_glob * ((R₀ * Rw) ^ (m / 2 - 1) + 1) *
              Real.exp ((α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2) := by positivity
          calc C_glob * (((R₀ * Rw) ^ (m / 2 - 1) + 1) *
                Real.exp ((α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2))
              = (C_glob * ((R₀ * Rw) ^ (m / 2 - 1) + 1) *
                  Real.exp ((α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2)) * 1 := by ring
            _ ≤ (C_glob * ((R₀ * Rw) ^ (m / 2 - 1) + 1) *
                  Real.exp ((α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2)) *
                  ((1 / A ^ 2) * ((intrinsicScale m α z) ^ 2)⁻¹) :=
                mul_le_mul_of_nonneg_left hinv_z hpos
            _ = C_glob * ((R₀ * Rw) ^ (m / 2 - 1) + 1) / A ^ 2 *
                  (Real.exp ((α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2) *
                    ((intrinsicScale m α z) ^ 2)⁻¹) := by
                ring
      _ ≤ max c₂_far c₂_cpt *
            (Real.exp ((α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2) / (intrinsicScale m α z) ^ 2) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hbase_nn

/-- **Lemma 3.1 (`\label{kerlem}`, `\eqref{tfloc}`, two-sided asymptotic)**: for `2 < m`, `0 < α`,
and `0 < R`, there exist `R₀ ≥ 1` and `0 < c₁ ≤ c₂` such that for `R₀ ≤ ‖z‖` and
`bergmanDist m α z w < R`,
`c₁ * (exp((α * ‖z‖^m + α * ‖w‖^m) / 2) / τ_α(z)^2) ≤ ‖K_α(z, w)‖ ≤ c₂ * (...)`. -/
theorem norm_genFockKernel_asymp_of_bergmanDist_lt {m α R : ℝ}
    (hm : 2 < m) (hα : 0 < α) (hR : 0 < R) :
    ∃ R₀ ≥ (1 : ℝ), ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ z w : ℂ, R₀ ≤ ‖z‖ → bergmanDist m α z w < R →
        c₁ * (Real.exp ((α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2) / (intrinsicScale m α z) ^ 2) ≤
          ‖genFockKernel m α z w‖ ∧
        ‖genFockKernel m α z w‖ ≤
          c₂ * (Real.exp ((α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2) / (intrinsicScale m α z) ^ 2) := by
  obtain ⟨R₁, hR₁, R', hR', hsub_bd⟩ := norm_sub_le_of_bergmanDist_lt hm hα hR
  obtain ⟨R₂, hR₂, c₁_near, _, hc₁_near, _, hnear⟩ := norm_genFockKernel_asymp_of_near hm hα hR'
  obtain ⟨c₂, hc₂, hub⟩ := norm_genFockKernel_le_of_bergmanDist_lt hm hα hR
  let A : ℝ := (m * Real.sqrt α) / 2
  have hA : 0 < A := by positivity
  let c₁_raw : ℝ := c₁_near / A ^ 2
  let c₁ : ℝ := min c₁_raw c₂
  refine ⟨max R₁ R₂, le_trans hR₁ (le_max_left R₁ R₂), c₁, c₂,
    lt_min (by positivity) hc₂, min_le_right _ _, fun z w hz hd ↦ ⟨?_, hub z w hd⟩⟩
  have hzw := hsub_bd z w ((le_max_left R₁ R₂).trans hz) hd
  have hlb := (hnear z w ((le_max_right R₁ R₂).trans hz) hzw).1
  have hexp_eq : (α / 2) * (‖z‖ ^ m + ‖w‖ ^ m) = (α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2 := by ring
  rw [hexp_eq] at hlb
  have hinv_z := inv_intrinsicScale_sq_le_one_add_rpow hm hα z
  have hexp_nn : 0 ≤ Real.exp ((α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2) := (Real.exp_pos _).le
  have hbase_nn : 0 ≤ Real.exp ((α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2) / (intrinsicScale m α z) ^ 2 := by
    positivity [intrinsicScale_pos (by linarith : 0 < m) hα z]
  calc c₁ * (Real.exp ((α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2) / (intrinsicScale m α z) ^ 2)
      ≤ c₁_raw * (Real.exp ((α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2) / (intrinsicScale m α z) ^ 2) :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) hbase_nn
    _ ≤ c₁_near * ((1 + ‖z‖) ^ (m - 2) * Real.exp ((α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2)) := by
        have h1 : ((intrinsicScale m α z) ^ 2)⁻¹ ≤ A ^ 2 * (1 + ‖z‖) ^ (m - 2) := hinv_z
        dsimp only [c₁_raw, A]; rw [div_eq_mul_inv]
        have hA2 : 0 < ((m * Real.sqrt α) / 2) ^ 2 := sq_pos_of_pos hA
        have h2 : (((m * Real.sqrt α) / 2) ^ 2)⁻¹ * ((intrinsicScale m α z) ^ 2)⁻¹ ≤
            (1 + ‖z‖) ^ (m - 2) := by
          rw [inv_mul_le_iff₀ hA2]
          exact h1
        calc c₁_near * (((m * Real.sqrt α) / 2) ^ 2)⁻¹ *
              (Real.exp ((α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2) * ((intrinsicScale m α z) ^ 2)⁻¹)
            = c₁_near * (((((m * Real.sqrt α) / 2) ^ 2)⁻¹ * ((intrinsicScale m α z) ^ 2)⁻¹) *
                Real.exp ((α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2)) := by ring
          _ ≤ c₁_near * ((1 + ‖z‖) ^ (m - 2) * Real.exp ((α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2)) := by
              gcongr
    _ ≤ ‖genFockKernel m α z w‖ := hlb

/-- **Lemma 3.1 (`\label{kerlem}`, `\eqref{inequ:diag-Ker-est}`)**: two-sided diagonal bound
`c₁ * (exp(α * ‖z‖^m) / τ_α(z)^2) ≤ (genFockKernel m α z z).re ≤ c₂ * (...)`
for all `z : ℂ`. -/
theorem genFockKernel_diag_asymp {m α : ℝ} (hm : 2 < m) (hα : 0 < α) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ z : ℂ,
        c₁ * (Real.exp (α * ‖z‖ ^ m) / (intrinsicScale m α z) ^ 2) ≤
          (genFockKernel m α z z).re ∧
        (genFockKernel m α z z).re ≤
          c₂ * (Real.exp (α * ‖z‖ ^ m) / (intrinsicScale m α z) ^ 2) := by
  have hm0 : 0 < m := by linarith
  obtain ⟨c₂_bd, hc₂_bd, hub_bd⟩ := norm_genFockKernel_le_of_bergmanDist_lt hm hα zero_lt_one
  obtain ⟨C_diag, hC_diag, hdiag⟩ := exists_norm_genFockKernel_diag_sub_le hm hα
  let A : ℝ := (m * Real.sqrt α) / 2
  have hA : 0 < A := by positivity
  let c_lead : ℝ := (m / 2) * Real.Gamma (2 / m) * α ^ (1 - 2 / m)
  have hc_lead : 0 < c_lead := by
    have : 0 < Real.Gamma (2 / m) := Real.Gamma_pos_of_pos (div_pos two_pos hm0)
    have : 0 < α ^ (1 - 2 / m) := Real.rpow_pos_of_pos hα _
    dsimp only [c_lead]; positivity
  let R₀ : ℝ := max 1 ((2 * C_diag / c_lead) ^ (1 / (m - 2)))
  have hR₀ : 1 ≤ R₀ := le_max_left 1 _
  have hK_cont : Continuous (fun z : ℂ ↦ (genFockKernel m α z z).re) := by
    have ha0 : 0 < 2 / m := div_pos two_pos hm0
    have hre : 0 < ((2 / m : ℝ) : ℂ).re := by simpa using ha0
    have hmlc : Continuous (Complex.mittagLeffler ((2 / m : ℝ) : ℂ) ((2 / m : ℝ) : ℂ)) :=
      (Complex.differentiable_mittagLeffler hre ((2 / m : ℝ) : ℂ)).continuous
    have harg : Continuous (fun z : ℂ ↦ ((α ^ (2 / m) : ℝ) : ℂ) * (z * starRingEnd ℂ z)) :=
      continuous_const.mul (continuous_id.mul (Complex.continuous_conj.comp continuous_id))
    exact Complex.continuous_re.comp (continuous_const.mul (hmlc.comp harg))
  have hpos_cpt : ∀ z ∈ Metric.closedBall (0 : ℂ) R₀, 0 < (genFockKernel m α z z).re :=
    fun z _ ↦ (genFockKernel_diag_pos hm0 hα z).1
  obtain ⟨z_min, hz_min_mem, hz_min⟩ :=
    (isCompact_closedBall (0 : ℂ) R₀).exists_isMinOn
      (Metric.nonempty_closedBall.mpr (by linarith)) hK_cont.continuousOn
  let m₀ : ℝ := (genFockKernel m α z_min z_min).re
  have hm₀ : 0 < m₀ := hpos_cpt z_min hz_min_mem
  let max_rhs : ℝ := Real.exp (α * R₀ ^ m) * (A ^ 2 * R₀ ^ (m - 2))
  have hmax_rhs : 0 < max_rhs := by dsimp only [max_rhs]; positivity [show 0 < R₀ by linarith]
  let c₁_cpt : ℝ := m₀ / max_rhs
  let c₁_far : ℝ := (c_lead / 2) / A ^ 2
  let c₁ : ℝ := min (min c₁_cpt c₁_far) c₂_bd
  refine ⟨c₁, c₂_bd, lt_min (lt_min (by positivity) (by positivity)) hc₂_bd, min_le_right _ _,
    fun z ↦ ⟨?_, ?_⟩⟩
  · have hbase_nn : 0 ≤ Real.exp (α * ‖z‖ ^ m) / (intrinsicScale m α z) ^ 2 := by
      positivity [intrinsicScale_pos hm0 hα z]
    by_cases hz : R₀ ≤ ‖z‖
    · have hz1 : 1 ≤ ‖z‖ := le_trans hR₀ hz
      have hz_pos : 0 < ‖z‖ := by linarith
      have h1 : (2 * C_diag / c_lead) ^ (1 / (m - 2)) ≤ ‖z‖ := (le_max_right 1 _).trans hz
      have h2 : ((2 * C_diag / c_lead) ^ (1 / (m - 2))) ^ (m - 2) ≤ ‖z‖ ^ (m - 2) :=
        Real.rpow_le_rpow (by positivity) h1 (by linarith)
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith : m - 2 ≠ 0),
        Real.rpow_one, div_le_iff₀' hc_lead] at h2
      have hexp1 : 1 ≤ Real.exp (α * ‖z‖ ^ m) := Real.one_le_exp (by positivity)
      have hdiag_z := (abs_le.mp (hdiag z)).1
      have hre_ge : (c_lead / 2) * (‖z‖ ^ (m - 2) * Real.exp (α * ‖z‖ ^ m)) ≤
          (genFockKernel m α z z).re := by
        dsimp only [c_lead] at h2 hdiag_z ⊢
        nlinarith [show 0 < ‖z‖ ^ (m - 2) by positivity]
      have hinv_z : ((intrinsicScale m α z) ^ 2)⁻¹ = A ^ 2 * ‖z‖ ^ (m - 2) := by
        rw [inv_intrinsicScale_sq_eq, max_eq_right hz1]
      calc c₁ * (Real.exp (α * ‖z‖ ^ m) / (intrinsicScale m α z) ^ 2)
          ≤ c₁_far * (Real.exp (α * ‖z‖ ^ m) / (intrinsicScale m α z) ^ 2) :=
            mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) hbase_nn
        _ = (c_lead / 2) * (‖z‖ ^ (m - 2) * Real.exp (α * ‖z‖ ^ m)) := by
            dsimp only [c₁_far]
            rw [div_eq_mul_inv (c_lead / 2), div_eq_mul_inv (Real.exp _), hinv_z]
            field_simp [hA.ne']
        _ ≤ (genFockKernel m α z z).re := hre_ge
    · push Not at hz
      have hmem : z ∈ Metric.closedBall (0 : ℂ) R₀ := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact hz.le
      have hmin_z : m₀ ≤ (genFockKernel m α z z).re := hz_min hmem
      have hinv_le : ((intrinsicScale m α z) ^ 2)⁻¹ ≤ A ^ 2 * R₀ ^ (m - 2) := by
        rw [inv_intrinsicScale_sq_eq]
        have hmax : max 1 ‖z‖ ≤ R₀ := max_le hR₀ hz.le
        have hrp : (max 1 ‖z‖) ^ (m - 2) ≤ R₀ ^ (m - 2) :=
          Real.rpow_le_rpow (by positivity) hmax (by linarith)
        exact mul_le_mul_of_nonneg_left hrp (by positivity)
      have hexp_le : Real.exp (α * ‖z‖ ^ m) ≤ Real.exp (α * R₀ ^ m) := by
        refine Real.exp_le_exp.mpr ?_
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (norm_nonneg z) hz.le hm0.le) hα.le
      have hrhs_le : Real.exp (α * ‖z‖ ^ m) / (intrinsicScale m α z) ^ 2 ≤ max_rhs := by
        rw [div_eq_mul_inv]
        dsimp only [max_rhs]
        exact mul_le_mul hexp_le hinv_le (by positivity) (Real.exp_pos _).le
      calc c₁ * (Real.exp (α * ‖z‖ ^ m) / (intrinsicScale m α z) ^ 2)
          ≤ c₁_cpt * (Real.exp (α * ‖z‖ ^ m) / (intrinsicScale m α z) ^ 2) :=
            mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) hbase_nn
        _ ≤ c₁_cpt * max_rhs := mul_le_mul_of_nonneg_left hrhs_le (by positivity)
        _ = m₀ := by dsimp only [c₁_cpt]; exact div_mul_cancel₀ _ hmax_rhs.ne'
        _ ≤ (genFockKernel m α z z).re := hmin_z
  · have hre_le : (genFockKernel m α z z).re ≤ ‖genFockKernel m α z z‖ := Complex.re_le_norm _
    have hd0 : bergmanDist m α z z < 1 := by rw [bergmanDist_self hm0 hα z]; exact zero_lt_one
    have hub := hub_bd z z hd0
    have hsum : (α * ‖z‖ ^ m + α * ‖z‖ ^ m) / 2 = α * ‖z‖ ^ m := by ring
    rw [hsum] at hub
    linarith

/-! ### 2. Counterexample to Unrestricted Local Lower Bounds (`\eqref{k3}`, `\eqref{tfloc}`,
`\eqref{kk2}`) -/

/-- The Mittag-Leffler function `E_{1/2, 1/2}` vanishes at some complex point `u ∈ ℂ`. -/
theorem exists_mittagLeffler_half_eq_zero :
    ∃ u : ℂ, Complex.mittagLeffler ((1 / 2 : ℝ) : ℂ) ((1 / 2 : ℝ) : ℂ) u = 0 := by
  by_contra hne
  push Not at hne
  let f : ℂ → ℂ := Complex.mittagLeffler ((1 / 2 : ℝ) : ℂ) ((1 / 2 : ℝ) : ℂ)
  have hf_diff : Differentiable ℂ f :=
    Complex.differentiable_mittagLeffler (by norm_num : (0 : ℝ) < ((1 / 2 : ℝ) : ℂ).re) _
  have hf_ord : TauCeti.OrderLE f 2 := by
    rw [TauCeti.orderLE_def]
    intro A' hA'
    obtain ⟨C, hC, hbd⟩ := Complex.exists_norm_mittagLeffler_self_le
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    let R₀ : ℝ := max 2 ((2 : ℝ) ^ (1 / (A' - 2)))
    rw [Asymptotics.isBigO_iff]
    refine ⟨2 * C, ?_⟩
    filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop R₀)] with z hz
    have hz2 : 2 < ‖z‖ := lt_of_le_of_lt (le_max_left _ _) hz
    have hz_pos : 0 < ‖z‖ := by linarith
    have hpow_re : (z ^ (((1 / 2 : ℝ)⁻¹ : ℝ) : ℂ)).re ≤ ‖z‖ ^ (2 : ℝ) := by
      have h1 : (z ^ (((1 / 2 : ℝ)⁻¹ : ℝ) : ℂ)).re ≤
          ‖z ^ (((1 / 2 : ℝ)⁻¹ : ℝ) : ℂ)‖ := Complex.re_le_norm _
      have h2 : ‖z ^ (((1 / 2 : ℝ)⁻¹ : ℝ) : ℂ)‖ = ‖z‖ ^ (2 : ℝ) := by
        rw [Complex.norm_cpow_real]; norm_num
      linarith
    have hbd_z := hbd z
    have hexp_1 : (1 - (1 / 2 : ℝ)) / (1 / 2 : ℝ) = 1 := by norm_num
    rw [hexp_1, Real.rpow_one] at hbd_z
    have hnorm_le_exp : ‖z‖ ≤ Real.exp (‖z‖ ^ (2 : ℝ)) := by
      calc ‖z‖ ≤ ‖z‖ ^ (2 : ℝ) := by
              rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]; nlinarith
        _ ≤ Real.exp (‖z‖ ^ (2 : ℝ)) := (Real.add_one_le_exp _).trans' (by linarith)
    have h2sq_le : 2 * ‖z‖ ^ (2 : ℝ) ≤ ‖z‖ ^ A' := by
      have hR : (2 : ℝ) ^ (1 / (A' - 2)) ≤ ‖z‖ := (le_max_right _ _).trans hz.le
      have hpow : 2 ≤ ‖z‖ ^ (A' - 2) := by
        calc (2 : ℝ) = ((2 : ℝ) ^ (1 / (A' - 2))) ^ (A' - 2) := by
                rw [← Real.rpow_mul zero_le_two, one_div_mul_cancel (by linarith), Real.rpow_one]
          _ ≤ ‖z‖ ^ (A' - 2) := Real.rpow_le_rpow (by positivity) hR (by linarith)
      calc 2 * ‖z‖ ^ (2 : ℝ) ≤ ‖z‖ ^ (A' - 2) * ‖z‖ ^ (2 : ℝ) := by gcongr
        _ = ‖z‖ ^ ((A' - 2) + 2) := (Real.rpow_add hz_pos _ _).symm
        _ = ‖z‖ ^ A' := by ring_nf
    have hinv_le : (1 + ‖z‖ ^ 2)⁻¹ ≤ Real.exp (‖z‖ ^ A') := by
      have h1 : (1 + ‖z‖ ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
      exact h1.trans (Real.one_le_exp (by positivity))
    have hprod_le : ‖z‖ * Real.exp ((z ^ (((1 / 2 : ℝ)⁻¹ : ℝ) : ℂ)).re) ≤
        Real.exp (‖z‖ ^ A') := by
      calc ‖z‖ * Real.exp ((z ^ (((1 / 2 : ℝ)⁻¹ : ℝ) : ℂ)).re)
          ≤ Real.exp (‖z‖ ^ (2 : ℝ)) * Real.exp (‖z‖ ^ (2 : ℝ)) :=
            mul_le_mul hnorm_le_exp (Real.exp_le_exp.mpr hpow_re)
              (Real.exp_pos _).le (by positivity)
        _ = Real.exp (2 * ‖z‖ ^ (2 : ℝ)) := by rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp (‖z‖ ^ A') := Real.exp_le_exp.mpr h2sq_le
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    calc ‖f z‖ ≤ C * (‖z‖ * Real.exp ((z ^ (((1 / 2 : ℝ)⁻¹ : ℝ) : ℂ)).re) +
            (1 + ‖z‖ ^ 2)⁻¹) := hbd_z
      _ ≤ C * (Real.exp (‖z‖ ^ A') + Real.exp (‖z‖ ^ A')) := by gcongr
      _ = 2 * C * Real.exp (‖z‖ ^ A') := by ring
  obtain ⟨q₀, q₁, q₂, hq⟩ :=
    Complex.exists_eq_cexp_quadratic_of_orderLE_two_ne_zero hf_diff hf_ord hne
  have hreal_norm : ∀ x : ℝ, |Real.mittagLeffler (1 / 2) (1 / 2) x| =
      Real.exp (q₀.re + q₁.re * x + q₂.re * x ^ 2) := fun x ↦ by
    have hcoe : ((Real.mittagLeffler (1 / 2) (1 / 2) x : ℝ) : ℂ) = f (x : ℂ) :=
      Complex.ofReal_mittagLeffler (1 / 2) (1 / 2) x
    have h1 : |Real.mittagLeffler (1 / 2) (1 / 2) x| = ‖f (x : ℂ)‖ := by
      rw [← hcoe, Complex.norm_real, Real.norm_eq_abs]
    rw [h1, hq (x : ℂ), Complex.norm_exp]
    congr 1
    have hsq : ((x : ℂ) ^ 2) = ((x ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [Complex.add_re, Complex.add_re, Complex.mul_re, hsq, Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have hq₂_pos : 0 < q₂.re := by
    by_contra hle
    push Not at hle
    have htend := Real.tendsto_mittagLeffler_self_div_exp
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    have hgt : ∀ᶠ x : ℝ in atTop,
        (1 / 2 : ℝ) < Real.mittagLeffler (1 / 2) (1 / 2) x /
          ((1 / 2 : ℝ)⁻¹ * x ^ ((1 - (1 / 2 : ℝ)) / (1 / 2 : ℝ)) *
            Real.exp (x ^ (1 / 2 : ℝ)⁻¹)) :=
      htend.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
    obtain ⟨M, hM⟩ := eventually_atTop.mp hgt
    let x : ℝ := max (max M 1) (|q₀.re| + |q₁.re| + 2)
    have hxM : M ≤ x := (le_max_left M 1).trans (le_max_left _ _)
    have hx1 : 1 ≤ x := (le_max_right M 1).trans (le_max_left _ _)
    have hxb : |q₀.re| + |q₁.re| + 2 ≤ x := le_max_right _ _
    have hx_pos : 0 < x := by linarith
    have hgt_x := hM x hxM
    have hden_eq : (1 / 2 : ℝ)⁻¹ * x ^ ((1 - (1 / 2 : ℝ)) / (1 / 2 : ℝ)) *
        Real.exp (x ^ (1 / 2 : ℝ)⁻¹) = 2 * x * Real.exp (x ^ 2) := by
      norm_num
    rw [hden_eq] at hgt_x
    have hden_pos : 0 < 2 * x * Real.exp (x ^ 2) := by positivity
    have hval_gt : x * Real.exp (x ^ 2) < Real.mittagLeffler (1 / 2) (1 / 2) x := by
      rw [lt_div_iff₀ hden_pos] at hgt_x; linarith
    have habs_le : x * Real.exp (x ^ 2) < |Real.mittagLeffler (1 / 2) (1 / 2) x| :=
      lt_of_lt_of_le hval_gt (le_abs_self _)
    rw [hreal_norm x] at habs_le
    have h1le : Real.exp (x ^ 2) ≤ x * Real.exp (x ^ 2) :=
      le_mul_of_one_le_left (Real.exp_pos _).le hx1
    have hexp_lt : x ^ 2 < q₀.re + q₁.re * x + q₂.re * x ^ 2 :=
      Real.exp_lt_exp.mp (lt_of_le_of_lt h1le habs_le)
    have hq0_le : q₀.re ≤ |q₀.re| := le_abs_self _
    have hq1_le : q₁.re * x ≤ |q₁.re| * x :=
      mul_le_mul_of_nonneg_right (le_abs_self _) hx_pos.le
    have hq2_le : q₂.re * x ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle (sq_nonneg x)
    nlinarith [abs_nonneg q₀.re, abs_nonneg q₁.re]
  obtain ⟨C_neg, hC_neg, hneg⟩ := Real.exists_abs_mittagLeffler_neg_le_div_one_add
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 2) (1 / 2)
  let x : ℝ := max 1 ((|q₀.re| + |q₁.re| + |Real.log C_neg| + 2) / q₂.re)
  have hx1 : 1 ≤ x := le_max_left _ _
  have hxb : (|q₀.re| + |q₁.re| + |Real.log C_neg| + 2) / q₂.re ≤ x := le_max_right _ _
  have hneg_x := hneg x (by linarith)
  rw [hreal_norm (-x)] at hneg_x
  have hC_le : Real.exp (q₀.re + q₁.re * (-x) + q₂.re * (-x) ^ 2) ≤ C_neg :=
    hneg_x.trans (div_le_self hC_neg.le (by linarith))
  have hlog_le : q₀.re + q₁.re * (-x) + q₂.re * (-x) ^ 2 ≤ Real.log C_neg := by
    rw [← Real.exp_le_exp, Real.exp_log hC_neg]; exact hC_le
  have hmul : |q₀.re| + |q₁.re| + |Real.log C_neg| + 2 ≤ q₂.re * x := by
    rwa [div_le_iff₀ hq₂_pos, mul_comm] at hxb
  have hsq_ge : (|q₀.re| + |q₁.re| + |Real.log C_neg| + 2) * x ≤ q₂.re * x ^ 2 := by
    have := mul_le_mul_of_nonneg_right hmul (by linarith : 0 ≤ x); linarith
  have hq0_ge : -|q₀.re| ≤ q₀.re := neg_abs_le _
  have hq1_ge : -(|q₁.re| * x) ≤ q₁.re * (-x) := by
    have := abs_le.mp (le_refl |q₁.re|)
    nlinarith
  have hlog_ge : Real.log C_neg ≤ |Real.log C_neg| := le_abs_self _
  nlinarith [show (-x) ^ 2 = x ^ 2 by ring, abs_nonneg q₀.re, abs_nonneg q₁.re,
    abs_nonneg (Real.log C_neg)]

/-- At `m = 4` and any `α > 0`, there exist `z ≠ 0` and `w ∈ ℂ` where both the reproducing kernel
`genFockKernel 4 α z w` and the Berezin kernel `berezinKernel 4 α z w` vanish. -/
theorem exists_genFockKernel_eq_zero_of_four {α : ℝ} (hα : 0 < α) :
    ∃ z w : ℂ, z ≠ 0 ∧ genFockKernel 4 α z w = 0 ∧ berezinKernel 4 α z w = 0 := by
  obtain ⟨u₀, hu₀⟩ := exists_mittagLeffler_half_eq_zero
  have hu₀_ne : u₀ ≠ 0 := by
    intro h0
    subst h0
    have hml0 : Complex.mittagLeffler ((1 / 2 : ℝ) : ℂ) ((1 / 2 : ℝ) : ℂ) 0 =
        (Complex.Gamma ((1 / 2 : ℝ) : ℂ))⁻¹ := by
      have h := Complex.mittagLeffler_sub_inv_Gamma
        (by norm_num : (0 : ℝ) < ((1 / 2 : ℝ) : ℂ).re) ((1 / 2 : ℝ) : ℂ) 0
      simp only [zero_mul, sub_eq_zero] at h
      exact h
    rw [hml0] at hu₀
    have hG_ne : Complex.Gamma ((1 / 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos (by norm_num : (0 : ℝ) < ((1 / 2 : ℝ) : ℂ).re)
    exact inv_ne_zero hG_ne hu₀
  let s : ℝ := α ^ (-(1 / 2 : ℝ))
  have hs_pos : 0 < s := Real.rpow_pos_of_pos hα _
  let z : ℂ := (s : ℂ) * u₀
  have hprod : ((α ^ (2 / (4 : ℝ)) : ℝ) : ℂ) * (z * starRingEnd ℂ (1 : ℂ)) = u₀ := by
    dsimp only [z, s]
    rw [map_one, mul_one, ← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add hα]
    norm_num
  have hK : genFockKernel 4 α z 1 = 0 := by
    rw [genFockKernel_def, show (2 / (4 : ℝ)) = 1 / 2 by norm_num]
    rw [show ((α ^ (1 / 2 : ℝ) : ℝ) : ℂ) * (z * starRingEnd ℂ 1) = u₀ by
      simpa [show (2 / (4 : ℝ)) = 1 / 2 by norm_num] using hprod, hu₀, mul_zero]
  refine ⟨z, 1, mul_ne_zero (Complex.ofReal_ne_zero.mpr hs_pos.ne') hu₀_ne, hK, ?_⟩
  rw [berezinKernel_def, hK, norm_zero, zero_pow two_ne_zero, zero_div, mul_zero, zero_mul]

/-- **Counterexample to unrestricted `\eqref{tfloc}` (`BFY2-l.tex`, lines 436–439)**: at `m = 4`
and any `α > 0`, the lower bound of `\eqref{tfloc}` fails without a large-`|z|` threshold
`R₀ ≤ ‖z‖`. -/
theorem not_genFockKernel_asymp_unrestricted {α : ℝ} (hα : 0 < α) :
    ¬ ∀ R : ℝ, 0 < R → ∃ c₁ > 0, ∀ z w : ℂ, bergmanDist 4 α z w < R →
      c₁ * (Real.exp ((smoothedFockWeight 4 α z + smoothedFockWeight 4 α w) / 2) /
        (intrinsicScale 4 α z) ^ 2) ≤ ‖genFockKernel 4 α z w‖ := by
  intro hall
  obtain ⟨z, w, _, hK, _⟩ := exists_genFockKernel_eq_zero_of_four hα
  let R : ℝ := bergmanDist 4 α z w + 1
  have hR : 0 < R := by linarith [bergmanDist_nonneg (by norm_num : (0 : ℝ) < 4) hα z w]
  obtain ⟨c₁, hc₁, hlb⟩ := hall R hR
  have h := hlb z w (by dsimp only [R]; linarith)
  rw [hK, norm_zero] at h
  have hpos : 0 < c₁ * (Real.exp ((smoothedFockWeight 4 α z + smoothedFockWeight 4 α w) / 2) /
      (intrinsicScale 4 α z) ^ 2) := by
    positivity [intrinsicScale_pos (by norm_num : (0 : ℝ) < 4) hα z]
  linarith

/-- **Counterexample to unrestricted `\eqref{kk2}` (`BFY2-l.tex`, lines 517–520)**: at `m = 4`
and any `α > 0`, the lower bound of `\eqref{kk2}` fails without a large-`|z|` threshold
`R₀ ≤ ‖z‖`. -/
theorem not_berezinKernel_asymp_unrestricted {α : ℝ} (hα : 0 < α) :
    ¬ ∀ R : ℝ, 0 < R → ∃ c₁ > 0, ∀ z w : ℂ, bergmanDist 4 α z w < R →
      c₁ / (intrinsicScale 4 α z) ^ 2 ≤ berezinKernel 4 α z w := by
  intro hall
  obtain ⟨z, w, _, _, hB⟩ := exists_genFockKernel_eq_zero_of_four hα
  let R : ℝ := bergmanDist 4 α z w + 1
  have hR : 0 < R := by linarith [bergmanDist_nonneg (by norm_num : (0 : ℝ) < 4) hα z w]
  obtain ⟨c₁, hc₁, hlb⟩ := hall R hR
  have h := hlb z w (by dsimp only [R]; linarith)
  rw [hB] at h
  have hpos : 0 < c₁ / (intrinsicScale 4 α z) ^ 2 := by
    positivity [intrinsicScale_pos (by norm_num : (0 : ℝ) < 4) hα z]
  linarith

/-- **Counterexample to unrestricted `\eqref{k3}` (`BFY2-l.tex`, lines 419–421)**: at `m = 4`
and any `α > 0`, the lower bound of `\eqref{k3}` fails without a large-`|z|` threshold
`R₀ ≤ ‖z‖`. -/
theorem not_genFockKernel_near_lower_unrestricted {α : ℝ} (hα : 0 < α) :
    ¬ ∀ R : ℝ, 0 < R → ∃ c₁ > 0, ∀ z w : ℂ, z ≠ 0 →
      ‖z - w‖ ≤ R * ‖z‖ ^ (1 - (4 : ℝ) / 2) →
      c₁ * ((1 + ‖z‖) ^ ((4 : ℝ) - 2) * Real.exp ((α / 2) * (‖z‖ ^ (4 : ℝ) + ‖w‖ ^ (4 : ℝ)))) ≤
        ‖genFockKernel 4 α z w‖ := by
  intro hall
  obtain ⟨z, w, hz, hK, _⟩ := exists_genFockKernel_eq_zero_of_four hα
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  let R : ℝ := ‖z - w‖ * ‖z‖ + 1
  have hR : 0 < R := by positivity
  obtain ⟨c₁, hc₁, hlb⟩ := hall R hR
  have hnear : ‖z - w‖ ≤ R * ‖z‖ ^ (1 - (4 : ℝ) / 2) := by
    rw [show (1 - (4 : ℝ) / 2) = -1 by norm_num, Real.rpow_neg_one, ← div_eq_mul_inv,
      le_div_iff₀ hz_pos]
    dsimp only [R]; linarith
  have h := hlb z w hz hnear
  rw [hK, norm_zero] at h
  have hpos : 0 < c₁ * ((1 + ‖z‖) ^ ((4 : ℝ) - 2) *
      Real.exp ((α / 2) * (‖z‖ ^ (4 : ℝ) + ‖w‖ ^ (4 : ℝ)))) := by positivity
  linarith

end

end

end Papers.arxiv_2610_33937
