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

public import Papers.arxiv_2610_33937.BergmanKernelLocal

/-!
# Berezin Kernel Decay Estimates (Lemma 3.2)

This module formalizes Lemma 3.2 (`\label{kercor}`, lines 504–538) of Alexander Borichev,
Gérard Fantolini, and El-Hassan Youssfi, *Berezin Transform Commutators* (`arXiv:2610.33937`):

1. `exists_berezinKernel_sub_exp_le` (`\eqref{kkk}`): full-sector Gaussian approximation of
   `B_\alpha(z, w)` for `|arg(z \bar w)| < \varepsilon`, `|z|, |w| \ge R_0`, with exponentially
   small remainder `O(e^{-c (‖z‖^m + ‖w‖^m)})`.
2. `berezinKernel_le_gaussian` (`\eqref{kk1}`): global Gaussian off-diagonal bound
   `B_\alpha(z, w) ≲ (\tau_\alpha(z) \tau_\alpha(w))⁻¹ e^{-c d_\alpha(z, w)^2}`.
3. `berezinKernel_le_of_bergmanDist_lt` and `berezinKernel_asymp_of_bergmanDist_lt`
   (`\eqref{kk2}`): two-sided lower and upper bounds on intrinsic Bergman balls.

## Main declarations

- `Papers.arxiv_2610_33937.exists_berezinKernel_sub_exp_le`
- `Papers.arxiv_2610_33937.berezinKernel_le_gaussian`
- `Papers.arxiv_2610_33937.berezinKernel_le_of_bergmanDist_lt`
- `Papers.arxiv_2610_33937.berezinKernel_asymp_of_bergmanDist_lt`

## Source correspondence

From `BFY2-l.tex` (`arXiv:2610.33937`):

- Lemma 3.2 (`\label{kercor}`, lines 509–538): `\eqref{kkk}`, `\eqref{kk1}`, `\eqref{kk2}`.

## Formalization notes

In Lemma 3.2 (`\eqref{kk2}`, `BFY2-l.tex`, lines 517–520, `arXiv:2610.33937`), the lower bound
`B_\alpha(z, w) \gtrsim \tau_\alpha(z)^{-2}` on `d_\alpha(z, w) < R` fails without a large-`|z|`
threshold `R₀ ≤ ‖z‖` (refuted at `m = 4` by `not_berezinKernel_asymp_unrestricted` in
`BergmanKernelLocal.lean`). Adding `R₀ ≤ ‖z‖` in `berezinKernel_asymp_of_bergmanDist_lt` repairs
the lower bound while preserving every downstream result. See `Papers/arxiv_2610_33937/README.md`
(`## Formalization Notes`).
-/

namespace Papers.arxiv_2610_33937

noncomputable section

open scoped Topology
open Filter MeasureTheory Set

/-! ### Lemma 3.2 (`\label{kercor}`): Berezin Kernel Estimates -/

private lemma inv_intrinsicScale_eq' {m α : ℝ} (z : ℂ) :
    (intrinsicScale m α z)⁻¹ = ((m * Real.sqrt α) / 2) * (max 1 ‖z‖) ^ (m / 2 - 1) := by
  rw [intrinsicScale_def]
  have hmax : 0 < max 1 ‖z‖ := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  rw [mul_inv, inv_div, ← Real.rpow_neg hmax.le]
  congr 2; ring

private lemma rpow_pos_mul_cpow' {c : ℝ} (hc : 0 < c) (ζ : ℂ) (p : ℝ) :
    ((c : ℂ) * ζ) ^ (p : ℂ) = ((c ^ p : ℝ) : ℂ) * ζ ^ (p : ℂ) := by
  by_cases hζ : ζ = 0
  · subst hζ
    rcases eq_or_ne p 0 with rfl | hp
    · simp
    · simp [hp]
  · have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
    have hmul0 : (c : ℂ) * ζ ≠ 0 := mul_ne_zero hc0 hζ
    rw [Complex.cpow_def_of_ne_zero hmul0, Complex.cpow_def_of_ne_zero hζ,
      Real.rpow_def_of_pos hc, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    have hlog : Complex.log ((c : ℂ) * ζ) = (Real.log c : ℂ) + Complex.log ζ := by
      apply Complex.ext
      · simp [Complex.log_re, abs_of_pos hc, Real.log_mul hc.ne' (norm_ne_zero_iff.mpr hζ)]
      · simp [Complex.log_im, Complex.arg_real_mul ζ hc]
    rw [hlog]
    push_cast
    ring

private lemma genFockKernel_mainTerm_eq' {m α : ℝ} (hm : 0 < m) (hα : 0 < α) (z w : ℂ) :
    (Real.Gamma (2 / m) : ℂ) *
      (((2 / m : ℝ) : ℂ)⁻¹ *
        (((α ^ (2 / m) : ℝ) : ℂ) * (z * starRingEnd ℂ w)) ^ (((1 - 2 / m) / (2 / m) : ℝ) : ℂ) *
        Complex.exp ((((α ^ (2 / m) : ℝ) : ℂ) * (z * starRingEnd ℂ w)) ^ (((2 / m)⁻¹ : ℝ) : ℂ))) =
    ((m / 2) * Real.Gamma (2 / m) * α ^ (1 - 2 / m) : ℝ) *
      (z * starRingEnd ℂ w) ^ ((m / 2 - 1 : ℝ) : ℂ) *
      Complex.exp ((α : ℂ) * (z * starRingEnd ℂ w) ^ ((m / 2 : ℝ) : ℂ)) := by
  have hs_pos : 0 < α ^ (2 / m) := Real.rpow_pos_of_pos hα _
  have hexp1 : (1 - 2 / m) / (2 / m) = m / 2 - 1 := by field_simp [hm.ne']
  have hexp2 : (2 / m)⁻¹ = m / 2 := by field_simp [hm.ne']
  have hpow1 : (((α ^ (2 / m) : ℝ) : ℂ) * (z * starRingEnd ℂ w)) ^ ((m / 2 - 1 : ℝ) : ℂ) =
      ((α ^ (1 - 2 / m) : ℝ) : ℂ) * (z * starRingEnd ℂ w) ^ ((m / 2 - 1 : ℝ) : ℂ) := by
    rw [rpow_pos_mul_cpow' hs_pos, ← Real.rpow_mul hα.le]
    congr 2; field_simp [hm.ne']
  have hpow2 : (((α ^ (2 / m) : ℝ) : ℂ) * (z * starRingEnd ℂ w)) ^ ((m / 2 : ℝ) : ℂ) =
      (α : ℂ) * (z * starRingEnd ℂ w) ^ ((m / 2 : ℝ) : ℂ) := by
    rw [rpow_pos_mul_cpow' hs_pos, ← Real.rpow_mul hα.le]
    have h1 : (2 / m) * (m / 2) = 1 := by field_simp [hm.ne']
    rw [h1, Real.rpow_one]
  rw [hexp1, hexp2, hpow1, hpow2]
  have hinv : ((2 / m : ℝ) : ℂ)⁻¹ = ((m / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_inv, inv_div]
  rw [hinv]
  push_cast
  ring

private lemma rpow_le_div_mul_exp {m k x : ℝ} (_hm : 2 < m) (hk : 0 < k) (hx : 1 ≤ x) :
    x ^ (m - 2) ≤ (1 / k) * Real.exp (k * x ^ m) := by
  have hm2 : x ^ (m - 2) ≤ x ^ m := Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  have hlin : k * x ^ m ≤ Real.exp (k * x ^ m) := by linarith [Real.add_one_le_exp (k * x ^ m)]
  have hmul : k * x ^ (m - 2) ≤ Real.exp (k * x ^ m) :=
    (mul_le_mul_of_nonneg_left hm2 hk.le).trans hlin
  calc x ^ (m - 2) = (1 / k) * (k * x ^ (m - 2)) := by field_simp [hk.ne']
    _ ≤ (1 / k) * Real.exp (k * x ^ m) := mul_le_mul_of_nonneg_left hmul (by positivity)

private lemma re_cpow_half_le_mul_rpow {m : ℝ} (_hm : 0 < m) (z w : ℂ) :
    ((z * starRingEnd ℂ w) ^ ((m / 2 : ℝ) : ℂ)).re ≤ ‖z‖ ^ (m / 2) * ‖w‖ ^ (m / 2) := by
  calc ((z * starRingEnd ℂ w) ^ ((m / 2 : ℝ) : ℂ)).re
      ≤ ‖(z * starRingEnd ℂ w) ^ ((m / 2 : ℝ) : ℂ)‖ := Complex.re_le_norm _
    _ = ‖z * starRingEnd ℂ w‖ ^ (m / 2) := Complex.norm_cpow_real _ _
    _ = (‖z‖ * ‖w‖) ^ (m / 2) := by rw [norm_mul, Complex.norm_conj]
    _ = ‖z‖ ^ (m / 2) * ‖w‖ ^ (m / 2) := Real.mul_rpow (norm_nonneg z) (norm_nonneg w)

public section

/-- **Lemma 3.2 (`\label{kercor}`, `\eqref{kkk}`)**: full-sector Gaussian approximation of the
Berezin kernel `berezinKernel`: for `2 < m` and `0 < α`, there exist `ε > 0`, `R₀ ≥ 1`, `C > 0`,
and `c > 0` such that whenever `R₀ ≤ ‖z‖`, `R₀ ≤ ‖w‖`, and `|(z * conj w).arg| < ε`,
`|B_α(z, w) - ((m^2 / (4 * π)) * α) * ‖w‖ ^ (m - 2) *`
`exp(-α * (‖z‖^m + ‖w‖^m - 2 * Re((z * conj w)^(m/2))))| ≤ C * exp(-c * (‖z‖^m + ‖w‖^m))`. -/
theorem exists_berezinKernel_sub_exp_le {m α : ℝ} (hm : 2 < m) (hα : 0 < α) :
    ∃ ε > 0, ∃ R₀ ≥ (1 : ℝ), ∃ C > 0, ∃ c > 0, ∀ z w : ℂ,
      R₀ ≤ ‖z‖ → R₀ ≤ ‖w‖ → |(z * starRingEnd ℂ w).arg| < ε →
      |berezinKernel m α z w -
        ((m ^ 2 / (4 * Real.pi)) * α) * ‖w‖ ^ (m - 2) *
          Real.exp (-α * (‖z‖ ^ m + ‖w‖ ^ m -
            2 * ((z * starRingEnd ℂ w) ^ ((m / 2 : ℝ) : ℂ)).re))| ≤
        C * Real.exp (-c * (‖z‖ ^ m + ‖w‖ ^ m)) := by
  have hm0 : 0 < m := by linarith
  have ha0 : 0 < 2 / m := div_pos two_pos hm0
  have ha1 : 2 / m < 1 := (div_lt_one hm0).mpr hm
  have hG : 0 < Real.Gamma (2 / m) := Real.Gamma_pos_of_pos ha0
  let ε : ℝ := Real.pi / (2 * m)
  have hε_pos : 0 < ε := by dsimp only [ε]; positivity
  have hε_lt : ε < Real.pi * (2 / m) / 2 := by
    dsimp only [ε]
    have : Real.pi * (2 / m) / 2 = Real.pi / m := by field_simp [hm0.ne']
    rw [this, div_lt_div_iff₀ (by positivity) hm0]
    nlinarith [Real.pi_pos]
  obtain ⟨C_ml, hC_ml, hml⟩ :=
    Complex.exists_norm_mittagLeffler_self_sub_exp_le_sq ha0 ha1 hε_pos hε_lt
  obtain ⟨C_diag, hC_diag, hdiag⟩ := exists_norm_genFockKernel_diag_sub_le hm hα
  let c_lead : ℝ := (m / 2) * Real.Gamma (2 / m) * α ^ (1 - 2 / m)
  have hc_lead : 0 < c_lead := by
    have : 0 < α ^ (1 - 2 / m) := Real.rpow_pos_of_pos hα _
    dsimp only [c_lead]; positivity
  let C_nd : ℝ := Real.Gamma (2 / m) * C_ml
  have hC_nd : 0 < C_nd := mul_pos hG hC_ml
  let R₁ : ℝ := max 1 (α ^ (-(1 / m)))
  let R₀ : ℝ := max R₁ ((2 * C_diag / c_lead) ^ (1 / (m - 2)))
  let c : ℝ := α / 12
  have hc : 0 < c := by positivity
  let K_rem1 : ℝ := 2 * C_nd * (2 * (1 / c) + C_nd / c_lead)
  let K_rem2 : ℝ := 2 * C_diag * (1 / c)
  let C : ℝ := kappaFock m α * (K_rem1 + K_rem2)
  refine ⟨ε, hε_pos, R₀, le_trans (le_max_left 1 _) (le_max_left R₁ _), C, by
    have : 0 < kappaFock m α := kappaFock_pos hm0 hα
    dsimp only [C, K_rem1, K_rem2]; positivity, c, hc, fun z w hz hw harg ↦ ?_⟩
  have hz_R₁ : R₁ ≤ ‖z‖ := (le_max_left R₁ _).trans hz
  have hw_R₁ : R₁ ≤ ‖w‖ := (le_max_left R₁ _).trans hw
  have hz1 : 1 ≤ ‖z‖ := (le_max_left 1 _).trans hz_R₁
  have hw1 : 1 ≤ ‖w‖ := (le_max_left 1 _).trans hw_R₁
  have hz_pos : 0 < ‖z‖ := by linarith
  have hw_pos : 0 < ‖w‖ := by linarith
  let u : ℂ := ((α ^ (2 / m) : ℝ) : ℂ) * (z * starRingEnd ℂ w)
  have hu_arg : |u.arg| ≤ ε := by
    dsimp only [u]; rw [Complex.arg_real_mul _ (Real.rpow_pos_of_pos hα _)]; exact harg.le
  have hu_norm : 1 ≤ ‖u‖ := by
    have hza : α ^ (-(1 / m)) ≤ ‖z‖ := (le_max_right 1 _).trans hz_R₁
    have hwa : α ^ (-(1 / m)) ≤ ‖w‖ := (le_max_right 1 _).trans hw_R₁
    dsimp only [u]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hα.le _),
      norm_mul, Complex.norm_conj]
    have hprod : α ^ (-(2 / m)) ≤ ‖z‖ * ‖w‖ := by
      have h1 : α ^ (-(1 / m)) * α ^ (-(1 / m)) = α ^ (-(2 / m)) := by
        rw [← Real.rpow_add hα]; congr 1; ring
      rw [← h1]
      exact mul_le_mul hza hwa (Real.rpow_nonneg hα.le _) hz_pos.le
    calc (1 : ℝ) = α ^ (2 / m) * α ^ (-(2 / m)) := by
          rw [← Real.rpow_add hα, add_neg_cancel, Real.rpow_zero]
      _ ≤ α ^ (2 / m) * (‖z‖ * ‖w‖) :=
          mul_le_mul_of_nonneg_left hprod (Real.rpow_nonneg hα.le _)
  let M : ℂ := (c_lead : ℝ) * (z * starRingEnd ℂ w) ^ ((m / 2 - 1 : ℝ) : ℂ) *
    Complex.exp ((α : ℂ) * (z * starRingEnd ℂ w) ^ ((m / 2 : ℝ) : ℂ))
  let D : ℝ := c_lead * ‖z‖ ^ (m - 2) * Real.exp (α * ‖z‖ ^ m)
  let E_zw : ℝ := ‖z‖ ^ m + ‖w‖ ^ m - 2 * ((z * starRingEnd ℂ w) ^ ((m / 2 : ℝ) : ℂ)).re
  have hdiff_k : ‖genFockKernel m α z w - M‖ ≤ C_nd := by
    have heq : genFockKernel m α z w - M = (Real.Gamma (2 / m) : ℂ) *
        (Complex.mittagLeffler ((2 / m : ℝ) : ℂ) ((2 / m : ℝ) : ℂ) u -
          ((2 / m : ℝ) : ℂ)⁻¹ * u ^ (((1 - 2 / m) / (2 / m) : ℝ) : ℂ) *
            Complex.exp (u ^ (((2 / m)⁻¹ : ℝ) : ℂ))) := by
      dsimp only [M, c_lead, u]
      rw [genFockKernel_def, mul_sub]
      congr 1
      exact (genFockKernel_mainTerm_eq' hm0 hα z w).symm
    rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hG.le]
    calc Real.Gamma (2 / m) *
          ‖Complex.mittagLeffler ((2 / m : ℝ) : ℂ) ((2 / m : ℝ) : ℂ) u -
            ((2 / m : ℝ) : ℂ)⁻¹ * u ^ (((1 - 2 / m) / (2 / m) : ℝ) : ℂ) *
              Complex.exp (u ^ (((2 / m)⁻¹ : ℝ) : ℂ))‖
        ≤ Real.Gamma (2 / m) * (C_ml / (1 + ‖u‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (hml u hu_norm hu_arg) hG.le
      _ ≤ Real.Gamma (2 / m) * C_ml :=
          mul_le_mul_of_nonneg_left (div_le_self hC_ml.le (by nlinarith [norm_nonneg u])) hG.le
  have hM_norm : ‖M‖ =
      c_lead * (‖z‖ * ‖w‖) ^ (m / 2 - 1) *
        Real.exp (α * ((z * starRingEnd ℂ w) ^ ((m / 2 : ℝ) : ℂ)).re) := by
    dsimp only [M]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc_lead.le,
      Complex.norm_cpow_real, Complex.norm_exp, Complex.re_ofReal_mul, norm_mul, Complex.norm_conj]
  have hM_sq_ratio : ‖M‖ ^ 2 * Real.exp (-α * ‖w‖ ^ m) / D =
      c_lead * ‖w‖ ^ (m - 2) * Real.exp (-α * E_zw) := by
    rw [hM_norm]
    dsimp only [D, E_zw]
    have hzw_sq : ((‖z‖ * ‖w‖) ^ (m / 2 - 1)) ^ 2 = ‖z‖ ^ (m - 2) * ‖w‖ ^ (m - 2) := by
      rw [Real.mul_rpow hz_pos.le hw_pos.le, mul_pow,
        ← Real.rpow_natCast (‖z‖ ^ (m / 2 - 1)) 2, ← Real.rpow_mul hz_pos.le,
        ← Real.rpow_natCast (‖w‖ ^ (m / 2 - 1)) 2, ← Real.rpow_mul hw_pos.le, Nat.cast_ofNat]
      congr 1 <;> (congr 1; ring)
    have hexp_sq : (Real.exp (α * ((z * starRingEnd ℂ w) ^ ((m / 2 : ℝ) : ℂ)).re)) ^ 2 =
        Real.exp (2 * α * ((z * starRingEnd ℂ w) ^ ((m / 2 : ℝ) : ℂ)).re) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have hexp_comb : Real.exp (2 * α * ((z * starRingEnd ℂ w) ^ ((m / 2 : ℝ) : ℂ)).re) *
        Real.exp (-α * ‖w‖ ^ m) / Real.exp (α * ‖z‖ ^ m) =
        Real.exp (-α * (‖z‖ ^ m + ‖w‖ ^ m -
          2 * ((z * starRingEnd ℂ w) ^ ((m / 2 : ℝ) : ℂ)).re)) := by
      rw [← Real.exp_add, ← Real.exp_sub]; congr 1; ring
    calc (c_lead * (‖z‖ * ‖w‖) ^ (m / 2 - 1) *
            Real.exp (α * ((z * starRingEnd ℂ w) ^ ((m / 2 : ℝ) : ℂ)).re)) ^ 2 *
            Real.exp (-α * ‖w‖ ^ m) / (c_lead * ‖z‖ ^ (m - 2) * Real.exp (α * ‖z‖ ^ m))
        = (c_lead ^ 2 * ((‖z‖ * ‖w‖) ^ (m / 2 - 1)) ^ 2 *
            (Real.exp (α * ((z * starRingEnd ℂ w) ^ ((m / 2 : ℝ) : ℂ)).re)) ^ 2 *
            Real.exp (-α * ‖w‖ ^ m)) / (c_lead * ‖z‖ ^ (m - 2) * Real.exp (α * ‖z‖ ^ m)) := by
            ring
      _ = c_lead * ‖w‖ ^ (m - 2) *
            (Real.exp (2 * α * ((z * starRingEnd ℂ w) ^ ((m / 2 : ℝ) : ℂ)).re) *
              Real.exp (-α * ‖w‖ ^ m) / Real.exp (α * ‖z‖ ^ m)) := by
            rw [hzw_sq, hexp_sq]
            have hz_pow_ne : ‖z‖ ^ (m - 2) ≠ 0 := (Real.rpow_pos_of_pos hz_pos _).ne'
            field_simp [hc_lead.ne', hz_pow_ne, (Real.exp_pos (α * ‖z‖ ^ m)).ne']
      _ = c_lead * ‖w‖ ^ (m - 2) *
            Real.exp (-α * (‖z‖ ^ m + ‖w‖ ^ m -
              2 * ((z * starRingEnd ℂ w) ^ ((m / 2 : ℝ) : ℂ)).re)) := by
            rw [hexp_comb]
  have hKzz_ge : D / 2 ≤ (genFockKernel m α z z).re := by
    have h1 : (2 * C_diag / c_lead) ^ (1 / (m - 2)) ≤ ‖z‖ := (le_max_right R₁ _).trans hz
    have h2 : ((2 * C_diag / c_lead) ^ (1 / (m - 2))) ^ (m - 2) ≤ ‖z‖ ^ (m - 2) :=
      Real.rpow_le_rpow (by positivity) h1 (by linarith)
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith : m - 2 ≠ 0),
      Real.rpow_one, div_le_iff₀' hc_lead] at h2
    have hexp1 : 1 ≤ Real.exp (α * ‖z‖ ^ m) := Real.one_le_exp (by positivity)
    have hdiag_z := (abs_le.mp (hdiag z)).1
    dsimp only [D, c_lead] at h2 hdiag_z ⊢
    nlinarith [show 0 < ‖z‖ ^ (m - 2) by positivity]
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  have hKzz_pos : 0 < (genFockKernel m α z z).re := by linarith
  have hw_rpow_exp : ‖w‖ ^ (m - 2) ≤ (1 / c) * Real.exp (c * ‖w‖ ^ m) :=
    rpow_le_div_mul_exp hm hc hw1
  have hzm_sq : (‖z‖ ^ (m / 2)) ^ 2 = ‖z‖ ^ m := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hz_pos.le, Nat.cast_ofNat]; congr 1; ring
  have hwm_sq : (‖w‖ ^ (m / 2)) ^ 2 = ‖w‖ ^ m := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hw_pos.le, Nat.cast_ofNat]; congr 1; ring
  have hre_le := re_cpow_half_le_mul_rpow hm0 z w
  have hquad_pos : (1 / 6 : ℝ) * (‖z‖ ^ m + ‖w‖ ^ m) ≤ E_zw + (1 / 2) * ‖z‖ ^ m := by
    dsimp only [E_zw]
    nlinarith [sq_nonneg (4 * ‖z‖ ^ (m / 2) - 3 * ‖w‖ ^ (m / 2)), hzm_sq, hwm_sq, hre_le]
  have hrem1 : |‖genFockKernel m α z w‖ ^ 2 - ‖M‖ ^ 2| * Real.exp (-α * ‖w‖ ^ m) /
      (genFockKernel m α z z).re ≤ K_rem1 * Real.exp (-c * (‖z‖ ^ m + ‖w‖ ^ m)) := by
    have hnorm_diff : |‖genFockKernel m α z w‖ - ‖M‖| ≤ C_nd :=
      (abs_norm_sub_norm_le _ _).trans hdiff_k
    have hnorm_sum : ‖genFockKernel m α z w‖ + ‖M‖ ≤ 2 * ‖M‖ + C_nd := by
      linarith [(abs_le.mp hnorm_diff).2]
    have hsq_diff : |‖genFockKernel m α z w‖ ^ 2 - ‖M‖ ^ 2| ≤ C_nd * (2 * ‖M‖ + C_nd) := by
      have hfac : ‖genFockKernel m α z w‖ ^ 2 - ‖M‖ ^ 2 =
          (‖genFockKernel m α z w‖ - ‖M‖) * (‖genFockKernel m α z w‖ + ‖M‖) := by ring
      rw [hfac, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖genFockKernel m α z w‖ + ‖M‖)]
      exact mul_le_mul hnorm_diff hnorm_sum (by positivity) hC_nd.le
    have hM_div_D : ‖M‖ * Real.exp (-α * ‖w‖ ^ m) / D ≤
        (1 / c) * Real.exp (-c * (‖z‖ ^ m + ‖w‖ ^ m)) := by
      rw [hM_norm]
      dsimp only [D]
      have hz_split : ‖z‖ ^ (m - 2) = ‖z‖ ^ (m / 2 - 1) * ‖z‖ ^ (m / 2 - 1) := by
        rw [← Real.rpow_add hz_pos]; congr 1; ring
      have hratio_pow : (‖z‖ * ‖w‖) ^ (m / 2 - 1) / ‖z‖ ^ (m - 2) ≤ ‖w‖ ^ (m - 2) := by
        rw [Real.mul_rpow hz_pos.le hw_pos.le, hz_split,
          mul_div_mul_left _ _ (Real.rpow_pos_of_pos hz_pos _).ne']
        have h1 : ‖w‖ ^ (m / 2 - 1) / ‖z‖ ^ (m / 2 - 1) ≤ ‖w‖ ^ (m / 2 - 1) :=
          div_le_self (by positivity) (Real.one_le_rpow hz1 (by linarith))
        exact h1.trans (Real.rpow_le_rpow_of_exponent_le hw1 (by linarith))
      have hratio_eq : c_lead * (‖z‖ * ‖w‖) ^ (m / 2 - 1) *
            Real.exp (α * ((z * starRingEnd ℂ w) ^ ((m / 2 : ℝ) : ℂ)).re) *
            Real.exp (-α * ‖w‖ ^ m) / (c_lead * ‖z‖ ^ (m - 2) * Real.exp (α * ‖z‖ ^ m)) =
          ((‖z‖ * ‖w‖) ^ (m / 2 - 1) / ‖z‖ ^ (m - 2)) *
            Real.exp (α * ((z * starRingEnd ℂ w) ^ ((m / 2 : ℝ) : ℂ)).re -
              α * ‖w‖ ^ m - α * ‖z‖ ^ m) := by
        have hexp_eq : Real.exp (α * ((z * starRingEnd ℂ w) ^ ((m / 2 : ℝ) : ℂ)).re) *
            Real.exp (-α * ‖w‖ ^ m) / Real.exp (α * ‖z‖ ^ m) =
            Real.exp (α * ((z * starRingEnd ℂ w) ^ ((m / 2 : ℝ) : ℂ)).re -
              α * ‖w‖ ^ m - α * ‖z‖ ^ m) := by
          rw [← Real.exp_add, ← Real.exp_sub]; congr 1; ring
        rw [← hexp_eq]
        have hz_pow_ne : ‖z‖ ^ (m - 2) ≠ 0 := (Real.rpow_pos_of_pos hz_pos _).ne'
        field_simp [hc_lead.ne', hz_pow_ne, (Real.exp_pos (α * ‖z‖ ^ m)).ne']
      rw [hratio_eq]
      have hexp_bound : Real.exp (c * ‖w‖ ^ m) *
          Real.exp (α * ((z * starRingEnd ℂ w) ^ ((m / 2 : ℝ) : ℂ)).re -
            α * ‖w‖ ^ m - α * ‖z‖ ^ m) ≤ Real.exp (-c * (‖z‖ ^ m + ‖w‖ ^ m)) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hamgm : 2 * ((z * starRingEnd ℂ w) ^ ((m / 2 : ℝ) : ℂ)).re ≤ ‖z‖ ^ m + ‖w‖ ^ m :=
          two_re_cpow_half_le_sum_rpow hm0 z w
        have h1 : α * ((z * starRingEnd ℂ w) ^ ((m / 2 : ℝ) : ℂ)).re ≤
            (α / 2) * (‖z‖ ^ m + ‖w‖ ^ m) := by
          calc α * ((z * starRingEnd ℂ w) ^ ((m / 2 : ℝ) : ℂ)).re
              = (α / 2) * (2 * ((z * starRingEnd ℂ w) ^ ((m / 2 : ℝ) : ℂ)).re) := by ring
            _ ≤ (α / 2) * (‖z‖ ^ m + ‖w‖ ^ m) := mul_le_mul_of_nonneg_left hamgm (by positivity)
        have hzm_nn : 0 ≤ ‖z‖ ^ m := by positivity
        have hwm_nn : 0 ≤ ‖w‖ ^ m := by positivity
        have hsum_nn : 0 ≤ ‖z‖ ^ m + ‖w‖ ^ m := add_nonneg hzm_nn hwm_nn
        have hw_le_sum : (α / 12) * ‖w‖ ^ m ≤ (α / 12) * (‖z‖ ^ m + ‖w‖ ^ m) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hzm_nn) (by positivity)
        dsimp only [c]
        calc (α / 12) * ‖w‖ ^ m +
              (α * ((z * starRingEnd ℂ w) ^ ((m / 2 : ℝ) : ℂ)).re - α * ‖w‖ ^ m - α * ‖z‖ ^ m)
            = (α / 12) * ‖w‖ ^ m + α * ((z * starRingEnd ℂ w) ^ ((m / 2 : ℝ) : ℂ)).re -
                α * (‖z‖ ^ m + ‖w‖ ^ m) := by ring
          _ ≤ (α / 12) * (‖z‖ ^ m + ‖w‖ ^ m) + (α / 2) * (‖z‖ ^ m + ‖w‖ ^ m) -
                α * (‖z‖ ^ m + ‖w‖ ^ m) := by linarith only [hw_le_sum, h1]
          _ = -(5 * α / 12) * (‖z‖ ^ m + ‖w‖ ^ m) := by ring
          _ ≤ -(α / 12) * (‖z‖ ^ m + ‖w‖ ^ m) :=
              mul_le_mul_of_nonneg_right (by linarith only [hα]) hsum_nn
      calc ((‖z‖ * ‖w‖) ^ (m / 2 - 1) / ‖z‖ ^ (m - 2)) *
            Real.exp (α * ((z * starRingEnd ℂ w) ^ ((m / 2 : ℝ) : ℂ)).re -
              α * ‖w‖ ^ m - α * ‖z‖ ^ m)
          ≤ ((1 / c) * Real.exp (c * ‖w‖ ^ m)) *
              Real.exp (α * ((z * starRingEnd ℂ w) ^ ((m / 2 : ℝ) : ℂ)).re -
                α * ‖w‖ ^ m - α * ‖z‖ ^ m) :=
            mul_le_mul_of_nonneg_right (hratio_pow.trans hw_rpow_exp) (Real.exp_pos _).le
        _ = (1 / c) * (Real.exp (c * ‖w‖ ^ m) *
              Real.exp (α * ((z * starRingEnd ℂ w) ^ ((m / 2 : ℝ) : ℂ)).re -
                α * ‖w‖ ^ m - α * ‖z‖ ^ m)) := by ring
        _ ≤ (1 / c) * Real.exp (-c * (‖z‖ ^ m + ‖w‖ ^ m)) :=
            mul_le_mul_of_nonneg_left hexp_bound (by positivity)
    have hC_div_D : C_nd * Real.exp (-α * ‖w‖ ^ m) / D ≤
        (C_nd / c_lead) * Real.exp (-c * (‖z‖ ^ m + ‖w‖ ^ m)) := by
      dsimp only [D]
      have hz_ge1 : 1 ≤ ‖z‖ ^ (m - 2) := Real.one_le_rpow hz1 (by linarith only [hm])
      have hden_ge : c_lead * Real.exp (α * ‖z‖ ^ m) ≤
          c_lead * ‖z‖ ^ (m - 2) * Real.exp (α * ‖z‖ ^ m) := by
        have h1 : c_lead ≤ c_lead * ‖z‖ ^ (m - 2) := le_mul_of_one_le_right hc_lead.le hz_ge1
        exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      have hexp_le : Real.exp (-α * ‖w‖ ^ m) / Real.exp (α * ‖z‖ ^ m) ≤
          Real.exp (-c * (‖z‖ ^ m + ‖w‖ ^ m)) := by
        rw [← Real.exp_sub]
        refine Real.exp_le_exp.mpr ?_
        have hzm_nn : 0 ≤ ‖z‖ ^ m := by positivity
        have hwm_nn : 0 ≤ ‖w‖ ^ m := by positivity
        have hsum_nn : 0 ≤ ‖z‖ ^ m + ‖w‖ ^ m := add_nonneg hzm_nn hwm_nn
        dsimp only [c]
        calc -α * ‖w‖ ^ m - α * ‖z‖ ^ m
            = -α * (‖z‖ ^ m + ‖w‖ ^ m) := by ring
          _ ≤ -(α / 12) * (‖z‖ ^ m + ‖w‖ ^ m) :=
              mul_le_mul_of_nonneg_right (by linarith only [hα]) hsum_nn
      calc C_nd * Real.exp (-α * ‖w‖ ^ m) / (c_lead * ‖z‖ ^ (m - 2) * Real.exp (α * ‖z‖ ^ m))
          ≤ C_nd * Real.exp (-α * ‖w‖ ^ m) / (c_lead * Real.exp (α * ‖z‖ ^ m)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
        _ = (C_nd / c_lead) * (Real.exp (-α * ‖w‖ ^ m) / Real.exp (α * ‖z‖ ^ m)) := by ring
        _ ≤ (C_nd / c_lead) * Real.exp (-c * (‖z‖ ^ m + ‖w‖ ^ m)) :=
            mul_le_mul_of_nonneg_left hexp_le (by positivity)
    have hsum_div : (2 * (‖M‖ * Real.exp (-α * ‖w‖ ^ m) / D) +
          C_nd * Real.exp (-α * ‖w‖ ^ m) / D) ≤
        2 * ((1 / c) * Real.exp (-c * (‖z‖ ^ m + ‖w‖ ^ m))) +
          (C_nd / c_lead) * Real.exp (-c * (‖z‖ ^ m + ‖w‖ ^ m)) :=
      add_le_add (mul_le_mul_of_nonneg_left hM_div_D zero_le_two) hC_div_D
    calc |‖genFockKernel m α z w‖ ^ 2 - ‖M‖ ^ 2| * Real.exp (-α * ‖w‖ ^ m) /
          (genFockKernel m α z z).re
        ≤ (C_nd * (2 * ‖M‖ + C_nd)) * Real.exp (-α * ‖w‖ ^ m) / (D / 2) :=
          div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_right hsq_diff (Real.exp_pos _).le)
            (by positivity) hKzz_ge
      _ = 2 * C_nd * (2 * (‖M‖ * Real.exp (-α * ‖w‖ ^ m) / D) +
            C_nd * Real.exp (-α * ‖w‖ ^ m) / D) := by ring
      _ ≤ 2 * C_nd * (2 * ((1 / c) * Real.exp (-c * (‖z‖ ^ m + ‖w‖ ^ m))) +
            (C_nd / c_lead) * Real.exp (-c * (‖z‖ ^ m + ‖w‖ ^ m))) :=
          mul_le_mul_of_nonneg_left hsum_div (by positivity)
      _ = K_rem1 * Real.exp (-c * (‖z‖ ^ m + ‖w‖ ^ m)) := by dsimp only [K_rem1]; ring
  have hrem2 : ‖M‖ ^ 2 * Real.exp (-α * ‖w‖ ^ m) *
      |(genFockKernel m α z z).re⁻¹ - D⁻¹| ≤ K_rem2 * Real.exp (-c * (‖z‖ ^ m + ‖w‖ ^ m)) := by
    have hinv_diff : |(genFockKernel m α z z).re⁻¹ - D⁻¹| ≤ 2 * C_diag / D ^ 2 := by
      have heq : (genFockKernel m α z z).re⁻¹ - D⁻¹ =
          (D - (genFockKernel m α z z).re) / ((genFockKernel m α z z).re * D) := by
        field_simp [hKzz_pos.ne', hD_pos.ne']
      rw [heq, abs_div, abs_of_pos (mul_pos hKzz_pos hD_pos), abs_sub_comm]
      have hden_ge : D ^ 2 / 2 ≤ (genFockKernel m α z z).re * D := by
        calc D ^ 2 / 2 = (D / 2) * D := by ring
          _ ≤ (genFockKernel m α z z).re * D := mul_le_mul_of_nonneg_right hKzz_ge hD_pos.le
      calc |(genFockKernel m α z z).re - D| / ((genFockKernel m α z z).re * D)
          ≤ C_diag / (D ^ 2 / 2) := div_le_div₀ hC_diag.le (hdiag z) (by positivity) hden_ge
        _ = 2 * C_diag / D ^ 2 := by ring
    have hD_ge : c_lead * Real.exp (α * ‖z‖ ^ m) ≤ D := by
      dsimp only [D]
      have h1 : c_lead ≤ c_lead * ‖z‖ ^ (m - 2) :=
        le_mul_of_one_le_right hc_lead.le (Real.one_le_rpow hz1 (by linarith only [hm]))
      exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    have hexp_comb : Real.exp (c * ‖w‖ ^ m) * (Real.exp (-α * E_zw) / Real.exp (α * ‖z‖ ^ m)) ≤
        Real.exp (-c * (‖z‖ ^ m + ‖w‖ ^ m)) := by
      rw [← Real.exp_sub, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hzm_nn : 0 ≤ ‖z‖ ^ m := by positivity
      have hwm_nn : 0 ≤ ‖w‖ ^ m := by positivity
      have hsum_nn : 0 ≤ ‖z‖ ^ m + ‖w‖ ^ m := add_nonneg hzm_nn hwm_nn
      have h1 : (α / 6) * (‖z‖ ^ m + ‖w‖ ^ m) ≤ α * (E_zw + (1 / 2) * ‖z‖ ^ m) := by
        calc (α / 6) * (‖z‖ ^ m + ‖w‖ ^ m)
            = α * ((1 / 6 : ℝ) * (‖z‖ ^ m + ‖w‖ ^ m)) := by ring
          _ ≤ α * (E_zw + (1 / 2) * ‖z‖ ^ m) := mul_le_mul_of_nonneg_left hquad_pos hα.le
      have hw_le_sum : (α / 12) * ‖w‖ ^ m ≤ (α / 12) * (‖z‖ ^ m + ‖w‖ ^ m) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hzm_nn) (by positivity)
      dsimp only [c]
      calc (α / 12) * ‖w‖ ^ m + (-α * E_zw - α * ‖z‖ ^ m)
          = (α / 12) * ‖w‖ ^ m - α * (E_zw + (1 / 2) * ‖z‖ ^ m) - (α / 2) * ‖z‖ ^ m := by ring
        _ ≤ (α / 12) * (‖z‖ ^ m + ‖w‖ ^ m) - (α / 6) * (‖z‖ ^ m + ‖w‖ ^ m) - 0 := by
            linarith only [hw_le_sum, h1, mul_nonneg (by positivity : 0 ≤ α / 2) hzm_nn]
        _ = -(α / 12) * (‖z‖ ^ m + ‖w‖ ^ m) := by ring
    calc ‖M‖ ^ 2 * Real.exp (-α * ‖w‖ ^ m) * |(genFockKernel m α z z).re⁻¹ - D⁻¹|
        ≤ ‖M‖ ^ 2 * Real.exp (-α * ‖w‖ ^ m) * (2 * C_diag / D ^ 2) :=
          mul_le_mul_of_nonneg_left hinv_diff (by positivity)
      _ = (‖M‖ ^ 2 * Real.exp (-α * ‖w‖ ^ m) / D) * (2 * C_diag / D) := by ring
      _ = (c_lead * ‖w‖ ^ (m - 2) * Real.exp (-α * E_zw)) * (2 * C_diag / D) := by
          rw [hM_sq_ratio]
      _ ≤ (c_lead * ‖w‖ ^ (m - 2) * Real.exp (-α * E_zw)) *
            (2 * C_diag / (c_lead * Real.exp (α * ‖z‖ ^ m))) := by
          refine mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left (by positivity) (by positivity) hD_ge) (by positivity)
      _ = 2 * C_diag * ‖w‖ ^ (m - 2) * (Real.exp (-α * E_zw) / Real.exp (α * ‖z‖ ^ m)) := by
          field_simp [hc_lead.ne', (Real.exp_pos (α * ‖z‖ ^ m)).ne']
      _ ≤ 2 * C_diag * ((1 / c) * Real.exp (c * ‖w‖ ^ m)) *
            (Real.exp (-α * E_zw) / Real.exp (α * ‖z‖ ^ m)) := by gcongr
      _ = 2 * C_diag * (1 / c) *
            (Real.exp (c * ‖w‖ ^ m) * (Real.exp (-α * E_zw) / Real.exp (α * ‖z‖ ^ m))) := by ring
      _ ≤ K_rem2 * Real.exp (-c * (‖z‖ ^ m + ‖w‖ ^ m)) := by
          dsimp only [K_rem2]
          exact mul_le_mul_of_nonneg_left hexp_comb (by positivity)
  have hconst_eq : kappaFock m α * c_lead = (m ^ 2 / (4 * Real.pi)) * α := by
    rw [kappaFock_def]
    dsimp only [c_lead]
    have hα_split : α ^ (2 / m) * α ^ (1 - 2 / m) = α := by
      rw [← Real.rpow_add hα]; ring_nf; exact Real.rpow_one α
    calc (m * α ^ (2 / m) / (2 * Real.pi * Real.Gamma (2 / m))) *
          ((m / 2) * Real.Gamma (2 / m) * α ^ (1 - 2 / m))
        = (m ^ 2 / (4 * Real.pi)) * (α ^ (2 / m) * α ^ (1 - 2 / m)) := by
            field_simp [hG.ne']; ring
      _ = (m ^ 2 / (4 * Real.pi)) * α := by rw [hα_split]
  have hsplit_b : berezinKernel m α z w -
      ((m ^ 2 / (4 * Real.pi)) * α) * ‖w‖ ^ (m - 2) * Real.exp (-α * E_zw) =
      kappaFock m α *
        ((‖genFockKernel m α z w‖ ^ 2 - ‖M‖ ^ 2) * Real.exp (-α * ‖w‖ ^ m) /
            (genFockKernel m α z z).re +
          ‖M‖ ^ 2 * Real.exp (-α * ‖w‖ ^ m) * ((genFockKernel m α z z).re⁻¹ - D⁻¹)) := by
    rw [berezinKernel_def, ← hconst_eq, mul_assoc (kappaFock m α) c_lead,
      mul_assoc (kappaFock m α) (c_lead * _), ← hM_sq_ratio]
    field_simp [hKzz_pos.ne', hD_pos.ne']; ring
  change |berezinKernel m α z w -
    ((m ^ 2 / (4 * Real.pi)) * α) * ‖w‖ ^ (m - 2) * Real.exp (-α * E_zw)| ≤ _
  rw [hsplit_b, abs_mul, abs_of_pos (kappaFock_pos hm0 hα)]
  have htri : |(‖genFockKernel m α z w‖ ^ 2 - ‖M‖ ^ 2) * Real.exp (-α * ‖w‖ ^ m) /
        (genFockKernel m α z z).re +
      ‖M‖ ^ 2 * Real.exp (-α * ‖w‖ ^ m) * ((genFockKernel m α z z).re⁻¹ - D⁻¹)| ≤
      |‖genFockKernel m α z w‖ ^ 2 - ‖M‖ ^ 2| * Real.exp (-α * ‖w‖ ^ m) /
        (genFockKernel m α z z).re +
      ‖M‖ ^ 2 * Real.exp (-α * ‖w‖ ^ m) * |(genFockKernel m α z z).re⁻¹ - D⁻¹| := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_div, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hKzz_pos]
    · rw [abs_mul, abs_of_nonneg (by positivity)]
  calc kappaFock m α *
        |(‖genFockKernel m α z w‖ ^ 2 - ‖M‖ ^ 2) * Real.exp (-α * ‖w‖ ^ m) /
            (genFockKernel m α z z).re +
          ‖M‖ ^ 2 * Real.exp (-α * ‖w‖ ^ m) * ((genFockKernel m α z z).re⁻¹ - D⁻¹)|
      ≤ kappaFock m α *
          (K_rem1 * Real.exp (-c * (‖z‖ ^ m + ‖w‖ ^ m)) +
            K_rem2 * Real.exp (-c * (‖z‖ ^ m + ‖w‖ ^ m))) :=
        mul_le_mul_of_nonneg_left (htri.trans (add_le_add hrem1 hrem2))
          (kappaFock_pos hm0 hα).le
    _ = C * Real.exp (-c * (‖z‖ ^ m + ‖w‖ ^ m)) := by dsimp only [C]; ring

/-- **Lemma 3.2 (`\label{kercor}`, `\eqref{kk1}`)**: global Gaussian off-diagonal decay of the
Berezin kernel in the intrinsic Bergman metric: for `2 < m` and `0 < α`, there exist `C > 0` and
`c > 0` such that
`B_α(z, w) ≤ C * (exp(-c * d_α(z, w)^2) / (τ_α(z) * τ_α(w)))`
for all `z, w : ℂ`. -/
theorem berezinKernel_le_gaussian {m α : ℝ} (hm : 2 < m) (hα : 0 < α) :
    ∃ C > 0, ∃ c > 0, ∀ z w : ℂ,
      berezinKernel m α z w ≤
        C * (Real.exp (-c * bergmanDist m α z w ^ 2) /
          (intrinsicScale m α z * intrinsicScale m α w)) := by
  have hm0 : 0 < m := by linarith
  have hkap : 0 < kappaFock m α := kappaFock_pos hm0 hα
  obtain ⟨C_k, hC_k, c_k, hc_k, hk_bd⟩ := norm_genFockKernel_le_bergman hm hα
  obtain ⟨c₁_d, _, hc₁_d, _, hdiag⟩ := genFockKernel_diag_asymp hm hα
  let A : ℝ := (m * Real.sqrt α) / 2
  have hA : 0 < A := by positivity
  let C_w : ℝ := kappaFock m α * C_k ^ 2 / c₁_d
  have hC_w : 0 < C_w := by dsimp only [C_w]; positivity
  have h_inv_w : ∀ z w : ℂ,
      berezinKernel m α z w ≤ C_w * (Real.exp (-(2 * c_k) * bergmanDist m α z w ^ 2) /
        (intrinsicScale m α w) ^ 2) := by
    intro z w
    have hKzz_pos : 0 < (genFockKernel m α z z).re := (genFockKernel_diag_pos hm0 hα z).1
    have hKzz_lb := (hdiag z).1
    have hk_sq : ‖genFockKernel m α z w‖ ^ 2 ≤
        (C_k * (Real.exp ((α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2) /
          (intrinsicScale m α z * intrinsicScale m α w)) *
          Real.exp (-c_k * bergmanDist m α z w ^ 2)) ^ 2 :=
      sq_le_sq.mpr (by rw [abs_norm, abs_of_nonneg (by
        positivity [intrinsicScale_pos hm0 hα z, intrinsicScale_pos hm0 hα w])]; exact hk_bd z w)
    have hexp1 : (Real.exp ((α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2)) ^ 2 =
        Real.exp (α * ‖z‖ ^ m) * Real.exp (α * ‖w‖ ^ m) := by
      rw [sq, ← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    have hexp2 : (Real.exp (-c_k * bergmanDist m α z w ^ 2)) ^ 2 =
        Real.exp (-(2 * c_k) * bergmanDist m α z w ^ 2) := by
      rw [sq, ← Real.exp_add]
      congr 1; ring
    rw [berezinKernel_def]
    have hnum : ‖genFockKernel m α z w‖ ^ 2 * Real.exp (-α * ‖w‖ ^ m) ≤
        C_k ^ 2 * (Real.exp (α * ‖z‖ ^ m) / (intrinsicScale m α z) ^ 2) *
          (Real.exp (-(2 * c_k) * bergmanDist m α z w ^ 2) / (intrinsicScale m α w) ^ 2) := by
      have hexp_w : Real.exp (α * ‖w‖ ^ m) * Real.exp (-α * ‖w‖ ^ m) = 1 := by
        rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero]
      calc ‖genFockKernel m α z w‖ ^ 2 * Real.exp (-α * ‖w‖ ^ m)
          ≤ (C_k * (Real.exp ((α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2) /
              (intrinsicScale m α z * intrinsicScale m α w)) *
              Real.exp (-c_k * bergmanDist m α z w ^ 2)) ^ 2 * Real.exp (-α * ‖w‖ ^ m) :=
            mul_le_mul_of_nonneg_right hk_sq (Real.exp_pos _).le
        _ = C_k ^ 2 * ((Real.exp ((α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2)) ^ 2 * Real.exp (-α * ‖w‖ ^ m)) *
              (Real.exp (-c_k * bergmanDist m α z w ^ 2)) ^ 2 /
              ((intrinsicScale m α z) ^ 2 * (intrinsicScale m α w) ^ 2) := by ring
        _ = C_k ^ 2 * (Real.exp (α * ‖z‖ ^ m) / (intrinsicScale m α z) ^ 2) *
              (Real.exp (-(2 * c_k) * bergmanDist m α z w ^ 2) / (intrinsicScale m α w) ^ 2) := by
            rw [hexp1, hexp2, mul_assoc (Real.exp (α * ‖z‖ ^ m)), hexp_w, mul_one]; ring
    have hden_pos : 0 < c₁_d * (Real.exp (α * ‖z‖ ^ m) / (intrinsicScale m α z) ^ 2) := by
      positivity [intrinsicScale_pos hm0 hα z]
    calc kappaFock m α * (‖genFockKernel m α z w‖ ^ 2 / (genFockKernel m α z z).re) *
          Real.exp (-α * ‖w‖ ^ m)
        = kappaFock m α * (‖genFockKernel m α z w‖ ^ 2 * Real.exp (-α * ‖w‖ ^ m) /
            (genFockKernel m α z z).re) := by ring
      _ ≤ kappaFock m α *
            ((C_k ^ 2 * (Real.exp (α * ‖z‖ ^ m) / (intrinsicScale m α z) ^ 2) *
              (Real.exp (-(2 * c_k) * bergmanDist m α z w ^ 2) / (intrinsicScale m α w) ^ 2)) /
              (c₁_d * (Real.exp (α * ‖z‖ ^ m) / (intrinsicScale m α z) ^ 2))) := by
          gcongr
      _ = C_w * (Real.exp (-(2 * c_k) * bergmanDist m α z w ^ 2) /
            (intrinsicScale m α w) ^ 2) := by
          have hfac_ne : Real.exp (α * ‖z‖ ^ m) / (intrinsicScale m α z) ^ 2 ≠ 0 := by
            positivity [intrinsicScale_pos hm0 hα z]
          have hz_ne : intrinsicScale m α z ≠ 0 := (intrinsicScale_pos hm0 hα z).ne'
          dsimp only [C_w]
          field_simp [hc₁_d.ne', hfac_ne, hz_ne]
  obtain ⟨c₁_far, _, hc₁_far, _, hfar⟩ := bergmanDist_asymp_far_shell hm hα
  let B₀ : ℝ := m * Real.sqrt α
  let M_grow : ℝ := 2 / (c_k * c₁_far ^ 2) + 2 * B₀ ^ 2 / c₁_far ^ 2 + 1
  have hM_grow : 0 < M_grow := by dsimp only [M_grow]; positivity
  let C : ℝ := C_w * max ((2 : ℝ) ^ (m / 2 - 1)) M_grow
  refine ⟨C, by positivity, c_k, hc_k, fun z w ↦ ?_⟩
  have hratio_bound : (intrinsicScale m α w)⁻¹ ≤
      max ((2 : ℝ) ^ (m / 2 - 1)) M_grow *
        (Real.exp (c_k * bergmanDist m α z w ^ 2) * (intrinsicScale m α z)⁻¹) := by
    by_cases hclose : ‖w‖ ≤ 2 * max 1 ‖z‖
    · have hmax_w : max 1 ‖w‖ ≤ 2 * max 1 ‖z‖ :=
        max_le (by linarith [le_max_left (1 : ℝ) ‖z‖]) hclose
      have hrp : (max 1 ‖w‖) ^ (m / 2 - 1) ≤ (2 : ℝ) ^ (m / 2 - 1) * (max 1 ‖z‖) ^ (m / 2 - 1) := by
        calc (max 1 ‖w‖) ^ (m / 2 - 1)
            ≤ (2 * max 1 ‖z‖) ^ (m / 2 - 1) :=
              Real.rpow_le_rpow (by positivity) hmax_w (by linarith)
          _ = (2 : ℝ) ^ (m / 2 - 1) * (max 1 ‖z‖) ^ (m / 2 - 1) :=
              Real.mul_rpow (by norm_num) (by positivity)
      have hexp1 : 1 ≤ Real.exp (c_k * bergmanDist m α z w ^ 2) := Real.one_le_exp (by positivity)
      rw [inv_intrinsicScale_eq', inv_intrinsicScale_eq']
      calc A * (max 1 ‖w‖) ^ (m / 2 - 1)
          ≤ (2 : ℝ) ^ (m / 2 - 1) * (A * (max 1 ‖z‖) ^ (m / 2 - 1)) := by
            have := mul_le_mul_of_nonneg_left hrp hA.le
            linarith [show A * ((2 : ℝ) ^ (m / 2 - 1) * (max 1 ‖z‖) ^ (m / 2 - 1)) =
              (2 : ℝ) ^ (m / 2 - 1) * (A * (max 1 ‖z‖) ^ (m / 2 - 1)) by ring]
        _ ≤ max ((2 : ℝ) ^ (m / 2 - 1)) M_grow *
              (Real.exp (c_k * bergmanDist m α z w ^ 2) * (A * (max 1 ‖z‖) ^ (m / 2 - 1))) := by
            have h1 : (2 : ℝ) ^ (m / 2 - 1) ≤ max ((2 : ℝ) ^ (m / 2 - 1)) M_grow := le_max_left _ _
            have h2 : A * (max 1 ‖z‖) ^ (m / 2 - 1) ≤
                Real.exp (c_k * bergmanDist m α z w ^ 2) * (A * (max 1 ‖z‖) ^ (m / 2 - 1)) := by
              nlinarith [show 0 ≤ A * (max 1 ‖z‖) ^ (m / 2 - 1) by positivity]
            exact mul_le_mul h1 h2 (by positivity) (by positivity)
    · push Not at hclose
      have hw1 : 1 ≤ ‖w‖ := by linarith [le_max_left (1 : ℝ) ‖z‖]
      have hmax_w : max 1 ‖w‖ = ‖w‖ := max_eq_right hw1
      let z₁ : ℂ := if 1 ≤ ‖z‖ then z else 1
      have hz₁_norm : ‖z₁‖ = max 1 ‖z‖ := by
        dsimp only [z₁]; split_ifs with h1 <;> simp [h1, le_of_not_ge]
      have hz₁_ge1 : 1 ≤ ‖z₁‖ := by rw [hz₁_norm]; exact le_max_left 1 _
      have hfar1 := (hfar z₁ w hz₁_ge1 hw1 (by
        rw [hz₁_norm]
        rw [abs_of_neg (by linarith), neg_sub]
        linarith)).1
      have hdist_z_z1 : bergmanDist m α z z₁ ≤ B₀ := by
        dsimp only [z₁, B₀]; split_ifs with h1
        · rw [bergmanDist_self hm0 hα]; positivity
        · push Not at h1
          have hl := bergmanDist_line_le hm hα (R := 1) le_rfl h1.le (by norm_num : ‖(1 : ℂ)‖ ≤ 1)
          have hnorm : ‖(1 : ℂ) - z‖ ≤ 2 := by
            calc ‖(1 : ℂ) - z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_sub_le _ _
              _ ≤ 1 + 1 := by simp [h1.le]
              _ = 2 := by norm_num
          have hA_pos : 0 < (m * Real.sqrt α) / 2 := by positivity
          have h1' : ((m * Real.sqrt α) / 2) * (1 : ℝ) ^ (m / 2 - 1) * ‖(1 : ℂ) - z‖ ≤
              ((m * Real.sqrt α) / 2) * 1 * 2 := by
            rw [Real.one_rpow, mul_one]
            exact mul_le_mul_of_nonneg_left hnorm hA_pos.le
          linarith only [hl, h1']
      have hdist_zw_ge : c₁_far * ‖w‖ ^ (m / 2) ≤ bergmanDist m α z w + B₀ := by
        have htri := bergmanDist_triangle hm0 hα z₁ z w
        rw [bergmanDist_symm m α z₁ z] at htri
        have : 0 ≤ ‖z₁‖ ^ (m / 2) := Real.rpow_nonneg (norm_nonneg z₁) _
        nlinarith
      have hw_rpow_le : ‖w‖ ^ (m / 2 - 1) ≤ M_grow * Real.exp (c_k * bergmanDist m α z w ^ 2) := by
        let d : ℝ := bergmanDist m α z w
        have hd_nn : 0 ≤ d := bergmanDist_nonneg hm0 hα z w
        have hw_le_m2 : ‖w‖ ^ (m / 2 - 1) ≤ ‖w‖ ^ (m / 2) :=
          Real.rpow_le_rpow_of_exponent_le hw1 (by linarith)
        have h1 : ‖w‖ ^ (m / 2) ≤ (d + B₀) / c₁_far := (le_div_iff₀' hc₁_far).mpr hdist_zw_ge
        have h2 : (d + B₀) / c₁_far ≤ ((d + B₀) / c₁_far) ^ 2 + 1 := by
          nlinarith [sq_nonneg ((d + B₀) / c₁_far - 1 / 2)]
        have h3 : ((d + B₀) / c₁_far) ^ 2 + 1 ≤
            (2 / (c_k * c₁_far ^ 2)) * (c_k * d ^ 2) + (2 * B₀ ^ 2 / c₁_far ^ 2 + 1) := by
          rw [div_pow]
          have hsq_ab : (d + B₀) ^ 2 ≤ 2 * d ^ 2 + 2 * B₀ ^ 2 := by
            nlinarith [sq_nonneg (d - B₀)]
          have hdiv_ab : (d + B₀) ^ 2 / c₁_far ^ 2 ≤ (2 * d ^ 2 + 2 * B₀ ^ 2) / c₁_far ^ 2 :=
            div_le_div_of_nonneg_right hsq_ab (sq_nonneg c₁_far)
          have h_id : (2 / (c_k * c₁_far ^ 2)) * (c_k * d ^ 2) + (2 * B₀ ^ 2 / c₁_far ^ 2 + 1) =
              (2 * d ^ 2 + 2 * B₀ ^ 2) / c₁_far ^ 2 + 1 := by
            field_simp [hc_k.ne', hc₁_far.ne']; ring
          linarith
        have hexp_ge1 : 1 ≤ Real.exp (c_k * d ^ 2) := Real.one_le_exp (by positivity)
        have hexp_ge_lin : c_k * d ^ 2 ≤ Real.exp (c_k * d ^ 2) := by
          linarith [Real.add_one_le_exp (c_k * d ^ 2)]
        dsimp only [M_grow]
        calc ‖w‖ ^ (m / 2 - 1)
            ≤ ‖w‖ ^ (m / 2) := hw_le_m2
          _ ≤ (2 / (c_k * c₁_far ^ 2)) * (c_k * d ^ 2) + (2 * B₀ ^ 2 / c₁_far ^ 2 + 1) := by
              linarith
          _ ≤ (2 / (c_k * c₁_far ^ 2)) * Real.exp (c_k * d ^ 2) +
                (2 * B₀ ^ 2 / c₁_far ^ 2 + 1) * Real.exp (c_k * d ^ 2) := by
              gcongr; nlinarith [show 0 < 2 * B₀ ^ 2 / c₁_far ^ 2 + 1 by positivity]
          _ = (2 / (c_k * c₁_far ^ 2) + 2 * B₀ ^ 2 / c₁_far ^ 2 + 1) * Real.exp (c_k * d ^ 2) := by
              ring
      have hz_ge1 : (1 : ℝ) ≤ (max 1 ‖z‖) ^ (m / 2 - 1) :=
        Real.one_le_rpow (le_max_left 1 _) (by linarith)
      rw [inv_intrinsicScale_eq', inv_intrinsicScale_eq', hmax_w]
      calc A * ‖w‖ ^ (m / 2 - 1)
          ≤ A * (M_grow * Real.exp (c_k * bergmanDist m α z w ^ 2)) * 1 := by
            nlinarith [mul_le_mul_of_nonneg_left hw_rpow_le hA.le]
        _ ≤ A * (M_grow * Real.exp (c_k * bergmanDist m α z w ^ 2)) *
              (max 1 ‖z‖) ^ (m / 2 - 1) :=
            mul_le_mul_of_nonneg_left hz_ge1 (by positivity)
        _ = M_grow * (Real.exp (c_k * bergmanDist m α z w ^ 2) *
              (A * (max 1 ‖z‖) ^ (m / 2 - 1))) := by
            ring
        _ ≤ max ((2 : ℝ) ^ (m / 2 - 1)) M_grow *
              (Real.exp (c_k * bergmanDist m α z w ^ 2) * (A * (max 1 ‖z‖) ^ (m / 2 - 1))) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have h1 := h_inv_w z w
  have hw_inv_pos : 0 < (intrinsicScale m α w)⁻¹ := inv_pos.mpr (intrinsicScale_pos hm0 hα w)
  have hsq_split : Real.exp (-(2 * c_k) * bergmanDist m α z w ^ 2) / (intrinsicScale m α w) ^ 2 =
      Real.exp (-c_k * bergmanDist m α z w ^ 2) * (intrinsicScale m α w)⁻¹ *
        (Real.exp (-c_k * bergmanDist m α z w ^ 2) * (intrinsicScale m α w)⁻¹) := by
    rw [div_eq_mul_inv, ← inv_pow, sq ((intrinsicScale m α w)⁻¹)]
    have hexp : Real.exp (-(2 * c_k) * bergmanDist m α z w ^ 2) =
        Real.exp (-c_k * bergmanDist m α z w ^ 2) * Real.exp (-c_k * bergmanDist m α z w ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]; ring
  have hcancel : Real.exp (-c_k * bergmanDist m α z w ^ 2) *
      Real.exp (c_k * bergmanDist m α z w ^ 2) = 1 := by
    rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
  calc berezinKernel m α z w
      ≤ C_w * (Real.exp (-(2 * c_k) * bergmanDist m α z w ^ 2) / (intrinsicScale m α w) ^ 2) := h1
    _ = C_w * (Real.exp (-c_k * bergmanDist m α z w ^ 2) * (intrinsicScale m α w)⁻¹ *
          (Real.exp (-c_k * bergmanDist m α z w ^ 2) * (intrinsicScale m α w)⁻¹)) := by
        rw [hsq_split]
    _ ≤ C_w * (Real.exp (-c_k * bergmanDist m α z w ^ 2) * (intrinsicScale m α w)⁻¹ *
          (Real.exp (-c_k * bergmanDist m α z w ^ 2) *
            (max ((2 : ℝ) ^ (m / 2 - 1)) M_grow *
              (Real.exp (c_k * bergmanDist m α z w ^ 2) * (intrinsicScale m α z)⁻¹)))) := by
        gcongr
    _ = C * (Real.exp (-c_k * bergmanDist m α z w ^ 2) /
          (intrinsicScale m α z * intrinsicScale m α w)) := by
        dsimp only [C]
        rw [div_eq_mul_inv (Real.exp _), mul_inv]
        calc C_w * (Real.exp (-c_k * bergmanDist m α z w ^ 2) * (intrinsicScale m α w)⁻¹ *
              (Real.exp (-c_k * bergmanDist m α z w ^ 2) *
                (max ((2 : ℝ) ^ (m / 2 - 1)) M_grow *
                  (Real.exp (c_k * bergmanDist m α z w ^ 2) * (intrinsicScale m α z)⁻¹))))
            = C_w * max ((2 : ℝ) ^ (m / 2 - 1)) M_grow *
                ((Real.exp (-c_k * bergmanDist m α z w ^ 2) *
                  Real.exp (c_k * bergmanDist m α z w ^ 2)) *
                Real.exp (-c_k * bergmanDist m α z w ^ 2) *
                ((intrinsicScale m α z)⁻¹ * (intrinsicScale m α w)⁻¹)) := by ring
          _ = C_w * max ((2 : ℝ) ^ (m / 2 - 1)) M_grow *
                (Real.exp (-c_k * bergmanDist m α z w ^ 2) *
                ((intrinsicScale m α z)⁻¹ * (intrinsicScale m α w)⁻¹)) := by
              rw [hcancel, one_mul]

/-- **Lemma 3.2 (`\label{kercor}`, `\eqref{kk2}`, upper bound)**: for `2 < m`, `0 < α`, and
`0 < R`, there exists `c₂ > 0` such that `B_α(z, w) ≤ c₂ / τ_α(z)^2` whenever
`bergmanDist m α z w < R`. -/
theorem berezinKernel_le_of_bergmanDist_lt {m α R : ℝ}
    (hm : 2 < m) (hα : 0 < α) (hR : 0 < R) :
    ∃ c₂ > 0, ∀ z w : ℂ, bergmanDist m α z w < R →
      berezinKernel m α z w ≤ c₂ / (intrinsicScale m α z) ^ 2 := by
  have hm0 : 0 < m := by linarith
  have hkap : 0 < kappaFock m α := kappaFock_pos hm0 hα
  obtain ⟨c₂_k, hc₂_k, hk_ub⟩ := norm_genFockKernel_le_of_bergmanDist_lt hm hα hR
  obtain ⟨c₁_d, _, hc₁_d, _, hdiag⟩ := genFockKernel_diag_asymp hm hα
  let c₂ : ℝ := kappaFock m α * c₂_k ^ 2 / c₁_d
  refine ⟨c₂, by dsimp only [c₂]; positivity, fun z w hd ↦ ?_⟩
  have hKzz_pos : 0 < (genFockKernel m α z z).re := (genFockKernel_diag_pos hm0 hα z).1
  have hKzz_lb := (hdiag z).1
  have hk_sq : ‖genFockKernel m α z w‖ ^ 2 ≤
      (c₂_k * (Real.exp ((α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2) / (intrinsicScale m α z) ^ 2)) ^ 2 :=
    sq_le_sq.mpr (by
      rw [abs_norm, abs_of_nonneg (by positivity [intrinsicScale_pos hm0 hα z])]
      exact hk_ub z w hd)
  have hexp1 : (Real.exp ((α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2)) ^ 2 =
      Real.exp (α * ‖z‖ ^ m) * Real.exp (α * ‖w‖ ^ m) := by
    rw [sq, ← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  have hexp_w : Real.exp (α * ‖w‖ ^ m) * Real.exp (-α * ‖w‖ ^ m) = 1 := by
    rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero]
  rw [berezinKernel_def]
  have hnum : ‖genFockKernel m α z w‖ ^ 2 * Real.exp (-α * ‖w‖ ^ m) ≤
      c₂_k ^ 2 * (Real.exp (α * ‖z‖ ^ m) / (intrinsicScale m α z) ^ 2) *
        (1 / (intrinsicScale m α z) ^ 2) := by
    calc ‖genFockKernel m α z w‖ ^ 2 * Real.exp (-α * ‖w‖ ^ m)
        ≤ (c₂_k * (Real.exp ((α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2) / (intrinsicScale m α z) ^ 2)) ^ 2 *
            Real.exp (-α * ‖w‖ ^ m) :=
          mul_le_mul_of_nonneg_right hk_sq (Real.exp_pos _).le
      _ = c₂_k ^ 2 * ((Real.exp ((α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2)) ^ 2 * Real.exp (-α * ‖w‖ ^ m)) /
            ((intrinsicScale m α z) ^ 2 * (intrinsicScale m α z) ^ 2) := by ring
      _ = c₂_k ^ 2 * (Real.exp (α * ‖z‖ ^ m) / (intrinsicScale m α z) ^ 2) *
            (1 / (intrinsicScale m α z) ^ 2) := by
          rw [hexp1, mul_assoc (Real.exp (α * ‖z‖ ^ m)), hexp_w, mul_one]; ring
  have hden_pos : 0 < c₁_d * (Real.exp (α * ‖z‖ ^ m) / (intrinsicScale m α z) ^ 2) := by
    positivity [intrinsicScale_pos hm0 hα z]
  calc kappaFock m α * (‖genFockKernel m α z w‖ ^ 2 / (genFockKernel m α z z).re) *
        Real.exp (-α * ‖w‖ ^ m)
      = kappaFock m α * (‖genFockKernel m α z w‖ ^ 2 * Real.exp (-α * ‖w‖ ^ m) /
          (genFockKernel m α z z).re) := by ring
    _ ≤ kappaFock m α *
          ((c₂_k ^ 2 * (Real.exp (α * ‖z‖ ^ m) / (intrinsicScale m α z) ^ 2) *
            (1 / (intrinsicScale m α z) ^ 2)) /
            (c₁_d * (Real.exp (α * ‖z‖ ^ m) / (intrinsicScale m α z) ^ 2))) := by
        gcongr
    _ = c₂ / (intrinsicScale m α z) ^ 2 := by
        have hfac_ne : Real.exp (α * ‖z‖ ^ m) / (intrinsicScale m α z) ^ 2 ≠ 0 := by
          positivity [intrinsicScale_pos hm0 hα z]
        dsimp only [c₂]
        field_simp [hc₁_d.ne', hfac_ne]

/-- **Lemma 3.2 (`\label{kercor}`, `\eqref{kk2}`, two-sided asymptotic)**: for `2 < m`, `0 < α`,
and `0 < R`, there exist `R₀ ≥ 1` and `0 < c₁ ≤ c₂` such that for `R₀ ≤ ‖z‖` and
`bergmanDist m α z w < R`,
`c₁ / τ_α(z)^2 ≤ B_α(z, w) ≤ c₂ / τ_α(z)^2`. -/
theorem berezinKernel_asymp_of_bergmanDist_lt {m α R : ℝ}
    (hm : 2 < m) (hα : 0 < α) (hR : 0 < R) :
    ∃ R₀ ≥ (1 : ℝ), ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ z w : ℂ, R₀ ≤ ‖z‖ → bergmanDist m α z w < R →
        c₁ / (intrinsicScale m α z) ^ 2 ≤ berezinKernel m α z w ∧
          berezinKernel m α z w ≤ c₂ / (intrinsicScale m α z) ^ 2 := by
  have hm0 : 0 < m := by linarith
  have hkap : 0 < kappaFock m α := kappaFock_pos hm0 hα
  obtain ⟨R₀, hR₀, c₁_k, _, hc₁_k, _, hk_asymp⟩ :=
    norm_genFockKernel_asymp_of_bergmanDist_lt hm hα hR
  obtain ⟨c₁_d, c₂_d, hc₁_d, hc₂_le, hdiag⟩ := genFockKernel_diag_asymp hm hα
  have hc₂_d : 0 < c₂_d := lt_of_lt_of_le hc₁_d hc₂_le
  obtain ⟨c₂, hc₂, hub⟩ := berezinKernel_le_of_bergmanDist_lt hm hα hR
  let c₁_raw : ℝ := kappaFock m α * c₁_k ^ 2 / c₂_d
  let c₁ : ℝ := min c₁_raw c₂
  refine ⟨R₀, hR₀, c₁, c₂, lt_min (by dsimp only [c₁_raw]; positivity) hc₂, min_le_right _ _,
    fun z w hz hd ↦ ⟨?_, hub z w hd⟩⟩
  have hKzz_pos : 0 < (genFockKernel m α z z).re := (genFockKernel_diag_pos hm0 hα z).1
  have hKzz_ub := (hdiag z).2
  have hk_lb := (hk_asymp z w hz hd).1
  have hk_sq : (c₁_k * (Real.exp ((α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2) /
      (intrinsicScale m α z) ^ 2)) ^ 2 ≤ ‖genFockKernel m α z w‖ ^ 2 :=
    sq_le_sq.mpr (by
      rw [abs_norm, abs_of_nonneg (by positivity [intrinsicScale_pos hm0 hα z])]; exact hk_lb)
  have hexp1 : (Real.exp ((α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2)) ^ 2 =
      Real.exp (α * ‖z‖ ^ m) * Real.exp (α * ‖w‖ ^ m) := by
    rw [sq, ← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  have hexp_w : Real.exp (α * ‖w‖ ^ m) * Real.exp (-α * ‖w‖ ^ m) = 1 := by
    rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero]
  have hnum : c₁_k ^ 2 * (Real.exp (α * ‖z‖ ^ m) / (intrinsicScale m α z) ^ 2) *
      (1 / (intrinsicScale m α z) ^ 2) ≤
      ‖genFockKernel m α z w‖ ^ 2 * Real.exp (-α * ‖w‖ ^ m) := by
    calc c₁_k ^ 2 * (Real.exp (α * ‖z‖ ^ m) / (intrinsicScale m α z) ^ 2) *
          (1 / (intrinsicScale m α z) ^ 2)
        = c₁_k ^ 2 * ((Real.exp ((α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2)) ^ 2 * Real.exp (-α * ‖w‖ ^ m)) /
            ((intrinsicScale m α z) ^ 2 * (intrinsicScale m α z) ^ 2) := by
          rw [hexp1, mul_assoc (Real.exp (α * ‖z‖ ^ m)), hexp_w, mul_one]; ring
      _ = (c₁_k * (Real.exp ((α * ‖z‖ ^ m + α * ‖w‖ ^ m) / 2) / (intrinsicScale m α z) ^ 2)) ^ 2 *
            Real.exp (-α * ‖w‖ ^ m) := by ring
      _ ≤ ‖genFockKernel m α z w‖ ^ 2 * Real.exp (-α * ‖w‖ ^ m) :=
          mul_le_mul_of_nonneg_right hk_sq (Real.exp_pos _).le
  have hfac_ne : Real.exp (α * ‖z‖ ^ m) / (intrinsicScale m α z) ^ 2 ≠ 0 := by
    positivity [intrinsicScale_pos hm0 hα z]
  have hbase_nn : 0 ≤ (1 : ℝ) / (intrinsicScale m α z) ^ 2 := by
    positivity [intrinsicScale_pos hm0 hα z]
  rw [berezinKernel_def]
  calc c₁ / (intrinsicScale m α z) ^ 2
      ≤ c₁_raw / (intrinsicScale m α z) ^ 2 :=
        div_le_div_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
    _ = kappaFock m α *
          ((c₁_k ^ 2 * (Real.exp (α * ‖z‖ ^ m) / (intrinsicScale m α z) ^ 2) *
            (1 / (intrinsicScale m α z) ^ 2)) /
            (c₂_d * (Real.exp (α * ‖z‖ ^ m) / (intrinsicScale m α z) ^ 2))) := by
        dsimp only [c₁_raw]
        field_simp [hc₂_d.ne', hfac_ne]
    _ ≤ kappaFock m α *
          (‖genFockKernel m α z w‖ ^ 2 * Real.exp (-α * ‖w‖ ^ m) /
            (genFockKernel m α z z).re) := by
        gcongr
    _ = kappaFock m α * (‖genFockKernel m α z w‖ ^ 2 / (genFockKernel m α z z).re) *
          Real.exp (-α * ‖w‖ ^ m) := by ring

end

end

end Papers.arxiv_2610_33937
