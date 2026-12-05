module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Hennessy, Nikola Popović, Zak
   Sattar, "A minimal model for rate-induced tipping to extinction", arXiv:2610.12319 (v1),
   https://arxiv.org/abs/2610.12319. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2610_12319.RampedSystem

import Mathlib.Tactic

/-!
# Folded Saddle Coordinate Asymptotics, Monotonicity, and Continuity

Formalizes the coordinate part of Proposition 7 (Eq. (15)) of `main.tex`:
- `O(r^2)` (Eq. (15)) and `O(r^3)` coordinate asymptotics of the folded saddle
  `FS_{\phi,r} = (u^*(a, r), \phi^*(a, r))`, together with the `O(r^2)` expansion of the
  inadmissible root `u^*_-(a, r)`.
- Continuity and strict monotonicity of `r ↦ u^*(a, r)` (strictly decreasing) and
  `r ↦ \phi^*(a, r)` (strictly increasing) on `[0, r_{\mathrm{FS}}(a)]`.

The Jacobian, eigenvalues `λ_±` (Eq. (16)), and eigenvectors `v_±` (Eq. (17)) are formalized
in `FoldedSaddleSpectral.lean`.

## Main declarations

- `Papers.arxiv_2610_12319.fsSqrtApprox2`, `fsUPlusApprox2`, `fsPhiPlusApprox2`: quadratic
  approximations in `r` to `√(Δ(a, r))`, `u^*(a, r)`, and `φ^*(a, r)`.
- `Papers.arxiv_2610_12319.fsUPlus_asymptotic`, `fsPhiPlus_asymptotic`, `fsUPlus_asymptotic2`,
  `fsPhiPlus_asymptotic2`, `fsUMinus_asymptotic`: Eq. (15) and second-order refinements.
- `Papers.arxiv_2610_12319.fsUPlus_strictAnti`, `fsPhiPlus_strictMono`,
  `fsUPlus_continuousOn`, `fsPhiPlus_continuousOn`: monotonicity and continuity in `r`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2610.12319v1`), Section 4 (Proposition 7, Eq. (15)) and
Appendix A.5 (first half).
-/

@[expose] public section

open Filter Set Topology
open scoped Asymptotics

namespace Papers.arxiv_2610_12319

/-! ### 1. Second-Order Coordinate Asymptotics (`eq-13`) and Remainder Bounds -/

section CoordinateAsymptotics

/-- Second-order Taylor polynomial in `r` for `\sqrt{\Delta(a, r)}`. -/
noncomputable def fsSqrtApprox2 (a r : ℝ) : ℝ :=
  (1 - a) - a * (3 - a) / (1 - a) * r - 2 * a ^ 2 * (2 - a) / (1 - a) ^ 3 * r ^ 2

theorem fsSqrtApprox2_def (a r : ℝ) :
    fsSqrtApprox2 a r =
      (1 - a) - a * (3 - a) / (1 - a) * r - 2 * a ^ 2 * (2 - a) / (1 - a) ^ 3 * r ^ 2 := rfl

/-- Second-order Taylor polynomial in `r` for `u^*(a, r)`. -/
noncomputable def fsUPlusApprox2 (a r : ℝ) : ℝ :=
  1 - (2 - a) / (1 - a) * r + (2 - a) * (2 - 4 * a + a ^ 2) / (1 - a) ^ 3 * r ^ 2

theorem fsUPlusApprox2_def (a r : ℝ) :
    fsUPlusApprox2 a r =
      1 - (2 - a) / (1 - a) * r + (2 - a) * (2 - 4 * a + a ^ 2) / (1 - a) ^ 3 * r ^ 2 := rfl

/-- Second-order Taylor polynomial in `r` for `\phi^*(a, r)`. -/
noncomputable def fsPhiPlusApprox2 (a r : ℝ) : ℝ :=
  (2 - a)⁻¹ + 2 / ((1 - a) * (2 - a)) * r + 2 * a / (1 - a) ^ 3 * r ^ 2

theorem fsPhiPlusApprox2_def (a r : ℝ) :
    fsPhiPlusApprox2 a r =
      (2 - a)⁻¹ + 2 / ((1 - a) * (2 - a)) * r + 2 * a / (1 - a) ^ 3 * r ^ 2 := rfl

theorem fsUPlus_at_zero {a : ℝ} (ha1 : a ≤ 1) : fsUPlus a 0 = 1 := by
  rw [fsUPlus_def, fsDisc_def]
  simp only [mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero, Real.sqrt_sq (sub_nonneg.mpr ha1)]
  ring

theorem fsPhiPlus_at_zero {a : ℝ} (ha1 : a ≤ 1) : fsPhiPlus a 0 = phiMin a := by
  rw [fsPhiPlus_def, fsUPlus_at_zero ha1, phiMin_def]
  ring_nf

theorem fsPoint_at_zero {a : ℝ} (ha1 : a ≤ 1) : fsPoint a 0 = (1, phiMin a) := by
  rw [fsPoint_def, fsUPlus_at_zero ha1, fsPhiPlus_at_zero ha1]

theorem fsSqrt_sub_approx2_bound {a r : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hr0 : 0 ≤ r)
    (hr : r ≤ fsRateBound a) :
    (1 - a) / 2 < fsSqrtApprox2 a r ∧
    √(fsDisc a r) ≤ fsSqrtApprox2 a r ∧
    |√(fsDisc a r) - fsSqrtApprox2 a r| ≤ 25 / (1 - a) ^ 5 * r ^ 3 := by
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  have hr_bd : r ≤ (1 - a) ^ 2 / 16 := by rwa [fsRateBound_def] at hr
  have hlin_bd : a * (3 - a) / (1 - a) * r ≤ 3 * (1 - a) / 16 := by
    have hnum : a * (3 - a) ≤ 3 := by nlinarith
    have h0 : 0 ≤ a * (3 - a) := by nlinarith
    calc a * (3 - a) / (1 - a) * r
        ≤ 3 / (1 - a) * ((1 - a) ^ 2 / 16) := by gcongr
      _ = 3 * (1 - a) / 16 := by field_simp [h1a.ne']
  have hquad_bd : 2 * a ^ 2 * (2 - a) / (1 - a) ^ 3 * r ^ 2 ≤ (1 - a) / 64 := by
    have hnum : 2 * a ^ 2 * (2 - a) ≤ 4 := by nlinarith [sq_nonneg a]
    have hr2 : r ^ 2 ≤ (1 - a) ^ 4 / 256 := by
      have : r ^ 2 ≤ ((1 - a) ^ 2 / 16) ^ 2 := by gcongr
      linarith
    calc 2 * a ^ 2 * (2 - a) / (1 - a) ^ 3 * r ^ 2
        ≤ 4 / (1 - a) ^ 3 * ((1 - a) ^ 4 / 256) := by gcongr
      _ = (1 - a) / 64 := by field_simp [h1a.ne']; ring
  have hS2_gt : (1 - a) / 2 < fsSqrtApprox2 a r := by
    rw [fsSqrtApprox2_def]; linarith
  have hdisc := fsDisc_lower_bound ha0 ha1 hr0 hr
  have hdisc_pos : 0 < fsDisc a r := lt_trans (by positivity) hdisc
  have hsqrt_gt : (1 - a) / 2 < √(fsDisc a r) := by
    have hsq : ((1 - a) / 2) ^ 2 < fsDisc a r := by nlinarith
    exact Real.lt_sqrt_of_sq_lt hsq
  have hdiff_id : fsSqrtApprox2 a r ^ 2 - fsDisc a r =
      (4 * a ^ 3 * (3 - a) * (2 - a) / (1 - a) ^ 4) * r ^ 3 +
        (4 * a ^ 4 * (2 - a) ^ 2 / (1 - a) ^ 6) * r ^ 4 := by
    rw [fsSqrtApprox2_def, fsDisc_def]
    field_simp [h1a.ne']
    ring
  have hdiff_nonneg : 0 ≤ fsSqrtApprox2 a r ^ 2 - fsDisc a r := by
    rw [hdiff_id]
    have h3 : 0 ≤ 4 * a ^ 3 * (3 - a) * (2 - a) / (1 - a) ^ 4 := by
      refine div_nonneg ?_ (by positivity)
      exact mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)
    have h4 : 0 ≤ 4 * a ^ 4 * (2 - a) ^ 2 / (1 - a) ^ 6 := by positivity
    positivity
  have hle_S2 : √(fsDisc a r) ≤ fsSqrtApprox2 a r := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ fsSqrtApprox2 a r)]
    exact Real.sqrt_le_sqrt (sub_nonneg.mp hdiff_nonneg)
  have hdiff_ub : fsSqrtApprox2 a r ^ 2 - fsDisc a r ≤ 25 / (1 - a) ^ 4 * r ^ 3 := by
    rw [hdiff_id]
    have hc3 : 4 * a ^ 3 * (3 - a) * (2 - a) / (1 - a) ^ 4 ≤ 24 / (1 - a) ^ 4 := by
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have h1 : a ^ 3 ≤ 1 := by nlinarith [sq_nonneg a]
      have h2 : (3 - a) * (2 - a) ≤ 6 := by nlinarith
      nlinarith
    have hc4 : 4 * a ^ 4 * (2 - a) ^ 2 / (1 - a) ^ 6 * r ≤ 1 / (1 - a) ^ 4 := by
      have h1 : 4 * a ^ 4 * (2 - a) ^ 2 ≤ 16 := by
        have ha2 : a ^ 2 ≤ 1 := by nlinarith
        have ha4 : a ^ 4 ≤ 1 := by nlinarith
        have h2a : (2 - a) ^ 2 ≤ 4 := by nlinarith
        nlinarith
      calc 4 * a ^ 4 * (2 - a) ^ 2 / (1 - a) ^ 6 * r
          ≤ 16 / (1 - a) ^ 6 * ((1 - a) ^ 2 / 16) := by gcongr
        _ = 1 / (1 - a) ^ 4 := by field_simp [h1a.ne']
    have hr3 : 0 ≤ r ^ 3 := pow_nonneg hr0 3
    calc (4 * a ^ 3 * (3 - a) * (2 - a) / (1 - a) ^ 4) * r ^ 3 +
          (4 * a ^ 4 * (2 - a) ^ 2 / (1 - a) ^ 6) * r ^ 4
        = (4 * a ^ 3 * (3 - a) * (2 - a) / (1 - a) ^ 4 +
            4 * a ^ 4 * (2 - a) ^ 2 / (1 - a) ^ 6 * r) * r ^ 3 := by ring
      _ ≤ (24 / (1 - a) ^ 4 + 1 / (1 - a) ^ 4) * r ^ 3 := by gcongr
      _ = 25 / (1 - a) ^ 4 * r ^ 3 := by ring
  have hsum_gt : 1 - a < fsSqrtApprox2 a r + √(fsDisc a r) := by linarith
  have hmul_eq : (fsSqrtApprox2 a r - √(fsDisc a r)) * (fsSqrtApprox2 a r + √(fsDisc a r)) =
      fsSqrtApprox2 a r ^ 2 - fsDisc a r := by
    have hsq := Real.sq_sqrt hdisc_pos.le
    calc (fsSqrtApprox2 a r - √(fsDisc a r)) * (fsSqrtApprox2 a r + √(fsDisc a r))
        = fsSqrtApprox2 a r ^ 2 - √(fsDisc a r) ^ 2 := by ring
      _ = fsSqrtApprox2 a r ^ 2 - fsDisc a r := by rw [hsq]
  have habs : |√(fsDisc a r) - fsSqrtApprox2 a r| ≤ 25 / (1 - a) ^ 5 * r ^ 3 := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle_S2)]
    rw [← mul_div_cancel_right₀ (fsSqrtApprox2 a r - √(fsDisc a r))
      (by linarith : fsSqrtApprox2 a r + √(fsDisc a r) ≠ 0), hmul_eq]
    calc (fsSqrtApprox2 a r ^ 2 - fsDisc a r) / (fsSqrtApprox2 a r + √(fsDisc a r))
        ≤ (25 / (1 - a) ^ 4 * r ^ 3) / (1 - a) :=
          div_le_div₀ (by positivity) hdiff_ub h1a hsum_gt.le
      _ = 25 / (1 - a) ^ 5 * r ^ 3 := by field_simp [h1a.ne']
  exact ⟨hS2_gt, hle_S2, habs⟩

theorem fsUPlus_sub_approx2_bound {a r : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hr0 : 0 ≤ r)
    (hr : r ≤ fsRateBound a) :
    |fsUPlus a r - fsUPlusApprox2 a r| ≤ 21 / (1 - a) ^ 5 * r ^ 3 := by
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  obtain ⟨_, _, hS2⟩ := fsSqrt_sub_approx2_bound ha0 ha1 hr0 hr
  have hden : 0 < 2 * (1 + 2 * r) := by positivity
  have hden_ge : (2 : ℝ) ≤ 2 * (1 + 2 * r) := by linarith
  have hlin : 2 * (1 + 2 * r) * fsUPlusApprox2 a r - (1 + a * (1 + r) + fsSqrtApprox2 a r) =
      4 * (2 - a) * (2 - 4 * a + a ^ 2) / (1 - a) ^ 3 * r ^ 3 := by
    rw [fsUPlusApprox2_def, fsSqrtApprox2_def]
    field_simp [h1a.ne']
    ring
  have hdiff : 2 * (1 + 2 * r) * (fsUPlus a r - fsUPlusApprox2 a r) =
      (√(fsDisc a r) - fsSqrtApprox2 a r) -
        4 * (2 - a) * (2 - 4 * a + a ^ 2) / (1 - a) ^ 3 * r ^ 3 := by
    have hmul : 2 * (1 + 2 * r) * fsUPlus a r = 1 + a * (1 + r) + √(fsDisc a r) := by
      rw [fsUPlus_def]; exact mul_div_cancel₀ _ hden.ne'
    linarith
  have hpoly_bd : |4 * (2 - a) * (2 - 4 * a + a ^ 2) / (1 - a) ^ 3 * r ^ 3| ≤
      16 / (1 - a) ^ 5 * r ^ 3 := by
    have h1a_le1 : 1 - a ≤ 1 := by linarith
    have h1a_sq : (1 - a) ^ 2 ≤ 1 := by nlinarith
    have h2a_abs : |2 - a| ≤ 2 := by rw [abs_of_pos (by linarith)]; linarith
    have hquad_abs : |2 - 4 * a + a ^ 2| ≤ 2 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (a - 1)]
    have hnum_abs : |4 * (2 - a) * (2 - 4 * a + a ^ 2)| ≤ 16 := by
      calc |4 * (2 - a) * (2 - 4 * a + a ^ 2)|
          = 4 * |2 - a| * |2 - 4 * a + a ^ 2| := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num)]
        _ ≤ 4 * 2 * 2 := by gcongr
        _ = 16 := by norm_num
    rw [abs_mul, abs_div, abs_of_pos (pow_pos h1a 3), abs_of_nonneg (pow_nonneg hr0 3)]
    have hpow : (1 - a) ^ 5 ≤ (1 - a) ^ 3 := by
      calc (1 - a) ^ 5 = (1 - a) ^ 3 * (1 - a) ^ 2 := by ring
        _ ≤ (1 - a) ^ 3 * 1 := by gcongr
        _ = (1 - a) ^ 3 := mul_one _
    calc |4 * (2 - a) * (2 - 4 * a + a ^ 2)| / (1 - a) ^ 3 * r ^ 3
        ≤ 16 / (1 - a) ^ 3 * r ^ 3 := by gcongr
      _ ≤ 16 / (1 - a) ^ 5 * r ^ 3 :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_left (by norm_num) (pow_pos h1a 5) hpow) (pow_nonneg hr0 3)
  have htot : |2 * (1 + 2 * r) * (fsUPlus a r - fsUPlusApprox2 a r)| ≤
      41 / (1 - a) ^ 5 * r ^ 3 := by
    rw [hdiff]
    calc |√(fsDisc a r) - fsSqrtApprox2 a r -
            4 * (2 - a) * (2 - 4 * a + a ^ 2) / (1 - a) ^ 3 * r ^ 3|
        ≤ |√(fsDisc a r) - fsSqrtApprox2 a r| +
            |4 * (2 - a) * (2 - 4 * a + a ^ 2) / (1 - a) ^ 3 * r ^ 3| := abs_sub _ _
      _ ≤ 25 / (1 - a) ^ 5 * r ^ 3 + 16 / (1 - a) ^ 5 * r ^ 3 := add_le_add hS2 hpoly_bd
      _ = 41 / (1 - a) ^ 5 * r ^ 3 := by ring
  rw [abs_mul, abs_of_pos hden] at htot
  calc |fsUPlus a r - fsUPlusApprox2 a r|
      ≤ 2 * (1 + 2 * r) * |fsUPlus a r - fsUPlusApprox2 a r| / 2 := by
        have h1 : 2 * |fsUPlus a r - fsUPlusApprox2 a r| ≤
            2 * (1 + 2 * r) * |fsUPlus a r - fsUPlusApprox2 a r| := by
          gcongr
        linarith
    _ ≤ (41 / (1 - a) ^ 5 * r ^ 3) / 2 := by gcongr
    _ = (41 / 2) / (1 - a) ^ 5 * r ^ 3 := by ring
    _ ≤ 21 / (1 - a) ^ 5 * r ^ 3 := by gcongr; norm_num

theorem fsUPlus_one_sub_bounds {a r : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hr0 : 0 ≤ r)
    (hr : r ≤ fsRateBound a) :
    r ≤ 1 - fsUPlus a r ∧ 1 - fsUPlus a r ≤ 4 / (1 - a) * r := by
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  have hdisc := fsDisc_lower_bound ha0 ha1 hr0 hr
  have hdisc_pos : 0 < fsDisc a r := lt_trans (by positivity) hdisc
  have hr_bd : r ≤ (1 - a) ^ 2 / 16 := by rwa [fsRateBound_def] at hr
  have hden : 0 < 2 * (1 + 2 * r) := by positivity
  have hmul : 2 * (1 + 2 * r) * fsUPlus a r = 1 + a * (1 + r) + √(fsDisc a r) := by
    rw [fsUPlus_def]; exact mul_div_cancel₀ _ hden.ne'
  have h1sub : 2 * (1 + 2 * r) * (1 - fsUPlus a r) = (1 - a) + (4 - a) * r - √(fsDisc a r) := by
    linarith
  have hle_S2 := (fsSqrt_sub_approx2_bound ha0 ha1 hr0 hr).2.1
  have hS2_le : fsSqrtApprox2 a r ≤ (1 - a) - a * (3 - a) / (1 - a) * r := by
    rw [fsSqrtApprox2_def]
    have hnonneg : 0 ≤ 2 * a ^ 2 * (2 - a) / (1 - a) ^ 3 * r ^ 2 := by
      refine mul_nonneg (div_nonneg ?_ (by positivity)) (sq_nonneg _)
      exact mul_nonneg (by positivity) (by linarith)
    linarith
  have hlow1 : (4 - a) * r + a * (3 - a) / (1 - a) * r ≤ 2 * (1 + 2 * r) * (1 - fsUPlus a r) := by
    linarith
  have hlow2 : 2 * (1 + 2 * r) * r ≤ (4 - a) * r + a * (3 - a) / (1 - a) * r := by
    have h4a : 0 ≤ a * (3 - a) / (1 - a) := div_nonneg (mul_nonneg ha0.le (by linarith)) h1a.le
    have hr_le14 : 4 * r ≤ 1 - a := by
      have : 1 - a ≤ 1 := by linarith
      nlinarith
    nlinarith
  have hsqrt_gt : (1 - a) - 4 / (1 - a) * r ≤ √(fsDisc a r) := by
    rcases eq_or_lt_of_le hr0 with rfl | hrpos
    · rw [fsDisc_def]; simp [Real.sqrt_sq h1a.le]
    · have hnonneg : 0 ≤ (1 - a) - 4 / (1 - a) * r := by
        have : 4 / (1 - a) * r ≤ (1 - a) / 4 := by
          calc 4 / (1 - a) * r ≤ 4 / (1 - a) * ((1 - a) ^ 2 / 16) := by gcongr
            _ = (1 - a) / 4 := by field_simp [h1a.ne']; ring
        linarith
      rw [← Real.sqrt_sq hnonneg]
      refine Real.sqrt_le_sqrt ?_
      have hdiff : fsDisc a r - ((1 - a) - 4 / (1 - a) * r) ^ 2 =
          (8 - 2 * a * (3 - a)) * r + (a ^ 2 - 16 / (1 - a) ^ 2) * r ^ 2 := by
        rw [fsDisc_def]; field_simp [h1a.ne']; ring
      rw [← sub_nonneg, hdiff]
      have hcoef1 : 2 ≤ 8 - 2 * a * (3 - a) := by nlinarith
      have hcoef2 : 16 / (1 - a) ^ 2 * r ≤ 1 := by
        calc 16 / (1 - a) ^ 2 * r ≤ 16 / (1 - a) ^ 2 * ((1 - a) ^ 2 / 16) := by gcongr
          _ = 1 := by field_simp [h1a.ne']
      nlinarith [sq_nonneg (a * r)]
  have hup1 : 2 * (1 + 2 * r) * (1 - fsUPlus a r) ≤ (4 - a) * r + 4 / (1 - a) * r := by
    linarith
  have hup2 : (4 - a) * r + 4 / (1 - a) * r ≤ 2 * (1 + 2 * r) * (4 / (1 - a) * r) := by
    have h4 : 4 - a ≤ 4 / (1 - a) := by
      rw [le_div_iff₀ h1a]
      nlinarith
    have h0 : 0 ≤ 4 / (1 - a) * r := mul_nonneg (div_nonneg (by norm_num) h1a.le) hr0
    nlinarith
  exact ⟨le_of_mul_le_mul_left (hlow2.trans hlow1) hden,
    le_of_mul_le_mul_left (hup1.trans hup2) hden⟩

theorem fsPhiPlus_sub_approx2_bound {a r : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hr0 : 0 ≤ r)
    (hr : r ≤ fsRateBound a) :
    |fsPhiPlus a r - fsPhiPlusApprox2 a r| ≤ 180 / (1 - a) ^ 6 * r ^ 3 := by
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  have h2a : 0 < 2 - a := by linarith
  have h1a_le1 : 1 - a ≤ 1 := by linarith
  have h1a_pow : ∀ k m : ℕ, k ≤ m → (1 - a) ^ m ≤ (1 - a) ^ k := fun k m hkm ↦
    pow_le_pow_of_le_one h1a.le h1a_le1 hkm
  have hr_bd : r ≤ (1 - a) ^ 2 / 16 := by rwa [fsRateBound_def] at hr
  have h2u_ge1 : 1 ≤ 2 * fsUPlus a r - a := by
    rcases eq_or_lt_of_le hr0 with rfl | hrpos
    · rw [fsUPlus_at_zero ha1.le]; linarith
    · exact (by linarith [(fsUPlus_bounds ha0 ha1 hrpos hr).1] : (1 : ℝ) < 2 * fsUPlus a r - a).le
  have h2u_ne : 2 * fsUPlus a r - a ≠ 0 := by linarith
  have hmul : (2 * fsUPlus a r - a) * (fsPhiPlus a r - fsPhiPlusApprox2 a r) =
      (1 - (2 * fsUPlusApprox2 a r - a) * fsPhiPlusApprox2 a r) -
        2 * (fsUPlus a r - fsUPlusApprox2 a r) * fsPhiPlusApprox2 a r := by
    have hinv : (2 * fsUPlus a r - a) * fsPhiPlus a r = 1 := by
      rw [fsPhiPlus_def]; exact mul_inv_cancel₀ h2u_ne
    linarith
  have hpoly_eq : 1 - (2 * fsUPlusApprox2 a r - a) * fsPhiPlusApprox2 a r =
      -(4 * (2 - 6 * a + 2 * a ^ 2) / (1 - a) ^ 4 +
        4 * a * (2 - a) * (2 - 4 * a + a ^ 2) / (1 - a) ^ 6 * r) * r ^ 3 := by
    rw [fsUPlusApprox2_def, fsPhiPlusApprox2_def]
    field_simp [h1a.ne', h2a.ne']
    ring
  have hq_abs : |2 - 4 * a + a ^ 2| ≤ 2 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (a - 1)]
  have hc3_bd : |4 * (2 - 6 * a + 2 * a ^ 2) / (1 - a) ^ 4| ≤ 8 / (1 - a) ^ 6 := by
    have hmid : |2 - 6 * a + 2 * a ^ 2| ≤ 2 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg a]
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos (pow_pos h1a 4)]
    calc 4 * |2 - 6 * a + 2 * a ^ 2| / (1 - a) ^ 4
        ≤ 4 * 2 / (1 - a) ^ 4 := by gcongr
      _ = 8 / (1 - a) ^ 4 := by ring
      _ ≤ 8 / (1 - a) ^ 6 :=
          div_le_div_of_nonneg_left (by positivity) (pow_pos h1a 6) (h1a_pow 4 6 (by norm_num))
  have hc4_bd : |4 * a * (2 - a) * (2 - 4 * a + a ^ 2) / (1 - a) ^ 6 * r| ≤ 1 / (1 - a) ^ 6 := by
    have hnum : |4 * a * (2 - a) * (2 - 4 * a + a ^ 2)| ≤ 16 := by
      calc |4 * a * (2 - a) * (2 - 4 * a + a ^ 2)|
          = 4 * |a| * |2 - a| * |2 - 4 * a + a ^ 2| := by
            simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        _ ≤ 4 * 1 * 2 * 2 := by
            gcongr
            · rw [abs_of_pos ha0]; exact ha1.le
            · rw [abs_of_pos h2a]; linarith
        _ = 16 := by norm_num
    rw [abs_mul, abs_div, abs_of_pos (pow_pos h1a 6), abs_of_nonneg hr0]
    calc |4 * a * (2 - a) * (2 - 4 * a + a ^ 2)| / (1 - a) ^ 6 * r
        ≤ 16 / (1 - a) ^ 6 * ((1 - a) ^ 2 / 16) := by gcongr
      _ = (1 - a) ^ 2 / (1 - a) ^ 6 := by ring
      _ ≤ 1 / (1 - a) ^ 6 :=
          div_le_div_of_nonneg_right (by nlinarith) (pow_pos h1a 6).le
  have hpoly_abs : |1 - (2 * fsUPlusApprox2 a r - a) * fsPhiPlusApprox2 a r| ≤
      9 / (1 - a) ^ 6 * r ^ 3 := by
    rw [hpoly_eq, abs_mul, abs_neg, abs_of_nonneg (pow_nonneg hr0 3)]
    have hsum := (abs_add_le _ _).trans (add_le_add hc3_bd hc4_bd)
    calc |4 * (2 - 6 * a + 2 * a ^ 2) / (1 - a) ^ 4 +
            4 * a * (2 - a) * (2 - 4 * a + a ^ 2) / (1 - a) ^ 6 * r| * r ^ 3
        ≤ (8 / (1 - a) ^ 6 + 1 / (1 - a) ^ 6) * r ^ 3 := by gcongr
      _ = 9 / (1 - a) ^ 6 * r ^ 3 := by ring
  have hPhi2_bd : |fsPhiPlusApprox2 a r| ≤ 3 / (1 - a) := by
    have h0 : 0 ≤ fsPhiPlusApprox2 a r := by
      rw [fsPhiPlusApprox2_def]
      positivity
    rw [abs_of_nonneg h0, fsPhiPlusApprox2_def]
    have ht1 : (2 - a)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have ht2 : 2 / ((1 - a) * (2 - a)) * r ≤ 1 := by
      have hprod : (1 - a) ^ 2 ≤ (1 - a) * (2 - a) := by nlinarith
      calc 2 / ((1 - a) * (2 - a)) * r
          ≤ 2 / (1 - a) ^ 2 * ((1 - a) ^ 2 / 16) := by gcongr
        _ = 1 / 8 := by field_simp [h1a.ne']; norm_num
        _ ≤ 1 := by norm_num
    have ht3 : 2 * a / (1 - a) ^ 3 * r ^ 2 ≤ 1 := by
      have hr2 : r ^ 2 ≤ (1 - a) ^ 4 / 256 := by
        have : r ^ 2 ≤ ((1 - a) ^ 2 / 16) ^ 2 := by gcongr
        linarith
      calc 2 * a / (1 - a) ^ 3 * r ^ 2
          ≤ 2 * 1 / (1 - a) ^ 3 * ((1 - a) ^ 4 / 256) := by gcongr
        _ = (1 - a) / 128 := by field_simp [h1a.ne']; ring
        _ ≤ 1 := by linarith
    calc (2 - a)⁻¹ + 2 / ((1 - a) * (2 - a)) * r + 2 * a / (1 - a) ^ 3 * r ^ 2
        ≤ 1 + 1 + 1 := add_le_add (add_le_add ht1 ht2) ht3
      _ = 3 := by norm_num
      _ ≤ 3 / (1 - a) := le_div_self (by norm_num) h1a h1a_le1
  have hu_bd := fsUPlus_sub_approx2_bound ha0 ha1 hr0 hr
  have hprod_bd : |fsPhiPlus a r - fsPhiPlusApprox2 a r| ≤
      |(2 * fsUPlus a r - a) * (fsPhiPlus a r - fsPhiPlusApprox2 a r)| := by
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 2 * fsUPlus a r - a)]
    exact le_mul_of_one_le_left (abs_nonneg _) h2u_ge1
  refine hprod_bd.trans ?_
  rw [hmul]
  calc |(1 - (2 * fsUPlusApprox2 a r - a) * fsPhiPlusApprox2 a r) -
          2 * (fsUPlus a r - fsUPlusApprox2 a r) * fsPhiPlusApprox2 a r|
      ≤ |1 - (2 * fsUPlusApprox2 a r - a) * fsPhiPlusApprox2 a r| +
          2 * |fsUPlus a r - fsUPlusApprox2 a r| * |fsPhiPlusApprox2 a r| := by
        have h1 := abs_sub (1 - (2 * fsUPlusApprox2 a r - a) * fsPhiPlusApprox2 a r)
          (2 * (fsUPlus a r - fsUPlusApprox2 a r) * fsPhiPlusApprox2 a r)
        simpa only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_assoc] using h1
    _ ≤ 9 / (1 - a) ^ 6 * r ^ 3 + 2 * (21 / (1 - a) ^ 5 * r ^ 3) * (3 / (1 - a)) := by
        gcongr
    _ = 135 / (1 - a) ^ 6 * r ^ 3 := by field_simp [h1a.ne']; ring
    _ ≤ 180 / (1 - a) ^ 6 * r ^ 3 := by gcongr; norm_num

theorem fsUPlus_asymptotic2 {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    (fun r ↦ fsUPlus a r - fsUPlusApprox2 a r) =O[𝓝[>] 0] (fun r ↦ r ^ 3) := by
  refine Asymptotics.isBigO_iff.mpr ⟨21 / (1 - a) ^ 5, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (fsRateBound_pos ha1)] with r hr
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hr.1 3)]
  exact fsUPlus_sub_approx2_bound ha0 ha1 hr.1.le hr.2.le

theorem fsPhiPlus_asymptotic2 {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    (fun r ↦ fsPhiPlus a r - fsPhiPlusApprox2 a r) =O[𝓝[>] 0] (fun r ↦ r ^ 3) := by
  refine Asymptotics.isBigO_iff.mpr ⟨180 / (1 - a) ^ 6, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (fsRateBound_pos ha1)] with r hr
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hr.1 3)]
  exact fsPhiPlus_sub_approx2_bound ha0 ha1 hr.1.le hr.2.le

/-- First-order `r \to 0^+` expansion of the folded saddle coordinate `u^*(a, r)`. -/
theorem fsUPlus_asymptotic {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    (fun r ↦ fsUPlus a r - (1 - (2 - a) / (1 - a) * r)) =O[𝓝[>] 0] (fun r ↦ r ^ 2) := by
  have hO3 := fsUPlus_asymptotic2 ha0 ha1
  have hquad : (fun r : ℝ ↦ (2 - a) * (2 - 4 * a + a ^ 2) / (1 - a) ^ 3 * r ^ 2)
      =O[𝓝[>] 0] (fun r ↦ r ^ 2) := by
    refine Asymptotics.isBigO_iff.mpr
      ⟨|(2 - a) * (2 - 4 * a + a ^ 2) / (1 - a) ^ 3|, Eventually.of_forall fun r ↦ ?_⟩
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg r)]
    exact le_rfl
  have hr3 : (fun r : ℝ ↦ r ^ 3) =O[𝓝[>] 0] (fun r ↦ r ^ 2) := by
    refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
    simp only [Real.norm_eq_abs, one_mul, abs_of_pos (pow_pos hr.1 3),
      abs_of_pos (pow_pos hr.1 2)]
    have hmul : r ^ 3 = r * r ^ 2 := by ring
    nlinarith [sq_nonneg r, hr.2]
  have hsum := (hO3.trans hr3).add hquad
  refine hsum.congr' (Eventually.of_forall fun r ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  dsimp only
  rw [fsUPlusApprox2_def]
  ring

/-- First-order `r \to 0^+` expansion of the folded saddle coordinate `\phi^*(a, r)`. -/
theorem fsPhiPlus_asymptotic {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    (fun r ↦ fsPhiPlus a r - (phiMin a + 2 / ((1 - a) * (2 - a)) * r)) =O[𝓝[>] 0]
      (fun r ↦ r ^ 2) := by
  have hO3 := fsPhiPlus_asymptotic2 ha0 ha1
  have hquad : (fun r : ℝ ↦ 2 * a / (1 - a) ^ 3 * r ^ 2) =O[𝓝[>] 0] (fun r ↦ r ^ 2) := by
    refine Asymptotics.isBigO_iff.mpr ⟨|2 * a / (1 - a) ^ 3|, Eventually.of_forall fun r ↦ ?_⟩
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg r)]
    exact le_rfl
  have hr3 : (fun r : ℝ ↦ r ^ 3) =O[𝓝[>] 0] (fun r ↦ r ^ 2) := by
    refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
    simp only [Real.norm_eq_abs, one_mul, abs_of_pos (pow_pos hr.1 3),
      abs_of_pos (pow_pos hr.1 2)]
    have hmul : r ^ 3 = r * r ^ 2 := by ring
    nlinarith [sq_nonneg r, hr.2]
  have hsum := (hO3.trans hr3).add hquad
  refine hsum.congr' (Eventually.of_forall fun r ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  dsimp only
  rw [fsPhiPlusApprox2_def, phiMin_def]
  ring

/-- First-order expansion of the inadmissible root
`u^*_-(a, r) = a + \frac{a^2}{1 - a} r + O(r^2)`. -/
theorem fsUMinus_asymptotic {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    (fun r ↦ fsUMinus a r - (a + a ^ 2 / (1 - a) * r)) =O[𝓝[>] 0] (fun r ↦ r ^ 2) := by
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  have hC : 0 ≤ (25 / (1 - a) ^ 5 + 4 / (1 - a) ^ 3 + 4 * a ^ 2 / (1 - a)) := by positivity
  refine Asymptotics.isBigO_iff.mpr
    ⟨(25 / (1 - a) ^ 5 + 4 / (1 - a) ^ 3 + 4 * a ^ 2 / (1 - a)) / 2, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (lt_min (fsRateBound_pos ha1) zero_lt_one)] with r hr
  have hr_fs : r ≤ fsRateBound a := hr.2.le.trans (min_le_left _ _)
  have hr_1 : r ≤ 1 := hr.2.le.trans (min_le_right _ _)
  obtain ⟨_, _, hS2⟩ := fsSqrt_sub_approx2_bound ha0 ha1 hr.1.le hr_fs
  have hden : 0 < 2 * (1 + 2 * r) := by linarith [hr.1]
  have hmul : 2 * (1 + 2 * r) * fsUMinus a r = 1 + a * (1 + r) - √(fsDisc a r) := by
    rw [fsUMinus_def]; exact mul_div_cancel₀ _ hden.ne'
  have hid : 2 * (1 + 2 * r) * (a + a ^ 2 / (1 - a) * r) -
      (1 + a * (1 + r) - fsSqrtApprox2 a r) =
      (4 * a ^ 2 / (1 - a) - 2 * a ^ 2 * (2 - a) / (1 - a) ^ 3) * r ^ 2 := by
    rw [fsSqrtApprox2_def]
    field_simp [h1a.ne']
    ring
  have hdiff : 2 * (1 + 2 * r) * (fsUMinus a r - (a + a ^ 2 / (1 - a) * r)) =
      (fsSqrtApprox2 a r - √(fsDisc a r)) -
        (4 * a ^ 2 / (1 - a) - 2 * a ^ 2 * (2 - a) / (1 - a) ^ 3) * r ^ 2 := by
    linarith
  have hr3_le : r ^ 3 ≤ r ^ 2 := by nlinarith [sq_nonneg r, hr.1]
  have hpoly_bd : |4 * a ^ 2 / (1 - a) - 2 * a ^ 2 * (2 - a) / (1 - a) ^ 3| ≤
      4 * a ^ 2 / (1 - a) + 4 / (1 - a) ^ 3 := by
    have h1 : 0 ≤ 4 * a ^ 2 / (1 - a) := by positivity
    have h2 : |2 * a ^ 2 * (2 - a) / (1 - a) ^ 3| ≤ 4 / (1 - a) ^ 3 := by
      rw [abs_of_nonneg (div_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity))]
      gcongr
      nlinarith [sq_nonneg a]
    calc |4 * a ^ 2 / (1 - a) - 2 * a ^ 2 * (2 - a) / (1 - a) ^ 3|
        ≤ |4 * a ^ 2 / (1 - a)| + |2 * a ^ 2 * (2 - a) / (1 - a) ^ 3| := abs_sub _ _
      _ ≤ 4 * a ^ 2 / (1 - a) + 4 / (1 - a) ^ 3 := by
          rw [abs_of_nonneg h1]; gcongr
  have htot : |2 * (1 + 2 * r) * (fsUMinus a r - (a + a ^ 2 / (1 - a) * r))| ≤
      (25 / (1 - a) ^ 5 + 4 / (1 - a) ^ 3 + 4 * a ^ 2 / (1 - a)) * r ^ 2 := by
    rw [hdiff]
    calc |fsSqrtApprox2 a r - √(fsDisc a r) -
            (4 * a ^ 2 / (1 - a) - 2 * a ^ 2 * (2 - a) / (1 - a) ^ 3) * r ^ 2|
        ≤ |fsSqrtApprox2 a r - √(fsDisc a r)| +
            |4 * a ^ 2 / (1 - a) - 2 * a ^ 2 * (2 - a) / (1 - a) ^ 3| * |r ^ 2| :=
          (abs_sub _ _).trans (by rw [abs_mul])
      _ ≤ 25 / (1 - a) ^ 5 * r ^ 3 + (4 * a ^ 2 / (1 - a) + 4 / (1 - a) ^ 3) * r ^ 2 := by
          rw [abs_sub_comm, abs_of_nonneg (sq_nonneg r)]
          exact add_le_add hS2 (mul_le_mul_of_nonneg_right hpoly_bd (sq_nonneg r))
      _ ≤ 25 / (1 - a) ^ 5 * r ^ 2 + (4 * a ^ 2 / (1 - a) + 4 / (1 - a) ^ 3) * r ^ 2 := by
          gcongr
      _ = (25 / (1 - a) ^ 5 + 4 / (1 - a) ^ 3 + 4 * a ^ 2 / (1 - a)) * r ^ 2 := by ring
  rw [abs_mul, abs_of_pos hden] at htot
  simp only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg r)]
  have hge2 : 2 * |fsUMinus a r - (a + a ^ 2 / (1 - a) * r)| ≤
      2 * (1 + 2 * r) * |fsUMinus a r - (a + a ^ 2 / (1 - a) * r)| := by
    gcongr; linarith [hr.1]
  linarith

end CoordinateAsymptotics

/-! ### 2. Continuity and Monotonicity of Folded-Saddle Coordinates in `r` -/

section MonotonicityAndContinuity

private lemma fsQuad_factor {a r u : ℝ} (hr0 : 0 ≤ r) (hdisc : 0 ≤ fsDisc a r) :
    (1 + 2 * r) * u ^ 2 - (1 + a * (1 + r)) * u + a =
      (1 + 2 * r) * (u - fsUMinus a r) * (u - fsUPlus a r) := by
  have hden : 2 * (1 + 2 * r) ≠ 0 := by positivity
  have hsum : fsUMinus a r + fsUPlus a r = (1 + a * (1 + r)) / (1 + 2 * r) := by
    rw [fsUMinus_def, fsUPlus_def]
    field_simp [show (1 + 2 * r) ≠ 0 by positivity]
    ring
  have hprod : fsUMinus a r * fsUPlus a r = a / (1 + 2 * r) := by
    rw [fsUMinus_def, fsUPlus_def]
    have hsq : √(fsDisc a r) ^ 2 = fsDisc a r := Real.sq_sqrt hdisc
    have hexp : ((1 + a * (1 + r) - √(fsDisc a r)) * (1 + a * (1 + r) + √(fsDisc a r))) =
        (1 + a * (1 + r)) ^ 2 - √(fsDisc a r) ^ 2 := by ring
    rw [div_mul_div_comm, hexp, hsq, fsDisc_def]
    field_simp [show (1 + 2 * r) ≠ 0 by positivity]
    ring
  calc (1 + 2 * r) * u ^ 2 - (1 + a * (1 + r)) * u + a
      = (1 + 2 * r) * (u ^ 2 - ((1 + a * (1 + r)) / (1 + 2 * r)) * u + a / (1 + 2 * r)) := by
        field_simp [show (1 + 2 * r) ≠ 0 by positivity]
    _ = (1 + 2 * r) * (u ^ 2 - (fsUMinus a r + fsUPlus a r) * u +
          fsUMinus a r * fsUPlus a r) := by rw [hsum, hprod]
    _ = (1 + 2 * r) * (u - fsUMinus a r) * (u - fsUPlus a r) := by ring

/-- `r \mapsto u^*(a, r)` is strictly decreasing on `[0, r_{\mathrm{FS}}(a)]`. -/
theorem fsUPlus_strictAnti {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    StrictAntiOn (fsUPlus a) (Icc 0 (fsRateBound a)) := by
  intro r₁ hr₁ r₂ hr₂ hr₁₂
  have hr₂_pos : 0 < r₂ := hr₁.1.trans_lt hr₁₂
  have hdisc₁ : 0 ≤ fsDisc a r₁ :=
    (lt_trans (by positivity) (fsDisc_lower_bound ha0 ha1 hr₁.1 hr₁.2)).le
  have hdisc₂ : 0 ≤ fsDisc a r₂ :=
    (lt_trans (by positivity) (fsDisc_lower_bound ha0 ha1 hr₂.1 hr₂.2)).le
  have hu₁_gt_mid : (1 + a) / 2 < fsUPlus a r₁ := by
    rcases eq_or_lt_of_le hr₁.1 with rfl | hr₁_pos
    · rw [fsUPlus_at_zero ha1.le]; linarith
    · exact (fsUPlus_bounds ha0 ha1 hr₁_pos hr₁.2).1
  have hu₁_pos : 0 < fsUPlus a r₁ := by linarith
  have h2u₁_pos : 0 < 2 * fsUPlus a r₁ - a := by linarith
  have hq₁ : (1 + 2 * r₁) * fsUPlus a r₁ ^ 2 - (1 + a * (1 + r₁)) * fsUPlus a r₁ + a = 0 := by
    rw [fsQuad_factor hr₁.1 hdisc₁]; ring
  have hval : (1 + 2 * r₂) * fsUPlus a r₁ ^ 2 - (1 + a * (1 + r₂)) * fsUPlus a r₁ + a =
      (r₂ - r₁) * fsUPlus a r₁ * (2 * fsUPlus a r₁ - a) := by
    linarith
  have hval_pos : 0 < (1 + 2 * r₂) * fsUPlus a r₁ ^ 2 - (1 + a * (1 + r₂)) * fsUPlus a r₁ + a := by
    rw [hval]; exact mul_pos (mul_pos (sub_pos.mpr hr₁₂) hu₁_pos) h2u₁_pos
  rw [fsQuad_factor hr₂.1 hdisc₂] at hval_pos
  have hu₂_minus_lt : fsUMinus a r₂ < fsUPlus a r₁ :=
    (fsUMinus_inadmissible ha0 ha1 hr₂_pos hr₂.2).2.1.trans hu₁_gt_mid
  have hlead_pos : 0 < (1 + 2 * r₂) * (fsUPlus a r₁ - fsUMinus a r₂) :=
    mul_pos (by positivity) (sub_pos.mpr hu₂_minus_lt)
  linarith [pos_of_mul_pos_right hval_pos hlead_pos.le]

/-- Exact difference identity linking `\phi^*(a, r_2) - \phi^*(a, r_1)` to
`u^*(a, r_1) - u^*(a, r_2)`. -/
theorem fsPhiPlus_sub_eq {a r₁ r₂ : ℝ} (h₁ : 2 * fsUPlus a r₁ - a ≠ 0)
    (h₂ : 2 * fsUPlus a r₂ - a ≠ 0) :
    fsPhiPlus a r₂ - fsPhiPlus a r₁ =
      2 * fsPhiPlus a r₁ * fsPhiPlus a r₂ * (fsUPlus a r₁ - fsUPlus a r₂) := by
  rw [fsPhiPlus_def, fsPhiPlus_def]
  field_simp [h₁, h₂]
  ring

/-- `r \mapsto \phi^*(a, r)` is strictly increasing on `[0, r_{\mathrm{FS}}(a)]`. -/
theorem fsPhiPlus_strictMono {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    StrictMonoOn (fsPhiPlus a) (Icc 0 (fsRateBound a)) := by
  intro r₁ hr₁ r₂ hr₂ hr₁₂
  have hanti := fsUPlus_strictAnti ha0 ha1 hr₁ hr₂ hr₁₂
  have hu₁ : (1 + a) / 2 < fsUPlus a r₁ := by
    rcases eq_or_lt_of_le hr₁.1 with rfl | hr₁_pos
    · rw [fsUPlus_at_zero ha1.le]; linarith
    · exact (fsUPlus_bounds ha0 ha1 hr₁_pos hr₁.2).1
  have hu₂ : (1 + a) / 2 < fsUPlus a r₂ :=
    (fsUPlus_bounds ha0 ha1 (hr₁.1.trans_lt hr₁₂) hr₂.2).1
  have h2u₁ : 0 < 2 * fsUPlus a r₁ - a := by linarith
  have h2u₂ : 0 < 2 * fsUPlus a r₂ - a := by linarith
  rw [fsPhiPlus_def, fsPhiPlus_def]
  exact inv_strictAnti₀ h2u₂ (by linarith)

theorem fsUPlus_continuousOn {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    ContinuousOn (fsUPlus a) (Icc 0 (fsRateBound a)) := by
  have hdisc : Continuous fun r ↦ fsDisc a r := by
    simp_rw [fsDisc_def]; fun_prop
  have hnum : Continuous fun r ↦ 1 + a * (1 + r) + √(fsDisc a r) :=
    (continuous_const.add (continuous_const.mul (continuous_const.add continuous_id))).add
      hdisc.sqrt
  have hden : Continuous fun r : ℝ ↦ 2 * (1 + 2 * r) := by fun_prop
  exact hnum.continuousOn.div hden.continuousOn fun r hr ↦ by linarith [hr.1]

theorem fsPhiPlus_continuousOn {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    ContinuousOn (fsPhiPlus a) (Icc 0 (fsRateBound a)) := by
  have hden : ContinuousOn (fun r ↦ 2 * fsUPlus a r - a) (Icc 0 (fsRateBound a)) :=
    (continuousOn_const.mul (fsUPlus_continuousOn ha0 ha1)).sub continuousOn_const
  refine hden.inv₀ fun r hr ↦ ?_
  rcases eq_or_lt_of_le hr.1 with rfl | hrpos
  · rw [fsUPlus_at_zero ha1.le]; linarith
  · linarith [(fsUPlus_bounds ha0 ha1 hrpos hr.2).1]

end MonotonicityAndContinuity

end Papers.arxiv_2610_12319
