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

public import PaperLib.Analysis.SpecialFunctions.MittagLeffler.LargeArg
public import Papers.arxiv_2610_33937.BergmanBalls
public import Papers.arxiv_2610_33937.FockKernel

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Global, Diagonal, and Near-Diagonal Estimates for Generalized Fock Kernels

This module formalizes the first part of Section 3 (lines 377–428) of Alexander Borichev,
Gérard Fantolini, and El-Hassan Youssfi, *Berezin Transform Commutators* (`arXiv:2610.33937`),
establishing rotational invariance and global, diagonal, and near-diagonal asymptotics for the
generalized Fock reproducing kernel `genFockKernel` when `m > 2` and `α > 0`:

1. **Rotational invariance**:
   - `genFockKernel_unit_mul`, `berezinKernel_unit_mul`, and `bergmanDist_unit_mul`: invariance
     under multiplication by `ω : ℂ` with `‖ω‖ = 1`.
2. **Reproducing kernel bounds (`\eqref{k1}`, `\eqref{k2}`, `\eqref{ktt}`, `\eqref{k3}`)**:
   - `norm_genFockKernel_le_global` (`\eqref{k1}`): global upper bound via `E_{2/m, 2/m}`.
   - `exists_norm_genFockKernel_diag_sub_le` and `tendsto_genFockKernel_diag_div` (`\eqref{k2}`):
     diagonal asymptotic expansion with `O(1)` remainder as `‖z‖ → ∞`.
   - `exists_norm_genFockKernel_sub_exp_le_of_near` (`\eqref{ktt}`): near-diagonal exponential
     expansion for `‖z - w‖ ≤ R * ‖z‖ ^ (1 - m / 2)` and `‖z‖ ≥ R₀`.
   - `norm_genFockKernel_le_of_near` and `norm_genFockKernel_asymp_of_near` (`\eqref{k3}`):
     two-sided near-diagonal kernel bounds for `‖z‖ ≥ R₀`.

## Main declarations

- `Papers.«arxiv-2610.33937».genFockKernel_unit_mul`
- `Papers.«arxiv-2610.33937».berezinKernel_unit_mul`
- `Papers.«arxiv-2610.33937».bergmanDist_unit_mul`
- `Papers.«arxiv-2610.33937».norm_genFockKernel_le_global`
- `Papers.«arxiv-2610.33937».exists_norm_genFockKernel_diag_sub_le`
- `Papers.«arxiv-2610.33937».tendsto_genFockKernel_diag_div`
- `Papers.«arxiv-2610.33937».exists_norm_genFockKernel_sub_exp_le_of_near`
- `Papers.«arxiv-2610.33937».norm_genFockKernel_le_of_near`
- `Papers.«arxiv-2610.33937».norm_genFockKernel_asymp_of_near`

## Source correspondence

From `BFY2-l.tex` (`arXiv:2610.33937`):

- Section 3 (lines 398–421): `\label{k1}`, `\label{k2}`, `\label{ktt}`, `\label{k3}`.

## Formalization notes

None.
-/

namespace Papers.arxiv_2610_33937

noncomputable section

open scoped Topology
open Bornology Filter MeasureTheory Set

/-! ### 1. Complex Power, Sectorial Angle, and Growth Helpers -/

private lemma rpow_two_div_mul_half {m : ℝ} (hm : 0 < m) : (2 / m) * (m / 2) = 1 := by
  field_simp [hm.ne']

private lemma rpow_pos_mul_cpow {c : ℝ} (hc : 0 < c) (ζ : ℂ) (p : ℝ) :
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

private lemma cpow_of_polar {r θ : ℝ} (hr : 0 < r) (hθ₁ : -Real.pi < θ) (hθ₂ : θ ≤ Real.pi)
    (p : ℝ) :
    (((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (p : ℂ)) =
      ((r ^ p : ℝ) : ℂ) * Complex.exp (((p * θ : ℝ) : ℂ) * Complex.I) := by
  rw [rpow_pos_mul_cpow hr, Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _)]
  have him₁ : -Real.pi < ((θ : ℂ) * Complex.I).im := by simpa using hθ₁
  have him₂ : ((θ : ℂ) * Complex.I).im ≤ Real.pi := by simpa using hθ₂
  rw [Complex.log_exp him₁ him₂]
  congr 2
  push_cast
  ring

public section

/-- For nonzero `z, w : ℂ` with `|arg z - arg w| < π`, `(z * \bar{w}) ^ (m / 2)` splits as
`z ^ (m / 2) * \bar{w ^ (m / 2)}`. -/
theorem cpow_half_conj_mul_of_abs_arg_sub_lt_pi {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0)
    (harg : |z.arg - w.arg| < Real.pi) (m : ℝ) :
    (z * starRingEnd ℂ w) ^ ((m / 2 : ℝ) : ℂ) =
      z ^ ((m / 2 : ℝ) : ℂ) * starRingEnd ℂ (w ^ ((m / 2 : ℝ) : ℂ)) := by
  have hzr : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hwr : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hpol_z : z = (‖z‖ : ℂ) * Complex.exp ((z.arg : ℂ) * Complex.I) :=
    (Complex.norm_mul_exp_arg_mul_I z).symm
  have hpol_w : w = (‖w‖ : ℂ) * Complex.exp ((w.arg : ℂ) * Complex.I) :=
    (Complex.norm_mul_exp_arg_mul_I w).symm
  have hpol_zw : z * starRingEnd ℂ w =
      ((‖z‖ * ‖w‖ : ℝ) : ℂ) * Complex.exp (((z.arg - w.arg : ℝ) : ℂ) * Complex.I) := by
    conv_lhs => rw [hpol_z, hpol_w]
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
      Complex.conj_I]
    have h1 : ((‖z‖ : ℂ) * Complex.exp ((z.arg : ℂ) * Complex.I)) *
        ((‖w‖ : ℂ) * Complex.exp ((w.arg : ℂ) * -Complex.I)) =
        ((‖z‖ : ℂ) * (‖w‖ : ℂ)) *
          (Complex.exp ((z.arg : ℂ) * Complex.I) * Complex.exp ((w.arg : ℂ) * -Complex.I)) := by
      ring
    rw [h1, ← Complex.exp_add, Complex.ofReal_mul]
    congr 2
    push_cast
    ring
  have habs := abs_lt.mp harg
  rw [hpol_zw, cpow_of_polar (mul_pos hzr hwr) habs.1 habs.2.le (m / 2)]
  conv_rhs => rw [hpol_z, hpol_w]
  rw [cpow_of_polar hzr (Complex.neg_pi_lt_arg z) (Complex.arg_le_pi z) (m / 2),
    cpow_of_polar hwr (Complex.neg_pi_lt_arg w) (Complex.arg_le_pi w) (m / 2),
    map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
    Complex.conj_I, Real.mul_rpow hzr.le hwr.le, Complex.ofReal_mul]
  have h2 : (((‖z‖ ^ (m / 2) : ℝ) : ℂ) * Complex.exp (((m / 2 * z.arg : ℝ) : ℂ) * Complex.I)) *
      (((‖w‖ ^ (m / 2) : ℝ) : ℂ) * Complex.exp (((m / 2 * w.arg : ℝ) : ℂ) * -Complex.I)) =
      (((‖z‖ ^ (m / 2) : ℝ) : ℂ) * ((‖w‖ ^ (m / 2) : ℝ) : ℂ)) *
        (Complex.exp (((m / 2 * z.arg : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((m / 2 * w.arg : ℝ) : ℂ) * -Complex.I)) := by ring
  rw [h2, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- Polarization identity
`2 Re((z * \bar{w}) ^ (m / 2)) - ‖z‖ ^ m - ‖w‖ ^ m = -‖z^(m/2) - w^(m/2)‖^2`
when `|arg z - arg w| < π`. -/
theorem two_re_cpow_half_sub_rpow_eq_neg_norm_sq {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0)
    (harg : |z.arg - w.arg| < Real.pi) (m : ℝ) :
    2 * ((z * starRingEnd ℂ w) ^ ((m / 2 : ℝ) : ℂ)).re - ‖z‖ ^ m - ‖w‖ ^ m =
      -‖z ^ ((m / 2 : ℝ) : ℂ) - w ^ ((m / 2 : ℝ) : ℂ)‖ ^ 2 := by
  set A : ℂ := z ^ ((m / 2 : ℝ) : ℂ)
  set B : ℂ := w ^ ((m / 2 : ℝ) : ℂ)
  have hA : ‖A‖ ^ 2 = ‖z‖ ^ m := by
    dsimp only [A]
    rw [Complex.norm_cpow_real, ← Real.rpow_natCast (‖z‖ ^ (m / 2)) 2,
      ← Real.rpow_mul (norm_nonneg z), Nat.cast_ofNat]
    congr 1; ring
  have hB : ‖B‖ ^ 2 = ‖w‖ ^ m := by
    dsimp only [B]
    rw [Complex.norm_cpow_real, ← Real.rpow_natCast (‖w‖ ^ (m / 2)) 2,
      ← Real.rpow_mul (norm_nonneg w), Nat.cast_ofNat]
    congr 1; ring
  have hprod : ((z * starRingEnd ℂ w) ^ ((m / 2 : ℝ) : ℂ)).re = (A * starRingEnd ℂ B).re := by
    rw [cpow_half_conj_mul_of_abs_arg_sub_lt_pi hz hw harg m]
  have hsq : ‖A - B‖ ^ 2 = ‖A‖ ^ 2 + ‖B‖ ^ 2 - 2 * (A * starRingEnd ℂ B).re := by
    rw [Complex.sq_norm, Complex.normSq_sub]
    simp only [Complex.normSq_eq_norm_sq, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  linarith

/-- Global AM-GM phase bound `2 Re((z * \bar{w}) ^ (m / 2)) ≤ ‖z‖ ^ m + ‖w‖ ^ m` for `0 < m`. -/
theorem two_re_cpow_half_le_sum_rpow {m : ℝ} (hm : 0 < m) (z w : ℂ) :
    2 * ((z * starRingEnd ℂ w) ^ ((m / 2 : ℝ) : ℂ)).re ≤ ‖z‖ ^ m + ‖w‖ ^ m := by
  by_cases hzw : z * starRingEnd ℂ w = 0
  · rw [hzw, Complex.zero_cpow (Complex.ofReal_ne_zero.mpr (by positivity)), Complex.zero_re]
    have h1 : 0 ≤ ‖z‖ ^ m := Real.rpow_nonneg (norm_nonneg z) m
    have h2 : 0 ≤ ‖w‖ ^ m := Real.rpow_nonneg (norm_nonneg w) m
    linarith
  · have hre : ((z * starRingEnd ℂ w) ^ ((m / 2 : ℝ) : ℂ)).re ≤
        ‖(z * starRingEnd ℂ w) ^ ((m / 2 : ℝ) : ℂ)‖ := Complex.re_le_norm _
    have hnorm : ‖(z * starRingEnd ℂ w) ^ ((m / 2 : ℝ) : ℂ)‖ =
        ‖z‖ ^ (m / 2) * ‖w‖ ^ (m / 2) := by
      rw [Complex.norm_cpow_real, norm_mul, Complex.norm_conj,
        Real.mul_rpow (norm_nonneg z) (norm_nonneg w)]
    have hz_sq : (‖z‖ ^ (m / 2)) ^ 2 = ‖z‖ ^ m := by
      rw [← Real.rpow_natCast (‖z‖ ^ (m / 2)) 2, ← Real.rpow_mul (norm_nonneg z), Nat.cast_ofNat]
      ring_nf
    have hw_sq : (‖w‖ ^ (m / 2)) ^ 2 = ‖w‖ ^ m := by
      rw [← Real.rpow_natCast (‖w‖ ^ (m / 2)) 2, ← Real.rpow_mul (norm_nonneg w), Nat.cast_ofNat]
      ring_nf
    nlinarith [sq_nonneg (‖z‖ ^ (m / 2) - ‖w‖ ^ (m / 2))]

/-- Sectorial argument bound: if `‖ζ - x‖ ≤ δ * x` with `x > 0` and `δ ≤ sin r`, then
`|arg ζ| ≤ r`. -/
theorem abs_arg_le_of_norm_sub_ofReal_le {x δ r : ℝ} (hx : 0 < x) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hr0 : 0 < r) (hr : r < Real.pi / 2) (hδr : δ ≤ Real.sin r) {ζ : ℂ}
    (hζ : ‖ζ - (x : ℂ)‖ ≤ δ * x) :
    |ζ.arg| ≤ r := by
  have hsub_sq : (ζ.re - x) ^ 2 + ζ.im ^ 2 ≤ (δ * x) ^ 2 := by
    have h1 : ‖ζ - (x : ℂ)‖ ^ 2 ≤ (δ * x) ^ 2 :=
      sq_le_sq.mpr (by rw [abs_norm, abs_of_nonneg (mul_nonneg hδ0 hx.le)]; exact hζ)
    rw [Complex.sq_norm, Complex.normSq_apply] at h1
    simpa [sq, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im] using h1
  have hre_pos : 0 < ζ.re := by
    have h1 : |ζ.re - x| ≤ δ * x := by
      calc |ζ.re - x| = |((ζ - (x : ℂ)).re)| := by simp
        _ ≤ ‖ζ - (x : ℂ)‖ := Complex.abs_re_le_norm _
        _ ≤ δ * x := hζ
    nlinarith [(abs_le.mp h1).1]
  have hζ0 : ζ ≠ 0 := fun h0 ↦ by simp [h0] at hre_pos
  have hζ_norm : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ0
  have hpoly : ζ.im ^ 2 ≤ (δ * ‖ζ‖) ^ 2 := by
    have hnorm_sq : ‖ζ‖ ^ 2 = ζ.re ^ 2 + ζ.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have h1 : 0 ≤ 1 - δ ^ 2 := by nlinarith
    have h2 : 0 ≤ (ζ.re - (1 - δ ^ 2) * x) ^ 2 := sq_nonneg _
    nlinarith
  have him_le : |ζ.im| ≤ δ * ‖ζ‖ := by
    have h := sq_le_sq.mp hpoly
    rwa [abs_of_nonneg (mul_nonneg hδ0 hζ_norm.le)] at h
  have hsin_abs : Real.sin |ζ.arg| = |Real.sin ζ.arg| := by
    rcases le_or_gt 0 ζ.arg with h | h
    · rw [abs_of_nonneg h,
        abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h (Complex.arg_le_pi ζ))]
    · rw [abs_of_neg h, Real.sin_neg,
        abs_of_neg (Real.sin_neg_of_neg_of_neg_pi_lt h (Complex.neg_pi_lt_arg ζ))]
  have hsin_le : Real.sin |ζ.arg| ≤ Real.sin r := by
    rw [hsin_abs, Complex.sin_arg, abs_div, abs_of_pos hζ_norm, div_le_iff₀ hζ_norm]
    exact him_le.trans (mul_le_mul_of_nonneg_right hδr hζ_norm.le)
  have harg_pi2 : |ζ.arg| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre_pos)
  exact (Real.strictMonoOn_sin.le_iff_le
    ⟨by linarith [abs_nonneg ζ.arg, Real.pi_pos], harg_pi2.le⟩
    ⟨by linarith [Real.pi_pos], hr.le⟩).mp hsin_le

end

private lemma norm_cpow_sub_le_on_re_pos {p M : ℝ} {a b : ℂ}
    (ha : 0 < a.re) (hb : 0 < b.re)
    (hbound : ∀ ξ ∈ segment ℝ a b, |p| * ‖ξ‖ ^ (p - 1) ≤ M) :
    ‖b ^ (p : ℂ) - a ^ (p : ℂ)‖ ≤ M * ‖b - a‖ := by
  let H : Set ℂ := {ξ : ℂ | 0 < ξ.re}
  have hH_conv : Convex ℝ H := by
    intro x hx y hy u v hu hv huv
    change 0 < (u • x + v • y).re
    simp only [Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul]
    rcases eq_or_lt_of_le hu with rfl | hu'
    · simp only [zero_add] at huv; subst huv; simpa [H] using hy
    · nlinarith [show 0 < x.re from hx, show 0 < y.re from hy]
  have hseg : segment ℝ a b ⊆ H := hH_conv.segment_subset ha hb
  have hderiv : ∀ ξ ∈ segment ℝ a b,
      HasDerivWithinAt (fun z : ℂ ↦ z ^ (p : ℂ)) ((p : ℂ) * ξ ^ ((p : ℂ) - 1))
        (segment ℝ a b) ξ := by
    intro ξ hξ
    have hξ_re : 0 < ξ.re := hseg hξ
    simpa using ((hasDerivAt_id ξ).cpow_const
      (Complex.mem_slitPlane_iff.mpr (Or.inl hξ_re))).hasDerivWithinAt
  have hnorm_d : ∀ ξ ∈ segment ℝ a b, ‖(p : ℂ) * ξ ^ ((p : ℂ) - 1)‖ ≤ M := by
    intro ξ hξ
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_one,
      ← Complex.ofReal_sub, Complex.norm_cpow_real]
    exact hbound ξ hξ
  exact (convex_segment a b).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hnorm_d
    (left_mem_segment ℝ a b) (right_mem_segment ℝ a b)

public section

/-- Near-diagonal quadratic upper bound on `‖z‖^m + ‖w‖^m - 2 Re((z * \bar{w})^(m/2))`. -/
theorem two_re_cpow_half_sub_rpow_le_of_norm_sub_le {m : ℝ} (hm : 2 < m) {z w : ℂ}
    (hz : 0 < ‖z‖) (hzw : ‖z - w‖ ≤ ‖z‖ / 2) :
    ‖z‖ ^ m + ‖w‖ ^ m - 2 * ((z * starRingEnd ℂ w) ^ ((m / 2 : ℝ) : ℂ)).re ≤
      ((m / 2) * (3 / 2 : ℝ) ^ (m / 2 - 1) * ‖z‖ ^ (m / 2 - 1) * ‖z - w‖) ^ 2 := by
  have hzne : z ≠ 0 := norm_pos_iff.mp hz
  let ω : ℂ := (‖z‖ : ℂ) / z
  have hω : ‖ω‖ = 1 := by simp [ω, hz.ne']
  let z' : ℂ := ω * z
  let w' : ℂ := ω * w
  have hz' : z' = (‖z‖ : ℂ) := by dsimp [z', ω]; exact div_mul_cancel₀ _ hzne
  have hz'_re : 0 < z'.re := by rw [hz']; simpa using hz
  have hdiff' : ‖w' - z'‖ = ‖z - w‖ := by
    have : w' - z' = ω * (w - z) := by dsimp [w', z']; ring
    rw [this, norm_mul, hω, one_mul, norm_sub_rev]
  have hw'_re : (1 / 2 : ℝ) * ‖z‖ ≤ w'.re := by
    have h1 : |w'.re - z'.re| ≤ ‖w' - z'‖ := by
      calc |w'.re - z'.re| = |((w' - z').re)| := by simp
        _ ≤ ‖w' - z'‖ := Complex.abs_re_le_norm _
    rw [hdiff', hz'] at h1
    simp only [Complex.ofReal_re] at h1
    linarith [(abs_le.mp h1).1]
  have hw'_pos : 0 < w'.re := by linarith
  have hw'ne : w' ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hw'_pos (Complex.re_le_norm w'))
  have hz'ne : z' ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hz'_re (Complex.re_le_norm z'))
  have harg_w' : |w'.arg| ≤ Real.pi / 3 := by
    refine abs_arg_le_of_norm_sub_ofReal_le (δ := 1 / 2) hz (by norm_num) (by norm_num)
      (by positivity) (by linarith [Real.pi_pos]) ?_
      (by rw [← hz', hdiff']; linarith)
    rw [Real.sin_pi_div_three]
    have hsq3 : (1 : ℝ) ≤ Real.sqrt 3 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  have harg' : |z'.arg - w'.arg| < Real.pi := by
    rw [hz', Complex.arg_ofReal_of_nonneg hz.le, zero_sub, abs_neg]
    linarith [Real.pi_pos]
  have harg_eq : z' * starRingEnd ℂ w' = z * starRingEnd ℂ w := by
    dsimp [z', w']
    have hmul : ω * starRingEnd ℂ ω = 1 := by rw [Complex.mul_conj', hω]; norm_num
    calc ω * z * starRingEnd ℂ (ω * w) = (ω * starRingEnd ℂ ω) * (z * starRingEnd ℂ w) := by
          rw [map_mul]; ring
      _ = z * starRingEnd ℂ w := by rw [hmul, one_mul]
  have hzn' : ‖z'‖ = ‖z‖ := by simp [z', hω]
  have hwn' : ‖w'‖ = ‖w‖ := by simp [w', hω]
  have hsq_id : ‖z‖ ^ m + ‖w‖ ^ m - 2 * ((z * starRingEnd ℂ w) ^ ((m / 2 : ℝ) : ℂ)).re =
      ‖w' ^ ((m / 2 : ℝ) : ℂ) - z' ^ ((m / 2 : ℝ) : ℂ)‖ ^ 2 := by
    have h1 := two_re_cpow_half_sub_rpow_eq_neg_norm_sq hz'ne hw'ne harg' m
    rw [harg_eq, hzn', hwn'] at h1
    change ‖z‖ ^ m + ‖w‖ ^ m - 2 * ((z * starRingEnd ℂ w) ^ ((m / 2 : ℝ) : ℂ)).re =
      ‖w' ^ ((m / 2 : ℝ) : ℂ) - z' ^ ((m / 2 : ℝ) : ℂ)‖ ^ 2
    rw [norm_sub_rev]
    linarith
  have hbd := norm_cpow_sub_le_on_re_pos (p := m / 2)
    (M := (m / 2) * (3 / 2 : ℝ) ^ (m / 2 - 1) * ‖z‖ ^ (m / 2 - 1))
    hz'_re hw'_pos fun ξ hξ ↦ by
      rcases hξ with ⟨s, t, hs, ht, hst, rfl⟩
      rw [abs_of_pos (by positivity : 0 < m / 2)]
      have hw'_le : ‖w'‖ ≤ (3 / 2 : ℝ) * ‖z‖ := by
        have htri : ‖w'‖ ≤ ‖z'‖ + ‖w' - z'‖ := norm_le_insert' w' z'
        rw [hzn', hdiff'] at htri
        linarith
      have hξ_norm : ‖s • z' + t • w'‖ ≤ (3 / 2 : ℝ) * ‖z‖ := by
        calc ‖s • z' + t • w'‖ ≤ s * ‖z'‖ + t * ‖w'‖ := by
              simpa [norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht] using
                norm_add_le (s • z') (t • w')
          _ ≤ s * ((3 / 2 : ℝ) * ‖z‖) + t * ((3 / 2 : ℝ) * ‖z‖) := by
              rw [hzn']
              have hs1 : s * ‖z‖ ≤ s * ((3 / 2 : ℝ) * ‖z‖) :=
                mul_le_mul_of_nonneg_left (by linarith) hs
              have ht1 : t * ‖w'‖ ≤ t * ((3 / 2 : ℝ) * ‖z‖) :=
                mul_le_mul_of_nonneg_left hw'_le ht
              linarith
          _ = (3 / 2 : ℝ) * ‖z‖ := by
              calc s * ((3 / 2 : ℝ) * ‖z‖) + t * ((3 / 2 : ℝ) * ‖z‖)
                  = (s + t) * ((3 / 2 : ℝ) * ‖z‖) := by ring
                _ = (3 / 2 : ℝ) * ‖z‖ := by rw [hst, one_mul]
      have hrp := Real.rpow_le_rpow (norm_nonneg _) hξ_norm (by linarith : 0 ≤ m / 2 - 1)
      rw [Real.mul_rpow (by norm_num) hz.le] at hrp
      nlinarith
  rw [hdiff'] at hbd
  rw [hsq_id]
  exact sq_le_sq.mpr (by
    rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)]
    exact hbd)

/-- Near-diagonal quadratic lower bound on `‖z‖^m + ‖w‖^m - 2 Re((z * \bar{w})^(m/2))`. -/
theorem le_two_re_cpow_half_sub_rpow_of_near {m : ℝ} (hm : 2 < m) {z w : ℂ}
    (hz : 0 < ‖z‖) (hzw : ‖z - w‖ ≤ ‖z‖ / 2)
    (harg : |(z * starRingEnd ℂ w).arg| ≤ Real.pi / (2 * m)) :
    ((2 / m) * (1 / 2 : ℝ) ^ (1 - m / 2) * (Real.cos (Real.pi / 4)) ^ (2 / m - 1))⁻¹ ^ 2 *
      (‖z‖ ^ (m - 2) * ‖z - w‖ ^ 2) ≤
      ‖z‖ ^ m + ‖w‖ ^ m - 2 * ((z * starRingEnd ℂ w) ^ ((m / 2 : ℝ) : ℂ)).re := by
  have hzne : z ≠ 0 := norm_pos_iff.mp hz
  let ω : ℂ := (‖z‖ : ℂ) / z
  have hω : ‖ω‖ = 1 := by simp [ω, hz.ne']
  let z' : ℂ := ω * z
  let w' : ℂ := ω * w
  have hz' : z' = (‖z‖ : ℂ) := by dsimp [z', ω]; exact div_mul_cancel₀ _ hzne
  have hdiff' : ‖w' - z'‖ = ‖z - w‖ := by
    have : w' - z' = ω * (w - z) := by dsimp [w', z']; ring
    rw [this, norm_mul, hω, one_mul, norm_sub_rev]
  have hw'_ge : (1 / 2 : ℝ) * ‖z‖ ≤ ‖w'‖ := by
    have := norm_sub_norm_le z' w'
    rw [norm_sub_rev, hdiff', hz', Complex.norm_real, Real.norm_of_nonneg hz.le] at this
    linarith
  have hw'_pos : 0 < ‖w'‖ := by linarith
  have hw'ne : w' ≠ 0 := norm_pos_iff.mp hw'_pos
  have hz'ne : z' ≠ 0 := norm_pos_iff.mp (by rw [hz']; simpa using hz)
  have harg_eq : z' * starRingEnd ℂ w' = z * starRingEnd ℂ w := by
    dsimp [z', w']
    have hmul : ω * starRingEnd ℂ ω = 1 := by rw [Complex.mul_conj', hω]; norm_num
    calc ω * z * starRingEnd ℂ (ω * w) = (ω * starRingEnd ℂ ω) * (z * starRingEnd ℂ w) := by
          rw [map_mul]; ring
      _ = z * starRingEnd ℂ w := by rw [hmul, one_mul]
  have harg_w' : |w'.arg| ≤ Real.pi / (2 * m) := by
    have h1 : (z' * starRingEnd ℂ w').arg = -w'.arg := by
      rw [hz', Complex.arg_real_mul _ hz, Complex.arg_conj]
      split_ifs with hpi
      · exfalso
        have hre_pos : 0 < w'.re := by
          have hsub : |w'.re - ‖z‖| ≤ ‖w' - z'‖ := by
            calc |w'.re - ‖z‖| = |((w' - z').re)| := by simp [hz']
              _ ≤ ‖w' - z'‖ := Complex.abs_re_le_norm _
          rw [hdiff'] at hsub
          linarith [(abs_le.mp hsub).1]
        have := Complex.arg_eq_pi_iff.mp hpi
        linarith
      · rfl
    rw [← harg_eq, h1, abs_neg] at harg
    exact harg
  let η₁ : ℂ := z' ^ ((m / 2 : ℝ) : ℂ)
  let η₂ : ℂ := w' ^ ((m / 2 : ℝ) : ℂ)
  have hη₁ : η₁ = ((‖z‖ ^ (m / 2) : ℝ) : ℂ) := by
    dsimp only [η₁]; rw [hz', Complex.ofReal_cpow hz.le _]
  have hη₂ : η₂ = ((‖w'‖ ^ (m / 2) : ℝ) : ℂ) *
      Complex.exp (((m / 2 * w'.arg : ℝ) : ℂ) * Complex.I) := by
    dsimp only [η₂]
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I w']
    exact cpow_of_polar hw'_pos (Complex.neg_pi_lt_arg w') (Complex.arg_le_pi w') (m / 2)
  have hθ_bd : |m / 2 * w'.arg| ≤ Real.pi / 4 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < m / 2)]
    calc (m / 2) * |w'.arg| ≤ (m / 2) * (Real.pi / (2 * m)) :=
          mul_le_mul_of_nonneg_left harg_w' (by positivity)
      _ = Real.pi / 4 := by field_simp [show m ≠ 0 by linarith]; ring
  have hcos_pos : 0 < Real.cos (Real.pi / 4) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hη₁_re : 0 < η₁.re := by rw [hη₁]; simpa using Real.rpow_pos_of_pos hz (m / 2)
  have hη₂_re : ((1 / 2 : ℝ) * ‖z‖) ^ (m / 2) * Real.cos (Real.pi / 4) ≤ η₂.re := by
    rw [hη₂, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    have hcos_ge : Real.cos (Real.pi / 4) ≤ Real.cos (m / 2 * w'.arg) := by
      rw [← Real.cos_abs (m / 2 * w'.arg)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hθ_bd
    have hrp_ge : ((1 / 2 : ℝ) * ‖z‖) ^ (m / 2) ≤ ‖w'‖ ^ (m / 2) :=
      Real.rpow_le_rpow (by positivity) hw'_ge (by positivity)
    exact mul_le_mul hrp_ge hcos_ge hcos_pos.le (Real.rpow_nonneg hw'_pos.le _)
  have hη₂_re_pos : 0 < η₂.re :=
    lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos (by positivity) _) hcos_pos) hη₂_re
  have hη₁_inv : η₁ ^ ((2 / m : ℝ) : ℂ) = z' := by
    rw [hη₁, hz', ← Complex.ofReal_cpow (Real.rpow_nonneg hz.le _) _]
    congr 1
    rw [← Real.rpow_mul hz.le,
      show m / 2 * (2 / m) = 1 by field_simp [show m ≠ 0 by linarith], Real.rpow_one]
  have hη₂_inv : η₂ ^ ((2 / m : ℝ) : ℂ) = w' := by
    rw [hη₂, cpow_of_polar (Real.rpow_pos_of_pos hw'_pos _)
      (by linarith [(abs_le.mp hθ_bd).1, Real.pi_pos])
      (by linarith [(abs_le.mp hθ_bd).2, Real.pi_pos]) (2 / m),
      ← Real.rpow_mul hw'_pos.le,
      show m / 2 * (2 / m) = 1 by field_simp [show m ≠ 0 by linarith], Real.rpow_one,
      show (2 / m) * (m / 2 * w'.arg) = w'.arg by field_simp [show m ≠ 0 by linarith]]
    exact Complex.norm_mul_exp_arg_mul_I w'
  let M : ℝ := (2 / m) * (((1 / 2 : ℝ) * ‖z‖) ^ (m / 2) * Real.cos (Real.pi / 4)) ^ (2 / m - 1)
  have hinv_bd : ‖w' - z'‖ ≤ M * ‖η₂ - η₁‖ := by
    rw [← hη₁_inv, ← hη₂_inv]
    refine norm_cpow_sub_le_on_re_pos hη₁_re hη₂_re_pos fun ξ hξ ↦ ?_
    rcases hξ with ⟨s, t, hs, ht, hst, rfl⟩
    rw [abs_of_pos (by positivity : 0 < 2 / m)]
    have hlb_pos : 0 < ((1 / 2 : ℝ) * ‖z‖) ^ (m / 2) * Real.cos (Real.pi / 4) := by positivity
    have hre_ge :
        ((1 / 2 : ℝ) * ‖z‖) ^ (m / 2) * Real.cos (Real.pi / 4) ≤ (s • η₁ + t • η₂).re := by
      have h1 : ((1 / 2 : ℝ) * ‖z‖) ^ (m / 2) * Real.cos (Real.pi / 4) ≤ η₁.re := by
        rw [hη₁, Complex.ofReal_re]
        have hcos1 : Real.cos (Real.pi / 4) ≤ 1 := Real.cos_le_one _
        calc ((1 / 2 : ℝ) * ‖z‖) ^ (m / 2) * Real.cos (Real.pi / 4)
            ≤ ‖z‖ ^ (m / 2) * 1 := mul_le_mul
              (Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)) hcos1
              hcos_pos.le (Real.rpow_nonneg hz.le _)
          _ = ‖z‖ ^ (m / 2) := mul_one _
      simp only [Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul]
      rcases eq_or_lt_of_le hs with rfl | hs'
      · simp only [zero_add] at hst; subst hst; simpa using hη₂_re
      · nlinarith
    have hnorm_ge : ((1 / 2 : ℝ) * ‖z‖) ^ (m / 2) * Real.cos (Real.pi / 4) ≤ ‖s • η₁ + t • η₂‖ :=
      hre_ge.trans (Complex.re_le_norm _)
    have hexp_le : 2 / m - 1 ≤ 0 := by
      have : 2 / m < 1 := (div_lt_one (by linarith)).mpr hm
      linarith
    have hrp := Real.rpow_le_rpow_of_nonpos hlb_pos hnorm_ge hexp_le
    exact mul_le_mul_of_nonneg_left hrp (by positivity)
  have hM_rew : M = ((2 / m) * (1 / 2 : ℝ) ^ (1 - m / 2) *
      (Real.cos (Real.pi / 4)) ^ (2 / m - 1)) * ‖z‖ ^ (1 - m / 2) := by
    have hm0 : m ≠ 0 := by linarith
    have he1 : (m / 2) * (2 / m - 1) = 1 - m / 2 := by field_simp [hm0]
    dsimp only [M]
    rw [Real.mul_rpow (by positivity) hcos_pos.le,
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) hz.le,
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hz.le _),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ← Real.rpow_mul hz.le, he1]
    ring
  let K : ℝ := (2 / m) * (1 / 2 : ℝ) ^ (1 - m / 2) * (Real.cos (Real.pi / 4)) ^ (2 / m - 1)
  have hK_pos : 0 < K := by dsimp only [K]; positivity
  have hη_ge : K⁻¹ * (‖z‖ ^ (m / 2 - 1) * ‖z - w‖) ≤ ‖η₂ - η₁‖ := by
    rw [hdiff', hM_rew] at hinv_bd
    have hz_inv : ‖z‖ ^ (m / 2 - 1) * ‖z‖ ^ (1 - m / 2) = 1 := by
      rw [← Real.rpow_add hz]; ring_nf; exact Real.rpow_zero _
    have h1 : K⁻¹ * (‖z‖ ^ (m / 2 - 1) * ‖z - w‖) ≤
        K⁻¹ * (‖z‖ ^ (m / 2 - 1) * (K * ‖z‖ ^ (1 - m / 2) * ‖η₂ - η₁‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv_bd (by positivity)) (by positivity)
    have h2 : K⁻¹ * (‖z‖ ^ (m / 2 - 1) * (K * ‖z‖ ^ (1 - m / 2) * ‖η₂ - η₁‖)) =
        (K⁻¹ * K) * (‖z‖ ^ (m / 2 - 1) * ‖z‖ ^ (1 - m / 2)) * ‖η₂ - η₁‖ := by ring
    rw [h2, inv_mul_cancel₀ hK_pos.ne', hz_inv, one_mul, one_mul] at h1
    exact h1
  have harg' : |z'.arg - w'.arg| < Real.pi := by
    rw [hz', Complex.arg_ofReal_of_nonneg hz.le, zero_sub, abs_neg]
    calc |w'.arg| ≤ Real.pi / (2 * m) := harg_w'
      _ < Real.pi := by rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
  have hsq_id : ‖z‖ ^ m + ‖w‖ ^ m - 2 * ((z * starRingEnd ℂ w) ^ ((m / 2 : ℝ) : ℂ)).re =
      ‖η₂ - η₁‖ ^ 2 := by
    have h1 := two_re_cpow_half_sub_rpow_eq_neg_norm_sq hz'ne hw'ne harg' m
    have hzn' : ‖z'‖ = ‖z‖ := by simp [z', hω]
    have hwn' : ‖w'‖ = ‖w‖ := by simp [w', hω]
    rw [harg_eq, hzn', hwn'] at h1
    change ‖z‖ ^ m + ‖w‖ ^ m - 2 * ((z * starRingEnd ℂ w) ^ ((m / 2 : ℝ) : ℂ)).re =
      ‖η₂ - η₁‖ ^ 2
    rw [norm_sub_rev]
    linarith
  have hsq_le : (K⁻¹ * (‖z‖ ^ (m / 2 - 1) * ‖z - w‖)) ^ 2 ≤ ‖η₂ - η₁‖ ^ 2 :=
    sq_le_sq.mpr (by
      rw [abs_of_nonneg (by positivity), abs_of_nonneg (norm_nonneg _)]
      exact hη_ge)
  have hz_pow : (‖z‖ ^ (m / 2 - 1)) ^ 2 = ‖z‖ ^ (m - 2) := by
    rw [← Real.rpow_natCast (‖z‖ ^ (m / 2 - 1)) 2, ← Real.rpow_mul hz.le, Nat.cast_ofNat]
    ring_nf
  rw [hsq_id]
  calc K⁻¹ ^ 2 * (‖z‖ ^ (m - 2) * ‖z - w‖ ^ 2)
      = (K⁻¹ * (‖z‖ ^ (m / 2 - 1) * ‖z - w‖)) ^ 2 := by rw [mul_pow, mul_pow, hz_pow]
    _ ≤ ‖η₂ - η₁‖ ^ 2 := hsq_le

end

/-! ### 2. Rotational Invariance of Kernels and Bergman Distance -/

public section

/-- Rotational invariance of `genFockKernel m α` under unit complex scalars `‖ω‖ = 1`. -/
theorem genFockKernel_unit_mul (m α : ℝ) {ω : ℂ} (hω : ‖ω‖ = 1) (z w : ℂ) :
    genFockKernel m α (ω * z) (ω * w) = genFockKernel m α z w := by
  rw [genFockKernel_def, genFockKernel_def]
  congr 2
  have hmul : ω * starRingEnd ℂ ω = 1 := by
    rw [Complex.mul_conj', hω]; norm_num
  calc ((α ^ (2 / m) : ℝ) : ℂ) * (ω * z * starRingEnd ℂ (ω * w))
      = ((α ^ (2 / m) : ℝ) : ℂ) * ((ω * starRingEnd ℂ ω) * (z * starRingEnd ℂ w)) := by
          rw [map_mul]; ring
    _ = ((α ^ (2 / m) : ℝ) : ℂ) * (z * starRingEnd ℂ w) := by rw [hmul, one_mul]

/-- Rotational invariance of `berezinKernel m α` under unit complex scalars `‖ω‖ = 1`. -/
theorem berezinKernel_unit_mul (m α : ℝ) {ω : ℂ} (hω : ‖ω‖ = 1) (z w : ℂ) :
    berezinKernel m α (ω * z) (ω * w) = berezinKernel m α z w := by
  rw [berezinKernel_def, berezinKernel_def, genFockKernel_unit_mul m α hω z w,
    genFockKernel_unit_mul m α hω z z, norm_mul, hω, one_mul]

/-- Rotational invariance of `bergmanDist m α` under unit complex scalars `‖ω‖ = 1`. -/
theorem bergmanDist_unit_mul {m α : ℝ} (hm : 0 < m) (hα : 0 < α) {ω : ℂ} (hω : ‖ω‖ = 1)
    (z w : ℂ) :
    bergmanDist m α (ω * z) (ω * w) = bergmanDist m α z w := by
  have hω0 : ω ≠ 0 := norm_pos_iff.mp (by linarith)
  have hstep : ∀ (η u v : ℂ), ‖η‖ = 1 →
      bergmanDist m α (η * u) (η * v) ≤ bergmanDist m α u v := by
    intro η u v hη
    refine le_csInf ⟨_, fun t : ℝ ↦ (1 - t) • u + t • v,
      isPiecewiseC1Curve_line u v,
      by simp only [sub_zero, one_smul, zero_smul, add_zero],
      by simp only [sub_self, zero_smul, one_smul, zero_add], rfl⟩ ?_
    rintro L ⟨γ, hγ, hγ0, hγ1, rfl⟩
    let γ' : ℝ → ℂ := fun t ↦ η * γ t
    have hγ' : IsPiecewiseC1Curve γ' := by
      rcases hγ with ⟨hcont, n, t, hmono, ht0, ht1, hpieces⟩
      refine ⟨continuousOn_const.mul hcont, n, t, hmono, ht0, ht1, fun i ↦ ?_⟩
      exact contDiffOn_const.mul (hpieces i)
    have hlen : bergmanCurveLength m α γ' = bergmanCurveLength m α γ := by
      rw [bergmanCurveLength_def, bergmanCurveLength_def]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      have hd : deriv γ' t = η * deriv γ t := by
        change deriv (fun s : ℝ ↦ η * γ s) t = η * deriv γ t
        rw [deriv_const_mul_field]
      have hsc : intrinsicScale m α (γ' t) = intrinsicScale m α (γ t) := by
        simp [intrinsicScale_def, γ', hη]
      rw [hd, hsc, norm_mul, hη, one_mul]
    calc bergmanDist m α (η * u) (η * v)
        ≤ bergmanCurveLength m α γ' := by
            rw [show η * u = γ' 0 by simp [γ', hγ0], show η * v = γ' 1 by simp [γ', hγ1]]
            exact bergmanDist_le_curveLength hm hα hγ'
      _ = bergmanCurveLength m α γ := hlen
  refine le_antisymm (hstep ω z w hω) ?_
  have hinv : ‖ω⁻¹‖ = 1 := by simp [hω]
  simpa [inv_mul_cancel_left₀ hω0] using hstep ω⁻¹ (ω * z) (ω * w) hinv

end

/-! ### 3. Reproducing Kernel Asymptotics (`\eqref{k1}`, `\eqref{k2}`, `\eqref{ktt}`) -/

private lemma alpha_rpow_mul_cpow_half {m α : ℝ} (hm : 0 < m) (hα : 0 < α) (ζ : ℂ) :
    (((α ^ (2 / m) : ℝ) : ℂ) * ζ) ^ ((m / 2 : ℝ) : ℂ) =
      (α : ℂ) * ζ ^ ((m / 2 : ℝ) : ℂ) := by
  rw [rpow_pos_mul_cpow (Real.rpow_pos_of_pos hα _) ζ (m / 2), ← Real.rpow_mul hα.le,
    rpow_two_div_mul_half hm, Real.rpow_one]

private lemma genFockKernel_mainTerm_eq {m α : ℝ} (hm : 0 < m) (hα : 0 < α) (z w : ℂ) :
    let u : ℂ := ((α ^ (2 / m) : ℝ) : ℂ) * (z * starRingEnd ℂ w)
    (Real.Gamma (2 / m) : ℂ) *
        (((2 / m : ℝ) : ℂ)⁻¹ * u ^ (((1 - 2 / m) / (2 / m) : ℝ) : ℂ) *
          Complex.exp (u ^ (((2 / m)⁻¹ : ℝ) : ℂ))) =
      ((m / 2) * Real.Gamma (2 / m) * α ^ (1 - 2 / m) : ℝ) *
        (z * starRingEnd ℂ w) ^ ((m / 2 - 1 : ℝ) : ℂ) *
        Complex.exp ((α : ℂ) * (z * starRingEnd ℂ w) ^ ((m / 2 : ℝ) : ℂ)) := by
  intro u
  have hm0 : m ≠ 0 := hm.ne'
  have he1 : (1 - 2 / m) / (2 / m) = m / 2 - 1 := by field_simp [hm0]
  have he2 : (2 / m)⁻¹ = m / 2 := by field_simp [hm0]
  have he3 : (2 / m) * (m / 2 - 1) = 1 - 2 / m := by field_simp [hm0]
  dsimp only [u]
  rw [he1, he2, rpow_pos_mul_cpow (Real.rpow_pos_of_pos hα _), ← Real.rpow_mul hα.le, he3,
    alpha_rpow_mul_cpow_half hm hα]
  push_cast
  field_simp [hm0]

public section

/-- **Global reproducing kernel bound (`\eqref{k1}`)**: for `2 < m` and `0 < α`, there exists
`C > 0` such that for all `z, w : ℂ`,
`‖K_α(z, w)‖ ≤`
`C * (‖z * w‖ ^ (m / 2 - 1) * exp(α * Re((z * \bar{w}) ^ (m / 2))) + (1 + ‖z * w‖ ^ 2)⁻¹)`. -/
theorem norm_genFockKernel_le_global {m α : ℝ} (hm : 2 < m) (hα : 0 < α) :
    ∃ C > 0, ∀ z w : ℂ,
      ‖genFockKernel m α z w‖ ≤
        C * (‖z * w‖ ^ (m / 2 - 1) *
          Real.exp (α * ((z * starRingEnd ℂ w) ^ ((m / 2 : ℝ) : ℂ)).re) +
          (1 + ‖z * w‖ ^ 2)⁻¹) := by
  have hm0 : 0 < m := by linarith
  have ha0 : 0 < 2 / m := div_pos two_pos hm0
  have ha1 : 2 / m < 1 := (div_lt_one hm0).mpr hm
  obtain ⟨C₀, hC₀, hml⟩ := Complex.exists_norm_mittagLeffler_self_le ha0 ha1
  have hG : 0 < Real.Gamma (2 / m) := Real.Gamma_pos_of_pos ha0
  let cα : ℝ := α ^ (2 / m)
  have hcα : 0 < cα := Real.rpow_pos_of_pos hα _
  let k₁ : ℝ := α ^ (1 - 2 / m)
  let k₂ : ℝ := (min 1 (cα ^ 2))⁻¹
  let C : ℝ := Real.Gamma (2 / m) * C₀ * max k₁ k₂
  have hk₁ : 0 < k₁ := Real.rpow_pos_of_pos hα _
  have hk₂ : 0 < k₂ := inv_pos.mpr (lt_min zero_lt_one (sq_pos_of_pos hcα))
  refine ⟨C, by positivity, fun z w ↦ ?_⟩
  let u : ℂ := (cα : ℂ) * (z * starRingEnd ℂ w)
  have hu_norm : ‖u‖ = cα * ‖z * w‖ := by
    dsimp only [u]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hcα.le, norm_mul, norm_mul,
      Complex.norm_conj]
  have he1 : (1 - 2 / m) / (2 / m) = m / 2 - 1 := by field_simp [hm0.ne']
  have he2 : (2 / m)⁻¹ = m / 2 := by field_simp [hm0.ne']
  have he3 : (2 / m) * (m / 2 - 1) = 1 - 2 / m := by field_simp [hm0.ne']
  have hterm1 : ‖u‖ ^ ((1 - 2 / m) / (2 / m)) = k₁ * ‖z * w‖ ^ (m / 2 - 1) := by
    rw [he1, hu_norm, Real.mul_rpow hcα.le (norm_nonneg _), ← Real.rpow_mul hα.le, he3]
  have hterm2 : (u ^ (((2 / m)⁻¹ : ℝ) : ℂ)).re =
      α * ((z * starRingEnd ℂ w) ^ ((m / 2 : ℝ) : ℂ)).re := by
    dsimp only [u, cα]
    rw [he2, alpha_rpow_mul_cpow_half hm0 hα, Complex.re_ofReal_mul]
  have hterm3 : (1 + ‖u‖ ^ 2)⁻¹ ≤ k₂ * (1 + ‖z * w‖ ^ 2)⁻¹ := by
    rw [hu_norm, mul_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    have hmin_pos : 0 < min 1 (cα ^ 2) := lt_min zero_lt_one (sq_pos_of_pos hcα)
    calc (1 + cα ^ 2 * ‖z * w‖ ^ 2)⁻¹ * (1 + ‖z * w‖ ^ 2)
        = (1 + ‖z * w‖ ^ 2) / (1 + cα ^ 2 * ‖z * w‖ ^ 2) := by
            rw [inv_mul_eq_div]
      _ ≤ (1 + ‖z * w‖ ^ 2) / (min 1 (cα ^ 2) * (1 + ‖z * w‖ ^ 2)) := by
            refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
            have h1 : min 1 (cα ^ 2) * 1 ≤ 1 := by simp
            have h2 : min 1 (cα ^ 2) * ‖z * w‖ ^ 2 ≤ cα ^ 2 * ‖z * w‖ ^ 2 :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
            linarith
      _ = k₂ := by
            rw [mul_comm (min 1 (cα ^ 2)), div_mul_cancel_left₀ (by positivity)]
  have h1 := mul_le_mul_of_nonneg_left (hml u) hG.le
  rw [hterm1, hterm2] at h1
  have hmain_nn : 0 ≤ ‖z * w‖ ^ (m / 2 - 1) *
      Real.exp (α * ((z * starRingEnd ℂ w) ^ ((m / 2 : ℝ) : ℂ)).re) :=
    mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.exp_pos _).le
  have hrem_nn : 0 ≤ (1 + ‖z * w‖ ^ 2)⁻¹ := by positivity
  rw [genFockKernel_def, norm_mul, Complex.norm_real, Real.norm_of_nonneg hG.le]
  calc Real.Gamma (2 / m) *
        ‖Complex.mittagLeffler ((2 / m : ℝ) : ℂ) ((2 / m : ℝ) : ℂ) u‖
      ≤ Real.Gamma (2 / m) * (C₀ * (k₁ * (‖z * w‖ ^ (m / 2 - 1) *
          Real.exp (α * ((z * starRingEnd ℂ w) ^ ((m / 2 : ℝ) : ℂ)).re)) +
          k₂ * (1 + ‖z * w‖ ^ 2)⁻¹)) := by
          rw [mul_assoc k₁] at h1
          exact h1.trans (by gcongr)
    _ ≤ Real.Gamma (2 / m) * (C₀ * (max k₁ k₂ * (‖z * w‖ ^ (m / 2 - 1) *
          Real.exp (α * ((z * starRingEnd ℂ w) ^ ((m / 2 : ℝ) : ℂ)).re)) +
          max k₁ k₂ * (1 + ‖z * w‖ ^ 2)⁻¹)) := by
          gcongr
          · exact le_max_left k₁ k₂
          · exact le_max_right k₁ k₂
    _ = C * (‖z * w‖ ^ (m / 2 - 1) *
          Real.exp (α * ((z * starRingEnd ℂ w) ^ ((m / 2 : ℝ) : ℂ)).re) +
          (1 + ‖z * w‖ ^ 2)⁻¹) := by dsimp only [C]; ring

/-- **Diagonal asymptotic expansion with bounded remainder (`\eqref{k2}`)**: for `2 < m` and
`0 < α`,
`|(genFockKernel m α z z).re -`
`(m / 2) * Γ(2 / m) * α ^ (1 - 2 / m) * ‖z‖ ^ (m - 2) * exp(α * ‖z‖ ^ m)| ≤ C`
for all `z : ℂ`. -/
theorem exists_norm_genFockKernel_diag_sub_le {m α : ℝ} (hm : 2 < m) (hα : 0 < α) :
    ∃ C > 0, ∀ z : ℂ,
      |(genFockKernel m α z z).re -
        (m / 2) * Real.Gamma (2 / m) * α ^ (1 - 2 / m) *
          ‖z‖ ^ (m - 2) * Real.exp (α * ‖z‖ ^ m)| ≤ C := by
  have hm0 : 0 < m := by linarith
  have ha0 : 0 < 2 / m := div_pos two_pos hm0
  have ha1 : 2 / m < 1 := (div_lt_one hm0).mpr hm
  obtain ⟨C₀, hC₀, hml⟩ := Complex.exists_norm_mittagLeffler_self_sub_exp_le_sq ha0 ha1
    (r := Real.pi * (2 / m) / 4) (by positivity) (by nlinarith [Real.pi_pos])
  let R₀ : ℝ := max 1 (α ^ (-(1 / m)))
  let D : ℂ → ℝ := fun z ↦
    (m / 2) * Real.Gamma (2 / m) * α ^ (1 - 2 / m) * ‖z‖ ^ (m - 2) * Real.exp (α * ‖z‖ ^ m)
  have hD_cont : Continuous D := by
    dsimp only [D]
    have h1 : Continuous (fun z : ℂ ↦ ‖z‖ ^ (m - 2)) :=
      continuous_norm.rpow_const fun _ ↦ Or.inr (by linarith)
    have h2 : Continuous (fun z : ℂ ↦ Real.exp (α * ‖z‖ ^ m)) :=
      Real.continuous_exp.comp
        (continuous_const.mul (continuous_norm.rpow_const fun _ ↦ Or.inr hm0.le))
    fun_prop
  have hK_cont : Continuous (fun z : ℂ ↦ (genFockKernel m α z z).re) := by
    have hre : 0 < ((2 / m : ℝ) : ℂ).re := by simpa using ha0
    have hmlc : Continuous (Complex.mittagLeffler ((2 / m : ℝ) : ℂ) ((2 / m : ℝ) : ℂ)) :=
      (Complex.differentiable_mittagLeffler hre ((2 / m : ℝ) : ℂ)).continuous
    have harg : Continuous (fun z : ℂ ↦ ((α ^ (2 / m) : ℝ) : ℂ) * (z * starRingEnd ℂ z)) :=
      continuous_const.mul (continuous_id.mul (Complex.continuous_conj.comp continuous_id))
    exact Complex.continuous_re.comp (continuous_const.mul (hmlc.comp harg))
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : ℂ) R₀).exists_bound_of_continuousOn
    (hK_cont.sub hD_cont).continuousOn
  let C : ℝ := max (max M₀ 1) (Real.Gamma (2 / m) * C₀)
  have hG : 0 < Real.Gamma (2 / m) := Real.Gamma_pos_of_pos ha0
  refine ⟨C, by positivity, fun z ↦ ?_⟩
  rcases le_or_gt ‖z‖ R₀ with hzR | hzR
  · have hmem : z ∈ Metric.closedBall (0 : ℂ) R₀ := by rwa [Metric.mem_closedBall, dist_zero_right]
    exact (hM₀ z hmem).trans ((le_max_left M₀ 1).trans (le_max_left _ _))
  · have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le zero_lt_one ((le_max_left 1 _).trans hzR.le)
    let x : ℝ := α ^ (2 / m) * ‖z‖ ^ 2
    have hx_ge : 1 ≤ x := by
      have h1 : α ^ (-(1 / m)) ≤ ‖z‖ := (le_max_right 1 _).trans hzR.le
      have h2 : (α ^ (-(1 / m))) ^ 2 ≤ ‖z‖ ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_pos (Real.rpow_pos_of_pos hα _), abs_of_pos hz_pos]; exact h1)
      rw [← Real.rpow_natCast (α ^ (-(1 / m))) 2, ← Real.rpow_mul hα.le, Nat.cast_ofNat] at h2
      dsimp only [x]
      calc (1 : ℝ) = α ^ (2 / m) * α ^ (-(1 / m) * 2) := by
            rw [← Real.rpow_add hα]; ring_nf; exact (Real.rpow_zero _).symm
        _ ≤ α ^ (2 / m) * ‖z‖ ^ 2 := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hα.le _)
    have hx_pos : 0 < x := by linarith
    have harg : |((x : ℂ)).arg| ≤ Real.pi * (2 / m) / 4 := by
      rw [Complex.arg_ofReal_of_nonneg hx_pos.le, abs_zero]; positivity
    have hnorm_x : ‖(x : ℂ)‖ = x := by rw [Complex.norm_real, Real.norm_of_nonneg hx_pos.le]
    have hdiff_eq : (((genFockKernel m α z z).re - D z : ℝ) : ℂ) =
        (Real.Gamma (2 / m) : ℂ) *
          (Complex.mittagLeffler ((2 / m : ℝ) : ℂ) ((2 / m : ℝ) : ℂ) (x : ℂ) -
            ((2 / m : ℝ) : ℂ)⁻¹ * (x : ℂ) ^ (((1 - 2 / m) / (2 / m) : ℝ) : ℂ) *
              Complex.exp ((x : ℂ) ^ (((2 / m)⁻¹ : ℝ) : ℂ))) := by
      rw [Complex.ofReal_sub, (genFockKernel_diag_pos hm0 hα z).2, genFockKernel_def]
      have hx_c : ((α ^ (2 / m) : ℝ) : ℂ) * (z * starRingEnd ℂ z) = (x : ℂ) := by
        dsimp only [x]; rw [Complex.mul_conj', Complex.ofReal_mul, Complex.ofReal_pow]
      rw [hx_c, mul_sub]
      congr 1
      have hmt := genFockKernel_mainTerm_eq hm0 hα z z
      dsimp only at hmt
      rw [hx_c] at hmt
      rw [hmt]
      dsimp only [D]
      have h1 : (z * starRingEnd ℂ z) ^ ((m / 2 - 1 : ℝ) : ℂ) = ((‖z‖ ^ (m - 2) : ℝ) : ℂ) := by
        rw [Complex.mul_conj', ← Complex.ofReal_pow,
          ← Complex.ofReal_cpow (sq_nonneg ‖z‖) (m / 2 - 1)]
        congr 1
        rw [← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_mul (norm_nonneg z), Nat.cast_ofNat]
        congr 1; ring
      have h2 : (z * starRingEnd ℂ z) ^ ((m / 2 : ℝ) : ℂ) = ((‖z‖ ^ m : ℝ) : ℂ) := by
        rw [Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_cpow (sq_nonneg ‖z‖) (m / 2)]
        congr 1
        rw [← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_mul (norm_nonneg z), Nat.cast_ofNat]
        congr 1; ring
      rw [h1, h2]
      push_cast
      ring
    have hbd := hml (x : ℂ) (by rwa [hnorm_x]) harg
    have hnorm_lhs : ‖(((genFockKernel m α z z).re - D z : ℝ) : ℂ)‖ =
        |(genFockKernel m α z z).re - D z| := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [← hnorm_lhs, hdiff_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hG.le]
    calc Real.Gamma (2 / m) *
          ‖Complex.mittagLeffler ((2 / m : ℝ) : ℂ) ((2 / m : ℝ) : ℂ) (x : ℂ) -
            ((2 / m : ℝ) : ℂ)⁻¹ * (x : ℂ) ^ (((1 - 2 / m) / (2 / m) : ℝ) : ℂ) *
              Complex.exp ((x : ℂ) ^ (((2 / m)⁻¹ : ℝ) : ℂ))‖
        ≤ Real.Gamma (2 / m) * (C₀ / (1 + ‖(x : ℂ)‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hbd hG.le
      _ ≤ Real.Gamma (2 / m) * C₀ :=
          mul_le_mul_of_nonneg_left (div_le_self hC₀.le (by nlinarith [norm_nonneg (x : ℂ)])) hG.le
      _ ≤ C := le_max_right _ _

/-- **Diagonal asymptotic equivalence (`\eqref{k2}`)**: for `2 < m` and `0 < α`, the ratio
`(genFockKernel m α z z).re /`
`((m / 2) * Γ(2 / m) * α ^ (1 - 2 / m) * ‖z‖ ^ (m - 2) * exp(α * ‖z‖ ^ m))`
tends to `1` as `‖z‖ → ∞` (`cobounded ℂ`). -/
theorem tendsto_genFockKernel_diag_div {m α : ℝ} (hm : 2 < m) (hα : 0 < α) :
    Tendsto (fun z : ℂ ↦
      (genFockKernel m α z z).re /
        ((m / 2) * Real.Gamma (2 / m) * α ^ (1 - 2 / m) *
          ‖z‖ ^ (m - 2) * Real.exp (α * ‖z‖ ^ m)))
      (cobounded ℂ) (𝓝 1) := by
  obtain ⟨C, hC, hsub⟩ := exists_norm_genFockKernel_diag_sub_le hm hα
  let D : ℂ → ℝ := fun z ↦
    (m / 2) * Real.Gamma (2 / m) * α ^ (1 - 2 / m) * ‖z‖ ^ (m - 2) * Real.exp (α * ‖z‖ ^ m)
  have hm0 : 0 < m := by linarith
  have hG : 0 < Real.Gamma (2 / m) := Real.Gamma_pos_of_pos (div_pos two_pos hm0)
  have hαp : 0 < α ^ (1 - 2 / m) := Real.rpow_pos_of_pos hα _
  have hD_atTop : Tendsto D (cobounded ℂ) atTop := by
    have hnorm : Tendsto (fun z : ℂ ↦ ‖z‖) (cobounded ℂ) atTop := tendsto_norm_cobounded_atTop
    have hrpow1 : Tendsto (fun z : ℂ ↦ ‖z‖ ^ (m - 2)) (cobounded ℂ) atTop :=
      (tendsto_rpow_atTop (by linarith : 0 < m - 2)).comp hnorm
    have hrpow2 : Tendsto (fun z : ℂ ↦ α * ‖z‖ ^ m) (cobounded ℂ) atTop :=
      Tendsto.const_mul_atTop hα ((tendsto_rpow_atTop hm0).comp hnorm)
    have hexp : Tendsto (fun z : ℂ ↦ Real.exp (α * ‖z‖ ^ m)) (cobounded ℂ) atTop :=
      Real.tendsto_exp_atTop.comp hrpow2
    have hconst : 0 < (m / 2) * Real.Gamma (2 / m) * α ^ (1 - 2 / m) := by positivity
    simpa only [D, mul_assoc] using Tendsto.const_mul_atTop hconst (hrpow1.atTop_mul_atTop₀ hexp)
  have hlim0 : Tendsto (fun z : ℂ ↦ C / D z) (cobounded ℂ) (𝓝 0) :=
    tendsto_const_nhds.div_atTop hD_atTop
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' ?_ hlim0
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop (1 : ℝ)] with z hz
  have hD_pos : 0 < D z := by
    have hz_pos : 0 < ‖z‖ := by linarith
    dsimp only [D]; positivity
  rw [Real.norm_eq_abs, abs_norm, Real.norm_eq_abs, div_sub_one hD_pos.ne', abs_div,
    abs_of_pos hD_pos]
  exact div_le_div_of_nonneg_right (hsub z) hD_pos.le

/-- **Near-diagonal exponential expansion (`\eqref{ktt}`)**: for `2 < m`, `0 < α`, `0 < R`, there
exist `R₀ ≥ 1` and `C > 0` such that whenever `R₀ ≤ ‖z‖` and `‖z - w‖ ≤ R * ‖z‖ ^ (1 - m / 2)`,
the difference between `K_α(z, w)` and
`(m / 2) * Γ(2 / m) * α ^ (1 - 2 / m) * (z * \bar{w}) ^ (m / 2 - 1) *`
`exp(α * (z * \bar{w}) ^ (m / 2))` has norm at most `C`. -/
theorem exists_norm_genFockKernel_sub_exp_le_of_near {m α R : ℝ}
    (hm : 2 < m) (hα : 0 < α) (hR : 0 < R) :
    ∃ R₀ ≥ (1 : ℝ), ∃ C > 0, ∀ z w : ℂ,
      R₀ ≤ ‖z‖ → ‖z - w‖ ≤ R * ‖z‖ ^ (1 - m / 2) →
      ‖genFockKernel m α z w -
        ((m / 2) * Real.Gamma (2 / m) * α ^ (1 - 2 / m) : ℝ) *
          (z * starRingEnd ℂ w) ^ ((m / 2 - 1 : ℝ) : ℂ) *
          Complex.exp ((α : ℂ) * (z * starRingEnd ℂ w) ^ ((m / 2 : ℝ) : ℂ))‖ ≤ C := by
  have hm0 : 0 < m := by linarith
  have ha0 : 0 < 2 / m := div_pos two_pos hm0
  have ha1 : 2 / m < 1 := (div_lt_one hm0).mpr hm
  let r : ℝ := Real.pi / (2 * m)
  have hr₀ : 0 < r := by dsimp only [r]; positivity
  have hr_lt : r < Real.pi * (2 / m) / 2 := by
    dsimp only [r]
    have : Real.pi * (2 / m) / 2 = Real.pi / m := by field_simp [hm0.ne']
    rw [this, div_lt_div_iff₀ (by positivity) hm0]
    nlinarith [Real.pi_pos]
  obtain ⟨C₀, hC₀, hml⟩ := Complex.exists_norm_mittagLeffler_self_sub_exp_le_sq ha0 ha1 hr₀ hr_lt
  let δ : ℝ := min (1 / 2) (Real.sin r)
  have hsin_pos : 0 < Real.sin r :=
    Real.sin_pos_of_pos_of_lt_pi hr₀ (by
      dsimp only [r]; rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos])
  have hδ0 : 0 < δ := lt_min (by norm_num) hsin_pos
  have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let R₁ : ℝ := max 1 ((R / δ) ^ (2 / m))
  let R₂ : ℝ := max R₁ ((2 / α ^ (2 / m)) ^ ((1 / 2 : ℝ)))
  refine ⟨R₂, le_trans (le_max_left 1 _) (le_max_left R₁ _),
    Real.Gamma (2 / m) * C₀, mul_pos (Real.Gamma_pos_of_pos ha0) hC₀, fun z w hz hzw ↦ ?_⟩
  have hz1 : 1 ≤ ‖z‖ := le_trans (le_trans (le_max_left 1 _) (le_max_left R₁ _)) hz
  have hz_pos : 0 < ‖z‖ := by linarith
  have hR_le_δ : R * ‖z‖ ^ (-m / 2) ≤ δ := by
    have h1 : (R / δ) ^ (2 / m) ≤ ‖z‖ := (le_max_right 1 _).trans ((le_max_left R₁ _).trans hz)
    have h2 : ((R / δ) ^ (2 / m)) ^ (m / 2) ≤ ‖z‖ ^ (m / 2) :=
      Real.rpow_le_rpow (by positivity) h1 (by positivity)
    rw [← Real.rpow_mul (by positivity), rpow_two_div_mul_half hm0, Real.rpow_one,
      div_le_iff₀ hδ0] at h2
    have hinv : ‖z‖ ^ (-m / 2) = (‖z‖ ^ (m / 2))⁻¹ := by
      rw [← Real.rpow_neg hz_pos.le]; congr 1; ring
    rw [hinv, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hz_pos _)]
    linarith
  have hζ_sub : ‖z * starRingEnd ℂ w - ((‖z‖ ^ 2 : ℝ) : ℂ)‖ ≤ δ * ‖z‖ ^ 2 := by
    have heq : z * starRingEnd ℂ w - ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ (w - z) := by
      rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sub]; ring
    rw [heq, norm_mul, Complex.norm_conj, norm_sub_rev]
    calc ‖z‖ * ‖z - w‖ ≤ ‖z‖ * (R * ‖z‖ ^ (1 - m / 2)) :=
          mul_le_mul_of_nonneg_left hzw hz_pos.le
      _ = (R * (‖z‖ * ‖z‖ ^ (1 - m / 2))) := by ring
      _ = (R * ‖z‖ ^ (-m / 2)) * ‖z‖ ^ 2 := by
          have hp1 : ‖z‖ * ‖z‖ ^ (1 - m / 2) = ‖z‖ ^ (2 - m / 2) := by
            conv_rhs => rw [show 2 - m / 2 = 1 + (1 - m / 2) by ring]
            rw [Real.rpow_add hz_pos, Real.rpow_one]
          have hp2 : ‖z‖ ^ (-m / 2) * ‖z‖ ^ 2 = ‖z‖ ^ (2 - m / 2) := by
            rw [← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_add hz_pos, Nat.cast_ofNat]
            congr 1; ring
          rw [hp1, ← hp2]; ring
      _ ≤ δ * ‖z‖ ^ 2 := mul_le_mul_of_nonneg_right hR_le_δ (sq_nonneg ‖z‖)
  have hζ_norm_ge : (1 / 2 : ℝ) * ‖z‖ ^ 2 ≤ ‖z * starRingEnd ℂ w‖ := by
    have h1 := norm_sub_norm_le ((‖z‖ ^ 2 : ℝ) : ℂ) (z * starRingEnd ℂ w)
    rw [norm_sub_rev, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg ‖z‖)] at h1
    have hδ_half : δ * ‖z‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖z‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg ‖z‖)
    linarith
  have hζ_arg : |(z * starRingEnd ℂ w).arg| ≤ r :=
    abs_arg_le_of_norm_sub_ofReal_le (sq_pos_of_pos hz_pos) hδ0.le hδ1 hr₀
      (by
        dsimp only [r]
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [Real.pi_pos])
      (min_le_right _ _) hζ_sub
  let u : ℂ := ((α ^ (2 / m) : ℝ) : ℂ) * (z * starRingEnd ℂ w)
  have hu_arg : |u.arg| ≤ r := by
    dsimp only [u]; rwa [Complex.arg_real_mul _ (Real.rpow_pos_of_pos hα _)]
  have hu_norm : 1 ≤ ‖u‖ := by
    have h1 : (2 / α ^ (2 / m)) ^ ((1 / 2 : ℝ)) ≤ ‖z‖ := (le_max_right R₁ _).trans hz
    have h2 : ((2 / α ^ (2 / m)) ^ ((1 / 2 : ℝ))) ^ 2 ≤ ‖z‖ ^ 2 :=
      sq_le_sq.mpr (by
        rw [abs_of_pos (Real.rpow_pos_of_pos (by positivity) _), abs_of_pos hz_pos]; exact h1)
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity), Nat.cast_ofNat] at h2
    norm_num at h2
    dsimp only [u]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hα.le _)]
    have hcα : 0 < α ^ (2 / m) := Real.rpow_pos_of_pos hα _
    calc (1 : ℝ) = α ^ (2 / m) * ((1 / 2 : ℝ) * (2 / α ^ (2 / m))) := by field_simp [hcα.ne']
      _ ≤ α ^ (2 / m) * ((1 / 2 : ℝ) * ‖z‖ ^ 2) := by nlinarith
      _ ≤ α ^ (2 / m) * ‖z * starRingEnd ℂ w‖ := mul_le_mul_of_nonneg_left hζ_norm_ge hcα.le
  have heq : genFockKernel m α z w -
      ((m / 2) * Real.Gamma (2 / m) * α ^ (1 - 2 / m) : ℝ) *
        (z * starRingEnd ℂ w) ^ ((m / 2 - 1 : ℝ) : ℂ) *
        Complex.exp ((α : ℂ) * (z * starRingEnd ℂ w) ^ ((m / 2 : ℝ) : ℂ)) =
      (Real.Gamma (2 / m) : ℂ) *
        (Complex.mittagLeffler ((2 / m : ℝ) : ℂ) ((2 / m : ℝ) : ℂ) u -
          ((2 / m : ℝ) : ℂ)⁻¹ * u ^ (((1 - 2 / m) / (2 / m) : ℝ) : ℂ) *
            Complex.exp (u ^ (((2 / m)⁻¹ : ℝ) : ℂ))) := by
    rw [genFockKernel_def, mul_sub]
    congr 1
    exact (genFockKernel_mainTerm_eq hm0 hα z w).symm
  rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.Gamma_pos_of_pos ha0).le]
  calc Real.Gamma (2 / m) *
        ‖Complex.mittagLeffler ((2 / m : ℝ) : ℂ) ((2 / m : ℝ) : ℂ) u -
          ((2 / m : ℝ) : ℂ)⁻¹ * u ^ (((1 - 2 / m) / (2 / m) : ℝ) : ℂ) *
            Complex.exp (u ^ (((2 / m)⁻¹ : ℝ) : ℂ))‖
      ≤ Real.Gamma (2 / m) * (C₀ / (1 + ‖u‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (hml u hu_norm hu_arg) (Real.Gamma_pos_of_pos ha0).le
    _ ≤ Real.Gamma (2 / m) * C₀ :=
        mul_le_mul_of_nonneg_left (div_le_self hC₀.le (by nlinarith [norm_nonneg u]))
          (Real.Gamma_pos_of_pos ha0).le

/-- **Near-diagonal upper bound (`\eqref{k3}`, upper half)**: for `2 < m`, `0 < α`, `0 < R`, there
exists `c₂ > 0` such that
`‖K_α(z, w)‖ ≤ c₂ * ((1 + ‖z‖) ^ (m - 2) * exp((α / 2) * (‖z‖ ^ m + ‖w‖ ^ m)))`
for all `z, w : ℂ` satisfying `‖z - w‖ ≤ R * (1 + ‖z‖) ^ (1 - m / 2)`. -/
theorem norm_genFockKernel_le_of_near {m α R : ℝ} (hm : 2 < m) (hα : 0 < α) (hR : 0 < R) :
    ∃ c₂ > 0, ∀ z w : ℂ, ‖z - w‖ ≤ R * (1 + ‖z‖) ^ (1 - m / 2) →
      ‖genFockKernel m α z w‖ ≤
        c₂ * ((1 + ‖z‖) ^ (m - 2) * Real.exp ((α / 2) * (‖z‖ ^ m + ‖w‖ ^ m))) := by
  have hm0 : 0 < m := by linarith
  obtain ⟨C, hC, hglob⟩ := norm_genFockKernel_le_global hm hα
  let c₂ : ℝ := C * ((1 + R) ^ (m / 2 - 1) + 1)
  refine ⟨c₂, by positivity, fun z w hzw ↦ ?_⟩
  have h1z_pos : 0 < 1 + ‖z‖ := by linarith [norm_nonneg z]
  have h1z_ge1 : 1 ≤ 1 + ‖z‖ := by linarith [norm_nonneg z]
  have hexp_le : Real.exp (α * ((z * starRingEnd ℂ w) ^ ((m / 2 : ℝ) : ℂ)).re) ≤
      Real.exp ((α / 2) * (‖z‖ ^ m + ‖w‖ ^ m)) := by
    refine Real.exp_le_exp.mpr ?_
    have htwo := mul_le_mul_of_nonneg_left (two_re_cpow_half_le_sum_rpow hm0 z w)
      (by positivity : 0 ≤ α / 2)
    linarith
  have hrem_le : (1 + ‖z * w‖ ^ 2)⁻¹ ≤
      (1 + ‖z‖) ^ (m - 2) * Real.exp ((α / 2) * (‖z‖ ^ m + ‖w‖ ^ m)) := by
    have h1 : (1 + ‖z * w‖ ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [norm_nonneg (z * w)])
    have h2 : 1 ≤ (1 + ‖z‖) ^ (m - 2) := Real.one_le_rpow h1z_ge1 (by linarith)
    have h3 : 1 ≤ Real.exp ((α / 2) * (‖z‖ ^ m + ‖w‖ ^ m)) :=
      Real.one_le_exp (by
        positivity [Real.rpow_nonneg (norm_nonneg z) m, Real.rpow_nonneg (norm_nonneg w) m])
    nlinarith
  have hw_le : ‖w‖ ≤ (1 + R) * (1 + ‖z‖) := by
    have hstep : ‖z - w‖ ≤ R := by
      have hrp : (1 + ‖z‖) ^ (1 - m / 2) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos h1z_ge1 (by linarith)
      nlinarith
    have htri : ‖w‖ ≤ ‖z‖ + ‖z - w‖ := by simpa [norm_sub_rev] using norm_add_le z (w - z)
    nlinarith [norm_nonneg z]
  have hprod_le : ‖z * w‖ ^ (m / 2 - 1) ≤ (1 + R) ^ (m / 2 - 1) * (1 + ‖z‖) ^ (m - 2) := by
    have h1 : ‖z * w‖ ≤ (1 + R) * (1 + ‖z‖) ^ 2 := by
      rw [norm_mul]
      calc ‖z‖ * ‖w‖ ≤ (1 + ‖z‖) * ((1 + R) * (1 + ‖z‖)) :=
            mul_le_mul (by linarith) hw_le (norm_nonneg w) (by positivity)
        _ = (1 + R) * (1 + ‖z‖) ^ 2 := by ring
    calc ‖z * w‖ ^ (m / 2 - 1)
        ≤ ((1 + R) * (1 + ‖z‖) ^ 2) ^ (m / 2 - 1) :=
          Real.rpow_le_rpow (norm_nonneg _) h1 (by linarith)
      _ = (1 + R) ^ (m / 2 - 1) * ((1 + ‖z‖) ^ 2) ^ (m / 2 - 1) :=
          Real.mul_rpow (by positivity) (sq_nonneg _)
      _ = (1 + R) ^ (m / 2 - 1) * (1 + ‖z‖) ^ (m - 2) := by
          rw [← Real.rpow_natCast (1 + ‖z‖) 2, ← Real.rpow_mul h1z_pos.le, Nat.cast_ofNat]
          congr 2; ring
  have hmain : ‖z * w‖ ^ (m / 2 - 1) *
      Real.exp (α * ((z * starRingEnd ℂ w) ^ ((m / 2 : ℝ) : ℂ)).re) ≤
      (1 + R) ^ (m / 2 - 1) * ((1 + ‖z‖) ^ (m - 2) * Real.exp ((α / 2) * (‖z‖ ^ m + ‖w‖ ^ m))) := by
    calc ‖z * w‖ ^ (m / 2 - 1) *
          Real.exp (α * ((z * starRingEnd ℂ w) ^ ((m / 2 : ℝ) : ℂ)).re)
        ≤ ((1 + R) ^ (m / 2 - 1) * (1 + ‖z‖) ^ (m - 2)) *
            Real.exp ((α / 2) * (‖z‖ ^ m + ‖w‖ ^ m)) :=
          mul_le_mul hprod_le hexp_le (Real.exp_pos _).le (by positivity)
      _ = (1 + R) ^ (m / 2 - 1) *
            ((1 + ‖z‖) ^ (m - 2) * Real.exp ((α / 2) * (‖z‖ ^ m + ‖w‖ ^ m))) := by ring
  have hsum_le : ‖z * w‖ ^ (m / 2 - 1) *
      Real.exp (α * ((z * starRingEnd ℂ w) ^ ((m / 2 : ℝ) : ℂ)).re) +
      (1 + ‖z * w‖ ^ 2)⁻¹ ≤
      ((1 + R) ^ (m / 2 - 1) + 1) *
        ((1 + ‖z‖) ^ (m - 2) * Real.exp ((α / 2) * (‖z‖ ^ m + ‖w‖ ^ m))) := by
    linarith
  calc ‖genFockKernel m α z w‖
      ≤ C * (((1 + R) ^ (m / 2 - 1) + 1) *
          ((1 + ‖z‖) ^ (m - 2) * Real.exp ((α / 2) * (‖z‖ ^ m + ‖w‖ ^ m)))) :=
        (hglob z w).trans (mul_le_mul_of_nonneg_left hsum_le hC.le)
    _ = c₂ * ((1 + ‖z‖) ^ (m - 2) * Real.exp ((α / 2) * (‖z‖ ^ m + ‖w‖ ^ m))) := by
        dsimp only [c₂]; ring

/-- **Near-diagonal two-sided kernel asymptotic (`\eqref{k3}`)**: for `2 < m`, `0 < α`, `0 < R`,
there exist `R₀ ≥ 1` and `0 < c₁ ≤ c₂` such that for `R₀ ≤ ‖z‖` and
`‖z - w‖ ≤ R * (1 + ‖z‖) ^ (1 - m / 2)`,
`c₁ * ((1 + ‖z‖) ^ (m - 2) * exp((α / 2) * (‖z‖ ^ m + ‖w‖ ^ m))) ≤ ‖K_α(z, w)‖ ≤ c₂ * (...)`. -/
theorem norm_genFockKernel_asymp_of_near {m α R : ℝ} (hm : 2 < m) (hα : 0 < α) (hR : 0 < R) :
    ∃ R₀ ≥ (1 : ℝ), ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ z w : ℂ, R₀ ≤ ‖z‖ → ‖z - w‖ ≤ R * (1 + ‖z‖) ^ (1 - m / 2) →
        c₁ * ((1 + ‖z‖) ^ (m - 2) * Real.exp ((α / 2) * (‖z‖ ^ m + ‖w‖ ^ m))) ≤
          ‖genFockKernel m α z w‖ ∧
        ‖genFockKernel m α z w‖ ≤
          c₂ * ((1 + ‖z‖) ^ (m - 2) * Real.exp ((α / 2) * (‖z‖ ^ m + ‖w‖ ^ m))) := by
  have hm0 : 0 < m := by linarith
  obtain ⟨R₁, hR₁, C_exp, hC_exp, hexp_bd⟩ := exists_norm_genFockKernel_sub_exp_le_of_near hm hα hR
  obtain ⟨c₂, hc₂, hub⟩ := norm_genFockKernel_le_of_near hm hα hR
  let c_lead : ℝ := (m / 2) * Real.Gamma (2 / m) * α ^ (1 - 2 / m)
  have hc_lead : 0 < c_lead := by
    have : 0 < Real.Gamma (2 / m) := Real.Gamma_pos_of_pos (div_pos two_pos hm0)
    have : 0 < α ^ (1 - 2 / m) := Real.rpow_pos_of_pos hα _
    dsimp only [c_lead]; positivity
  let C_phase : ℝ := (α / 2) * ((m / 2) * (3 / 2 : ℝ) ^ (m / 2 - 1) * R) ^ 2
  let c_pow : ℝ := (1 / 2 : ℝ) ^ (m - 2) * (1 / 2 : ℝ) ^ (m / 2 - 1)
  let c₁_raw : ℝ := (1 / 2 : ℝ) * c_lead * c_pow * Real.exp (-C_phase)
  have hc₁_raw : 0 < c₁_raw := by dsimp only [c₁_raw, c_pow]; positivity
  let R₂ : ℝ := max R₁ (max ((2 * R) ^ (2 / m)) ((C_exp / c₁_raw) ^ (1 / (m - 2))))
  let c₁ : ℝ := min c₁_raw c₂
  refine ⟨R₂, le_trans hR₁ (le_max_left R₁ _), c₁, c₂, lt_min hc₁_raw hc₂, min_le_right _ _,
    fun z w hz hzw ↦ ⟨?_, hub z w hzw⟩⟩
  have hz_R₁ : R₁ ≤ ‖z‖ := (le_max_left R₁ _).trans hz
  have hz1 : 1 ≤ ‖z‖ := le_trans hR₁ hz_R₁
  have hz_pos : 0 < ‖z‖ := by linarith
  have hzw_rpow : ‖z - w‖ ≤ R * ‖z‖ ^ (1 - m / 2) := by
    have hrp : (1 + ‖z‖) ^ (1 - m / 2) ≤ ‖z‖ ^ (1 - m / 2) :=
      Real.rpow_le_rpow_of_nonpos hz_pos (by linarith) (by linarith)
    nlinarith
  have hzw_half : ‖z - w‖ ≤ ‖z‖ / 2 := by
    have h1 : (2 * R) ^ (2 / m) ≤ ‖z‖ := (le_max_left _ _).trans ((le_max_right R₁ _).trans hz)
    have h2 : ((2 * R) ^ (2 / m)) ^ (m / 2) ≤ ‖z‖ ^ (m / 2) :=
      Real.rpow_le_rpow (by positivity) h1 (by positivity)
    rw [← Real.rpow_mul (by positivity), rpow_two_div_mul_half hm0, Real.rpow_one] at h2
    have hsplit : ‖z‖ ^ (m / 2) * ‖z‖ ^ (1 - m / 2) = ‖z‖ := by
      rw [← Real.rpow_add hz_pos]; ring_nf; exact Real.rpow_one ‖z‖
    calc ‖z - w‖ ≤ R * ‖z‖ ^ (1 - m / 2) := hzw_rpow
      _ ≤ ((1 / 2 : ℝ) * ‖z‖ ^ (m / 2)) * ‖z‖ ^ (1 - m / 2) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ‖z‖ / 2 := by rw [mul_assoc, hsplit]; ring
  have hw_ge : (1 / 2 : ℝ) * ‖z‖ ≤ ‖w‖ := by
    have := norm_sub_norm_le z w; linarith
  have hw_le : ‖w‖ ≤ (3 / 2 : ℝ) * ‖z‖ := by
    have := norm_sub_norm_le w z; rw [norm_sub_rev] at this; linarith
  have hphase_diff : ‖z‖ ^ m + ‖w‖ ^ m -
      2 * ((z * starRingEnd ℂ w) ^ ((m / 2 : ℝ) : ℂ)).re ≤
      ((m / 2) * (3 / 2 : ℝ) ^ (m / 2 - 1) * R) ^ 2 := by
    have h1 := two_re_cpow_half_sub_rpow_le_of_norm_sub_le hm hz_pos hzw_half
    have h2 : (m / 2) * (3 / 2 : ℝ) ^ (m / 2 - 1) * ‖z‖ ^ (m / 2 - 1) * ‖z - w‖ ≤
        (m / 2) * (3 / 2 : ℝ) ^ (m / 2 - 1) * R := by
      have hz_cancel : ‖z‖ ^ (m / 2 - 1) * ‖z‖ ^ (1 - m / 2) = 1 := by
        rw [← Real.rpow_add hz_pos]; ring_nf; exact Real.rpow_zero _
      calc (m / 2) * (3 / 2 : ℝ) ^ (m / 2 - 1) * ‖z‖ ^ (m / 2 - 1) * ‖z - w‖
          ≤ (m / 2) * (3 / 2 : ℝ) ^ (m / 2 - 1) * ‖z‖ ^ (m / 2 - 1) *
              (R * ‖z‖ ^ (1 - m / 2)) :=
            mul_le_mul_of_nonneg_left hzw_rpow (by positivity)
        _ = (m / 2) * (3 / 2 : ℝ) ^ (m / 2 - 1) * R *
              (‖z‖ ^ (m / 2 - 1) * ‖z‖ ^ (1 - m / 2)) := by ring
        _ = (m / 2) * (3 / 2 : ℝ) ^ (m / 2 - 1) * R := by rw [hz_cancel, mul_one]
    have hsq_le : ((m / 2) * (3 / 2 : ℝ) ^ (m / 2 - 1) * ‖z‖ ^ (m / 2 - 1) * ‖z - w‖) ^ 2 ≤
        ((m / 2) * (3 / 2 : ℝ) ^ (m / 2 - 1) * R) ^ 2 :=
      sq_le_sq.mpr (by
        rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
        exact h2)
    linarith
  let M_term : ℂ := (c_lead : ℝ) * (z * starRingEnd ℂ w) ^ ((m / 2 - 1 : ℝ) : ℂ) *
    Complex.exp ((α : ℂ) * (z * starRingEnd ℂ w) ^ ((m / 2 : ℝ) : ℂ))
  have hM_norm : 2 * c₁_raw * ((1 + ‖z‖) ^ (m - 2) * Real.exp ((α / 2) * (‖z‖ ^ m + ‖w‖ ^ m))) ≤
      ‖M_term‖ := by
    have hzw_pos : 0 < ‖z * starRingEnd ℂ w‖ := by
      rw [norm_mul, Complex.norm_conj]; exact mul_pos hz_pos (by linarith)
    dsimp only [M_term]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc_lead.le,
      Complex.norm_cpow_real, Complex.norm_exp, Complex.re_ofReal_mul, norm_mul, Complex.norm_conj]
    have hrp_ge : c_pow * (1 + ‖z‖) ^ (m - 2) ≤ (‖z‖ * ‖w‖) ^ (m / 2 - 1) := by
      have hz_part : (1 / 2 : ℝ) ^ (m - 2) * (1 + ‖z‖) ^ (m - 2) ≤ ‖z‖ ^ (m - 2) := by
        rw [← Real.mul_rpow (by norm_num) (by linarith)]
        exact Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
      have hw_part : (1 / 2 : ℝ) ^ (m / 2 - 1) * ‖z‖ ^ (m / 2 - 1) ≤ ‖w‖ ^ (m / 2 - 1) := by
        rw [← Real.mul_rpow (by norm_num) hz_pos.le]
        exact Real.rpow_le_rpow (by positivity) hw_ge (by linarith)
      calc c_pow * (1 + ‖z‖) ^ (m - 2)
          = (1 / 2 : ℝ) ^ (m / 2 - 1) * ((1 / 2 : ℝ) ^ (m - 2) * (1 + ‖z‖) ^ (m - 2)) := by
              dsimp only [c_pow]; ring
        _ ≤ (1 / 2 : ℝ) ^ (m / 2 - 1) * ‖z‖ ^ (m - 2) :=
              mul_le_mul_of_nonneg_left hz_part (by positivity)
        _ = ‖z‖ ^ (m / 2 - 1) * ((1 / 2 : ℝ) ^ (m / 2 - 1) * ‖z‖ ^ (m / 2 - 1)) := by
              have hsplit : ‖z‖ ^ (m - 2) = ‖z‖ ^ (m / 2 - 1) * ‖z‖ ^ (m / 2 - 1) := by
                rw [← Real.rpow_add hz_pos]; congr 1; ring
              rw [hsplit]; ring
        _ ≤ ‖z‖ ^ (m / 2 - 1) * ‖w‖ ^ (m / 2 - 1) :=
              mul_le_mul_of_nonneg_left hw_part (by positivity)
        _ = (‖z‖ * ‖w‖) ^ (m / 2 - 1) :=
              (Real.mul_rpow hz_pos.le (norm_nonneg w)).symm
    have hexp_ge : Real.exp (-C_phase) * Real.exp ((α / 2) * (‖z‖ ^ m + ‖w‖ ^ m)) ≤
        Real.exp (α * ((z * starRingEnd ℂ w) ^ ((m / 2 : ℝ) : ℂ)).re) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hmul := mul_le_mul_of_nonneg_left hphase_diff (by positivity : 0 ≤ α / 2)
      dsimp only [C_phase]
      linarith
    calc 2 * c₁_raw * ((1 + ‖z‖) ^ (m - 2) * Real.exp ((α / 2) * (‖z‖ ^ m + ‖w‖ ^ m)))
        = 2 * ((1 / 2 : ℝ) * c_lead * c_pow * Real.exp (-C_phase)) *
            ((1 + ‖z‖) ^ (m - 2) * Real.exp ((α / 2) * (‖z‖ ^ m + ‖w‖ ^ m))) := by
          dsimp only [c₁_raw]
      _ = c_lead * (c_pow * (1 + ‖z‖) ^ (m - 2)) *
            (Real.exp (-C_phase) * Real.exp ((α / 2) * (‖z‖ ^ m + ‖w‖ ^ m))) := by ring
      _ ≤ c_lead * (‖z‖ * ‖w‖) ^ (m / 2 - 1) *
            Real.exp (α * ((z * starRingEnd ℂ w) ^ ((m / 2 : ℝ) : ℂ)).re) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hrp_ge hc_lead.le) hexp_ge
            (by positivity) (by positivity)
  have hC_exp_le : C_exp ≤
      c₁_raw * ((1 + ‖z‖) ^ (m - 2) * Real.exp ((α / 2) * (‖z‖ ^ m + ‖w‖ ^ m))) := by
    have h1 : (C_exp / c₁_raw) ^ (1 / (m - 2)) ≤ ‖z‖ :=
      (le_max_right _ _).trans ((le_max_right R₁ _).trans hz)
    have h2 : ((C_exp / c₁_raw) ^ (1 / (m - 2))) ^ (m - 2) ≤ (1 + ‖z‖) ^ (m - 2) :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith : m - 2 ≠ 0),
      Real.rpow_one, div_le_iff₀' hc₁_raw] at h2
    have hexp1 : 1 ≤ Real.exp ((α / 2) * (‖z‖ ^ m + ‖w‖ ^ m)) :=
      Real.one_le_exp (by
        positivity [Real.rpow_nonneg hz_pos.le m, Real.rpow_nonneg (norm_nonneg w) m])
    nlinarith
  have hdiff := hexp_bd z w hz_R₁ hzw_rpow
  have htri : ‖M_term‖ ≤ ‖genFockKernel m α z w‖ + ‖genFockKernel m α z w - M_term‖ := by
    simpa [sub_add_cancel, norm_sub_rev] using
      norm_add_le (genFockKernel m α z w) (M_term - genFockKernel m α z w)
  have hc₁_le : c₁ ≤ c₁_raw := min_le_left _ _
  have hbase_nn : 0 ≤ (1 + ‖z‖) ^ (m - 2) * Real.exp ((α / 2) * (‖z‖ ^ m + ‖w‖ ^ m)) := by
    positivity
  calc c₁ * ((1 + ‖z‖) ^ (m - 2) * Real.exp ((α / 2) * (‖z‖ ^ m + ‖w‖ ^ m)))
      ≤ c₁_raw * ((1 + ‖z‖) ^ (m - 2) * Real.exp ((α / 2) * (‖z‖ ^ m + ‖w‖ ^ m))) :=
        mul_le_mul_of_nonneg_right hc₁_le hbase_nn
    _ ≤ ‖genFockKernel m α z w‖ := by linarith

end

end

end Papers.arxiv_2610_33937
