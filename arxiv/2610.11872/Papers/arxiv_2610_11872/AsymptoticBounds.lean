module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guy Amit, "Explicit upper bounds on the
   threshold of one-dimensional long-range percolation", arXiv:2610.11872,
   https://arxiv.org/abs/2610.11872. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Papers.arxiv_2610_11872.Model
public import Papers.arxiv_2610_11872.ExplicitBounds

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Dougall
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.Complex.Exponential
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import TauCeti.NumberTheory.LSeries.RiemannZeta

/-!
# Small-Sigma Threshold Asymptotics and Discussion Gamma Expansion

Establishes the small-$\sigma$ asymptotic expansions of the simplified Sibuya threshold bound and
of the oriented and unoriented critical thresholds in one-dimensional long-range percolation,
together with the third-order $4\zeta(3)\alpha^3 + O(\alpha^4)$ expansion of
$1 - \mathrm{sibuyaDenom}(\alpha)$ under standard Lean axioms.

## Source correspondence (`lr_upper_bound_arxiv.tex`)
- `\label{cor:bound}` (`\label{eq:simple}`, lines 343–362, 780–788):
  `riemannZeta_one_add_re_sub_inv_sub_euler_isBigO`, `gamma_ratio_sub_one_isBigO`,
  `simpleBound_isBigO`, `simpleBound_sub_sigma_isBigO`, `mul_zeta_simpleBound_isBigO`,
  `one_le_zeta_mul_critCOriented`, `one_half_le_zeta_mul_critC`, `zeta_mul_critCOriented_asymp`,
  `zeta_mul_critC_asymp`, `tendsto_zeta_mul_critCOriented`, `critCOriented_sub_sigma_isBigO`,
  `tendsto_critCOriented_div_self`, `critC_div_self_asymp`.
- Section 7 Discussion (lines 945–951): `one_sub_sibuyaDenom_isBigO`,
  `four_lt_four_mul_riemannZeta_three_re`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2610_11872

open Asymptotics Filter
open scoped Topology

/-! ### Private complex log-Gamma zeta series helpers -/

private noncomputable def zetaLogSeries (z : ℂ) : ℂ :=
  ∑' n : ℕ, riemannZeta ((n : ℂ) + 2) / ((n : ℂ) + 2) * z ^ (n + 2)
private noncomputable def zetaLogTail (z : ℂ) : ℂ :=
  ∑' m : ℕ, riemannZeta ((m : ℂ) + 4) / ((m : ℂ) + 4) * z ^ (m + 4)
private noncomputable def zetaLogDiff (z : ℂ) : ℂ := 2 * zetaLogSeries z - zetaLogSeries (2 * z)
private noncomputable def zetaLogTailDiff (z : ℂ) : ℂ := 2 * zetaLogTail z - zetaLogTail (2 * z)

private lemma norm_riemannZeta_div_add_two_le (n : ℕ) :
    ‖riemannZeta ((n : ℂ) + 2) / ((n : ℂ) + 2)‖ ≤ 1 := by
  have hsq_sum : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1) ^ 2) := by
    simpa using (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
  have hsq_le : (∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ 2) ≤ 2 := by
    have htele : ∀ k : ℕ,
        (1 : ℝ) / ((k : ℝ) + 2) ^ 2 ≤ 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2) := fun k ↦ by
      rw [div_sub_div _ _ (by positivity) (by positivity),
        show (1 : ℝ) * (k + 2) - (k + 1) * 1 = 1 by ring]
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    have hst : HasSum (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) 1 := by
      rw [hasSum_iff_tendsto_nat_of_nonneg fun k ↦ sub_nonneg.mpr
        (one_div_le_one_div_of_le (by positivity) (by linarith))]
      have hsum_eq : ∀ N : ℕ, ∑ k ∈ Finset.range N,
          ((1 : ℝ) / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) = 1 - 1 / ((N : ℝ) + 1) := fun N ↦ by
        induction N with
        | zero => simp
        | succ N ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
      simp_rw [hsum_eq]
      simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have htail := (Summable.tsum_le_tsum htele
      (hst.summable.of_nonneg_of_le (fun _ ↦ by positivity) htele) hst.summable).trans_eq
      hst.tsum_eq
    rw [hsq_sum.tsum_eq_zero_add, Nat.cast_zero, show (1 : ℝ) / ((0 : ℝ) + 1) ^ 2 = 1 by norm_num,
      show (∑' k : ℕ, (1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 1) ^ 2) =
        ∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 2) ^ 2 from tsum_congr fun k ↦ by push_cast; ring_nf]
    linarith
  have hz_le : ‖riemannZeta ((n : ℂ) + 2)‖ ≤ 2 := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by
      simp only [Complex.add_re, Complex.natCast_re, Complex.re_ofNat]
      linarith [Nat.cast_nonneg (α := ℝ) n])]
    have hterm : ∀ k : ℕ,
        ‖(1 : ℂ) / ((k : ℂ) + 1) ^ ((n : ℂ) + 2)‖ ≤ (1 : ℝ) / ((k : ℝ) + 1) ^ 2 := fun k ↦ by
      rw [norm_div, norm_one, show ((k : ℂ) + 1) = (((k : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
      have hrpow : ((k : ℝ) + 1) ^ (2 : ℝ) ≤ ((k : ℝ) + 1) ^ (((n : ℂ) + 2).re) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) k])
          (by simp only [Complex.add_re, Complex.natCast_re, Complex.re_ofNat]
              linarith [Nat.cast_nonneg (α := ℝ) n])
      rw [Real.rpow_two] at hrpow; exact one_div_le_one_div_of_le (by positivity) hrpow
    have hsum := hsq_sum.of_norm_bounded hterm
    exact ((norm_tsum_le_tsum_norm hsum.norm).trans
      (Summable.tsum_le_tsum hterm hsum.norm hsq_sum)).trans hsq_le
  have hden : ‖(n : ℂ) + 2‖ = (n : ℝ) + 2 := by
    rw [show ((n : ℂ) + 2) = (((n : ℝ) + 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [norm_div, hden]
  exact (div_le_one (by positivity)).mpr (hz_le.trans (by linarith [Nat.cast_nonneg (α := ℝ) n]))

private lemma summable_and_norm_zetaLogShift_le (k : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    Summable (fun n : ℕ ↦ ‖riemannZeta (((n + k : ℕ) : ℂ) + 2) / (((n + k : ℕ) : ℂ) + 2) *
        z ^ (n + k + 2)‖) ∧
      ‖∑' n : ℕ, riemannZeta (((n + k : ℕ) : ℂ) + 2) / (((n + k : ℕ) : ℂ) + 2) *
        z ^ (n + k + 2)‖ ≤ 2 * ‖z‖ ^ (k + 2) := by
  have hgeom : Summable (fun n : ℕ ↦ ‖z‖ ^ (k + 2) * (1 / 2 : ℝ) ^ n) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (‖z‖ ^ (k + 2))
  have hterm : ∀ n : ℕ, ‖riemannZeta (((n + k : ℕ) : ℂ) + 2) / (((n + k : ℕ) : ℂ) + 2) *
      z ^ (n + k + 2)‖ ≤ ‖z‖ ^ (k + 2) * (1 / 2 : ℝ) ^ n := fun n ↦ by
    rw [norm_mul, norm_pow, show n + k + 2 = n + (k + 2) by omega, pow_add, mul_comm (‖z‖ ^ n)]
    exact (mul_le_of_le_one_left (by positivity) (norm_riemannZeta_div_add_two_le (n + k))).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz n) (by positivity))
  have hs := hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
  refine ⟨hs, ((norm_tsum_le_tsum_norm hs).trans (Summable.tsum_le_tsum hterm hs hgeom)).trans_eq
    (by rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring)⟩

private lemma norm_zetaLogSeries_le {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖zetaLogSeries z‖ ≤ 2 * ‖z‖ ^ 2 := by
  simpa [zetaLogSeries] using (summable_and_norm_zetaLogShift_le 0 hz).2

private lemma zetaLogSeries_eq_quad_cubic_add_tail {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    zetaLogSeries z = riemannZeta 2 / 2 * z ^ 2 + riemannZeta 3 / 3 * z ^ 3 + zetaLogTail z := by
  have hs : Summable (fun n : ℕ ↦ riemannZeta ((n : ℂ) + 2) / ((n : ℂ) + 2) * z ^ (n + 2)) :=
    (by simpa using (summable_and_norm_zetaLogShift_le 0 hz).1 : Summable _).of_norm
  rw [zetaLogSeries, hs.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hs).tsum_eq_zero_add,
    show (∑' m : ℕ, riemannZeta (((m + 1 + 1 : ℕ) : ℂ) + 2) / (((m + 1 + 1 : ℕ) : ℂ) + 2) *
      z ^ (m + 1 + 1 + 2)) = zetaLogTail z from tsum_congr fun m ↦ by
        rw [show (((m + 1 + 1 : ℕ) : ℂ) + 2) = (m : ℂ) + 4 by push_cast; ring,
          show m + 1 + 1 + 2 = m + 4 by omega]]
  push_cast; ring_nf
private lemma norm_zetaLogTail_le {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖zetaLogTail z‖ ≤ 2 * ‖z‖ ^ 4 := by
  have h := (summable_and_norm_zetaLogShift_le 2 hz).2
  rwa [show (∑' n : ℕ, riemannZeta (((n + 2 : ℕ) : ℂ) + 2) / (((n + 2 : ℕ) : ℂ) + 2) *
      z ^ (n + 2 + 2)) = zetaLogTail z from tsum_congr fun m ↦ by
        rw [show (((m + 2 : ℕ) : ℂ) + 2) = (m : ℂ) + 4 by push_cast; ring]] at h
private lemma norm_zetaLogDiff_le {z : ℂ} (hz : ‖z‖ ≤ 1 / 4) :
    ‖zetaLogDiff z‖ ≤ 12 * ‖z‖ ^ 2 := by
  have hz_half : ‖z‖ ≤ 1 / 2 := hz.trans (by norm_num)
  have h2z_half : ‖2 * z‖ ≤ 1 / 2 := by rw [norm_mul, Complex.norm_ofNat]; linarith
  refine (norm_sub_le _ _).trans ?_; rw [norm_mul, Complex.norm_ofNat]
  refine (add_le_add (mul_le_mul_of_nonneg_left (norm_zetaLogSeries_le hz_half) zero_le_two)
    (norm_zetaLogSeries_le h2z_half)).trans_eq (by rw [norm_mul, Complex.norm_ofNat]; ring)
private lemma norm_zetaLogTailDiff_le {z : ℂ} (hz : ‖z‖ ≤ 1 / 4) :
    ‖zetaLogTailDiff z‖ ≤ 36 * ‖z‖ ^ 4 := by
  have hz_half : ‖z‖ ≤ 1 / 2 := hz.trans (by norm_num)
  have h2z_half : ‖2 * z‖ ≤ 1 / 2 := by rw [norm_mul, Complex.norm_ofNat]; linarith
  refine (norm_sub_le _ _).trans ?_; rw [norm_mul, Complex.norm_ofNat]
  refine (add_le_add (mul_le_mul_of_nonneg_left (norm_zetaLogTail_le hz_half) zero_le_two)
    (norm_zetaLogTail_le h2z_half)).trans_eq (by rw [norm_mul, Complex.norm_ofNat]; ring)
private lemma zetaLogDiff_eq_quad_cubic_add_tail {z : ℂ} (hz : ‖z‖ ≤ 1 / 4) :
    zetaLogDiff z = -riemannZeta 2 * z ^ 2 - 2 * riemannZeta 3 * z ^ 3 + zetaLogTailDiff z := by
  have hz_half : ‖z‖ ≤ 1 / 2 := hz.trans (by norm_num)
  have h2z_half : ‖2 * z‖ ≤ 1 / 2 := by rw [norm_mul, Complex.norm_ofNat]; linarith
  dsimp only [zetaLogDiff, zetaLogTailDiff]
  rw [zetaLogSeries_eq_quad_cubic_add_tail hz_half,
    zetaLogSeries_eq_quad_cubic_add_tail h2z_half]; ring

private lemma gamma_one_sub_sq_div_eq_exp {z : ℂ} (hz : ‖z‖ ≤ 1 / 4) :
    Complex.Gamma (1 - z) ^ 2 / Complex.Gamma (1 - 2 * z) = Complex.exp (zetaLogDiff z) := by
  have hz1 : ‖z‖ < 1 := hz.trans_lt (by norm_num)
  have hz2 : ‖2 * z‖ < 1 := by rw [norm_mul, Complex.norm_ofNat]; linarith
  rw [Complex.Gamma_one_sub_eq_exp_tsum_riemannZeta hz1,
    Complex.Gamma_one_sub_eq_exp_tsum_riemannZeta hz2, ← zetaLogSeries, ← zetaLogSeries,
    sq, ← Complex.exp_add, ← Complex.exp_sub, zetaLogDiff]
  congr 1; ring

private lemma gamma_one_sub_two_div_sq_eq_exp {z : ℂ} (hz : ‖z‖ ≤ 1 / 4) :
    Complex.Gamma (1 - 2 * z) / Complex.Gamma (1 - z) ^ 2 = Complex.exp (-zetaLogDiff z) := by
  rw [← inv_div, gamma_one_sub_sq_div_eq_exp hz, ← Complex.exp_neg]

private lemma gamma_one_add_two_div_sq_eq_exp {z : ℂ} (hz : ‖z‖ ≤ 1 / 4) :
    Complex.Gamma (1 + 2 * z) / Complex.Gamma (1 + z) ^ 2 = Complex.exp (-zetaLogDiff (-z)) := by
  have hz1 : ‖z‖ < 1 := hz.trans_lt (by norm_num)
  have hz2 : ‖2 * z‖ < 1 := by rw [norm_mul, Complex.norm_ofNat]; linarith
  have hneg_sum : ∀ w : ℂ,
      (∑' n : ℕ, (-1 : ℂ) ^ (n + 1) * riemannZeta ((n : ℂ) + 2) / ((n : ℂ) + 2) * w ^ (n + 2)) =
        -zetaLogSeries (-w) := fun w ↦ by
    rw [zetaLogSeries, ← tsum_neg]
    refine tsum_congr fun n ↦ ?_
    rw [neg_eq_neg_one_mul w, mul_pow, pow_succ (-1 : ℂ) (n + 1)]; ring
  have hG : ∀ {w : ℂ}, ‖w‖ < 1 → Complex.Gamma (1 + w) =
      Complex.exp (-(Real.eulerMascheroniConstant * w) + zetaLogSeries (-w)) := fun {w} hw ↦ by
    have hinv := congrArg Inv.inv (Complex.inv_exp_mul_Gamma_one_add_eq_exp_tsum_riemannZeta hw)
    rw [hneg_sum w, inv_inv, ← Complex.exp_neg, neg_neg] at hinv
    calc
      Complex.Gamma (1 + w) = (Complex.exp (Real.eulerMascheroniConstant * w))⁻¹ *
          (Complex.exp (Real.eulerMascheroniConstant * w) * Complex.Gamma (1 + w)) :=
        (inv_mul_cancel_left₀ (Complex.exp_ne_zero _) _).symm
      _ = Complex.exp (-(Real.eulerMascheroniConstant * w) + zetaLogSeries (-w)) := by
        rw [← Complex.exp_neg, hinv, Complex.exp_add]
  rw [hG hz2, hG hz1, sq, ← Complex.exp_add, ← Complex.exp_sub, zetaLogDiff]
  rw [show (-(2 * z) : ℂ) = 2 * (-z) by ring]; congr 1; ring

/-! ### Section 1: Zeta and Gamma small-argument expansions -/

/-- Laurent expansion of the real Riemann zeta function near $1^+$:
$\mathrm{Re}\,\zeta(1 + \sigma) - (\sigma^{-1} + \gamma) = O(\sigma)$ as $\sigma \to 0^+$. -/
theorem riemannZeta_one_add_re_sub_inv_sub_euler_isBigO :
    (fun σ : ℝ ↦ (riemannZeta (1 + σ : ℂ)).re - (σ⁻¹ + Real.eulerMascheroniConstant))
      =O[𝓝[>] (0 : ℝ)] id := by
  let g : ℝ → ℝ := fun σ ↦ (riemannZeta₀ (1 + (σ : ℂ))).re
  have hg_diff : DifferentiableAt ℝ g 0 := by
    have h1 : Differentiable ℝ (fun σ : ℝ ↦ (1 : ℂ) + (σ : ℂ)) :=
      (differentiable_const (1 : ℂ)).add Complex.ofRealCLM.differentiable
    exact (Complex.reCLM.differentiable.comp
      ((differentiable_riemannZeta₀.restrictScalars ℝ).comp h1)).differentiableAt
  have hg0 : g 0 = Real.eulerMascheroniConstant := by simp [g, riemannZeta₀_one]
  have hbig : (fun σ : ℝ ↦ g σ - g 0) =O[𝓝[>] (0 : ℝ)] id :=
    (hg_diff.isBigO_sub.mono nhdsWithin_le_nhds).congr' EventuallyEq.rfl
      (Eventually.of_forall fun σ ↦ sub_zero σ)
  refine hbig.congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  have hne : (1 : ℂ) + (σ : ℂ) ≠ 1 := fun h ↦ by
    have hre := congrArg Complex.re h; simp at hre; linarith [show 0 < σ from hσ]
  have hre := congrArg Complex.re (riemannZeta_eq_inv_sub_add hne)
  rw [add_sub_cancel_left, ← Complex.ofReal_inv, Complex.add_re, Complex.ofReal_re] at hre
  rw [hre, hg0]; dsimp only [g]; ring

/-- Small-argument quadratic expansion of the Sibuya overlap Gamma ratio:
$\Gamma(1 - 2\sigma) / \Gamma(1 - \sigma)^2 - 1 = O(\sigma^2)$ as $\sigma \to 0$. -/
theorem gamma_ratio_sub_one_isBigO :
    (fun σ : ℝ ↦ Real.Gamma (1 - 2 * σ) / Real.Gamma (1 - σ) ^ 2 - 1)
      =O[𝓝 (0 : ℝ)] (fun σ ↦ σ ^ 2) := by
  rw [isBigO_iff']
  refine ⟨24, by norm_num, ?_⟩
  filter_upwards [Ioo_mem_nhds (by norm_num : -(1 / 4 : ℝ) < 0)
    (by norm_num : (0 : ℝ) < 1 / 4)] with σ hσ
  have hσ_abs : |σ| ≤ 1 / 4 := abs_le.mpr ⟨by linarith [hσ.1], hσ.2.le⟩
  let z : ℂ := (σ : ℂ)
  have hz : ‖z‖ ≤ 1 / 4 := by simpa [z, Complex.norm_real] using hσ_abs
  have hw_le : ‖-zetaLogDiff z‖ ≤ 12 * σ ^ 2 := by
    rw [norm_neg]; exact (norm_zetaLogDiff_le hz).trans_eq (by simp [z, Complex.norm_real])
  have hw1 : ‖-zetaLogDiff z‖ ≤ 1 := by
    have hsq : σ ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := sq_le_sq.mpr (by simpa [abs_of_pos] using hσ_abs)
    linarith
  have hcast : (((Real.Gamma (1 - 2 * σ) / Real.Gamma (1 - σ) ^ 2 - 1 : ℝ) : ℂ)) =
      Complex.exp (-zetaLogDiff z) - 1 := by
    have hG := gamma_one_sub_two_div_sq_eq_exp hz
    rw [show (1 : ℂ) - 2 * z = ((1 - 2 * σ : ℝ) : ℂ) by simp [z],
      show (1 : ℂ) - z = ((1 - σ : ℝ) : ℂ) by simp [z],
      Complex.Gamma_ofReal, Complex.Gamma_ofReal] at hG
    push_cast; rw [← hG]
  rw [← Complex.norm_real, hcast, Real.norm_of_nonneg (sq_nonneg σ)]
  exact (Complex.norm_exp_sub_one_le hw1).trans (by linarith)

/-! ### Section 2: Asymptotics of `simpleBound`, `critCOriented`, and `critC` -/

private lemma isBigO_pow_succ_nhdsGT_zero (n : ℕ) :
    (fun σ : ℝ ↦ σ ^ (n + 1)) =O[𝓝[>] (0 : ℝ)] (fun σ ↦ σ ^ n) := by
  rw [isBigO_iff']; refine ⟨1, zero_lt_one, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with σ hσ
  rw [Real.norm_of_nonneg (pow_nonneg hσ.1.le _), Real.norm_of_nonneg (pow_nonneg hσ.1.le _),
    pow_succ, one_mul]
  exact mul_le_of_le_one_right (pow_nonneg hσ.1.le n) hσ.2.le

private lemma isBigO_id_one_nhdsGT_zero : id =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) :=
  (isBigO_pow_succ_nhdsGT_zero 0).congr'
    (Eventually.of_forall fun σ ↦ pow_one σ) (Eventually.of_forall fun σ ↦ pow_zero σ)

private lemma isBigO_sq_id_nhdsGT_zero : (fun σ : ℝ ↦ σ ^ 2) =O[𝓝[>] (0 : ℝ)] id :=
  (isBigO_pow_succ_nhdsGT_zero 1).congr' EventuallyEq.rfl (Eventually.of_forall fun σ ↦ pow_one σ)

/-- Cubic-remainder expansion of the simplified upper bound as $\sigma \to 0^+$:
$\mathrm{simpleBound}(\sigma) = \sigma + \gamma \sigma^2 + O(\sigma^3)$. -/
theorem simpleBound_isBigO :
    (fun σ : ℝ ↦ simpleBound σ - (σ + Real.eulerMascheroniConstant * σ ^ 2))
      =O[𝓝[>] (0 : ℝ)] (fun σ ↦ σ ^ 3) := by
  let γ : ℝ := Real.eulerMascheroniConstant
  let rZ : ℝ → ℝ := fun σ ↦ (riemannZeta (1 + σ : ℂ)).re - (σ⁻¹ + γ)
  let W : ℝ → ℝ := fun σ ↦ Real.Gamma (1 - 2 * σ) / Real.Gamma (1 - σ) ^ 2
  let rW : ℝ → ℝ := fun σ ↦ W σ - 1
  have hrZ : rZ =O[𝓝[>] (0 : ℝ)] id := riemannZeta_one_add_re_sub_inv_sub_euler_isBigO
  have hrW : rW =O[𝓝[>] (0 : ℝ)] (fun σ ↦ σ ^ 2) :=
    gamma_ratio_sub_one_isBigO.mono nhdsWithin_le_nhds
  have hrW_one : rW =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) :=
    hrW.trans (isBigO_sq_id_nhdsGT_zero.trans isBigO_id_one_nhdsGT_zero)
  have hW_one : W =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) :=
    ((isBigO_refl (fun _ : ℝ ↦ (1 : ℝ)) (𝓝[>] (0 : ℝ))).add hrW_one).congr'
      (Eventually.of_forall fun σ ↦ by simp [rW]) EventuallyEq.rfl
  have h1_plus : (fun σ : ℝ ↦ 1 + γ * σ) =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) :=
    (isBigO_refl (fun _ : ℝ ↦ (1 : ℝ)) (𝓝[>] (0 : ℝ))).add
      (((isBigO_refl id (𝓝[>] (0 : ℝ))).const_mul_left γ).trans isBigO_id_one_nhdsGT_zero)
  have hterm1 : (fun σ : ℝ ↦ (1 + γ * σ) * (σ * rW σ)) =O[𝓝[>] (0 : ℝ)] (fun σ ↦ σ ^ 3) := by
    have hsrW : (fun σ : ℝ ↦ σ * rW σ) =O[𝓝[>] (0 : ℝ)] (fun σ ↦ σ ^ 3) :=
      ((isBigO_refl (fun σ : ℝ ↦ σ) (𝓝[>] (0 : ℝ))).mul hrW).congr' EventuallyEq.rfl
        (Eventually.of_forall fun σ ↦ by ring)
    exact (h1_plus.mul hsrW).congr' EventuallyEq.rfl (Eventually.of_forall fun _ ↦ one_mul _)
  have hterm2 : (fun σ : ℝ ↦ W σ * (σ ^ 2 * rZ σ)) =O[𝓝[>] (0 : ℝ)] (fun σ ↦ σ ^ 3) := by
    have hs2rZ : (fun σ : ℝ ↦ σ ^ 2 * rZ σ) =O[𝓝[>] (0 : ℝ)] (fun σ ↦ σ ^ 3) :=
      ((isBigO_refl (fun σ : ℝ ↦ σ ^ 2) (𝓝[>] (0 : ℝ))).mul hrZ).congr' EventuallyEq.rfl
        (Eventually.of_forall fun σ ↦ by simp [id_eq]; ring)
    exact (hW_one.mul hs2rZ).congr' EventuallyEq.rfl (Eventually.of_forall fun _ ↦ one_mul _)
  refine (hterm1.add hterm2).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  have hσ_ne : σ ≠ 0 := ne_of_gt hσ
  have hZ : (riemannZeta (1 + σ : ℂ)).re = σ⁻¹ + γ + rZ σ := by simp [rZ]
  have hW_eq : W σ = 1 + rW σ := by simp [rW]
  rw [simpleBound_def, hZ]
  change (1 + γ * σ) * (σ * rW σ) + W σ * (σ ^ 2 * rZ σ) =
    σ ^ 2 * (σ⁻¹ + γ + rZ σ) * W σ - (σ + γ * σ ^ 2)
  have hs2 : σ ^ 2 * (σ⁻¹ + γ + rZ σ) = σ + γ * σ ^ 2 + σ ^ 2 * rZ σ := by field_simp [hσ_ne]
  rw [hs2, hW_eq]; ring

/-- Quadratic-remainder expansion $\mathrm{simpleBound}(\sigma) - \sigma = O(\sigma^2)$ as
$\sigma \to 0^+$. -/
theorem simpleBound_sub_sigma_isBigO :
    (fun σ : ℝ ↦ simpleBound σ - σ) =O[𝓝[>] (0 : ℝ)] (fun σ ↦ σ ^ 2) := by
  have h1 := simpleBound_isBigO.trans (isBigO_pow_succ_nhdsGT_zero 2)
  have h2 := (isBigO_refl (fun σ : ℝ ↦ σ ^ 2) (𝓝[>] (0 : ℝ))).const_mul_left
    Real.eulerMascheroniConstant
  exact (h1.add h2).congr' (Eventually.of_forall fun σ ↦ by ring) EventuallyEq.rfl

/-- Expansion $\mathrm{Re}\,\zeta(1 + \sigma) \cdot \mathrm{simpleBound}(\sigma) =
1 + 2\gamma\sigma + O(\sigma^2)$ as $\sigma \to 0^+$. -/
theorem mul_zeta_simpleBound_isBigO :
    (fun σ : ℝ ↦ (riemannZeta (1 + σ : ℂ)).re * simpleBound σ -
      (1 + 2 * Real.eulerMascheroniConstant * σ)) =O[𝓝[>] (0 : ℝ)] (fun σ ↦ σ ^ 2) := by
  let γ : ℝ := Real.eulerMascheroniConstant
  let rZ : ℝ → ℝ := fun σ ↦ (riemannZeta (1 + σ : ℂ)).re - (σ⁻¹ + γ)
  let rW : ℝ → ℝ := fun σ ↦ Real.Gamma (1 - 2 * σ) / Real.Gamma (1 - σ) ^ 2 - 1
  let u : ℝ → ℝ := fun σ ↦ γ * σ + σ * rZ σ
  have hrZ : rZ =O[𝓝[>] (0 : ℝ)] id := riemannZeta_one_add_re_sub_inv_sub_euler_isBigO
  have hrW : rW =O[𝓝[>] (0 : ℝ)] (fun σ ↦ σ ^ 2) :=
    gamma_ratio_sub_one_isBigO.mono nhdsWithin_le_nhds
  have hsrZ : (fun σ : ℝ ↦ σ * rZ σ) =O[𝓝[>] (0 : ℝ)] (fun σ ↦ σ ^ 2) :=
    ((isBigO_refl id (𝓝[>] (0 : ℝ))).mul hrZ).congr' EventuallyEq.rfl
      (Eventually.of_forall fun σ ↦ by simp [id_eq]; ring)
  have hu_id : u =O[𝓝[>] (0 : ℝ)] id :=
    ((isBigO_refl id (𝓝[>] (0 : ℝ))).const_mul_left γ).add (hsrZ.trans isBigO_sq_id_nhdsGT_zero)
  have hu_sq : (fun σ : ℝ ↦ u σ ^ 2) =O[𝓝[>] (0 : ℝ)] (fun σ ↦ σ ^ 2) :=
    (hu_id.mul hu_id).congr' (Eventually.of_forall fun σ ↦ by ring)
      (Eventually.of_forall fun σ ↦ by simp [id_eq]; ring)
  have hsq_rem : (fun σ : ℝ ↦ 2 * (σ * rZ σ) + u σ ^ 2) =O[𝓝[>] (0 : ℝ)] (fun σ ↦ σ ^ 2) :=
    (hsrZ.const_mul_left 2).add hu_sq
  have h1u_one : (fun σ : ℝ ↦ (1 + u σ) ^ 2) =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) := by
    have h1u : (fun σ : ℝ ↦ 1 + u σ) =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) :=
      (isBigO_refl (fun _ : ℝ ↦ (1 : ℝ)) (𝓝[>] (0 : ℝ))).add
        (hu_id.trans isBigO_id_one_nhdsGT_zero)
    exact (h1u.mul h1u).congr' (Eventually.of_forall fun σ ↦ by ring)
      (Eventually.of_forall fun _ ↦ one_mul 1)
  have hprod_rW : (fun σ : ℝ ↦ (1 + u σ) ^ 2 * rW σ) =O[𝓝[>] (0 : ℝ)] (fun σ ↦ σ ^ 2) :=
    (h1u_one.mul hrW).congr' EventuallyEq.rfl (Eventually.of_forall fun _ ↦ one_mul _)
  refine (hsq_rem.add hprod_rW).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  have hσ_ne : σ ≠ 0 := ne_of_gt hσ
  have hZ : (riemannZeta (1 + σ : ℂ)).re = σ⁻¹ + γ + rZ σ := by simp [rZ]
  have hW : Real.Gamma (1 - 2 * σ) / Real.Gamma (1 - σ) ^ 2 = 1 + rW σ := by simp [rW]
  dsimp only [Pi.add_apply, u]; rw [simpleBound_def, hZ, hW]; field_simp [hσ_ne]; ring

/-- First-moment product lower bound $1 \le \mathrm{Re}\,\zeta(1 + \sigma) \cdot
C_{\mathrm{or}}(\sigma)$ for all $\sigma > 0$. -/
theorem one_le_zeta_mul_critCOriented {σ : ℝ} (hσ : 0 < σ) :
    1 ≤ (riemannZeta (1 + σ : ℂ)).re * critCOriented σ := by
  have hz := riemannZeta_one_add_re_pos hσ
  exact (mul_inv_cancel₀ hz.ne').symm.trans_le
    (mul_le_mul_of_nonneg_left (critCOriented_ge_inv_zeta hσ) hz.le)

/-- First-moment product lower bound $1 / 2 \le \mathrm{Re}\,\zeta(1 + \sigma) \cdot C_c(\sigma)$
for all $\sigma > 0$. -/
theorem one_half_le_zeta_mul_critC {σ : ℝ} (hσ : 0 < σ) :
    1 / 2 ≤ (riemannZeta (1 + σ : ℂ)).re * critC σ := by
  have hz := riemannZeta_one_add_re_pos hσ
  have hinv : (1 / 2 : ℝ) = (riemannZeta (1 + σ : ℂ)).re * (2 * (riemannZeta (1 + σ : ℂ)).re)⁻¹ :=
    by field_simp [hz.ne']
  exact hinv.trans_le (mul_le_mul_of_nonneg_left (critC_ge_inv_two_mul_zeta hσ) hz.le)

/-- Two-sided small-$\sigma$ asymptotic sandwich for the oriented critical threshold:
$1 \le \mathrm{Re}\,\zeta(1 + \sigma)\,C_{\mathrm{or}}(\sigma) \le 1 + 2\gamma\sigma + K\sigma^2$
eventually as $\sigma \to 0^+$. -/
theorem zeta_mul_critCOriented_asymp :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ σ : ℝ in 𝓝[>] (0 : ℝ),
      1 ≤ (riemannZeta (1 + σ : ℂ)).re * critCOriented σ ∧
        (riemannZeta (1 + σ : ℂ)).re * critCOriented σ ≤
          1 + 2 * Real.eulerMascheroniConstant * σ + K * σ ^ 2 := by
  obtain ⟨K, hK, hbig⟩ := isBigO_iff'.mp mul_zeta_simpleBound_isBigO
  refine ⟨K, hK, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2), hbig] with σ hσ hKσ
  have hσ1 : σ < 1 := by linarith [hσ.2]
  have hcor_le : critCOriented σ ≤ simpleBound σ :=
    ((critC_le_critCOriented_le_cU hσ.1 hσ1).2.trans (cU_le_cCf hσ.1 hσ1)).trans
      (cCf_le_simpleBound hσ.1 hσ.2)
  have hmul_le := mul_le_mul_of_nonneg_left hcor_le (riemannZeta_one_add_re_pos hσ.1).le
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg σ)] at hKσ
  exact ⟨one_le_zeta_mul_critCOriented hσ.1, by linarith [(abs_le.mp hKσ).2, hmul_le]⟩

/-- Two-sided small-$\sigma$ asymptotic sandwich for the unoriented critical threshold:
$1 / 2 \le \mathrm{Re}\,\zeta(1 + \sigma)\,C_c(\sigma) \le 1 + 2\gamma\sigma + K\sigma^2$
eventually as $\sigma \to 0^+$. -/
theorem zeta_mul_critC_asymp :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ σ : ℝ in 𝓝[>] (0 : ℝ),
      1 / 2 ≤ (riemannZeta (1 + σ : ℂ)).re * critC σ ∧
        (riemannZeta (1 + σ : ℂ)).re * critC σ ≤
          1 + 2 * Real.eulerMascheroniConstant * σ + K * σ ^ 2 := by
  obtain ⟨K, hK, hbig⟩ := zeta_mul_critCOriented_asymp
  refine ⟨K, hK, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hbig] with σ hσ hcor
  have hz := riemannZeta_one_add_re_pos hσ
  exact ⟨one_half_le_zeta_mul_critC hσ,
    (mul_le_mul_of_nonneg_left (critC_le_critCOriented σ) hz.le).trans hcor.2⟩

/-- Sharp small-$\sigma$ limit $\lim_{\sigma \to 0^+} \mathrm{Re}\,\zeta(1 + \sigma)\,
C_{\mathrm{or}}(\sigma) = 1$. -/
theorem tendsto_zeta_mul_critCOriented :
    Tendsto (fun σ : ℝ ↦ (riemannZeta (1 + σ : ℂ)).re * critCOriented σ)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  obtain ⟨K, _, hbig⟩ := zeta_mul_critCOriented_asymp
  have hupper : Tendsto (fun σ : ℝ ↦ 1 + 2 * Real.eulerMascheroniConstant * σ + K * σ ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hcont : Continuous (fun σ : ℝ ↦ 1 + 2 * Real.eulerMascheroniConstant * σ + K * σ ^ 2) :=
      by fun_prop
    have hlim := (hcont.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rwa [show (1 : ℝ) + 2 * Real.eulerMascheroniConstant * 0 + K * 0 ^ 2 = 1 by ring] at hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (hbig.mono fun _ h ↦ h.1) (hbig.mono fun _ h ↦ h.2)

private lemma inv_riemannZeta_one_add_re_sub_sigma_isBigO :
    (fun σ : ℝ ↦ (riemannZeta (1 + σ : ℂ)).re⁻¹ - σ) =O[𝓝[>] (0 : ℝ)] (fun σ ↦ σ ^ 2) := by
  let γ : ℝ := Real.eulerMascheroniConstant
  let rZ : ℝ → ℝ := fun σ ↦ (riemannZeta (1 + σ : ℂ)).re - (σ⁻¹ + γ)
  have hrZ_one : rZ =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) :=
    riemannZeta_one_add_re_sub_inv_sub_euler_isBigO.trans isBigO_id_one_nhdsGT_zero
  obtain ⟨M, hM, hMbnd⟩ := isBigO_iff'.mp hrZ_one
  rw [isBigO_iff']; refine ⟨2 * (|γ| + M) + 1, by positivity, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / (2 * (|γ| + M) + 1)),
    hMbnd] with σ hσ hrZσ
  rw [Real.norm_eq_abs, norm_one, mul_one] at hrZσ
  have hσ_pos : 0 < σ := hσ.1
  have hZ_pos : 0 < (riemannZeta (1 + σ : ℂ)).re := riemannZeta_one_add_re_pos hσ_pos
  have hZ_eq : (riemannZeta (1 + σ : ℂ)).re = σ⁻¹ + γ + rZ σ := by simp [rZ]
  have hγrZ : |γ + rZ σ| ≤ |γ| + M := (abs_add_le γ (rZ σ)).trans (by linarith)
  have hprod_lt : σ * |γ + rZ σ| < 1 / 2 := by
    have hlt1 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (|γ| + M) + 1)).mp hσ.2
    linarith [mul_le_mul_of_nonneg_left hγrZ hσ_pos.le]
  have hsZ_ge : 1 / 2 ≤ σ * (riemannZeta (1 + σ : ℂ)).re := by
    have hsZ : σ * (riemannZeta (1 + σ : ℂ)).re = 1 + σ * (γ + rZ σ) := by
      rw [hZ_eq]; field_simp [hσ_pos.ne']; ring
    rw [hsZ]; nlinarith [neg_abs_le (γ + rZ σ), hσ_pos, hprod_lt]
  have hid : (riemannZeta (1 + σ : ℂ)).re⁻¹ - σ =
      -(σ ^ 2 * (γ + rZ σ)) / (σ * (riemannZeta (1 + σ : ℂ)).re) := by
    have hZ_ne : (riemannZeta (1 + σ : ℂ)).re ≠ 0 := hZ_pos.ne'
    have h1 : 1 - σ * (riemannZeta (1 + σ : ℂ)).re = -(σ * (γ + rZ σ)) := by
      rw [hZ_eq]; field_simp [hσ_pos.ne']; ring
    rw [show (riemannZeta (1 + σ : ℂ)).re⁻¹ - σ =
      (1 - σ * (riemannZeta (1 + σ : ℂ)).re) / (riemannZeta (1 + σ : ℂ)).re by field_simp [hZ_ne],
      h1]
    field_simp [hσ_pos.ne', hZ_ne]
  rw [hid, Real.norm_eq_abs, abs_div, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg σ),
    abs_of_pos (mul_pos hσ_pos hZ_pos), Real.norm_of_nonneg (sq_nonneg σ)]
  have hdiv := div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg σ) (abs_nonneg (γ + rZ σ)))
    (by norm_num) hsZ_ge
  nlinarith [sq_nonneg σ]

/-- Small-$\sigma$ expansion of the oriented critical threshold:
$C_{\mathrm{or}}(\sigma) - \sigma = O(\sigma^2)$ as $\sigma \to 0^+$. -/
theorem critCOriented_sub_sigma_isBigO :
    (fun σ : ℝ ↦ critCOriented σ - σ) =O[𝓝[>] (0 : ℝ)] (fun σ ↦ σ ^ 2) := by
  obtain ⟨K₁, hK₁, hb₁⟩ := isBigO_iff'.mp inv_riemannZeta_one_add_re_sub_sigma_isBigO
  obtain ⟨K₂, hK₂, hb₂⟩ := isBigO_iff'.mp simpleBound_sub_sigma_isBigO
  rw [isBigO_iff']; refine ⟨K₁ + K₂, add_pos hK₁ hK₂, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2), hb₁, hb₂] with σ hσ h₁ h₂
  have hσ1 : σ < 1 := by linarith [hσ.2]
  have hlow := sub_le_sub_right (critCOriented_ge_inv_zeta hσ.1) σ
  have hhigh := sub_le_sub_right (((critC_le_critCOriented_le_cU hσ.1 hσ1).2.trans
    (cU_le_cCf hσ.1 hσ1)).trans (cCf_le_simpleBound hσ.1 hσ.2)) σ
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg σ)] at h₁ h₂ ⊢
  exact abs_le.mpr ⟨by linarith [(abs_le.mp h₁).1, hlow, mul_nonneg hK₂.le (sq_nonneg σ)],
    by linarith [(abs_le.mp h₂).2, hhigh, mul_nonneg hK₁.le (sq_nonneg σ)]⟩

/-- Asymptotic equivalence $\lim_{\sigma \to 0^+} C_{\mathrm{or}}(\sigma) / \sigma = 1$. -/
theorem tendsto_critCOriented_div_self :
    Tendsto (fun σ : ℝ ↦ critCOriented σ / σ) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  obtain ⟨K, hK, hb⟩ := isBigO_iff'.mp critCOriented_sub_sigma_isBigO
  have hzero : Tendsto (fun σ : ℝ ↦ critCOriented σ / σ - 1) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    filter_upwards [Ioo_mem_nhdsGT (div_pos hε hK), hb] with σ hσ hKσ
    rw [Real.dist_eq, sub_zero, show critCOriented σ / σ - 1 = (critCOriented σ - σ) / σ by
        field_simp [hσ.1.ne'], abs_div, abs_of_pos hσ.1]
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg σ)] at hKσ
    have hdiv : |critCOriented σ - σ| / σ ≤ K * σ := (div_le_iff₀ hσ.1).mpr (by linarith)
    exact hdiv.trans_lt (by rw [mul_comm, ← lt_div_iff₀ hK]; exact hσ.2)
  simpa using hzero.add_const (1 : ℝ)

/-- Small-$\sigma$ ratio window for the unoriented critical threshold:
$1 / 2 - O(\sigma) \le C_c(\sigma) / \sigma \le 1 + O(\sigma)$ as $\sigma \to 0^+$. -/
theorem critC_div_self_asymp :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ σ : ℝ in 𝓝[>] (0 : ℝ),
      1 / 2 - K * σ ≤ critC σ / σ ∧ critC σ / σ ≤ 1 + K * σ := by
  obtain ⟨K₁, hK₁, hb₁⟩ := isBigO_iff'.mp inv_riemannZeta_one_add_re_sub_sigma_isBigO
  obtain ⟨K₂, hK₂, hb₂⟩ := isBigO_iff'.mp critCOriented_sub_sigma_isBigO
  refine ⟨max K₁ K₂, lt_max_of_lt_left hK₁, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hb₁, hb₂] with σ hσ h₁ h₂
  have hσ_pos : 0 < σ := hσ
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg σ)] at h₁ h₂
  constructor
  · have hge := div_le_div_of_nonneg_right (critC_ge_inv_two_mul_zeta hσ_pos) hσ_pos.le
    have hd : 1 - K₁ * σ ≤ (riemannZeta (1 + σ : ℂ)).re⁻¹ / σ :=
      (le_div_iff₀ hσ_pos).mpr (by linarith [(abs_le.mp h₁).1])
    have hdiv : 1 / 2 - (K₁ / 2) * σ ≤ (2 * (riemannZeta (1 + σ : ℂ)).re)⁻¹ / σ := by
      rw [mul_inv, show (2 : ℝ)⁻¹ * (riemannZeta (1 + σ : ℂ)).re⁻¹ / σ =
        (1 / 2) * ((riemannZeta (1 + σ : ℂ)).re⁻¹ / σ) by ring]
      linarith
    linarith [mul_le_mul_of_nonneg_right (by linarith [le_max_left K₁ K₂] : K₁ / 2 ≤ max K₁ K₂)
      hσ_pos.le]
  · have hle := div_le_div_of_nonneg_right (critC_le_critCOriented σ) hσ_pos.le
    have hd : critCOriented σ / σ ≤ 1 + K₂ * σ :=
      (div_le_iff₀ hσ_pos).mpr (by linarith [(abs_le.mp h₂).2])
    linarith [mul_le_mul_of_nonneg_right (le_max_right K₁ K₂) hσ_pos.le]

/-! ### Section 3: Third-order Gamma expansion for `1 - sibuyaDenom` -/

/-- Third-order small-$\alpha$ expansion of one minus the Sibuya denominator:
$1 - \mathrm{sibuyaDenom}(\alpha) = 4\,\mathrm{Re}\,\zeta(3)\,\alpha^3 + O(\alpha^4)$ as
$\alpha \to 0$. -/
theorem one_sub_sibuyaDenom_isBigO :
    (fun α : ℝ ↦ 1 - sibuyaDenom α - 4 * (riemannZeta (3 : ℂ)).re * α ^ 3)
      =O[𝓝 (0 : ℝ)] (fun α ↦ α ^ 4) := by
  rw [isBigO_iff']; refine ⟨360, by norm_num, ?_⟩
  filter_upwards [Ioo_mem_nhds (by norm_num : -(1 / 4 : ℝ) < 0)
    (by norm_num : (0 : ℝ) < 1 / 4)] with α hα
  have hα_abs : |α| ≤ 1 / 4 := abs_le.mpr ⟨by linarith [hα.1], hα.2.le⟩
  let z : ℂ := (α : ℂ)
  have hz : ‖z‖ ≤ 1 / 4 := by simpa [z, Complex.norm_real] using hα_abs
  have hnz : ‖-z‖ ≤ 1 / 4 := by simpa using hz
  let U : ℂ := zetaLogDiff z
  let V : ℂ := -zetaLogDiff (-z)
  let E₁ : ℂ := zetaLogTailDiff z
  let E₂ : ℂ := -zetaLogTailDiff (-z)
  have hnz_sq : ‖z‖ ^ 2 = α ^ 2 := by simp [z, Complex.norm_real]
  have hnz_pow4 : ‖z‖ ^ 4 = α ^ 4 := by nlinarith [hnz_sq]
  have hU_norm : ‖U‖ ≤ 12 * α ^ 2 := (norm_zetaLogDiff_le hz).trans_eq (by rw [hnz_sq])
  have hV_norm : ‖V‖ ≤ 12 * α ^ 2 :=
    (norm_neg _).trans_le ((norm_zetaLogDiff_le hnz).trans_eq (by rw [norm_neg, hnz_sq]))
  have hα_sq_le : α ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := sq_le_sq.mpr (by simpa [abs_of_pos] using hα_abs)
  have hU1 : ‖U‖ ≤ 1 := by linarith
  have hV1 : ‖V‖ ≤ 1 := by linarith
  have hE₁_norm : ‖E₁‖ ≤ 36 * α ^ 4 := (norm_zetaLogTailDiff_le hz).trans_eq (by rw [hnz_pow4])
  have hE₂_norm : ‖E₂‖ ≤ 36 * α ^ 4 :=
    (norm_neg _).trans_le ((norm_zetaLogTailDiff_le hnz).trans_eq (by rw [norm_neg, hnz_pow4]))
  have hUV_sum : U + V = -4 * riemannZeta (3 : ℂ) * z ^ 3 + E₁ + E₂ := by
    dsimp only [U, V, E₁, E₂]
    rw [zetaLogDiff_eq_quad_cubic_add_tail hz, zetaLogDiff_eq_quad_cubic_add_tail hnz]; ring
  have hD_cast : ((sibuyaDenom α : ℂ)) = Complex.exp U + Complex.exp V - 1 := by
    have h1 := gamma_one_sub_sq_div_eq_exp hz
    have h2 := gamma_one_add_two_div_sq_eq_exp hz
    rw [show (1 : ℂ) - z = ((1 - α : ℝ) : ℂ) by simp [z],
      show (1 : ℂ) - 2 * z = ((1 - 2 * α : ℝ) : ℂ) by simp [z],
      Complex.Gamma_ofReal, Complex.Gamma_ofReal] at h1
    rw [show (1 : ℂ) + 2 * z = ((1 + 2 * α : ℝ) : ℂ) by simp [z],
      show (1 : ℂ) + z = ((1 + α : ℝ) : ℂ) by simp [z],
      Complex.Gamma_ofReal, Complex.Gamma_ofReal] at h2
    rw [sibuyaDenom_def]; push_cast; rw [h1, h2]
  let remC : ℂ := -(Complex.exp U - 1 - U) - (Complex.exp V - 1 - V) - E₁ - E₂
  have hrem_eq : (1 : ℂ) - (sibuyaDenom α : ℂ) - 4 * riemannZeta (3 : ℂ) * z ^ 3 = remC := by
    rw [hD_cast]; dsimp only [remC]; linear_combination -hUV_sum
  have hre_eq : 1 - sibuyaDenom α - 4 * (riemannZeta (3 : ℂ)).re * α ^ 3 = remC.re := by
    have hre := congrArg Complex.re hrem_eq
    have hz3_re : (4 * riemannZeta (3 : ℂ) * z ^ 3).re =
        4 * (riemannZeta (3 : ℂ)).re * α ^ 3 := by
      simp only [z, ← Complex.ofReal_pow, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    simpa [Complex.sub_re, hz3_re] using hre
  have hU_exp : ‖Complex.exp U - 1 - U‖ ≤ 144 * α ^ 4 :=
    (Complex.norm_exp_sub_one_sub_id_le hU1).trans (by nlinarith [hU_norm, norm_nonneg U])
  have hV_exp : ‖Complex.exp V - 1 - V‖ ≤ 144 * α ^ 4 :=
    (Complex.norm_exp_sub_one_sub_id_le hV1).trans (by nlinarith [hV_norm, norm_nonneg V])
  have hrem_norm : ‖remC‖ ≤ 360 * α ^ 4 := by
    dsimp only [remC]
    have h1 := norm_sub_le (-(Complex.exp U - 1 - U) - (Complex.exp V - 1 - V) - E₁) E₂
    have h2 := norm_sub_le (-(Complex.exp U - 1 - U) - (Complex.exp V - 1 - V)) E₁
    have h3 := norm_sub_le (-(Complex.exp U - 1 - U)) (Complex.exp V - 1 - V)
    rw [norm_neg] at h3; linarith
  rw [hre_eq, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity : 0 ≤ α ^ 4)]
  exact (Complex.abs_re_le_norm remC).trans hrem_norm

/-- Non-vanishing check for the leading cubic coefficient in `one_sub_sibuyaDenom_isBigO`:
$4 < 4\,\mathrm{Re}\,\zeta(3)$. -/
theorem four_lt_four_mul_riemannZeta_three_re :
    4 < 4 * (riemannZeta (3 : ℂ)).re := by
  have hsum : HasSum (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-(3 : ℝ))) (riemannZeta (3 : ℂ)).re := by
    simpa using TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re (s := 3) (by norm_num)
  have hle : ∑ n ∈ Finset.range 2, ((n : ℝ) + 1) ^ (-(3 : ℝ)) ≤ (riemannZeta (3 : ℂ)).re :=
    (hsum.summable.sum_le_tsum (Finset.range 2) fun n _ ↦ by positivity).trans_eq hsum.tsum_eq
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hle; norm_num at hle; linarith

end Papers.arxiv_2610_11872
