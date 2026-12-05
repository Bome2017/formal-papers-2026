module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samir Adly, Vinh Thanh Ho, Huu Nhan Nguyen,
   "Accelerated Inertial Gradient Algorithms with Vanishing Tikhonov Regularization",
   arXiv:2601.23035, https://arxiv.org/abs/2601.23035. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2601_23035.AnalyticTools
public import Papers.arxiv_2601_23035.PolynomialSchedule

import Papers.arxiv_2601_23035.ParameterTable
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Polynomial Convergence Rates `1 / k ^ p` (`0 < p < 2`) for TRIGA

Formalization of the polynomial energy decay, main convergence theorem, monotonicity remark
((v)), and step-size counterexample when `L * s ≥ 1`
from Samir Adly, Vinh Thanh Ho, and Huu Nhan Nguyen,
*Accelerated Inertial Gradient Algorithms with Vanishing Tikhonov Regularization*
(`AHN_12-01-2026.tex`, `arXiv:2601.23035`),
in an arbitrary real Hilbert space `H` without finite-dimensionality restrictions.

## Main declarations

* `Papers.arxiv_2601_23035.triga_polynomial_energy_isBigO`: `O(1 / k ^ ((2 + p) / 2))` decay of
  the standard discrete Lyapunov energy `trigaStdEnergy` via the Stolz–Cesàro limit theorem.
* `Papers.arxiv_2601_23035.triga_polynomial_convergence_rate`: main convergence theorem
   establishing `O(1 / k ^ p)` objective suboptimality,
  `O(1 / k ^ ((2 - p) / 2))` squared viscosity-tracking error, strong convergence
  `x_k → minNormMinimizer f`, and `O(1 / k ^ ((2 + p) / 4))` discrete velocity decay.
* `Papers.arxiv_2601_23035.strictAntiOn_succ_rpow_half_div`,
  `Papers.arxiv_2601_23035.remark_particular_case_delta_le`: monotonicity and initial-step upper
  bound on `((k : ℝ) + 1) ^ (p / 2) / ((k : ℝ) * √s)`
  ((v)).
* `Papers.arxiv_2601_23035.errata_theorem_conv_rate_grad_algo_stepSize_false`: `1`-dimensional
  counterexample showing that  fails when `L * s ≥ 1`
  (`L = 1`, `s = 2`, `p = 1`, `δ = 1 / 2`).

## Source correspondence

Anchored to `AHN_12-01-2026.tex` (`arXiv:2601.23035`),
Subsection 3.1 (lines 874–1044):
*  (lines 879–1025): `triga_polynomial_energy_isBigO`,
  `triga_polynomial_convergence_rate`, `errata_theorem_conv_rate_grad_algo_stepSize_false`.
* (v) (lines 1039–1043):
  `strictAntiOn_succ_rpow_half_div`, `remark_particular_case_delta_le`.

## Formalization Notes

In `AHN_12-01-2026.tex`, Theorem `\ref{theorem:conv_rate_grad_algo}`
(lines 879–888) omits the step-size bound `L * s < 1` (noted only in Remark
`\ref{remark:choices_parameter}`). At `L = 1`, `s = 2`, `δ = 1 / 2`, `p = 1`, the iterates
oscillate and stay bounded away from `0` (`errata_theorem_conv_rate_grad_algo_stepSize_false`).
See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2601_23035

noncomputable section

open Filter Finset Set Topology
open scoped BigOperators

section SlopeHelpers

private lemma tendsto_slope_one_add_rpow (r : ℝ) {u : ℕ → ℝ} (hu_lim : Tendsto u atTop (𝓝 0))
    (hu_ne : ∀ᶠ m in atTop, u m ≠ 0) :
    Tendsto (fun m : ℕ ↦ (u m)⁻¹ * ((1 + u m) ^ r - 1)) atTop (𝓝 r) := by
  have hd : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ r) r 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 0 := by
      simpa only [zero_add, id_eq] using (hasDerivAt_id (0 : ℝ)).const_add 1
    have h2 : HasDerivAt (fun x : ℝ ↦ x ^ r) (r * (1 : ℝ) ^ (r - 1)) (1 + 0) := by
      rw [add_zero]; exact Real.hasDerivAt_rpow_const (Or.inl one_ne_zero)
    simpa only [Function.comp_def, add_zero, Real.one_rpow, mul_one] using h2.comp 0 h1
  refine (hd.tendsto_slope_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hu_lim, hu_ne⟩)).congr fun m ↦ ?_
  simp only [Function.comp_apply, smul_eq_mul, zero_add, add_zero, Real.one_rpow]

private lemma tendsto_nat_mul_one_add_inv_rpow_sub_one (r : ℝ) :
    Tendsto (fun m : ℕ ↦ (m : ℝ) * ((1 + 1 / (m : ℝ)) ^ r - 1)) atTop (𝓝 r) := by
  have hu_lim : Tendsto (fun m : ℕ ↦ 1 / (m : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hu_ne : ∀ᶠ m : ℕ in atTop, 1 / (m : ℝ) ≠ 0 :=
    eventually_ge_atTop 1 |>.mono fun m hm ↦ (one_div_pos.mpr (Nat.cast_pos.mpr hm)).ne'
  exact (tendsto_slope_one_add_rpow r hu_lim hu_ne).congr fun m ↦ by rw [one_div, inv_inv]

private lemma tendsto_nat_mul_one_sub_inv_rpow_sub_one (r : ℝ) :
    Tendsto (fun m : ℕ ↦ (m : ℝ) * ((1 - 1 / (m : ℝ)) ^ r - 1)) atTop (𝓝 (-r)) := by
  have hu_lim : Tendsto (fun m : ℕ ↦ -(1 / (m : ℝ))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun m : ℕ ↦ 1 / (m : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa only [neg_zero] using h0.neg
  have hu_ne : ∀ᶠ m : ℕ in atTop, -(1 / (m : ℝ)) ≠ 0 :=
    eventually_ge_atTop 1 |>.mono fun m hm ↦
      neg_ne_zero.mpr (one_div_pos.mpr (Nat.cast_pos.mpr hm)).ne'
  refine (tendsto_slope_one_add_rpow r hu_lim hu_ne).neg.congr fun m ↦ ?_
  rw [one_div, inv_neg, inv_inv, neg_mul, neg_neg, ← sub_eq_add_neg]


end SlopeHelpers

/-! ### Energy decay and main convergence rate -/

section ConvergenceRate

private lemma trigaGamma_diff_mul_rpow_eq (s δ lam p : ℝ) (hs : 0 ≤ s) {m : ℕ} (hm : 1 ≤ m) :
    let ε : ℕ → ℝ := fun j ↦ 1 / (j : ℝ) ^ p
    ((1 + trigaMu s δ lam ε (m + 1)) / ((m : ℝ) + 1) ^ ((2 + p) / 2) -
        1 / (m : ℝ) ^ ((2 + p) / 2)) * (m : ℝ) ^ (p + 1) =
      ((m : ℝ) / ((m : ℝ) + 1)) ^ ((2 + p) / 2) *
        (-(((m : ℝ) + 1) ^ (p / 2) / (m : ℝ)) +
          (δ / (1 - δ * Real.sqrt (s * ε m)) - lam) * Real.sqrt s) := by
  intro ε
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hrpow1 : (m : ℝ) ^ ((2 + p) / 2) = (m : ℝ) * (m : ℝ) ^ (p / 2) := by
    rw [show (2 + p) / 2 = 1 + p / 2 by ring, Real.rpow_add hm_pos, Real.rpow_one]
  have hrpow2 : ((m : ℝ) + 1) ^ ((2 + p) / 2) = ((m : ℝ) + 1) * ((m : ℝ) + 1) ^ (p / 2) := by
    rw [show (2 + p) / 2 = 1 + p / 2 by ring, Real.rpow_add hm1_pos, Real.rpow_one]
  have hrpow3 : (m : ℝ) ^ (p + 1) = (m : ℝ) * ((m : ℝ) ^ (p / 2) * (m : ℝ) ^ (p / 2)) := by
    rw [show p + 1 = 1 + (p / 2 + p / 2) by ring, Real.rpow_add hm_pos, Real.rpow_one,
      Real.rpow_add hm_pos]
  rw [one_add_trigaMu_succ s δ lam (one_div_rpow_nonneg p m) (one_div_rpow_pos (by omega)),
    sqrt_one_div_rpow_div_rev hm p, sqrt_mul_one_div_rpow hs m p,
    Real.div_rpow hm_pos.le hm1_pos.le, hrpow1, hrpow2, hrpow3]
  field_simp [hm_pos.ne', hm1_pos.ne',
    (Real.rpow_pos_of_pos hm_pos (p / 2)).ne', (Real.rpow_pos_of_pos hm1_pos (p / 2)).ne']
  ring

private lemma tendsto_trigaTheta_mul_rpow (s a b q δ lam p : ℝ) (hp0 : 0 < p) (hp2 : p < 2)
    (hs : 0 < s) :
    Tendsto (fun m : ℕ ↦
      trigaTheta s a b q δ lam (fun j : ℕ ↦ 1 / (j : ℝ) ^ p) m * (m : ℝ) ^ (p + 1))
      atTop (𝓝 ((1 + q) * p * s)) := by
  let ε : ℕ → ℝ := fun j ↦ 1 / (j : ℝ) ^ p
  have hsqrt_lim := tendsto_sqrt_mul_one_div_rpow_zero s hp0
  have hden1 := tendsto_one_sub_mul_sqrt_one_div_rpow δ s hp0
  have hden_lim :
      Tendsto (fun m : ℕ ↦ (1 - δ * Real.sqrt (s * ε m)) * (1 - s * ε m)) atTop (𝓝 1) := by
    have h2 : Tendsto (fun m : ℕ ↦ 1 - s * ε m) atTop (𝓝 1) := by
      simpa only [mul_zero, sub_zero] using
        tendsto_const_nhds.sub ((tendsto_nat_one_div_rpow_zero hp0).const_mul s)
    simpa only [mul_one] using hden1.mul h2
  have hmu_lim : Tendsto (fun m : ℕ ↦ 1 + trigaMu s δ lam ε (m + 1)) atTop (𝓝 1) := by
    have htail_lim :
        Tendsto (fun m : ℕ ↦ (δ / (1 - δ * Real.sqrt (s * ε m)) - lam) * Real.sqrt (s * ε m))
          atTop (𝓝 0) := by
      have hd1 :
          Tendsto (fun m : ℕ ↦ δ / (1 - δ * Real.sqrt (s * ε m)) - lam) atTop (𝓝 (δ - lam)) := by
        simpa only [Pi.div_apply, div_one] using
          ((tendsto_const_nhds (x := δ)).div hden1 one_ne_zero).sub (tendsto_const_nhds (x := lam))
      simpa only [mul_zero] using hd1.mul hsqrt_lim
    have hsum := (tendsto_one_add_inv_rpow (p / 2)).add htail_lim
    rw [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    rw [one_add_trigaMu_succ s δ lam (one_div_rpow_nonneg p m) (one_div_rpow_pos (by omega)),
      sqrt_one_div_rpow_div_rev hm p,
      show (1 + 1 / (m : ℝ)) = ((m : ℝ) + 1) / (m : ℝ) by field_simp [hm_pos.ne'],
      Real.div_rpow (by positivity) hm_pos.le]
  have ht1_lim :
      Tendsto (fun m : ℕ ↦
        (a + b) * lam * Real.sqrt (s * ε m) * ((ε m - ε (m - 1)) ^ 2 / (ε (m - 1)) ^ 2) *
          (m : ℝ) ^ (p + 1)) atTop (𝓝 0) := by
    have hneg_lim : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ ((p - 2) / 2)) atTop (𝓝 0) :=
      ((tendsto_rpow_neg_atTop (by linarith : 0 < (2 - p) / 2)).comp
        tendsto_natCast_atTop_atTop).congr fun m ↦ by simp only [Function.comp_apply]; ring_nf
    have hprod := (((tendsto_nat_mul_one_sub_inv_rpow_sub_one p).pow 2).const_mul
      ((a + b) * lam * Real.sqrt s)).mul hneg_lim
    rw [mul_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with m hm
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := sub_pos.mpr (Nat.one_lt_cast.mpr (by omega))
    have hε_ratio : (ε m - ε (m - 1)) / ε (m - 1) = (1 - 1 / (m : ℝ)) ^ p - 1 := by
      dsimp only [ε]
      rw [show ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 by rw [Nat.cast_sub (by omega), Nat.cast_one],
        sub_div, div_self (one_div_pos.mpr (Real.rpow_pos_of_pos hm1_pos p)).ne',
        show (1 / (m : ℝ) ^ p) / (1 / ((m : ℝ) - 1) ^ p) = ((m : ℝ) - 1) ^ p / (m : ℝ) ^ p by
          field_simp,
        ← Real.div_rpow hm1_pos.le hm_pos.le, sub_div, div_self hm_pos.ne']
    have hpow_split :
        (m : ℝ) ^ (p + 1) / (m : ℝ) ^ (p / 2) = (m : ℝ) ^ 2 * (m : ℝ) ^ ((p - 2) / 2) := by
      rw [← Real.rpow_sub hm_pos, ← Real.rpow_natCast (m : ℝ) 2, ← Real.rpow_add hm_pos]
      congr 1; ring
    rw [sqrt_mul_one_div_rpow hs.le m p, ← div_pow, hε_ratio]
    symm
    calc (a + b) * lam * (Real.sqrt s / (m : ℝ) ^ (p / 2)) * ((1 - 1 / (m : ℝ)) ^ p - 1) ^ 2 *
          (m : ℝ) ^ (p + 1)
        = (a + b) * lam * Real.sqrt s * ((1 - 1 / (m : ℝ)) ^ p - 1) ^ 2 *
            ((m : ℝ) ^ (p + 1) / (m : ℝ) ^ (p / 2)) := by ring
      _ = (a + b) * lam * Real.sqrt s * ((m : ℝ) * ((1 - 1 / (m : ℝ)) ^ p - 1)) ^ 2 *
            (m : ℝ) ^ ((p - 2) / 2) := by rw [hpow_split]; ring
  have ht2_lim :
      Tendsto (fun m : ℕ ↦
        (1 + q) * s * (ε (m + 1) - ε m) * (m : ℝ) ^ (p + 1) /
          ((1 - δ * Real.sqrt (s * ε m)) * (1 - s * ε m)) *
          (1 + trigaMu s δ lam ε (m + 1)))
        atTop (𝓝 ((1 + q) * s * (-p) / 1 * 1)) := by
    have hnum : Tendsto (fun m : ℕ ↦ (ε (m + 1) - ε m) * (m : ℝ) ^ (p + 1)) atTop (𝓝 (-p)) := by
      refine (tendsto_nat_mul_one_add_inv_rpow_sub_one (-p)).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with m hm
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hpow_split : (m : ℝ) ^ (p + 1) = (m : ℝ) * (m : ℝ) ^ p := by
        rw [add_comm p 1, Real.rpow_add hm_pos, Real.rpow_one]
      have hinv : ((1 + 1 / (m : ℝ)) ^ (-p)) = (m : ℝ) ^ p / ((m : ℝ) + 1) ^ p := by
        rw [show 1 + 1 / (m : ℝ) = ((m : ℝ) + 1) / (m : ℝ) by field_simp [hm_pos.ne'],
          Real.rpow_neg (by positivity), Real.div_rpow hm1_pos.le hm_pos.le, inv_div]
      dsimp only [ε]
      rw [show ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 by push_cast; ring, hpow_split, hinv]
      field_simp [(Real.rpow_pos_of_pos hm_pos p).ne', (Real.rpow_pos_of_pos hm1_pos p).ne']
    exact (((hnum.const_mul ((1 + q) * s)).div hden_lim one_ne_zero).mul hmu_lim).congr fun m ↦ by
      simp only [Pi.div_apply]; ring
  have hsub := ht1_lim.sub ht2_lim
  rw [show 0 - (1 + q) * s * -p / 1 * 1 = (1 + q) * p * s by ring] at hsub
  refine hsub.congr fun m ↦ ?_
  rw [trigaTheta_def]; ring

private lemma tendsto_stolz_ratio_sum_gamma_theta {p s a b q δ lam : ℝ} {N : ℕ}
    (hp0 : 0 < p) (hp2 : p < 2) (hs : 0 < s) (hδ : 0 < δ) (hlam0 : 0 < lam)
    (hlam : lam < δ) (hN2 : 2 ≤ N)
    (hpos_pred : ∀ j ≥ N - 1, δ * Real.sqrt (s * (1 / (j : ℝ) ^ p)) < 1)
    (hγ_pos : ∀ k ≥ N, 0 < trigaGamma s δ lam (fun j : ℕ ↦ 1 / (j : ℝ) ^ p) N k) :
    let ε : ℕ → ℝ := fun j ↦ 1 / (j : ℝ) ^ p
    Tendsto (fun k : ℕ ↦
      (∑ j ∈ Finset.Icc N k, trigaGamma s δ lam ε N j * trigaTheta s a b q δ lam ε j) /
        (trigaGamma s δ lam ε N (k + 1) / ((k : ℝ) + 1) ^ ((2 + p) / 2)))
      atTop (𝓝 ((1 + q) * p * Real.sqrt s / (δ - lam))) := by
  intro ε
  let A : ℕ → ℝ := fun k ↦
    ∑ j ∈ Finset.Icc N k, trigaGamma s δ lam ε N j * trigaTheta s a b q δ lam ε j
  let B : ℕ → ℝ := fun k ↦ trigaGamma s δ lam ε N (k + 1) / ((k : ℝ) + 1) ^ ((2 + p) / 2)
  have hB_top : Tendsto B atTop atTop :=
    tendsto_trigaGamma_one_div_rpow_div_atTop hp0 hp2 hs hδ hlam0 hlam hN2 hpos_pred
  have hden_term_lim :
      Tendsto (fun m : ℕ ↦
        ((m : ℝ) / ((m : ℝ) + 1)) ^ ((2 + p) / 2) *
          (-(((m : ℝ) + 1) ^ (p / 2) / (m : ℝ)) +
            (δ / (1 - δ * Real.sqrt (s * ε m)) - lam) * Real.sqrt s))
        atTop (𝓝 ((δ - lam) * Real.sqrt s)) := by
    have hden1 := tendsto_one_sub_mul_sqrt_one_div_rpow δ s hp0
    have hd : Tendsto (fun m : ℕ ↦ δ / (1 - δ * Real.sqrt (s * ε m)) - lam)
        atTop (𝓝 (δ - lam)) := by
      simpa only [Pi.div_apply, div_one] using
        ((tendsto_const_nhds (x := δ)).div hden1 one_ne_zero).sub (tendsto_const_nhds (x := lam))
    simpa only [neg_zero, zero_add, one_mul] using (tendsto_nat_div_add_one ((2 + p) / 2)).mul
      ((tendsto_succ_rpow_half_div_nat_zero hp2).neg.add (hd.mul_const (Real.sqrt s)))
  have hB_diff : ∀ k ≥ N, B (k + 1) - B k =
      trigaGamma s δ lam ε N (k + 1) / ((k + 1 : ℕ) : ℝ) ^ (p + 1) *
        (((1 + trigaMu s δ lam ε (k + 1 + 1)) / (((k + 1 : ℕ) : ℝ) + 1) ^ ((2 + p) / 2) -
          1 / ((k + 1 : ℕ) : ℝ) ^ ((2 + p) / 2)) * ((k + 1 : ℕ) : ℝ) ^ (p + 1)) := by
    intro k hk
    have hm_rpow_ne : ((k + 1 : ℕ) : ℝ) ^ (p + 1) ≠ 0 :=
      (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _).ne'
    dsimp only [B]
    rw [trigaGamma_succ s δ lam ε (k₀ := N) (k := k + 1) (by omega),
      show ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 by push_cast; ring]
    field_simp [hm_rpow_ne]
  have hB_mono : ∃ M, ∀ k ≥ M, B k < B (k + 1) := by
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (hden_term_lim.eventually (lt_mem_nhds
      (mul_pos (sub_pos.mpr hlam) (Real.sqrt_pos.mpr hs))))
    refine ⟨max N M₀, fun k hk ↦ sub_pos.mp ?_⟩
    have hm1 : 1 ≤ k + 1 := by omega
    rw [hB_diff k (le_of_max_le_left hk), trigaGamma_diff_mul_rpow_eq s δ lam p hs.le hm1]
    exact mul_pos (div_pos (hγ_pos (k + 1) (by omega))
      (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hm1) _)) (hM₀ (k + 1) (by omega))
  have hnum_lim :
      Tendsto (fun k : ℕ ↦ trigaTheta s a b q δ lam ε (k + 1) * ((k + 1 : ℕ) : ℝ) ^ (p + 1))
        atTop (𝓝 ((1 + q) * p * s)) :=
    (tendsto_add_atTop_iff_nat 1).mpr (tendsto_trigaTheta_mul_rpow s a b q δ lam p hp0 hp2 hs)
  have hden_lim_shift :
      Tendsto (fun k : ℕ ↦
        ((1 + trigaMu s δ lam ε (k + 1 + 1)) / (((k + 1 : ℕ) : ℝ) + 1) ^ ((2 + p) / 2) -
          1 / ((k + 1 : ℕ) : ℝ) ^ ((2 + p) / 2)) * ((k + 1 : ℕ) : ℝ) ^ (p + 1))
        atTop (𝓝 ((δ - lam) * Real.sqrt s)) :=
    ((tendsto_add_atTop_iff_nat 1).mpr hden_term_lim).congr' (eventually_ge_atTop 1 |>.mono
      fun k _ ↦ (trigaGamma_diff_mul_rpow_eq s δ lam p hs.le (by omega : 1 ≤ k + 1)).symm)
  have hquot_lim :
      Tendsto (fun k : ℕ ↦ (A (k + 1) - A k) / (B (k + 1) - B k))
        atTop (𝓝 ((1 + q) * p * Real.sqrt s / (δ - lam))) := by
    have hdl_ne : (δ - lam) * Real.sqrt s ≠ 0 :=
      (mul_pos (sub_pos.mpr hlam) (Real.sqrt_pos.mpr hs)).ne'
    have hdiv := hnum_lim.div hden_lim_shift hdl_ne
    have hlim_eq : (1 + q) * p * s / ((δ - lam) * Real.sqrt s) =
        (1 + q) * p * Real.sqrt s / (δ - lam) := by
      rw [div_eq_iff hdl_ne]; conv_lhs => rw [← Real.mul_self_sqrt hs.le]
      field_simp [(sub_pos.mpr hlam).ne']
    rw [hlim_eq] at hdiv
    refine hdiv.congr' (eventually_ge_atTop N |>.mono fun k hk ↦ ?_)
    have hA_diff : A (k + 1) - A k =
        trigaGamma s δ lam ε N (k + 1) * trigaTheta s a b q δ lam ε (k + 1) := by
      dsimp only [A]
      rw [Finset.sum_Icc_succ_top (by omega : N ≤ k + 1), add_sub_cancel_left]
    have hγm_ne : trigaGamma s δ lam ε N (k + 1) ≠ 0 := (hγ_pos (k + 1) (by omega)).ne'
    have hm_rpow_ne : ((k + 1 : ℕ) : ℝ) ^ (p + 1) ≠ 0 :=
      (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _).ne'
    simp only [Pi.div_apply]
    rw [hA_diff, hB_diff k hk]
    field_simp [hγm_ne, hm_rpow_ne]
  exact tendsto_div_stolz_cesaro_eventually hB_mono hB_top hquot_lim

/-- For convex `f : H → ℝ` with `L`-Lipschitz gradient `g`, nonempty `minimizerSet f`, `0 < p < 2`,
`0 < s`, and `TrigaK1 δ s L a b q lam`, the standard discrete Lyapunov energy along a `TRIGA`
trajectory for `ε_k = 1 / k ^ p` satisfies `E_k = O(1 / k ^ ((2 + p) / 2))`. -/
theorem triga_polynomial_energy_isBigO {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {L p s δ a b q lam : ℝ}
    {f : H → ℝ} {g : H → H} {x y : ℕ → H}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_lip : TauCeti.HasLipschitzGrad L f g)
    (hne : (minimizerSet f).Nonempty) (hp0 : 0 < p) (hp2 : p < 2) (hs : 0 < s)
    (hK1 : TrigaK1 δ s L a b q lam)
    (htriga : IsTrigaSeq g (fun k : ℕ ↦ 1 / (k : ℝ) ^ p) δ s x y) :
    (fun k : ℕ ↦ trigaStdEnergy f (fun n : ℕ ↦ 1 / (n : ℝ) ^ p) s q δ lam x k) =O[atTop]
      fun k : ℕ ↦ 1 / (k : ℝ) ^ ((2 + p) / 2) := by
  let ε : ℕ → ℝ := fun k ↦ 1 / (k : ℝ) ^ p
  have hε : IsTikhonovSchedule ε := isTikhonovSchedule_one_div_rpow hp0
  obtain ⟨k₀, _, hK0⟩ := trigaK0_one_div_rpow_of_trigaK1 hp0 hp2 hs hf_lip.nonneg hK1
  obtain ⟨N, hN_ge, hN_pred, hN_bound⟩ :=
    exists_triga_lyapunov_bound hf_conv hf_lip hne hε hs htriga hK0
  have hN2 : 2 ≤ N := (le_max_right k₀ 2).trans hN_ge
  have hpos_pred : ∀ j ≥ N - 1, δ * Real.sqrt (s * ε j) < 1 := fun j hj ↦ (hN_pred j hj).2
  have hγ_pos : ∀ k ≥ N, 0 < trigaGamma s δ lam ε N k := fun k hk ↦ (hN_bound k hk).1
  have hlim1 := tendsto_rpow_div_trigaGamma_one_div_rpow_zero hp0 hp2 hs hK1.delta_pos hK1.lam_pos
    hK1.lam_lt_delta hN2 hpos_pred
  have hlim2 := tendsto_stolz_ratio_sum_gamma_theta (a := a) (b := b) (q := q)
    hp0 hp2 hs hK1.delta_pos hK1.lam_pos hK1.lam_lt_delta hN2 hpos_pred hγ_pos
  set L_lim : ℝ :=
    (1 / 2 * ‖minNormMinimizer f‖ ^ 2) * ((1 + q) * p * Real.sqrt s / (δ - lam))
  have hrhs_lim :
      Tendsto (fun k : ℕ ↦
        (trigaGamma s δ lam ε N N * trigaStdEnergy f ε s q δ lam x N) *
          (((k : ℝ) + 1) ^ ((2 + p) / 2) / trigaGamma s δ lam ε N (k + 1)) +
        (1 / 2 * ‖minNormMinimizer f‖ ^ 2) *
          ((∑ j ∈ Finset.Icc N k, trigaGamma s δ lam ε N j * trigaTheta s a b q δ lam ε j) /
            (trigaGamma s δ lam ε N (k + 1) / ((k : ℝ) + 1) ^ ((2 + p) / 2))))
        atTop (𝓝 L_lim) := by
    simpa only [mul_zero, zero_add] using
      (hlim1.const_mul (trigaGamma s δ lam ε N N * trigaStdEnergy f ε s q δ lam x N)).add
        (hlim2.const_mul (1 / 2 * ‖minNormMinimizer f‖ ^ 2))
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hrhs_lim.eventually (gt_mem_nhds (lt_add_one L_lim)))
  refine Asymptotics.isBigO_iff.mpr ⟨L_lim + 1, ?_⟩
  filter_upwards [eventually_ge_atTop (max N N₁ + 1)] with k hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hm1_rpow : 0 < ((m : ℝ) + 1) ^ ((2 + p) / 2) := Real.rpow_pos_of_pos (by positivity) _
  have hE_nn : 0 ≤ trigaStdEnergy f ε s q δ lam x (m + 1) := by
    rw [trigaStdEnergy_def]
    exact trigaEnergy_nonneg hf_conv hf_lip.continuous
      (hN_bound (m + 1) (by omega)).2.1.le (hN_bound (m + 1) (by omega)).2.2.1.le
      (hε.pos (by omega))
  have hE_scaled :
      trigaStdEnergy f ε s q δ lam x (m + 1) * ((m : ℝ) + 1) ^ ((2 + p) / 2) ≤
        (trigaGamma s δ lam ε N N * trigaStdEnergy f ε s q δ lam x N) *
          (((m : ℝ) + 1) ^ ((2 + p) / 2) / trigaGamma s δ lam ε N (m + 1)) +
        (1 / 2 * ‖minNormMinimizer f‖ ^ 2) *
          ((∑ j ∈ Finset.Icc N m, trigaGamma s δ lam ε N j * trigaTheta s a b q δ lam ε j) /
            (trigaGamma s δ lam ε N (m + 1) / ((m : ℝ) + 1) ^ ((2 + p) / 2))) := by
    refine (mul_le_mul_of_nonneg_right (hN_bound m (by omega)).2.2.2.2 hm1_rpow.le).trans_eq ?_
    field_simp [(hγ_pos (m + 1) (by omega)).ne', hm1_rpow.ne']
  have hdiv_le : trigaStdEnergy f ε s q δ lam x (m + 1) ≤
      (L_lim + 1) * (1 / ((m + 1 : ℕ) : ℝ) ^ ((2 + p) / 2)) := by
    rw [show ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 by push_cast; ring, mul_one_div, le_div_iff₀ hm1_rpow]
    exact hE_scaled.trans (hN₁ m (by omega)).le
  rw [Real.norm_of_nonneg hE_nn, Real.norm_of_nonneg (one_div_rpow_nonneg ((2 + p) / 2) (m + 1))]
  exact hdiv_le

/-- **Main polynomial convergence theorem**:
for `ε_k = 1 / k ^ p` with `0 < p < 2`, if `f : H → ℝ` is convex with `L`-Lipschitz gradient `g`,
`minimizerSet f` is nonempty, `0 < s`, `0 < δ`, and `L * s < 1`, then any `TRIGA` trajectory
satisfies:
(i) `f (x k) - f (minNormMinimizer f) = O(1 / k ^ p)`,
(ii) `‖x k - viscosityPoint f (1 / k ^ p)‖ ^ 2 = O(1 / k ^ ((2 - p) / 2))`,
(iii) `x k → minNormMinimizer f` strongly in `H`, and
(iv) `x k - x (k - 1) = O(1 / k ^ ((2 + p) / 4))`. -/
theorem triga_polynomial_convergence_rate {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {L p s δ : ℝ} {f : H → ℝ} {g : H → H}
    {x y : ℕ → H} (hf_conv : ConvexOn ℝ Set.univ f) (hf_lip : TauCeti.HasLipschitzGrad L f g)
    (hne : (minimizerSet f).Nonempty) (hp0 : 0 < p) (hp2 : p < 2) (hs : 0 < s) (hδ : 0 < δ)
    (hLs : L * s < 1) (htriga : IsTrigaSeq g (fun k : ℕ ↦ 1 / (k : ℝ) ^ p) δ s x y) :
    ((fun k : ℕ ↦ f (x k) - f (minNormMinimizer f)) =O[atTop] fun k : ℕ ↦ 1 / (k : ℝ) ^ p) ∧
    ((fun k : ℕ ↦ ‖x k - viscosityPoint f (1 / (k : ℝ) ^ p)‖ ^ 2) =O[atTop]
      fun k : ℕ ↦ 1 / (k : ℝ) ^ ((2 - p) / 2)) ∧
    Tendsto x atTop (𝓝 (minNormMinimizer f)) ∧
    ((fun k : ℕ ↦ x k - x (k - 1)) =O[atTop] fun k : ℕ ↦ 1 / (k : ℝ) ^ ((2 + p) / 4)) := by
  let ε : ℕ → ℝ := fun k ↦ 1 / (k : ℝ) ^ p
  have hε : IsTikhonovSchedule ε := isTikhonovSchedule_one_div_rpow hp0
  obtain ⟨a, b, q, lam, hq1, hK1⟩ := exists_trigaK1_of_mul_lt_one hδ hLs
  have hq0 : 0 < q := zero_lt_one.trans hq1
  obtain ⟨cE, hcE⟩ := Asymptotics.isBigO_iff.mp
    (triga_polynomial_energy_isBigO hf_conv hf_lip hne hp0 hp2 hs hK1 htriga)
  set C : ℝ := max cE 0
  have hC_nn : 0 ≤ C := le_max_right cE 0
  have hev_s : ∀ᶠ k : ℕ in atTop, s * ε k < 1 :=
    (by simpa only [mul_zero] using hε.tendsto_zero.const_mul s :
      Tendsto (fun k : ℕ ↦ s * ε k) atTop (𝓝 0)).eventually (gt_mem_nhds zero_lt_one)
  have hev_d : ∀ᶠ k : ℕ in atTop, δ * Real.sqrt (s * ε k) < 1 / 2 :=
    (by simpa only [mul_zero] using (tendsto_sqrt_mul_one_div_rpow_zero s hp0).const_mul δ :
      Tendsto (fun k : ℕ ↦ δ * Real.sqrt (s * ε k)) atTop (𝓝 0)).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hE_bound : ∀ᶠ k : ℕ in atTop,
      0 ≤ trigaStdEnergy f ε s q δ lam x k ∧
        trigaStdEnergy f ε s q δ lam x k ≤ C * (1 / (k : ℝ) ^ ((2 + p) / 2)) := by
    filter_upwards [eventually_ge_atTop 1, hev_s, hev_d, hcE] with k hk hsk hdk hkE
    have hdk1 : δ * Real.sqrt (s * ε k) < 1 := hdk.trans (by norm_num)
    have hE_nn : 0 ≤ trigaStdEnergy f ε s q δ lam x k := by
      rw [trigaStdEnergy_def]
      exact trigaEnergy_nonneg hf_conv hf_lip.continuous
        (trigaAlpha_pos hs hq0 hsk hdk1).le (trigaBeta_pos hq0 hdk1).le (hε.pos hk)
    rw [Real.norm_of_nonneg hE_nn,
      Real.norm_of_nonneg (one_div_rpow_nonneg ((2 + p) / 2) k)] at hkE
    exact ⟨hE_nn, hkE.trans (mul_le_mul_of_nonneg_right (le_max_left cE 0)
      (one_div_rpow_nonneg _ k))⟩
  have hrpow_div : ∀ k : ℕ, 1 ≤ k →
      (1 / (k : ℝ) ^ ((2 + p) / 2)) / (1 / (k : ℝ) ^ p) = 1 / (k : ℝ) ^ ((2 - p) / 2) := by
    intro k hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    simp only [one_div, div_inv_eq_mul]
    rw [mul_comm, ← Real.rpow_neg hk_pos.le, ← Real.rpow_add hk_pos,
      show p + -((2 + p) / 2) = -((2 - p) / 2) by ring, Real.rpow_neg hk_pos.le]
  have hE_div_bd : ∀ᶠ k : ℕ in atTop,
      0 ≤ trigaStdEnergy f ε s q δ lam x k / (trigaAlpha s q δ ε k * ε k) ∧
        trigaStdEnergy f ε s q δ lam x k / (trigaAlpha s q δ ε k * ε k) ≤
          (C / s) * (1 / (k : ℝ) ^ ((2 - p) / 2)) := by
    filter_upwards [eventually_ge_atTop 1, hev_s, hev_d, hE_bound] with
        k hk hsk hdk ⟨hE_nn, hE_bd⟩
    have hdk1 : δ * Real.sqrt (s * ε k) < 1 := hdk.trans (by norm_num)
    have hεk := hε.pos hk
    refine ⟨div_nonneg hE_nn (mul_pos (trigaAlpha_pos hs hq0 hsk hdk1) hεk).le, ?_⟩
    calc trigaStdEnergy f ε s q δ lam x k / (trigaAlpha s q δ ε k * ε k)
        ≤ trigaStdEnergy f ε s q δ lam x k / (s * ε k) :=
          div_le_div_of_nonneg_left hE_nn (mul_pos hs hεk)
            (mul_le_mul_of_nonneg_right (s_lt_trigaAlpha hs hq0 hδ hεk hsk hdk1).le hεk.le)
      _ ≤ (C * (1 / (k : ℝ) ^ ((2 + p) / 2))) / (s * ε k) :=
          div_le_div_of_nonneg_right hE_bd (mul_pos hs hεk).le
      _ = (C / s) * (1 / (k : ℝ) ^ ((2 - p) / 2)) := by
          dsimp only [ε]; rw [← hrpow_div k hk]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine Asymptotics.isBigO_iff.mpr ⟨C / s + ‖minNormMinimizer f‖ ^ 2 / 2, ?_⟩
    filter_upwards [eventually_ge_atTop 1, hev_s, hev_d, hE_bound] with
        k hk hsk hdk ⟨hE_nn, hE_bd⟩
    have hdk1 : δ * Real.sqrt (s * ε k) < 1 := hdk.trans (by norm_num)
    have hsub_nn : 0 ≤ f (x k) - f (minNormMinimizer f) :=
      sub_nonneg.mpr (minNormMinimizer_apply_le hf_conv hf_lip.continuous hne (x k))
    have hsub_le := trigaStdEnergy_suboptimality_le hf_conv hf_lip.continuous
      (lam := lam) (x := x) hs hq0 (hε.pos hk) hsk hdk1
    have hdiv_s : trigaStdEnergy f ε s q δ lam x k / trigaAlpha s q δ ε k ≤
        trigaStdEnergy f ε s q δ lam x k / s :=
      div_le_div_of_nonneg_left hE_nn hs (s_lt_trigaAlpha hs hq0 hδ (hε.pos hk) hsk hdk1).le
    have hpow_le : 1 / (k : ℝ) ^ ((2 + p) / 2) ≤ 1 / (k : ℝ) ^ p :=
      one_div_le_one_div_of_le (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hk) p)
        (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hk : (1 : ℝ) ≤ k) (by linarith))
    have hdiv_bd : trigaStdEnergy f ε s q δ lam x k / s ≤ (C / s) * (1 / (k : ℝ) ^ p) :=
      (div_le_div_of_nonneg_right hE_bd hs.le).trans <| by
        rw [mul_div_right_comm]; exact mul_le_mul_of_nonneg_left hpow_le (div_nonneg hC_nn hs.le)
    rw [Real.norm_of_nonneg hsub_nn, Real.norm_of_nonneg (one_div_rpow_nonneg p k)]
    linarith [show ε k / 2 * ‖minNormMinimizer f‖ ^ 2 =
      (‖minNormMinimizer f‖ ^ 2 / 2) * (1 / (k : ℝ) ^ p) by dsimp only [ε]; ring]
  · refine Asymptotics.isBigO_iff.mpr ⟨2 * C / s, ?_⟩
    filter_upwards [eventually_ge_atTop 1, hev_s, hev_d, hE_div_bd] with
        k hk hsk hdk ⟨_, hdiv_bd⟩
    have hdist_le := trigaStdEnergy_viscosity_dist_sq_le hf_conv hf_lip.continuous
      (lam := lam) (x := x) hs hq0 (hε.pos hk) hsk (hdk.trans (by norm_num))
    rw [Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_of_nonneg (one_div_rpow_nonneg ((2 - p) / 2) k)]
    calc ‖x k - viscosityPoint f (1 / (k : ℝ) ^ p)‖ ^ 2
        ≤ 2 * (trigaStdEnergy f ε s q δ lam x k / (trigaAlpha s q δ ε k * ε k)) := by
          rw [← mul_div_assoc]; exact hdist_le
      _ ≤ 2 * ((C / s) * (1 / (k : ℝ) ^ ((2 - p) / 2))) :=
          mul_le_mul_of_nonneg_left hdiv_bd two_pos.le
      _ = (2 * C / s) * (1 / (k : ℝ) ^ ((2 - p) / 2)) := by ring
  · refine tendsto_minNormMinimizer_of_tendsto_trigaStdEnergy_div (δ := δ) (lam := lam)
        hf_conv hf_lip hne hε hs hq0 ?_
    have hupper : Tendsto (fun k : ℕ ↦ (C / s) * (1 / (k : ℝ) ^ ((2 - p) / 2))) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_nat_one_div_rpow_zero (by linarith : 0 < (2 - p) / 2)).const_mul (C / s)
    exact squeeze_zero' (hE_div_bd.mono fun _ h ↦ h.1) (hE_div_bd.mono fun _ h ↦ h.2) hupper
  · have hsq_bigO :
        (fun k : ℕ ↦ ‖x k - x (k - 1)‖ ^ 2) =O[atTop] fun k : ℕ ↦ (k : ℝ) ^ (-((2 + p) / 2)) := by
      refine Asymptotics.isBigO_iff.mpr ⟨4 * C / q, ?_⟩
      filter_upwards [eventually_ge_atTop 1, hev_s, hev_d, hE_bound] with
          k hk hsk hdk ⟨_, hE_bd⟩
      have hvel := trigaStdEnergy_velocity_sq_le hf_conv hf_lip.continuous (lam := lam) (x := x)
        hs hq0 (hε.pos hk) hsk (hdk.trans (by norm_num))
      have hβ_ge : q / 2 ≤ trigaBeta s q δ ε k := by rw [trigaBeta_def]; nlinarith
      have hbd : 2 * trigaStdEnergy f ε s q δ lam x k / trigaBeta s q δ ε k ≤
            (4 * C / q) * (k : ℝ) ^ (-((2 + p) / 2)) := by
        calc 2 * trigaStdEnergy f ε s q δ lam x k / trigaBeta s q δ ε k
            ≤ 2 * trigaStdEnergy f ε s q δ lam x k / (q / 2) :=
              div_le_div_of_nonneg_left (by positivity) (half_pos hq0) hβ_ge
          _ ≤ 2 * (C * (1 / (k : ℝ) ^ ((2 + p) / 2))) / (q / 2) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hE_bd two_pos.le)
                (half_pos hq0).le
          _ = (4 * C / q) * (k : ℝ) ^ (-((2 + p) / 2)) := by
              rw [Real.rpow_neg (Nat.cast_nonneg k), one_div]; ring
      rw [Real.norm_of_nonneg (sq_nonneg _),
        Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) _)]
      exact hvel.trans hbd
    refine (isBigO_norm_rpow_neg_half_of_norm_sq hsq_bigO).congr_right fun k ↦ ?_
    rw [Real.rpow_neg (Nat.cast_nonneg k), one_div]; ring_nf

end ConvergenceRate

/-! ### Monotonicity and parameter choice remark ((v)) -/

section Remark

/-- For `0 < p < 2` and `0 < s`, the sequence `k ↦ ((k : ℝ) + 1) ^ (p / 2) / ((k : ℝ) * √s)`
is strictly decreasing on `[1, ∞)`. -/
theorem strictAntiOn_succ_rpow_half_div {p s : ℝ} (hp0 : 0 < p) (hp2 : p < 2) (hs : 0 < s) :
    StrictAntiOn (fun k : ℕ ↦ ((k : ℝ) + 1) ^ (p / 2) / ((k : ℝ) * Real.sqrt s)) (Set.Ici 1) := by
  intro i hi j hj hij
  have hi_pos : (0 : ℝ) < i := Nat.cast_pos.mpr (Set.mem_Ici.mp hi)
  have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr (Set.mem_Ici.mp hj)
  have hij_r : (i : ℝ) < j := Nat.cast_lt.mpr hij
  have hfac1 : (1 + 1 / (j : ℝ)) ^ (p / 2) < (1 + 1 / (i : ℝ)) ^ (p / 2) :=
    Real.rpow_lt_rpow (by positivity) (by linarith [one_div_lt_one_div_of_lt hi_pos hij_r])
      (half_pos hp0)
  have hfac2 : (1 : ℝ) / (j : ℝ) ^ ((2 - p) / 2) < 1 / (i : ℝ) ^ ((2 - p) / 2) :=
    one_div_lt_one_div_of_lt (Real.rpow_pos_of_pos hi_pos _)
      (Real.rpow_lt_rpow hi_pos.le hij_r (by linarith))
  have hmul := mul_lt_mul' hfac1.le hfac2 (by positivity) (Real.rpow_pos_of_pos (by positivity) _)
  have hdiv := div_lt_div_of_pos_right hmul (Real.sqrt_pos.mpr hs)
  have hid : ∀ k : ℕ, 0 < (k : ℝ) →
      ((1 + 1 / (k : ℝ)) ^ (p / 2) * (1 / (k : ℝ) ^ ((2 - p) / 2))) / Real.sqrt s =
        ((k : ℝ) + 1) ^ (p / 2) / ((k : ℝ) * Real.sqrt s) := fun k hk_pos ↦ by
    have hmul_pow : (k : ℝ) ^ (p / 2) * (k : ℝ) ^ ((2 - p) / 2) = (k : ℝ) := by
      rw [← Real.rpow_add hk_pos, show p / 2 + (2 - p) / 2 = 1 by ring, Real.rpow_one]
    rw [show 1 + 1 / (k : ℝ) = ((k : ℝ) + 1) / (k : ℝ) by field_simp [hk_pos.ne'],
      Real.div_rpow (by positivity) hk_pos.le, div_mul_div_comm, mul_one, div_div, hmul_pow]
  rwa [hid j hj_pos, hid i hi_pos] at hdiv

/-- For `0 < p < 2` and `0 < s`, every `k ≥ 1` satisfies
`((k : ℝ) + 1) ^ (p / 2) / ((k : ℝ) * √s) ≤ 2 ^ (p / 2) / √s`. -/
theorem remark_particular_case_delta_le {p s : ℝ} (hp0 : 0 < p) (hp2 : p < 2) (hs : 0 < s) :
    ∀ k ≥ (1 : ℕ),
      ((k : ℝ) + 1) ^ (p / 2) / ((k : ℝ) * Real.sqrt s) ≤ (2 : ℝ) ^ (p / 2) / Real.sqrt s := by
  intro k hk
  have h1 : (1 : ℕ) ∈ Set.Ici 1 := Set.mem_Ici.mpr le_rfl
  simpa only [Nat.cast_one, one_mul, show (1 : ℝ) + 1 = 2 by norm_num] using
    (strictAntiOn_succ_rpow_half_div hp0 hp2 hs).antitoneOn h1 (Set.mem_Ici.mpr hk) hk

end Remark


/-! ### Step-size counterexample when `L * s ≥ 1` -/

section StepSizeCounterexample

/-- Counterexample on `(ℝ, f x = x ^ 2 / 2)` (`L = 1`) with `p = 1`, `ε k = 1 / k`, `s = 2`,
`δ = 1 / 2`, `x₀ = 0`, and `x₁ = 1`: all explicit hypotheses of the polynomial convergence
theorem hold except the omitted step-size restriction `L * s < 1` (here `L * s = 2`), yet
`(-1) ^ (k + 1) * x k ≥ 1` for all `k ≥ 1` and `‖x (k + 1) - x k‖ ≥ 2` for all `k ≥ 1`, refuting
the objective suboptimality rate `O(1 / k)`, viscosity tracking rate `O(1 / k ^ (1 / 2))`,
convergence `x k → 0`, and velocity decay `O(1 / k ^ (3 / 4))`. -/
theorem errata_theorem_conv_rate_grad_algo_stepSize_false :
    let f : ℝ → ℝ := fun x ↦ x ^ 2 / 2
    let g : ℝ → ℝ := id
    let p : ℝ := 1
    let ε : ℕ → ℝ := fun k : ℕ ↦ 1 / (k : ℝ) ^ p
    let s : ℝ := 2
    let δ : ℝ := 1 / 2
    let x := trigaIter g ε δ s 0 1
    let y := trigaAuxIter g ε δ s 0 1
    ConvexOn ℝ Set.univ f ∧
      TauCeti.HasLipschitzGrad 1 f g ∧
      (minimizerSet f).Nonempty ∧
      0 < p ∧ p < 2 ∧ 0 < s ∧ 0 < δ ∧
      (1 : ℝ) ≤ 1 * s ∧
      IsTrigaSeq g ε δ s x y ∧
      (∀ k ≥ 1, 1 ≤ (-1 : ℝ) ^ (k + 1) * x k ∧ 0 ≤ (-1 : ℝ) ^ k * x (k - 1)) ∧
      ¬ ((fun k : ℕ ↦ f (x k) - f (minNormMinimizer f)) =O[atTop]
          fun k : ℕ ↦ 1 / (k : ℝ) ^ p) ∧
      ¬ ((fun k : ℕ ↦ ‖x k - viscosityPoint f (1 / (k : ℝ) ^ p)‖ ^ 2) =O[atTop]
          fun k : ℕ ↦ 1 / (k : ℝ) ^ ((2 - p) / 2)) ∧
      ¬ Tendsto x atTop (𝓝 (minNormMinimizer f)) ∧
      ¬ ((fun k : ℕ ↦ x k - x (k - 1)) =O[atTop]
          fun k : ℕ ↦ 1 / (k : ℝ) ^ ((2 + p) / 4)) := by
  intro f g p ε s δ x y
  have hf_conv : ConvexOn ℝ Set.univ f := by
    refine ⟨convex_univ, fun u _ v _ α β hα hβ hαβ ↦ ?_⟩
    simp only [f, smul_eq_mul]
    have hdiff : α * (u ^ 2 / 2) + β * (v ^ 2 / 2) - (α * u + β * v) ^ 2 / 2 =
        α * β / 2 * (u - v) ^ 2 := by
      have : α = 1 - β := by linarith
      subst this
      ring
    have hnn : 0 ≤ α * β / 2 * (u - v) ^ 2 := by positivity
    linarith
  have hf_lip : TauCeti.HasLipschitzGrad 1 f g := by
    have hf_eq : f = fun t : ℝ ↦ ‖t‖ ^ 2 / 2 := by
      ext t
      simp [f]
    rw [hf_eq]
    exact TauCeti.hasLipschitzGrad_half_norm_sq
  have hne : (minimizerSet f).Nonempty :=
    ⟨0, mem_minimizerSet_iff.mpr fun t _ ↦ by
      change (0 : ℝ) ^ 2 / 2 ≤ f t; rw [zero_pow two_ne_zero, zero_div]; positivity⟩
  have htriga := isTrigaSeq_trigaIter g ε δ s (0 : ℝ) (1 : ℝ)
  have hx0_star : minNormMinimizer f = 0 :=
    (eq_minNormMinimizer_of_mem_of_norm_le hf_conv hf_lip.continuous hne
      (mem_minimizerSet_iff.mpr fun t _ ↦ by
        change (0 : ℝ) ^ 2 / 2 ≤ f t; rw [zero_pow two_ne_zero, zero_div]; positivity)
      fun z _ ↦ by simp).symm
  have hvisc : ∀ r : ℝ, 0 < r → viscosityPoint f r = 0 := fun r hr ↦
    (viscosityPoint_unique hf_conv hf_lip.continuous hr fun t _ ↦ by
      have h0 : tikhonovObj f r 0 = 0 := by simp [f]
      change tikhonovObj f r 0 ≤ tikhonovObj f r t
      rw [h0, tikhonovObj_apply]
      dsimp only [f]
      positivity).symm
  have hind : ∀ k : ℕ, 1 ≤ k → 1 ≤ (-1 : ℝ) ^ (k + 1) * x k ∧ 0 ≤ (-1 : ℝ) ^ k * x (k - 1) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      have hx0 : x 0 = 0 := trigaIter_zero g ε δ s 0 1
      have hx1 : x 1 = 1 := trigaIter_one g ε δ s 0 1
      norm_num [hx0, hx1]
    | succ m hm ih =>
      obtain ⟨ih1, ih2⟩ := ih
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      have hεm : ε m = 1 / (m : ℝ) := by simp [ε, p]
      have hε_pos : 0 < ε m := by rw [hεm]; positivity
      have hse_le : s * ε m ≤ 2 := by
        rw [hεm]
        have hinv : (1 : ℝ) / (m : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hm) hm_pos.le
        dsimp only [s]
        linarith
      have hsqrt_lt : Real.sqrt (s * ε m) < 2 := by
        rw [Real.sqrt_lt' (by norm_num)]
        linarith
      have hck : 0 < 1 - δ * Real.sqrt (s * ε m) := by dsimp only [δ]; linarith
      have hy_step := htriga.y_eq hm
      have hx_step := htriga.x_succ_eq hm
      change y m = x m + (1 - δ * Real.sqrt (s * ε m)) * (x m - x (m - 1)) at hy_step
      change x (m + 1) = y m - s * tikhonovGrad g (ε m) (y m) at hx_step
      simp only [tikhonovGrad_apply, id_eq, g, s, smul_eq_mul] at hx_step
      have hy_sign : 1 ≤ (-1 : ℝ) ^ (m + 1) * y m := by
        have hid :
            (-1 : ℝ) ^ (m + 1) * y m =
              (-1 : ℝ) ^ (m + 1) * x m +
                (1 - δ * Real.sqrt (s * ε m)) *
                  ((-1 : ℝ) ^ (m + 1) * x m + (-1 : ℝ) ^ m * x (m - 1)) := by
          rw [hy_step, pow_succ (-1 : ℝ) m]
          ring
        rw [hid]
        nlinarith
      have hx_sign :
          (-1 : ℝ) ^ (m + 1 + 1) * x (m + 1) = (1 + 2 * ε m) * ((-1 : ℝ) ^ (m + 1) * y m) := by
        rw [hx_step, pow_succ (-1 : ℝ) (m + 1)]
        ring
      refine ⟨?_, by simp only [Nat.add_sub_cancel]; linarith⟩
      rw [hx_sign]
      nlinarith
  have h1_not_bigO :
      ¬ ((fun k : ℕ ↦ f (x k) - f (minNormMinimizer f)) =O[atTop]
          fun k : ℕ ↦ 1 / (k : ℝ) ^ p) := by
    intro hO
    have hf_lim : Tendsto (fun k : ℕ ↦ f (x k) - f (minNormMinimizer f)) atTop (𝓝 0) := by
      have hr : Tendsto (fun k : ℕ ↦ 1 / (k : ℝ) ^ p) atTop (𝓝 0) :=
        tendsto_nat_one_div_rpow_zero (by norm_num [p])
      exact hO.trans_tendsto hr
    obtain ⟨K, hK⟩ :=
      eventually_atTop.mp (hf_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
    have hK' := hK (max K 1) (le_max_left K 1)
    have hxk := (hind (max K 1) (le_max_right K 1)).1
    have hsq : 1 ≤ (x (max K 1)) ^ 2 := by
      have habs : (1 : ℝ) ≤ |x (max K 1)| := by
        calc (1 : ℝ) ≤ (-1 : ℝ) ^ (max K 1 + 1) * x (max K 1) := hxk
          _ ≤ |(-1 : ℝ) ^ (max K 1 + 1) * x (max K 1)| := le_abs_self _
          _ = |x (max K 1)| := by rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      nlinarith [sq_abs (x (max K 1)), abs_nonneg (x (max K 1))]
    rw [hx0_star] at hK'
    dsimp only [f] at hK'
    linarith
  have h2_not_bigO :
      ¬ ((fun k : ℕ ↦ ‖x k - viscosityPoint f (1 / (k : ℝ) ^ p)‖ ^ 2) =O[atTop]
          fun k : ℕ ↦ 1 / (k : ℝ) ^ ((2 - p) / 2)) := by
    intro hO
    have hv_lim :
        Tendsto (fun k : ℕ ↦ ‖x k - viscosityPoint f (1 / (k : ℝ) ^ p)‖ ^ 2) atTop (𝓝 0) := by
      have hr : Tendsto (fun k : ℕ ↦ 1 / (k : ℝ) ^ ((2 - p) / 2)) atTop (𝓝 0) :=
        tendsto_nat_one_div_rpow_zero (by norm_num [p])
      exact hO.trans_tendsto hr
    obtain ⟨K, hK⟩ := eventually_atTop.mp (hv_lim.eventually (gt_mem_nhds one_pos))
    have hK' := hK (max K 1) (le_max_left K 1)
    have hε_pos : 0 < 1 / ((max K 1 : ℕ) : ℝ) ^ p := one_div_rpow_pos (le_max_right K 1)
    rw [hvisc _ hε_pos, sub_zero, Real.norm_eq_abs, sq_abs] at hK'
    have hxk := (hind (max K 1) (le_max_right K 1)).1
    have habs : (1 : ℝ) ≤ |x (max K 1)| := by
      calc (1 : ℝ) ≤ (-1 : ℝ) ^ (max K 1 + 1) * x (max K 1) := hxk
        _ ≤ |(-1 : ℝ) ^ (max K 1 + 1) * x (max K 1)| := le_abs_self _
        _ = |x (max K 1)| := by rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    nlinarith [sq_abs (x (max K 1)), abs_nonneg (x (max K 1))]
  have h3_not_lim : ¬ Tendsto x atTop (𝓝 (minNormMinimizer f)) := by
    intro hlim
    rw [hx0_star] at hlim
    obtain ⟨K, hK⟩ := eventually_atTop.mp (hlim.eventually (Metric.ball_mem_nhds (0 : ℝ) one_pos))
    have hK' := hK (max K 1) (le_max_left K 1)
    rw [Real.dist_eq, sub_zero] at hK'
    have hxk := (hind (max K 1) (le_max_right K 1)).1
    have habs : (1 : ℝ) ≤ |x (max K 1)| := by
      calc (1 : ℝ) ≤ (-1 : ℝ) ^ (max K 1 + 1) * x (max K 1) := hxk
        _ ≤ |(-1 : ℝ) ^ (max K 1 + 1) * x (max K 1)| := le_abs_self _
        _ = |x (max K 1)| := by rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    linarith
  have h4_not_bigO :
      ¬ ((fun k : ℕ ↦ x k - x (k - 1)) =O[atTop] fun k : ℕ ↦ 1 / (k : ℝ) ^ ((2 + p) / 4)) := by
    intro hO
    have hvel_lim : Tendsto (fun k : ℕ ↦ x k - x (k - 1)) atTop (𝓝 0) := by
      have hr : Tendsto (fun k : ℕ ↦ 1 / (k : ℝ) ^ ((2 + p) / 4)) atTop (𝓝 0) :=
        tendsto_nat_one_div_rpow_zero (by norm_num [p])
      exact hO.trans_tendsto hr
    obtain ⟨K, hK⟩ :=
      eventually_atTop.mp (hvel_lim.eventually (Metric.ball_mem_nhds (0 : ℝ) one_pos))
    have hK' := hK (max K 2) (le_max_left K 2)
    rw [Real.dist_eq, sub_zero] at hK'
    have hm1 : 1 ≤ max K 2 - 1 := by omega
    have h1 := (hind (max K 2) (by omega)).1
    have h2 := (hind (max K 2 - 1) hm1).1
    have hsub_ge : 2 ≤ (-1 : ℝ) ^ (max K 2 + 1) * (x (max K 2) - x (max K 2 - 1)) := by
      have heq : max K 2 - 1 + 1 = max K 2 := Nat.sub_add_cancel (by omega)
      rw [heq] at h2
      have hid :
          (-1 : ℝ) ^ (max K 2 + 1) * (x (max K 2) - x (max K 2 - 1)) =
            (-1 : ℝ) ^ (max K 2 + 1) * x (max K 2) +
              (-1 : ℝ) ^ (max K 2) * x (max K 2 - 1) := by
        rw [pow_succ (-1 : ℝ) (max K 2)]
        ring
      linarith
    have habs : (2 : ℝ) ≤ |x (max K 2) - x (max K 2 - 1)| := by
      calc (2 : ℝ) ≤ (-1 : ℝ) ^ (max K 2 + 1) * (x (max K 2) - x (max K 2 - 1)) := hsub_ge
        _ ≤ |(-1 : ℝ) ^ (max K 2 + 1) * (x (max K 2) - x (max K 2 - 1))| := le_abs_self _
        _ = |x (max K 2) - x (max K 2 - 1)| := by
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    linarith
  exact ⟨hf_conv, hf_lip, hne, by norm_num [p], by norm_num [p], by norm_num [s], by norm_num [δ],
    by norm_num [s], htriga, hind, h1_not_bigO, h2_not_bigO, h3_not_lim, h4_not_bigO⟩

end StepSizeCounterexample

end

end Papers.arxiv_2601_23035
