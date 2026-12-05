module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Beck-Tiefenbach, Robin Kaiser, Julia
   Überbacher, "Limit shape of single-source stochastic sandpiles with $p$-topplings on
   $\mathbb{Z}$", arXiv:2605.10361v1, https://arxiv.org/abs/2605.10361v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2605_10361.LimitShape

import PaperLib.Probability.CentralLimitTheorem.HallHeyde
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky

/-!
# Boundary Fluctuations and Central Limit Theorem for Single-Source Stochastic Sandpiles

This module completes the formalization of `arxiv-2605.10361` by proving the weak laws for the final
square center of mass and stabilization time (`\label{lem:weak-law-for-Kn}`), the convergence in
probability of the normalized quadratic variation of the center-of-mass martingale
(`\label{lem:squared-difference-conv}`), the central limit theorem for the final center of mass
via Layer 3's standard Lean axioms Hall–Heyde optional-quadratic-variation martingale CLT, the
central limit
theorem for the left and right boundary fluctuations (`\label{thm:main2}`) via metric Slutsky
transfer, and an explicit non-degenerate intended-domain witness at `p = 1 / 2`, `n = 2`.

## Main declarations

* `Papers.arxiv_2605_10361.tendstoInMeasure_sqCenterOfMass_finalConfig_div`,
  `Papers.arxiv_2605_10361.tendstoInMeasure_stabTime_div`:
  weak laws (`\label{lem:weak-law-for-Kn}`): `S_{K_n}^{(n)} / n^3 →^P 1 / 12` and
  `K_n / n^3 →^P 1 / (24 * p)` for `0 < p ≤ 1`.
* `Papers.arxiv_2605_10361.tendstoInMeasure_sum_centerOfMass_diff_sq_div`:
  quadratic-variation convergence (`\label{lem:squared-difference-conv}`):
  `(∑ i ∈ Icc 1 (n^5), (M_i^{(n)} - M_{i-1}^{(n)})^2) / n^3 →^P (1 - p) / 12`.
* `Papers.arxiv_2605_10361.tendstoInDistribution_centerOfMass_pow_five_div`,
  `Papers.arxiv_2605_10361.tendstoInDistribution_centerOfMass_finalConfig_div`:
  central limit theorem for `M_{n^5}^{(n)} / n^{3/2}` and `M_{K_n}^{(n)} / n^{3/2}` with limit
  `N(0, (1 - p) / 12)`.
* `Papers.arxiv_2605_10361.tendstoInDistribution_leftBoundary_fluct`,
  `Papers.arxiv_2605_10361.tendstoInDistribution_rightBoundary_fluct`:
  Gaussian boundary fluctuations (`\label{thm:main2}`):
  `(l_n + n / 2) / √n →^D N(0, (1 - p) / 12)` and `(r_n - n / 2) / √n →^D N(0, (1 - p) / 12)`.
* `Papers.arxiv_2605_10361.exists_nondegenerate_sandpile_witness`:
  joint non-vacuity witness on a genuine stabilizing configuration at `p = 1 / 2`, `n = 2` with a
  vacant interior hole and non-degenerate positive Gaussian limit variance `1 / 24`.

## Source correspondence

Corresponds to Sections 1 (`\label{thm:main2}`) and 4 (`\label{sec:gaussian}`) of
`single-source-paper.tex`:
* Lines 219–246 (`\label{lem:weak-law-for-Kn}`):
  `tendstoInMeasure_sqCenterOfMass_finalConfig_div`, `tendstoInMeasure_stabTime_div`.
* Lines 248–265 (`\label{lem:squared-difference-conv}`):
  `tendstoInMeasure_sum_centerOfMass_diff_sq_div`.
* Lines 267–284 (center-of-mass CLT proposition):
  `tendstoInDistribution_centerOfMass_pow_five_div`,
  `tendstoInDistribution_centerOfMass_finalConfig_div`.
* Lines 81–87, 286–300 (`\label{thm:main2}`):
  `tendstoInDistribution_leftBoundary_fluct`, `tendstoInDistribution_rightBoundary_fluct`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2605_10361

/-! ### Weak Laws for Final Square Center of Mass and Stabilization Time -/

private lemma measurable_int_toReal : Measurable (fun x : ℤ ↦ (x : ℝ)) :=
  fun _ _ ↦ (Set.to_countable _).measurableSet

private lemma measurable_enat_toENNReal : Measurable (fun m : ℕ∞ ↦ (m : ℝ≥0∞)) :=
  fun _ _ ↦ (Set.to_countable _).measurableSet

private lemma measurable_toReal_stabTime (n : ℕ) :
    Measurable (fun ω ↦ (stabTime n ω : ℝ≥0∞).toReal) :=
  (measurable_enat_toENNReal.comp (measurable_stabTime n)).ennreal_toReal

private lemma measureReal_abs_ge_le_integral_sq' {μ : Measure StackSpace} [IsProbabilityMeasure μ]
    {f : StackSpace → ℝ} (hint : Integrable (fun ω ↦ f ω ^ 2) μ) {δ : ℝ} (hδ : 0 < δ) :
    μ.real {ω | δ ≤ |f ω|} ≤ (∫ ω, f ω ^ 2 ∂μ) / δ ^ 2 := by
  have hsub : {ω | δ ≤ |f ω|} ⊆ {ω | δ ^ 2 ≤ f ω ^ 2} := fun ω hω ↦ by
    rw [Set.mem_ofPred_eq] at hω ⊢
    rw [← sq_abs (f ω)]
    exact pow_le_pow_left₀ hδ.le hω 2
  have hmk := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun ω ↦ sq_nonneg (f ω)) hint (δ ^ 2)
  have hle : δ ^ 2 * μ.real {ω | δ ≤ |f ω|} ≤ ∫ ω, f ω ^ 2 ∂μ :=
    (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (sq_nonneg δ)).trans hmk
  exact (le_div_iff₀' (sq_pos_of_pos hδ)).mpr hle

private lemma sum_Icc_sq_formula (m : ℕ) :
    ∑ i ∈ Finset.Icc 1 m, (i : ℝ) ^ 2 = (m : ℝ) ^ 3 / 3 + (m : ℝ) ^ 2 / 2 + (m : ℝ) / 6 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by rw [Finset.mem_Icc]; omega), ih]
    push_cast; ring

private lemma abs_cube_div_three_sub_le {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    |a ^ 3 / 3 - b ^ 3 / 3| ≤ |a - b| := by
  have hid : a ^ 3 / 3 - b ^ 3 / 3 = (a - b) * ((a ^ 2 + a * b + b ^ 2) / 3) := by ring
  have hq : |(a ^ 2 + a * b + b ^ 2) / 3| ≤ 1 := by
    rw [abs_div, show |(3 : ℝ)| = 3 by norm_num, div_le_one (by norm_num)]
    calc |a ^ 2 + a * b + b ^ 2|
        ≤ |a ^ 2 + a * b| + |b ^ 2| := abs_add_le _ _
      _ ≤ (|a ^ 2| + |a * b|) + |b ^ 2| := add_le_add (abs_add_le _ _) le_rfl
      _ = |a| ^ 2 + |a| * |b| + |b| ^ 2 := by simp only [abs_pow, abs_mul]
      _ ≤ 1 ^ 2 + 1 * 1 + 1 ^ 2 := by gcongr
      _ = 3 := by norm_num
  rw [hid, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) hq

private lemma abs_sqCenterOfMass_div_sub_le {n : ℕ} (hn : 1 ≤ n) {ω : StackSpace}
    (hfin : stabTime n ω < ⊤) :
    |sqCenterOfMass (finalConfig n ω) / (n : ℝ) ^ 3 - 1 / 12| ≤
      |(rightBoundary (finalConfig n ω) : ℝ) / (n : ℝ) - 1 / 2| +
        |(leftBoundary (finalConfig n ω) : ℝ) / (n : ℝ) - (-1 / 2)| + 3 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsq := sqCenterOfMass_finalConfig_eq hn hfin
  rw [sum_Icc_sq_formula, sum_Icc_sq_formula] at hsq
  have hr_nn : 0 ≤ rightBoundary (finalConfig n ω) := rightBoundary_finalConfig_nonneg hn hfin
  have hr_lt : rightBoundary (finalConfig n ω) < (n : ℤ) :=
    rightBoundary_finalConfig_lt_natCast hn hfin
  have hl_np : leftBoundary (finalConfig n ω) ≤ 0 := leftBoundary_finalConfig_nonpos hn hfin
  have hl_gt : -(n : ℤ) < leftBoundary (finalConfig n ω) :=
    neg_natCast_lt_leftBoundary_finalConfig hn hfin
  have hr_cast : ((rightBoundary (finalConfig n ω)).toNat : ℝ) =
      (rightBoundary (finalConfig n ω) : ℝ) := by
    calc ((rightBoundary (finalConfig n ω)).toNat : ℝ)
        = (((rightBoundary (finalConfig n ω)).toNat : ℤ) : ℝ) := (Int.cast_natCast _).symm
      _ = (rightBoundary (finalConfig n ω) : ℝ) := by
          rw [show ((rightBoundary (finalConfig n ω)).toNat : ℤ) =
            rightBoundary (finalConfig n ω) by omega]
  have hl_cast : ((leftBoundary (finalConfig n ω)).natAbs : ℝ) =
      -(leftBoundary (finalConfig n ω) : ℝ) := by
    calc ((leftBoundary (finalConfig n ω)).natAbs : ℝ)
        = (((leftBoundary (finalConfig n ω)).natAbs : ℤ) : ℝ) := (Int.cast_natCast _).symm
      _ = -((leftBoundary (finalConfig n ω) : ℤ) : ℝ) := by
          rw [show ((leftBoundary (finalConfig n ω)).natAbs : ℤ) =
            -leftBoundary (finalConfig n ω) by omega, Int.cast_neg]
  rw [hr_cast, hl_cast] at hsq
  let xr : ℝ := (rightBoundary (finalConfig n ω) : ℝ) / (n : ℝ)
  let xl : ℝ := -(leftBoundary (finalConfig n ω) : ℝ) / (n : ℝ)
  have hxr_nn : 0 ≤ xr := div_nonneg (by exact_mod_cast hr_nn) hn_pos.le
  have hxr_le : xr ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hr_lt.le)
  have hxl_nn : 0 ≤ xl := div_nonneg (neg_nonneg.mpr (by exact_mod_cast hl_np)) hn_pos.le
  have hxl_le : xl ≤ 1 := (div_le_one hn_pos).mpr (by
    have : -(leftBoundary (finalConfig n ω) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega :
      -leftBoundary (finalConfig n ω) ≤ (n : ℤ))
    exact this)
  have hh_le : |(holeVertex (finalConfig n ω) : ℝ)| ≤ (n : ℝ) := by
    exact_mod_cast abs_holeVertex_finalConfig_le n ω
  have hsplit : sqCenterOfMass (finalConfig n ω) / (n : ℝ) ^ 3 - 1 / 12 =
      (xr ^ 3 / 3 - (1 / 2 : ℝ) ^ 3 / 3) + (xl ^ 3 / 3 - (1 / 2 : ℝ) ^ 3 / 3) +
        (xr ^ 2 / (2 * (n : ℝ)) + xr / (6 * (n : ℝ) ^ 2) +
          xl ^ 2 / (2 * (n : ℝ)) + xl / (6 * (n : ℝ) ^ 2) -
          (holeVertex (finalConfig n ω) : ℝ) ^ 2 / (n : ℝ) ^ 3) := by
    rw [hsq]; dsimp only [xr, xl]; field_simp [hn_pos.ne']; ring
  have hc1 : |xr ^ 3 / 3 - (1 / 2 : ℝ) ^ 3 / 3| ≤ |xr - 1 / 2| :=
    abs_cube_div_three_sub_le (abs_le.mpr ⟨by linarith, hxr_le⟩) (by norm_num)
  have hc2 : |xl ^ 3 / 3 - (1 / 2 : ℝ) ^ 3 / 3| ≤ |xl - 1 / 2| :=
    abs_cube_div_three_sub_le (abs_le.mpr ⟨by linarith, hxl_le⟩) (by norm_num)
  have hxl_eq : |xl - 1 / 2| = |(leftBoundary (finalConfig n ω) : ℝ) / (n : ℝ) - (-1 / 2)| := by
    dsimp only [xl]; rw [show -((leftBoundary (finalConfig n ω) : ℝ)) / (n : ℝ) - 1 / 2 =
      -((leftBoundary (finalConfig n ω) : ℝ) / (n : ℝ) - (-1 / 2)) by ring, abs_neg]
  have hrem : |xr ^ 2 / (2 * (n : ℝ)) + xr / (6 * (n : ℝ) ^ 2) +
      xl ^ 2 / (2 * (n : ℝ)) + xl / (6 * (n : ℝ) ^ 2) -
      (holeVertex (finalConfig n ω) : ℝ) ^ 2 / (n : ℝ) ^ 3| ≤ 3 / (n : ℝ) := by
    have h1 : |xr ^ 2 / (2 * (n : ℝ))| ≤ 1 / (2 * (n : ℝ)) := by
      rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (by positivity))]
      exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
    have h2 : |xr / (6 * (n : ℝ) ^ 2)| ≤ 1 / (6 * (n : ℝ) ^ 2) := by
      rw [abs_of_nonneg (div_nonneg hxr_nn (by positivity))]
      exact div_le_div_of_nonneg_right hxr_le (by positivity)
    have h3 : |xl ^ 2 / (2 * (n : ℝ))| ≤ 1 / (2 * (n : ℝ)) := by
      rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (by positivity))]
      exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
    have h4 : |xl / (6 * (n : ℝ) ^ 2)| ≤ 1 / (6 * (n : ℝ) ^ 2) := by
      rw [abs_of_nonneg (div_nonneg hxl_nn (by positivity))]
      exact div_le_div_of_nonneg_right hxl_le (by positivity)
    have h5 : |(holeVertex (finalConfig n ω) : ℝ) ^ 2 / (n : ℝ) ^ 3| ≤ 1 / (n : ℝ) := by
      rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (by positivity))]
      have hh_sq : (holeVertex (finalConfig n ω) : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by
        rw [← sq_abs (holeVertex (finalConfig n ω) : ℝ)]
        exact pow_le_pow_left₀ (abs_nonneg _) hh_le 2
      calc (holeVertex (finalConfig n ω) : ℝ) ^ 2 / (n : ℝ) ^ 3
          ≤ (n : ℝ) ^ 2 / (n : ℝ) ^ 3 := div_le_div_of_nonneg_right hh_sq (by positivity)
        _ = 1 / (n : ℝ) := by field_simp [hn_pos.ne']
    have hn_sq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith
    have h6 : 1 / (6 * (n : ℝ) ^ 2) ≤ 1 / (6 * (n : ℝ)) := by gcongr
    have hsum_bd : 1 / (2 * (n : ℝ)) + 1 / (6 * (n : ℝ) ^ 2) +
        1 / (2 * (n : ℝ)) + 1 / (6 * (n : ℝ) ^ 2) + 1 / (n : ℝ) ≤ 3 / (n : ℝ) := by
      calc 1 / (2 * (n : ℝ)) + 1 / (6 * (n : ℝ) ^ 2) +
            1 / (2 * (n : ℝ)) + 1 / (6 * (n : ℝ) ^ 2) + 1 / (n : ℝ)
          ≤ 1 / (2 * (n : ℝ)) + 1 / (6 * (n : ℝ)) +
            1 / (2 * (n : ℝ)) + 1 / (6 * (n : ℝ)) + 1 / (n : ℝ) := by linarith
        _ = (7 / 3) / (n : ℝ) := by ring
        _ ≤ 3 / (n : ℝ) := div_le_div_of_nonneg_right (by norm_num) hn_pos.le
    calc |xr ^ 2 / (2 * (n : ℝ)) + xr / (6 * (n : ℝ) ^ 2) +
            xl ^ 2 / (2 * (n : ℝ)) + xl / (6 * (n : ℝ) ^ 2) -
            (holeVertex (finalConfig n ω) : ℝ) ^ 2 / (n : ℝ) ^ 3|
        ≤ |xr ^ 2 / (2 * (n : ℝ)) + xr / (6 * (n : ℝ) ^ 2) +
            xl ^ 2 / (2 * (n : ℝ)) + xl / (6 * (n : ℝ) ^ 2)| +
            |(holeVertex (finalConfig n ω) : ℝ) ^ 2 / (n : ℝ) ^ 3| := abs_sub _ _
      _ ≤ |xr ^ 2 / (2 * (n : ℝ)) + xr / (6 * (n : ℝ) ^ 2) + xl ^ 2 / (2 * (n : ℝ))| +
            |xl / (6 * (n : ℝ) ^ 2)| + |(holeVertex (finalConfig n ω) : ℝ) ^ 2 / (n : ℝ) ^ 3| :=
            add_le_add (abs_add_le _ _) le_rfl
      _ ≤ |xr ^ 2 / (2 * (n : ℝ)) + xr / (6 * (n : ℝ) ^ 2)| + |xl ^ 2 / (2 * (n : ℝ))| +
            |xl / (6 * (n : ℝ) ^ 2)| + |(holeVertex (finalConfig n ω) : ℝ) ^ 2 / (n : ℝ) ^ 3| := by
            linarith [abs_add_le (xr ^ 2 / (2 * (n : ℝ)) + xr / (6 * (n : ℝ) ^ 2))
              (xl ^ 2 / (2 * (n : ℝ)))]
      _ ≤ |xr ^ 2 / (2 * (n : ℝ))| + |xr / (6 * (n : ℝ) ^ 2)| + |xl ^ 2 / (2 * (n : ℝ))| +
            |xl / (6 * (n : ℝ) ^ 2)| + |(holeVertex (finalConfig n ω) : ℝ) ^ 2 / (n : ℝ) ^ 3| := by
            linarith [abs_add_le (xr ^ 2 / (2 * (n : ℝ))) (xr / (6 * (n : ℝ) ^ 2))]
      _ ≤ 3 / (n : ℝ) := by linarith
  rw [hsplit]
  calc _ ≤ |(xr ^ 3 / 3 - (1 / 2 : ℝ) ^ 3 / 3) + (xl ^ 3 / 3 - (1 / 2 : ℝ) ^ 3 / 3)| +
          |xr ^ 2 / (2 * (n : ℝ)) + xr / (6 * (n : ℝ) ^ 2) +
            xl ^ 2 / (2 * (n : ℝ)) + xl / (6 * (n : ℝ) ^ 2) -
            (holeVertex (finalConfig n ω) : ℝ) ^ 2 / (n : ℝ) ^ 3| := abs_add_le _ _
    _ ≤ (|xr ^ 3 / 3 - (1 / 2 : ℝ) ^ 3 / 3| + |xl ^ 3 / 3 - (1 / 2 : ℝ) ^ 3 / 3|) +
          3 / (n : ℝ) := add_le_add (abs_add_le _ _) hrem
    _ ≤ |xr - 1 / 2| + |xl - 1 / 2| + 3 / (n : ℝ) := by linarith
    _ = _ := by rw [hxl_eq]

/-- Weak law of large numbers for the final square center of mass:
`sqCenterOfMass (finalConfig n ·) / n ^ 3` converges in probability to `1 / 12` for `0 < p ≤ 1`.
-/
theorem tendstoInMeasure_sqCenterOfMass_finalConfig_div {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    TendstoInMeasure (sandpileMeasure p hp0.le hp1)
      (fun (n : ℕ) ω ↦ sqCenterOfMass (finalConfig n ω) / (n : ℝ) ^ 3)
      atTop (fun _ ↦ (1 / 12 : ℝ)) := by
  let μ := sandpileMeasure p hp0.le hp1
  rw [tendstoInMeasure_iff_measureReal_dist]
  intro ε hε
  let N₀ : ℕ := Nat.ceil (8 / ε) + 1
  have hr_lim := (tendstoInMeasure_iff_measureReal_dist.mp
    (tendstoInMeasure_rightBoundary_div hp0 hp1)) (ε / 4) (by positivity)
  have hl_lim := (tendstoInMeasure_iff_measureReal_dist.mp
    (tendstoInMeasure_leftBoundary_div hp0 hp1)) (ε / 4) (by positivity)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (by simpa only [add_zero] using hr_lim.add hl_lim)
  filter_upwards [eventually_ge_atTop (max N₀ 1)] with n hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hnN : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have h3n : 3 / (n : ℝ) < ε / 2 := by
    have h8ε : 8 / ε ≤ (n : ℝ) :=
      (Nat.le_ceil (8 / ε)).trans (Nat.cast_le.mpr (le_trans (Nat.le_succ _) hnN))
    have hle : 3 / (n : ℝ) ≤ 3 * ε / 8 := by
      calc 3 / (n : ℝ) ≤ 3 / (8 / ε) := by gcongr
        _ = 3 * ε / 8 := by field_simp
    linarith
  have hsub : {ω | ε ≤ dist (sqCenterOfMass (finalConfig n ω) / (n : ℝ) ^ 3) (1 / 12)} ∩
      {ω | stabTime n ω < ⊤} ⊆
      {ω | ε / 4 ≤ dist ((rightBoundary (finalConfig n ω) : ℝ) / (n : ℝ)) (1 / 2)} ∪
        {ω | ε / 4 ≤ dist ((leftBoundary (finalConfig n ω) : ℝ) / (n : ℝ)) (-1 / 2)} := by
    intro ω ⟨hω, hfin⟩
    rw [Set.mem_ofPred_eq, Real.dist_eq] at hω
    simp only [Set.mem_union, Set.mem_ofPred_eq, Real.dist_eq]
    by_contra hnot
    rw [not_or, not_le, not_le] at hnot
    linarith [abs_sqCenterOfMass_div_sub_le hn1 hfin]
  have hcongr : μ.real {ω | ε ≤ dist (sqCenterOfMass (finalConfig n ω) / (n : ℝ) ^ 3) (1 / 12)} =
      μ.real ({ω | ε ≤ dist (sqCenterOfMass (finalConfig n ω) / (n : ℝ) ^ 3) (1 / 12)} ∩
        {ω | stabTime n ω < ⊤}) := by
    refine measureReal_congr ?_
    filter_upwards [ae_lt_top_stabTime hp0 hp1 n] with ω hfin
    exact ⟨fun h ↦ ⟨h, hfin⟩, fun h ↦ h.1⟩
  rw [hcongr]
  exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

/-- Weak law of large numbers for the stabilization time (`\label{lem:weak-law-for-Kn}`):
`(stabTime n · : ℝ≥0∞).toReal / n ^ 3` converges in probability to `1 / (24 * p)` for
`0 < p ≤ 1`. -/
theorem tendstoInMeasure_stabTime_div {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    TendstoInMeasure (sandpileMeasure p hp0.le hp1)
      (fun (n : ℕ) ω ↦ (stabTime n ω : ℝ≥0∞).toReal / (n : ℝ) ^ 3)
      atTop (fun _ ↦ 1 / (24 * p)) := by
  let μ := sandpileMeasure p hp0.le hp1
  rw [tendstoInMeasure_iff_measureReal_dist]
  intro ε hε
  have hS := (tendstoInMeasure_iff_measureReal_dist.mp
    (tendstoInMeasure_sqCenterOfMass_finalConfig_div hp0 hp1)) (p * ε) (mul_pos hp0 hε)
  have hdev : Tendsto (fun (n : ℕ) ↦ μ.real {ω | p * ε ≤
      |(sqCenterOfMass (finalConfig n ω) - 2 * p * (stabTime n ω : ℝ≥0∞).toReal) /
        (n : ℝ) ^ 3|}) atTop (𝓝 0) := by
    have hbd (n : ℕ) (hn : 1 ≤ n) :
        μ.real {ω | p * ε ≤
          |(sqCenterOfMass (finalConfig n ω) - 2 * p * (stabTime n ω : ℝ≥0∞).toReal) /
            (n : ℝ) ^ 3|} ≤ 25 / (2 * p * (p * ε) ^ 2 * (n : ℝ)) := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hset : {ω | p * ε ≤
            |(sqCenterOfMass (finalConfig n ω) - 2 * p * (stabTime n ω : ℝ≥0∞).toReal) /
              (n : ℝ) ^ 3|} =
          {ω | (p * ε) * (n : ℝ) ^ 3 ≤
            |sqCenterOfMass (finalConfig n ω) - 2 * p * (stabTime n ω : ℝ≥0∞).toReal|} := by
        ext ω
        simp only [Set.mem_ofPred_eq, abs_div, abs_pow, abs_of_pos hn_pos,
          le_div_iff₀ (pow_pos hn_pos 3)]
      rw [hset]
      refine (measureReal_abs_ge_le_integral_sq' (integrable_hatSqCenterOfMass_final_sq hp0 hp1 n)
        (by positivity)).trans ?_
      have hint := integral_hatSqCenterOfMass_final_sq_le hp0 hp1 n
      have h2n3 : (2 * (n : ℝ) + 3) ^ 2 ≤ 25 * (n : ℝ) ^ 2 := by
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        nlinarith
      calc (∫ ω, (sqCenterOfMass (finalConfig n ω) -
              2 * p * (stabTime n ω : ℝ≥0∞).toReal) ^ 2 ∂μ) / ((p * ε) * (n : ℝ) ^ 3) ^ 2
          ≤ ((2 * (n : ℝ) + 3) ^ 2 * (n : ℝ) ^ 3 / (2 * p)) /
              ((p * ε) * (n : ℝ) ^ 3) ^ 2 := div_le_div_of_nonneg_right hint (sq_nonneg _)
        _ ≤ (25 * (n : ℝ) ^ 2 * (n : ℝ) ^ 3 / (2 * p)) /
              ((p * ε) * (n : ℝ) ^ 3) ^ 2 := by gcongr
        _ = 25 / (2 * p * (p * ε) ^ 2 * (n : ℝ)) := by
            field_simp [hn_pos.ne', hp0.ne', hε.ne']
    have hlim : Tendsto (fun (n : ℕ) ↦ 25 / (2 * p * (p * ε) ^ 2 * (n : ℝ))) atTop (𝓝 0) := by
      have heq : (fun (n : ℕ) ↦ 25 / (2 * p * (p * ε) ^ 2 * (n : ℝ))) =
          fun (n : ℕ) ↦ (25 / (2 * p * (p * ε) ^ 2)) * ((n : ℝ)⁻¹) := by ext n; ring
      rw [heq]
      conv_rhs => rw [← mul_zero (25 / (2 * p * (p * ε) ^ 2))]
      exact tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg)
      ((eventually_ge_atTop 1).mono hbd) hlim
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (by simpa only [add_zero] using hS.add hdev)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsub : {ω | ε ≤ dist ((stabTime n ω : ℝ≥0∞).toReal / (n : ℝ) ^ 3) (1 / (24 * p))} ⊆
      {ω | p * ε ≤ dist (sqCenterOfMass (finalConfig n ω) / (n : ℝ) ^ 3) (1 / 12)} ∪
        {ω | p * ε ≤ |(sqCenterOfMass (finalConfig n ω) -
          2 * p * (stabTime n ω : ℝ≥0∞).toReal) / (n : ℝ) ^ 3|} := by
    intro ω hω
    rw [Set.mem_ofPred_eq, Real.dist_eq] at hω
    simp only [Set.mem_union, Set.mem_ofPred_eq, Real.dist_eq]
    by_contra hnot
    rw [not_or, not_le, not_le] at hnot
    have hid : 2 * p * ((stabTime n ω : ℝ≥0∞).toReal / (n : ℝ) ^ 3 - 1 / (24 * p)) =
        (sqCenterOfMass (finalConfig n ω) / (n : ℝ) ^ 3 - 1 / 12) -
          (sqCenterOfMass (finalConfig n ω) - 2 * p * (stabTime n ω : ℝ≥0∞).toReal) /
            (n : ℝ) ^ 3 := by
      field_simp [hp0.ne', hn_pos.ne']; ring
    have hlt : 2 * p * |(stabTime n ω : ℝ≥0∞).toReal / (n : ℝ) ^ 3 - 1 / (24 * p)| <
        2 * p * ε := by
      nth_rw 1 [← abs_of_pos (mul_pos zero_lt_two hp0)]
      rw [← abs_mul, hid]
      exact (abs_sub _ _).trans_lt (by linarith)
    linarith [mul_le_mul_of_nonneg_left hω (by positivity : 0 ≤ 2 * p)]
  exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

/-! ### Quadratic Variation Convergence of the Center-of-Mass Martingale -/

private lemma measureReal_stabTime_gt_le {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (n k : ℕ)
    (hk : 1 ≤ k) :
    (sandpileMeasure p hp0.le hp1).real {ω | (k : ℕ∞) < stabTime n ω} ≤
      (n : ℝ) ^ 3 / (2 * p * (k : ℝ)) := by
  let μ := sandpileMeasure p hp0.le hp1
  have hsub : {ω | (k : ℕ∞) < stabTime n ω} ⊆ {ω | (k : ℝ≥0∞) ≤ (stabTime n ω : ℝ≥0∞)} := by
    intro ω hω
    rw [Set.mem_ofPred_eq] at hω ⊢
    exact ENat.toENNReal_mono hω.le
  have hmk := mul_meas_ge_le_lintegral₀ (μ := μ)
    (measurable_enat_toENNReal.comp (measurable_stabTime n)).aemeasurable (k : ℝ≥0∞)
  have hle : (k : ℝ≥0∞) * μ {ω | (k : ℕ∞) < stabTime n ω} ≤
      ENNReal.ofReal ((n : ℝ) ^ 3 / (2 * p)) :=
    (mul_le_mul_of_nonneg_left (measure_mono hsub) (by positivity)).trans
      (hmk.trans (lintegral_stabTime_le hp0 hp1 n))
  have hk_ne : (k : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdiv : μ {ω | (k : ℕ∞) < stabTime n ω} ≤
      ENNReal.ofReal ((n : ℝ) ^ 3 / (2 * p)) / (k : ℝ≥0∞) :=
    (ENNReal.le_div_iff_mul_le (Or.inl hk_ne) (Or.inl (ENNReal.natCast_ne_top k))).mpr
      (by simpa [mul_comm] using hle)
  have hto := ENNReal.toReal_mono (ENNReal.div_ne_top ENNReal.ofReal_ne_top hk_ne) hdiv
  have hrhs : (ENNReal.ofReal ((n : ℝ) ^ 3 / (2 * p)) / (k : ℝ≥0∞)).toReal =
      (n : ℝ) ^ 3 / (2 * p * (k : ℝ)) := by
    rw [ENNReal.toReal_div, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_natCast]
    ring
  rw [show μ {ω | (k : ℕ∞) < stabTime n ω} =
    sandpileMeasure p hp0.le hp1 {ω | (k : ℕ∞) < stabTime n ω} from rfl, hrhs] at hto
  simpa only [Measure.real_def] using hto

private lemma sum_Icc_succ_eq_sum_range (f : ℕ → ℕ → ℝ) (m : ℕ) :
    ∑ i ∈ Finset.Icc 1 m, f i (i - 1) = ∑ l ∈ Finset.range m, f (l + 1) l := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by rw [Finset.mem_Icc]; omega),
      Finset.sum_range_succ, Nat.add_sub_cancel, ih]; ring

/-- Convergence in probability of the normalized quadratic variation of the center-of-mass
martingale (`\label{lem:squared-difference-conv}`): for `0 < p ≤ 1`,
`(∑ i ∈ Finset.Icc 1 (n^5), (M_i^{(n)} - M_{i-1}^{(n)})^2) / n^3 →^P (1 - p) / 12`. -/
theorem tendstoInMeasure_sum_centerOfMass_diff_sq_div {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    TendstoInMeasure (sandpileMeasure p hp0.le hp1)
      (fun (n : ℕ) ω ↦
        (∑ i ∈ Finset.Icc 1 (n ^ 5),
          (centerOfMass (sandpileConfig n i ω) -
            centerOfMass (sandpileConfig n (i - 1) ω)) ^ 2) / (n : ℝ) ^ 3)
      atTop (fun _ ↦ (1 - p) / 12) := by
  let μ := sandpileMeasure p hp0.le hp1
  rw [tendstoInMeasure_iff_measureReal_dist]
  intro ε hε
  have hW_lim : Tendsto (fun (n : ℕ) ↦ μ.real {ω | ε / 2 ≤
      |centerOfMassQuadVarDev n p (n ^ 5) ω / (n : ℝ) ^ 3|}) atTop (𝓝 0) := by
    have hbd (n : ℕ) (hn : 1 ≤ n) :
        μ.real {ω | ε / 2 ≤ |centerOfMassQuadVarDev n p (n ^ 5) ω / (n : ℝ) ^ 3|} ≤
          16 / (ε ^ 2 * (n : ℝ)) := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hset : {ω | ε / 2 ≤ |centerOfMassQuadVarDev n p (n ^ 5) ω / (n : ℝ) ^ 3|} =
          {ω | (ε / 2) * (n : ℝ) ^ 3 ≤ |centerOfMassQuadVarDev n p (n ^ 5) ω|} := by
        ext ω
        simp only [Set.mem_ofPred_eq, abs_div, abs_pow, abs_of_pos hn_pos,
          le_div_iff₀ (pow_pos hn_pos 3)]
      rw [hset]
      have hint := (memLp_two_centerOfMassQuadVarDev hp0.le hp1 n (n ^ 5)).integrable_sq
      refine (measureReal_abs_ge_le_integral_sq' hint (by positivity)).trans ?_
      have hsq := integral_centerOfMassQuadVarDev_sq_le hp0.le hp1 n (n ^ 5)
      calc (∫ ω, centerOfMassQuadVarDev n p (n ^ 5) ω ^ 2 ∂μ) /
              ((ε / 2) * (n : ℝ) ^ 3) ^ 2
          ≤ (4 * ((n ^ 5 : ℕ) : ℝ)) / ((ε / 2) * (n : ℝ) ^ 3) ^ 2 :=
            div_le_div_of_nonneg_right hsq (sq_nonneg _)
        _ = 16 / (ε ^ 2 * (n : ℝ)) := by push_cast; field_simp [hn_pos.ne', hε.ne']; ring
    have hlim : Tendsto (fun (n : ℕ) ↦ 16 / (ε ^ 2 * (n : ℝ))) atTop (𝓝 0) := by
      have heq : (fun (n : ℕ) ↦ 16 / (ε ^ 2 * (n : ℝ))) =
          fun (n : ℕ) ↦ (16 / ε ^ 2) * ((n : ℝ)⁻¹) := by ext n; ring
      rw [heq]; conv_rhs => rw [← mul_zero (16 / ε ^ 2)]
      exact tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg)
      ((eventually_ge_atTop 1).mono hbd) hlim
  have hK_lim := (tendstoInMeasure_iff_measureReal_dist.mp
    (tendstoInMeasure_stabTime_div hp0 hp1)) (ε / 4) (by positivity)
  have htail_lim : Tendsto (fun (n : ℕ) ↦ μ.real {ω | ((n ^ 5 : ℕ) : ℕ∞) < stabTime n ω})
      atTop (𝓝 0) := by
    have hbd (n : ℕ) (hn : 1 ≤ n) :
        μ.real {ω | ((n ^ 5 : ℕ) : ℕ∞) < stabTime n ω} ≤ 1 / (2 * p * (n : ℝ) ^ 2) := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have h1 : 1 ≤ n ^ 5 := one_le_pow₀ hn
      refine (measureReal_stabTime_gt_le hp0 hp1 n (n ^ 5) h1).trans_eq ?_
      push_cast; field_simp [hn_pos.ne', hp0.ne']
    have hlim : Tendsto (fun (n : ℕ) ↦ 1 / (2 * p * (n : ℝ) ^ 2)) atTop (𝓝 0) := by
      have heq : (fun (n : ℕ) ↦ 1 / (2 * p * (n : ℝ) ^ 2)) =
          fun (n : ℕ) ↦ (1 / (2 * p)) * (((n : ℝ)⁻¹) ^ 2) := by ext n; ring
      rw [heq]
      have hpow : Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹) ^ 2) atTop (𝓝 0) := by
        simpa only [Function.comp_def, zero_pow two_ne_zero] using
          (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).pow 2
      conv_rhs => rw [← mul_zero (1 / (2 * p))]
      exact tendsto_const_nhds.mul hpow
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg)
      ((eventually_ge_atTop 1).mono hbd) hlim
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (by simpa only [add_zero] using (hW_lim.add hK_lim).add htail_lim)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsub : {ω | ε ≤ dist ((∑ i ∈ Finset.Icc 1 (n ^ 5),
        (centerOfMass (sandpileConfig n i ω) -
          centerOfMass (sandpileConfig n (i - 1) ω)) ^ 2) / (n : ℝ) ^ 3) ((1 - p) / 12)} ⊆
      ({ω | ε / 2 ≤ |centerOfMassQuadVarDev n p (n ^ 5) ω / (n : ℝ) ^ 3|} ∪
        {ω | ε / 4 ≤ dist ((stabTime n ω : ℝ≥0∞).toReal / (n : ℝ) ^ 3) (1 / (24 * p))}) ∪
        {ω | ((n ^ 5 : ℕ) : ℕ∞) < stabTime n ω} := by
    intro ω hω
    rw [Set.mem_ofPred_eq, Real.dist_eq] at hω
    simp only [Set.mem_union, Set.mem_ofPred_eq, Real.dist_eq]
    by_contra hnot
    rw [not_or, not_or, not_le, not_le, not_lt] at hnot
    have hsum_eq := sum_Icc_succ_eq_sum_range
      (fun a b ↦ (centerOfMass (sandpileConfig n a ω) -
        centerOfMass (sandpileConfig n b ω)) ^ 2) (n ^ 5)
    have hW_id : centerOfMassQuadVarDev n p (n ^ 5) ω =
        (∑ i ∈ Finset.Icc 1 (n ^ 5),
          (centerOfMass (sandpileConfig n i ω) -
            centerOfMass (sandpileConfig n (i - 1) ω)) ^ 2) -
          2 * p * (1 - p) * (stabTime n ω : ℝ≥0∞).toReal := by
      rw [centerOfMassQuadVarDev_def, Finset.sum_sub_distrib, ← hsum_eq, ← Finset.mul_sum,
        sum_range_indicator_lt_stabTime_eq_toReal_of_le hnot.2]
    have hid : (∑ i ∈ Finset.Icc 1 (n ^ 5),
          (centerOfMass (sandpileConfig n i ω) -
            centerOfMass (sandpileConfig n (i - 1) ω)) ^ 2) / (n : ℝ) ^ 3 - (1 - p) / 12 =
        centerOfMassQuadVarDev n p (n ^ 5) ω / (n : ℝ) ^ 3 +
          (2 * p * (1 - p)) * ((stabTime n ω : ℝ≥0∞).toReal / (n : ℝ) ^ 3 - 1 / (24 * p)) := by
      rw [hW_id]; field_simp [hp0.ne', hn_pos.ne']; ring
    have hc_nn : 0 ≤ 2 * p * (1 - p) := mul_nonneg (by positivity) (sub_nonneg.mpr hp1)
    have hc_le : 2 * p * (1 - p) ≤ 2 := by nlinarith [hp0.le, hp1]
    have hprod_lt : |(2 * p * (1 - p)) *
        ((stabTime n ω : ℝ≥0∞).toReal / (n : ℝ) ^ 3 - 1 / (24 * p))| < ε / 2 := by
      rw [abs_mul, abs_of_nonneg hc_nn]
      calc (2 * p * (1 - p)) * |(stabTime n ω : ℝ≥0∞).toReal / (n : ℝ) ^ 3 - 1 / (24 * p)|
          ≤ 2 * |(stabTime n ω : ℝ≥0∞).toReal / (n : ℝ) ^ 3 - 1 / (24 * p)| :=
            mul_le_mul_of_nonneg_right hc_le (abs_nonneg _)
        _ < 2 * (ε / 4) := by linarith [hnot.1.2]
        _ = ε / 2 := by ring
    linarith [hid ▸ abs_add_le (centerOfMassQuadVarDev n p (n ^ 5) ω / (n : ℝ) ^ 3)
      ((2 * p * (1 - p)) * ((stabTime n ω : ℝ≥0∞).toReal / (n : ℝ) ^ 3 - 1 / (24 * p)))]
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    (add_le_add (measureReal_union_le _ _) le_rfl))

/-! ### Central Limit Theorem for the Final Center of Mass -/

private noncomputable def flucDenom (n : ℕ) : ℝ :=
  ((max n 1 : ℕ) : ℝ) * √((max n 1 : ℕ) : ℝ)

private lemma flucDenom_eq_of_pos {n : ℕ} (hn : 1 ≤ n) :
    flucDenom n = (n : ℝ) * √(n : ℝ) := by
  simp only [flucDenom, max_eq_left hn]

private lemma one_le_flucDenom (n : ℕ) : 1 ≤ flucDenom n := by
  have hm1 : (1 : ℝ) ≤ ((max n 1 : ℕ) : ℝ) := by exact_mod_cast le_max_right n 1
  have hsqrt : (1 : ℝ) ≤ √((max n 1 : ℕ) : ℝ) := Real.one_le_sqrt.mpr hm1
  dsimp only [flucDenom]
  nlinarith

private lemma flucDenom_sq_of_pos {n : ℕ} (hn : 1 ≤ n) :
    flucDenom n ^ 2 = (n : ℝ) ^ 3 := by
  rw [flucDenom_eq_of_pos hn, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  ring

private lemma natCast_rpow_three_halves (n : ℕ) :
    (n : ℝ) ^ ((3 : ℝ) / 2) = (n : ℝ) * √(n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Real.zero_rpow (by norm_num : ((3 : ℝ) / 2) ≠ 0)]
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num, Real.rpow_add hn_pos, Real.rpow_one,
      ← Real.sqrt_eq_rpow]

private lemma tendsto_inv_flucDenom : Tendsto (fun n ↦ 1 / flucDenom n) atTop (𝓝 0) := by
  refine squeeze_zero'
    (Eventually.of_forall fun n ↦ div_nonneg zero_le_one (zero_le_one.trans (one_le_flucDenom n)))
    ?_ (by simpa only [one_div] using tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hm1 : (1 : ℝ) ≤ √((max n 1 : ℕ) : ℝ) :=
    Real.one_le_sqrt.mpr (by exact_mod_cast le_max_right n 1)
  have hle : (n : ℝ) ≤ flucDenom n := by
    rw [flucDenom_eq_of_pos hn]
    calc (n : ℝ) = (n : ℝ) * 1 := (mul_one _).symm
      _ ≤ (n : ℝ) * √(n : ℝ) :=
          mul_le_mul_of_nonneg_left (max_eq_left hn ▸ hm1) (Nat.cast_nonneg n)
  simpa only [one_div, Function.comp_def] using
    one_div_le_one_div_of_le (Nat.cast_pos.mpr hn) hle

private lemma fold_max_zero_le_of {ι : Type*} (s : Finset ι) {f : ι → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ i ∈ s, f i ≤ c) : s.fold max (0 : ℝ) f ≤ c := by
  classical
  induction s using Finset.induction with
  | empty => simpa using hc
  | insert a t _ ih =>
    rw [Finset.fold_insert_idem]
    exact max_le (hf a (Finset.mem_insert_self a t))
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma fold_max_zero_lt_of {ι : Type*} (s : Finset ι) {f : ι → ℝ} {c : ℝ} (hc : 0 < c)
    (hf : ∀ i ∈ s, f i < c) : s.fold max (0 : ℝ) f < c := by
  classical
  induction s using Finset.induction with
  | empty => simpa using hc
  | insert a t _ ih =>
    rw [Finset.fold_insert_idem]
    exact max_lt (hf a (Finset.mem_insert_self a t))
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma fold_max_zero_nonneg_of {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    0 ≤ s.fold max (0 : ℝ) f := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert _ _ _ ih => rw [Finset.fold_insert_idem]; exact le_max_of_le_right ih

private lemma measurable_fold_max_zero_of {ι : Type*} (s : Finset ι) {f : ι → StackSpace → ℝ}
    (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun ω ↦ s.fold max (0 : ℝ) (fun i ↦ f i ω)) := by
  classical
  induction s using Finset.induction with
  | empty => simp [measurable_const]
  | insert a t _ ih =>
    have heq : (fun ω ↦ (insert a t).fold max (0 : ℝ) (fun i ↦ f i ω)) =
        fun ω ↦ max (f a ω) (t.fold max (0 : ℝ) (fun i ↦ f i ω)) := by
      ext ω; exact Finset.fold_insert_idem
    rw [heq]
    exact (hf a (Finset.mem_insert_self a t)).max (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Central limit theorem for the normalized center of mass at deterministic time `n^5`:
`centerOfMass (sandpileConfig n (n^5) ·) / n^{3/2}` converges in distribution to
`N(0, (1 - p) / 12)` for `0 < p ≤ 1`. -/
theorem tendstoInDistribution_centerOfMass_pow_five_div {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 (Real.toNNReal ((1 - p) / 12))) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ centerOfMass (sandpileConfig n (n ^ 5) ω) / (n : ℝ) ^ ((3 : ℝ) / 2))
      atTop Z (fun _ ↦ sandpileMeasure p hp0.le hp1) P' := by
  let μ := sandpileMeasure p hp0.le hp1
  let S : ℕ → ℕ → StackSpace → ℝ :=
    fun n i ω ↦ (flucDenom n)⁻¹ * centerOfMass (sandpileConfig n i ω)
  let c : ℕ → ℕ := fun n ↦ n ^ 5
  let v : ℝ≥0 := Real.toNNReal ((1 - p) / 12)
  have hS0 : ∀ n ω, S n 0 ω = 0 := fun n ω ↦ by
    simp [S, sandpileConfig_zero, centerOfMass_initialConfig]
  have hS_sm : ∀ n, ∀ i ≤ c n, StronglyMeasurable[sandpileFiltration n i] (S n i) :=
    fun n i _ ↦ (stronglyMeasurable_centerOfMass_sandpileFiltration n i).const_mul _
  have hS_mem : ∀ n, ∀ i ≤ c n, MemLp (S n i) 2 μ :=
    fun n i _ ↦ (memLp_two_centerOfMass_sandpileConfig hp0.le hp1 n i).const_mul _
  have hS_cond : ∀ n, ∀ i ∈ Finset.Icc 1 (c n),
      μ[fun ω ↦ S n i ω - S n (i - 1) ω | sandpileFiltration n (i - 1)] =ᵐ[μ] 0 := by
    intro n i hi
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    let k := i - 1
    have hik : k + 1 = i := Nat.sub_add_cancel hi1
    have hdiff : (fun ω ↦ S n i ω - S n (i - 1) ω) =
        (flucDenom n)⁻¹ • fun ω ↦
          centerOfMass (sandpileConfig n (k + 1) ω) - centerOfMass (sandpileConfig n k ω) := by
      ext ω; dsimp only [S, Pi.smul_apply, smul_eq_mul, k]; rw [hik]; ring
    have hD_cond : μ[fun ω ↦
        centerOfMass (sandpileConfig n (k + 1) ω) - centerOfMass (sandpileConfig n k ω) |
        sandpileFiltration n k] =ᵐ[μ] 0 := by
      have hsub := condExp_sub (integrable_centerOfMass_sandpileConfig hp0.le hp1 n (k + 1))
        (integrable_centerOfMass_sandpileConfig hp0.le hp1 n k) (sandpileFiltration n k)
      have hself := condExp_of_stronglyMeasurable ((sandpileFiltration n).le k)
        (stronglyMeasurable_centerOfMass_sandpileFiltration n k)
        (integrable_centerOfMass_sandpileConfig hp0.le hp1 n k)
      refine hsub.trans ?_
      filter_upwards [condExp_centerOfMass_succ_ae_eq hp0.le hp1 n k] with ω hω
      change μ[fun ω' ↦ centerOfMass (sandpileConfig n (k + 1) ω') | sandpileFiltration n k] ω -
        μ[fun ω' ↦ centerOfMass (sandpileConfig n k ω') | sandpileFiltration n k] ω = 0
      rw [hω, hself, sub_self]
    change μ[fun ω ↦ S n i ω - S n k ω | sandpileFiltration n k] =ᵐ[μ] 0
    rw [show (fun ω ↦ S n i ω - S n k ω) = (fun ω ↦ S n i ω - S n (i - 1) ω) from rfl, hdiff]
    refine (condExp_smul (flucDenom n)⁻¹ (fun ω ↦
      centerOfMass (sandpileConfig n (k + 1) ω) - centerOfMass (sandpileConfig n k ω))
      (sandpileFiltration n k)).trans ?_
    filter_upwards [hD_cond] with ω hω
    change (flucDenom n)⁻¹ • μ[fun ω' ↦ centerOfMass (sandpileConfig n (k + 1) ω') -
      centerOfMass (sandpileConfig n k ω') | sandpileFiltration n k] ω = 0
    rw [hω, Pi.zero_apply, smul_zero]
  have hdiff_le (n i : ℕ) (hi : i ∈ Finset.Icc 1 (c n)) (ω : StackSpace) :
      |S n i ω - S n (i - 1) ω| ≤ 1 / flucDenom n := by
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hstep := abs_centerOfMass_succ_sub_le n (i - 1) ω
    rw [Nat.sub_add_cancel hi1] at hstep
    have hid : S n i ω - S n (i - 1) ω = (flucDenom n)⁻¹ *
        (centerOfMass (sandpileConfig n i ω) - centerOfMass (sandpileConfig n (i - 1) ω)) := by
      dsimp only [S]; ring
    rw [hid, abs_mul, abs_of_pos (inv_pos.mpr (lt_of_lt_of_le zero_lt_one (one_le_flucDenom n))),
      one_div]
    exact mul_le_of_le_one_right (inv_nonneg.mpr (lt_of_lt_of_le zero_lt_one
      (one_le_flucDenom n)).le) hstep
  have hmax_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ μ.real {ω | ε ≤ (Finset.Icc 1 (c n)).fold max (0 : ℝ)
        (fun i ↦ |S n i ω - S n (i - 1) ω|)}) atTop (𝓝 0) := by
    intro ε hε
    refine tendsto_const_nhds.congr'
      ((tendsto_inv_flucDenom.eventually (gt_mem_nhds hε)).mono fun n hn ↦ ?_)
    have heq : {ω | ε ≤ (Finset.Icc 1 (c n)).fold max (0 : ℝ)
        (fun i ↦ |S n i ω - S n (i - 1) ω|)} = ∅ := by
      ext ω
      rw [Set.mem_empty_iff_false, iff_false, Set.mem_ofPred_eq, not_le]
      exact fold_max_zero_lt_of _ hε fun i hi ↦ (hdiff_le n i hi ω).trans_lt hn
    dsimp only; rw [heq, measureReal_empty]
  have hQV_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ μ.real {ω | ε ≤ |(∑ i ∈ Finset.Icc 1 (c n),
        (S n i ω - S n (i - 1) ω) ^ 2) - (v : ℝ)|}) atTop (𝓝 0) := by
    intro ε hε
    have hlim := (tendstoInMeasure_iff_measureReal_dist.mp
      (tendstoInMeasure_sum_centerOfMass_diff_sq_div hp0 hp1)) ε hε
    refine hlim.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    congr 1; ext ω
    have hsq := flucDenom_sq_of_pos hn
    have hsum : ∑ i ∈ Finset.Icc 1 (c n), (S n i ω - S n (i - 1) ω) ^ 2 =
        (∑ i ∈ Finset.Icc 1 (n ^ 5), (centerOfMass (sandpileConfig n i ω) -
          centerOfMass (sandpileConfig n (i - 1) ω)) ^ 2) / (n : ℝ) ^ 3 := by
      simp only [S, c]
      simp_rw [← mul_sub, mul_pow, inv_pow, hsq]
      rw [← Finset.mul_sum]; ring
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, Real.dist_eq]
    dsimp only [v]
    rw [Real.coe_toNNReal _ (div_nonneg (sub_nonneg.mpr hp1) (by norm_num)), hsum]
  have hmax_bdd : ∃ B : ℝ, ∀ n,
      ∫ ω, (Finset.Icc 1 (c n)).fold max (0 : ℝ)
        (fun i ↦ (S n i ω - S n (i - 1) ω) ^ 2) ∂μ ≤ B := by
    refine ⟨1, fun n ↦ ?_⟩
    have hm : Measurable (fun ω ↦ (Finset.Icc 1 (c n)).fold max (0 : ℝ)
        (fun i ↦ (S n i ω - S n (i - 1) ω) ^ 2)) :=
      measurable_fold_max_zero_of _ fun i _ ↦
        (((measurable_centerOfMass_sandpileConfig n i).const_mul _).sub
          ((measurable_centerOfMass_sandpileConfig n (i - 1)).const_mul _)).pow_const 2
    have hle1 (ω : StackSpace) :
        (Finset.Icc 1 (c n)).fold max (0 : ℝ) (fun i ↦ (S n i ω - S n (i - 1) ω) ^ 2) ≤ 1 := by
      refine fold_max_zero_le_of _ zero_le_one fun i hi ↦ ?_
      rw [← sq_abs]
      have h1 : |S n i ω - S n (i - 1) ω| ≤ 1 :=
        (hdiff_le n i hi ω).trans
          (div_le_one_of_le₀ (one_le_flucDenom n) (zero_le_one.trans (one_le_flucDenom n)))
      exact (pow_le_pow_left₀ (abs_nonneg _) h1 2).trans_eq (one_pow 2)
    have hint : Integrable (fun ω ↦ (Finset.Icc 1 (c n)).fold max (0 : ℝ)
        (fun i ↦ (S n i ω - S n (i - 1) ω) ^ 2)) μ :=
      Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (fold_max_zero_nonneg_of _ _)]; exact hle1 ω)
    exact (integral_mono_ae hint (integrable_const (1 : ℝ))
      (Eventually.of_forall hle1)).trans_eq (by simp)
  have hclt := tendstoInDistribution_martingale_Icc_of_optQuadVar
    hS0 hS_sm hS_mem hS_cond hmax_prob hQV_prob hmax_bdd hZ
  have hmeas_lim : ∀ n, AEMeasurable (fun ω ↦ centerOfMass (sandpileConfig n (n ^ 5) ω) /
      (n : ℝ) ^ ((3 : ℝ) / 2)) μ := fun n ↦
    ((measurable_centerOfMass_sandpileConfig n (n ^ 5)).div_const _).aemeasurable
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hclt hmeas_lim fun ε hε ↦ ?_
  refine tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  have heq_set : {ω | ε ≤ dist (centerOfMass (sandpileConfig n (n ^ 5) ω) /
      (n : ℝ) ^ ((3 : ℝ) / 2)) (S n (c n) ω)} = ∅ := by
    ext ω
    rw [Set.mem_empty_iff_false, iff_false, Set.mem_ofPred_eq]
    have hpt : centerOfMass (sandpileConfig n (n ^ 5) ω) / (n : ℝ) ^ ((3 : ℝ) / 2) =
        S n (c n) ω := by
      dsimp only [S, c]
      rw [natCast_rpow_three_halves, ← flucDenom_eq_of_pos hn, div_eq_inv_mul]
    rw [hpt, dist_self]; exact not_le_of_gt hε
  dsimp only; rw [heq_set, measureReal_empty]

/-- Central limit theorem for the normalized center of mass of the final stable configuration:
`centerOfMass (finalConfig n ·) / n^{3/2}` converges in distribution to `N(0, (1 - p) / 12)` for
`0 < p ≤ 1`. -/
theorem tendstoInDistribution_centerOfMass_finalConfig_div {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 (Real.toNNReal ((1 - p) / 12))) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ centerOfMass (finalConfig n ω) / (n : ℝ) ^ ((3 : ℝ) / 2))
      atTop Z (fun _ ↦ sandpileMeasure p hp0.le hp1) P' := by
  let μ := sandpileMeasure p hp0.le hp1
  have hpow5 := tendstoInDistribution_centerOfMass_pow_five_div hp0 hp1 hZ
  have hmeas : ∀ n : ℕ, AEMeasurable
      (fun ω ↦ centerOfMass (finalConfig n ω) / (n : ℝ) ^ ((3 : ℝ) / 2)) μ := fun n ↦
    ((measurable_centerOfMass_finalConfig n).div_const _).aemeasurable
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hpow5 hmeas fun ε hε ↦ ?_
  have hlim : Tendsto (fun (n : ℕ) ↦ 1 / (2 * p * (n : ℝ) ^ 2)) atTop (𝓝 0) := by
    have heq : (fun (n : ℕ) ↦ 1 / (2 * p * (n : ℝ) ^ 2)) =
        fun (n : ℕ) ↦ (1 / (2 * p)) * (((n : ℝ)⁻¹) ^ 2) := by ext n; ring
    rw [heq]
    have hpow : Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹) ^ 2) atTop (𝓝 0) := by
      simpa only [Function.comp_def, zero_pow two_ne_zero] using
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).pow 2
    conv_rhs => rw [← mul_zero (1 / (2 * p))]
    exact tendsto_const_nhds.mul hpow
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hlim
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsub : {ω | ε ≤ dist (centerOfMass (finalConfig n ω) / (n : ℝ) ^ ((3 : ℝ) / 2))
        (centerOfMass (sandpileConfig n (n ^ 5) ω) / (n : ℝ) ^ ((3 : ℝ) / 2))} ⊆
      {ω | ((n ^ 5 : ℕ) : ℕ∞) < stabTime n ω} := fun ω hω ↦ by
    rw [Set.mem_ofPred_eq] at hω ⊢
    by_contra hnot
    rw [not_lt] at hnot
    rw [finalConfig_eq_sandpileConfig_of_stabTime_le hnot, dist_self] at hω
    exact not_le_of_gt hε hω
  refine (measureReal_mono hsub).trans ((measureReal_stabTime_gt_le hp0 hp1 n (n ^ 5)
    (one_le_pow₀ hn)).trans_eq ?_)
  push_cast; field_simp [hn_pos.ne', hp0.ne']

/-! ### Gaussian Fluctuations of the Left and Right Boundaries (`\label{thm:main2}`) -/

private lemma abs_boundary_fluct_sub_centerOfMass_le {n : ℕ} (hn : 1 ≤ n) {ω : StackSpace}
    (hfin : stabTime n ω < ⊤) (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) :
    |(sgn * (((rightBoundary (finalConfig n ω) : ℝ) -
        (leftBoundary (finalConfig n ω) : ℝ) - (n : ℝ)) / (2 * √(n : ℝ))) +
        ((leftBoundary (finalConfig n ω) : ℝ) + (rightBoundary (finalConfig n ω) : ℝ)) /
          (2 * √(n : ℝ))) -
        centerOfMass (finalConfig n ω) / (n : ℝ) ^ ((3 : ℝ) / 2)| ≤
      3 / (2 * √(n : ℝ)) + |centerOfMass (finalConfig n ω) / (n : ℝ) ^ 2| := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsqrt_ge : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  let A : ℝ := (leftBoundary (finalConfig n ω) : ℝ)
  let B : ℝ := (rightBoundary (finalConfig n ω) : ℝ)
  let W : ℝ := B - A + 1
  have hW_ge : (n : ℝ) ≤ W := by
    dsimp only [A, B, W]; exact_mod_cast sub_leftBoundary_finalConfig_ge hn hfin
  have hW_le : W ≤ (n : ℝ) + 1 := by
    dsimp only [A, B, W]; exact_mod_cast sub_leftBoundary_finalConfig_le hn hfin
  have hW_pos : 0 < W := lt_of_lt_of_le hn_pos hW_ge
  have hW_ne : W ≠ 0 := hW_pos.ne'
  have hcm := centerOfMass_finalConfig_eq hn hfin
  have hh_le : |(holeVertex (finalConfig n ω) : ℝ)| ≤ (n : ℝ) := by
    exact_mod_cast abs_holeVertex_finalConfig_le n ω
  have hsum_id : (A + B) / (2 * √(n : ℝ)) -
        centerOfMass (finalConfig n ω) / (n : ℝ) ^ ((3 : ℝ) / 2) =
      centerOfMass (finalConfig n ω) * ((n : ℝ) - W) / ((n : ℝ) * √(n : ℝ) * W) +
        (holeVertex (finalConfig n ω) : ℝ) / (√(n : ℝ) * W) := by
    rw [natCast_rpow_three_halves, hcm]
    dsimp only [A, B, W] at hcm hW_ne ⊢
    field_simp [hn_pos.ne', hsqrt_pos.ne', hW_ne]
    ring
  have hterm1 : |sgn * ((B - A - (n : ℝ)) / (2 * √(n : ℝ)))| ≤ 1 / (2 * √(n : ℝ)) := by
    have hBA : |B - A - (n : ℝ)| ≤ 1 := by
      dsimp only [W] at hW_ge hW_le
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    rw [abs_mul, show |sgn| = 1 by rcases hsgn with rfl | rfl <;> norm_num, one_mul,
      abs_div, abs_of_pos (by positivity : 0 < 2 * √(n : ℝ))]
    exact div_le_div_of_nonneg_right hBA (by positivity)
  have hterm2 : |(holeVertex (finalConfig n ω) : ℝ) / (√(n : ℝ) * W)| ≤ 1 / √(n : ℝ) := by
    rw [abs_div, abs_of_pos (mul_pos hsqrt_pos hW_pos)]
    calc |(holeVertex (finalConfig n ω) : ℝ)| / (√(n : ℝ) * W)
        ≤ (n : ℝ) / (√(n : ℝ) * (n : ℝ)) := by gcongr
      _ = 1 / √(n : ℝ) := by field_simp [hn_pos.ne', hsqrt_pos.ne']
  have hterm3 : |centerOfMass (finalConfig n ω) * ((n : ℝ) - W) / ((n : ℝ) * √(n : ℝ) * W)| ≤
      |centerOfMass (finalConfig n ω) / (n : ℝ) ^ 2| := by
    have hnW : |(n : ℝ) - W| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hden : (n : ℝ) ^ 2 ≤ (n : ℝ) * √(n : ℝ) * W := by
      calc (n : ℝ) ^ 2 = (n : ℝ) * 1 * (n : ℝ) := by ring
        _ ≤ (n : ℝ) * √(n : ℝ) * W := by gcongr
    rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < (n : ℝ) * √(n : ℝ) * W),
      abs_div, abs_pow, abs_of_pos hn_pos]
    calc |centerOfMass (finalConfig n ω)| * |(n : ℝ) - W| / ((n : ℝ) * √(n : ℝ) * W)
        ≤ |centerOfMass (finalConfig n ω)| * 1 / (n : ℝ) ^ 2 := by gcongr
      _ = |centerOfMass (finalConfig n ω)| / (n : ℝ) ^ 2 := by rw [mul_one]
  calc |(sgn * ((B - A - (n : ℝ)) / (2 * √(n : ℝ))) + (A + B) / (2 * √(n : ℝ))) -
          centerOfMass (finalConfig n ω) / (n : ℝ) ^ ((3 : ℝ) / 2)|
      = |sgn * ((B - A - (n : ℝ)) / (2 * √(n : ℝ))) +
          ((A + B) / (2 * √(n : ℝ)) -
            centerOfMass (finalConfig n ω) / (n : ℝ) ^ ((3 : ℝ) / 2))| := by ring_nf
    _ ≤ |sgn * ((B - A - (n : ℝ)) / (2 * √(n : ℝ)))| +
          |(A + B) / (2 * √(n : ℝ)) -
            centerOfMass (finalConfig n ω) / (n : ℝ) ^ ((3 : ℝ) / 2)| := abs_add_le _ _
    _ ≤ 1 / (2 * √(n : ℝ)) +
          (|centerOfMass (finalConfig n ω) * ((n : ℝ) - W) / ((n : ℝ) * √(n : ℝ) * W)| +
            |(holeVertex (finalConfig n ω) : ℝ) / (√(n : ℝ) * W)|) := by
          rw [hsum_id]; exact add_le_add hterm1 (abs_add_le _ _)
    _ ≤ 1 / (2 * √(n : ℝ)) + (|centerOfMass (finalConfig n ω) / (n : ℝ) ^ 2| + 1 / √(n : ℝ)) :=
          add_le_add le_rfl (add_le_add hterm3 hterm2)
    _ = 3 / (2 * √(n : ℝ)) + |centerOfMass (finalConfig n ω) / (n : ℝ) ^ 2| := by ring

private lemma tendstoInDistribution_boundary_fluct_aux {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 (Real.toNNReal ((1 - p) / 12))) P')
    (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ sgn * (((rightBoundary (finalConfig n ω) : ℝ) -
        (leftBoundary (finalConfig n ω) : ℝ) - (n : ℝ)) / (2 * √(n : ℝ))) +
        ((leftBoundary (finalConfig n ω) : ℝ) + (rightBoundary (finalConfig n ω) : ℝ)) /
          (2 * √(n : ℝ)))
      atTop Z (fun _ ↦ sandpileMeasure p hp0.le hp1) P' := by
  let μ := sandpileMeasure p hp0.le hp1
  let Y : ℕ → StackSpace → ℝ := fun n ω ↦
    sgn * (((rightBoundary (finalConfig n ω) : ℝ) -
      (leftBoundary (finalConfig n ω) : ℝ) - (n : ℝ)) / (2 * √(n : ℝ))) +
      ((leftBoundary (finalConfig n ω) : ℝ) + (rightBoundary (finalConfig n ω) : ℝ)) /
        (2 * √(n : ℝ))
  have hY_aem : ∀ n, AEMeasurable (Y n) μ := fun n ↦ by
    have hl := measurable_int_toReal.comp (measurable_leftBoundary_finalConfig n)
    have hr := measurable_int_toReal.comp (measurable_rightBoundary_finalConfig n)
    exact ((((hr.sub hl).sub_const _).div_const _).const_mul _ |>.add
      ((hl.add hr).div_const _)).aemeasurable
  refine tendstoInDistribution_of_tendsto_measure_dist_ge
    (tendstoInDistribution_centerOfMass_finalConfig_div hp0 hp1 hZ) hY_aem fun ε hε ↦ ?_
  let N₀ : ℕ := Nat.ceil ((4 / ε) ^ 2) + 1
  have hcm := (tendstoInMeasure_iff_measureReal_dist.mp
    (tendstoInMeasure_centerOfMass_finalConfig_div_sq hp0 hp1)) (ε / 2) (half_pos hε)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hcm
  filter_upwards [eventually_ge_atTop (max N₀ 1)] with n hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hnN : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have h3s : 3 / (2 * √(n : ℝ)) < ε / 2 := by
    have h4ε : (4 / ε) ^ 2 ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_trans (Nat.le_succ _) hnN))
    have hsqrt_ge : 4 / ε ≤ √(n : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 4 / ε)]
      exact Real.sqrt_le_sqrt h4ε
    have hle : 3 / (2 * √(n : ℝ)) ≤ 3 * ε / 8 := by
      calc 3 / (2 * √(n : ℝ)) ≤ 3 / (2 * (4 / ε)) := by gcongr
        _ = 3 * ε / 8 := by field_simp; ring
    linarith
  have hsub : {ω | ε ≤ dist (Y n ω) (centerOfMass (finalConfig n ω) / (n : ℝ) ^ ((3 : ℝ) / 2))} ∩
      {ω | stabTime n ω < ⊤} ⊆
      {ω | ε / 2 ≤ dist (centerOfMass (finalConfig n ω) / (n : ℝ) ^ 2) 0} := by
    intro ω ⟨hω, hfin⟩
    rw [Set.mem_ofPred_eq, Real.dist_eq, sub_zero]
    rw [Set.mem_ofPred_eq, Real.dist_eq] at hω
    linarith [abs_boundary_fluct_sub_centerOfMass_le hn1 hfin sgn hsgn]
  have hcongr : μ.real {ω | ε ≤ dist (Y n ω)
        (centerOfMass (finalConfig n ω) / (n : ℝ) ^ ((3 : ℝ) / 2))} =
      μ.real ({ω | ε ≤ dist (Y n ω)
        (centerOfMass (finalConfig n ω) / (n : ℝ) ^ ((3 : ℝ) / 2))} ∩
        {ω | stabTime n ω < ⊤}) := by
    refine measureReal_congr ?_
    filter_upwards [ae_lt_top_stabTime hp0 hp1 n] with ω hfin
    exact ⟨fun h ↦ ⟨h, hfin⟩, fun h ↦ h.1⟩
  rw [hcongr]
  exact measureReal_mono hsub

/-- Gaussian fluctuation central limit theorem for the left boundary (`\label{thm:main2}`):
for `0 < p ≤ 1`, `(leftBoundary (finalConfig n ·) + n / 2) / √n` converges in distribution to
`N(0, (1 - p) / 12)`. -/
theorem tendstoInDistribution_leftBoundary_fluct {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 (Real.toNNReal ((1 - p) / 12))) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ ((leftBoundary (finalConfig n ω) : ℝ) + (n : ℝ) / 2) / √(n : ℝ))
      atTop Z (fun _ ↦ sandpileMeasure p hp0.le hp1) P' := by
  have h := tendstoInDistribution_boundary_fluct_aux hp0 hp1 hZ (-1) (Or.inr rfl)
  have heq : (fun (n : ℕ) ω ↦ (-1 : ℝ) * (((rightBoundary (finalConfig n ω) : ℝ) -
        (leftBoundary (finalConfig n ω) : ℝ) - (n : ℝ)) / (2 * √(n : ℝ))) +
        ((leftBoundary (finalConfig n ω) : ℝ) + (rightBoundary (finalConfig n ω) : ℝ)) /
          (2 * √(n : ℝ))) =
      fun (n : ℕ) ω ↦ ((leftBoundary (finalConfig n ω) : ℝ) + (n : ℝ) / 2) / √(n : ℝ) := by
    ext n ω
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [Nat.cast_zero, Real.sqrt_zero, mul_zero, div_zero, sub_zero, zero_div, add_zero]
    · have hsqrt_ne : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
      field_simp [hsqrt_ne]; ring
  exact heq ▸ h

/-- Gaussian fluctuation central limit theorem for the right boundary (`\label{thm:main2}`):
for `0 < p ≤ 1`, `(rightBoundary (finalConfig n ·) - n / 2) / √n` converges in distribution to
`N(0, (1 - p) / 12)`. -/
theorem tendstoInDistribution_rightBoundary_fluct {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 (Real.toNNReal ((1 - p) / 12))) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ ((rightBoundary (finalConfig n ω) : ℝ) - (n : ℝ) / 2) / √(n : ℝ))
      atTop Z (fun _ ↦ sandpileMeasure p hp0.le hp1) P' := by
  have h := tendstoInDistribution_boundary_fluct_aux hp0 hp1 hZ 1 (Or.inl rfl)
  have heq : (fun (n : ℕ) ω ↦ (1 : ℝ) * (((rightBoundary (finalConfig n ω) : ℝ) -
        (leftBoundary (finalConfig n ω) : ℝ) - (n : ℝ)) / (2 * √(n : ℝ))) +
        ((leftBoundary (finalConfig n ω) : ℝ) + (rightBoundary (finalConfig n ω) : ℝ)) /
          (2 * √(n : ℝ))) =
      fun (n : ℕ) ω ↦ ((rightBoundary (finalConfig n ω) : ℝ) - (n : ℝ) / 2) / √(n : ℝ) := by
    ext n ω
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [Nat.cast_zero, Real.sqrt_zero, mul_zero, div_zero, sub_zero, zero_div, add_zero]
    · have hsqrt_ne : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
      field_simp [hsqrt_ne]; ring
  exact heq ▸ h

/-! ### Joint Intended-Domain Non-Vacuity Witness -/

/-- **Joint intended-domain non-vacuity witness**: at `p = 1 / 2 ∈ (0, 1)`, the model
`sandpileMeasure (1 / 2)` is a probability measure supporting a concrete stack realization `ω₀`
for `n = 2` particles that stabilizes at `stabTime 2 ω₀ = 1` with boundary `[-1, 1]` and an
actual interior hole at `0`, while simultaneously satisfying the symmetric limit-shape theorem,
the weak law for boundaries and stabilization time, and the Gaussian boundary-fluctuation CLT
with strictly non-degenerate variance `1 / 24`. -/
theorem exists_nondegenerate_sandpile_witness :
    ∃ (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) (ω₀ : StackSpace),
      p < 1 ∧
      IsProbabilityMeasure (sandpileMeasure p hp0.le hp1) ∧
      stabTime 2 ω₀ = 1 ∧
      leftBoundary (finalConfig 2 ω₀) = -1 ∧
      rightBoundary (finalConfig 2 ω₀) = 1 ∧
      finalConfig 2 ω₀ 0 = 0 ∧
      holeVertex (finalConfig 2 ω₀) = 0 ∧
      finalConfig 2 ω₀ ≠ Set.indicator (limitShape 2 ω₀) (fun _ ↦ 1) ∧
      (∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ ↦ (sandpileMeasure p hp0.le hp1).real {ω |
          {x : ℤ | -(n : ℝ) / 2 * (1 - ε) ≤ (x : ℝ) ∧ (x : ℝ) ≤ (n : ℝ) / 2 * (1 - ε)} ⊆
            limitShape n ω ∧
          limitShape n ω ⊆
            {x : ℤ | -(n : ℝ) / 2 * (1 + ε) ≤ (x : ℝ) ∧ (x : ℝ) ≤ (n : ℝ) / 2 * (1 + ε)}})
        atTop (𝓝 1)) ∧
      TendstoInDistribution
        (fun (n : ℕ) ω ↦ ((leftBoundary (finalConfig n ω) : ℝ) + (n : ℝ) / 2) / √(n : ℝ))
        atTop (id : ℝ → ℝ) (fun _ ↦ sandpileMeasure p hp0.le hp1)
        (gaussianReal 0 (Real.toNNReal ((1 - p) / 12))) ∧
      TendstoInDistribution
        (fun (n : ℕ) ω ↦ ((rightBoundary (finalConfig n ω) : ℝ) - (n : ℝ) / 2) / √(n : ℝ))
        atTop (id : ℝ → ℝ) (fun _ ↦ sandpileMeasure p hp0.le hp1)
        (gaussianReal 0 (Real.toNNReal ((1 - p) / 12))) ∧
      (Real.toNNReal ((1 - p) / 12) : ℝ) = (1 - p) / 12 ∧
      gaussianReal 0 (Real.toNNReal ((1 - p) / 12)) ≠ Measure.dirac 0 := by
  let p : ℝ := 1 / 2
  have hp0 : 0 < p := by norm_num
  have hp1 : p ≤ 1 := by norm_num
  let ω₀ : StackSpace := fun _ ↦ .both
  have hlmu : leftmostUnstable (initialConfig 2) = 0 := by
    have hset : {v : ℤ | 1 < initialConfig 2 v} = {0} := by
      ext v; by_cases hv : v = 0 <;> simp [hv]
    rw [leftmostUnstable_def, hset, csInf_singleton]
  have hcfg1 : ∀ v : ℤ, sandpileConfig 2 1 ω₀ v =
      if v = -1 then 1 else if v = 1 then 1 else 0 := fun v ↦ by
    have hnot : ¬ IsStableConfig (initialConfig 2) := fun h ↦ by
      have := h 0; simp at this
    rw [sandpileConfig_succ, sandpileStateFrom_zero, stepFrom_of_not_isStableConfig hnot, hlmu]
    dsimp only [ω₀]
    by_cases hm1 : v = -1
    · subst hm1; rw [show (-1 : ℤ) = 0 - 1 by norm_num, toppleAt_both_sub_one]; simp
    · by_cases hp : v = 1
      · subst hp; rw [show (1 : ℤ) = 0 + 1 by norm_num, toppleAt_both_add_one]; simp
      · by_cases h0 : v = 0
        · subst h0; rw [toppleAt_both_self]; simp
        · rw [toppleAt_both_of_ne 0 (initialConfig 2) h0 (by omega) (by omega)]
          simp [h0, hm1, hp]
  have hst1 : IsStableConfig (sandpileConfig 2 1 ω₀) := fun v ↦ by
    rw [hcfg1 v]; split_ifs <;> norm_num
  have hstab : stabTime 2 ω₀ = 1 := by
    refine le_antisymm (stabTime_le_coe_iff.mpr hst1) ?_
    by_contra hlt
    rw [not_le] at hlt
    have h0 : stabTime 2 ω₀ ≤ ((0 : ℕ) : ℕ∞) := by
      cases h : stabTime 2 ω₀ with
      | top => simp [h] at hlt
      | coe k =>
        rw [h] at hlt
        have hk : k = 0 := by
          have : k < 1 := by exact_mod_cast hlt
          omega
        simp [hk]
    have hs0 := stabTime_le_coe_iff.mp h0 0
    simp at hs0
  have hfin : finalConfig 2 ω₀ = sandpileConfig 2 1 ω₀ :=
    finalConfig_of_stabTime_eq_coe hstab
  have hset : {v : ℤ | 0 < finalConfig 2 ω₀ v} = {-1, 1} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    rw [hfin, hcfg1 x]
    split_ifs <;> omega
  have hl : leftBoundary (finalConfig 2 ω₀) = -1 := by
    rw [leftBoundary_def, hset]
    exact csInf_eq_of_forall_ge_of_forall_gt_exists_lt (by simp)
      (by rintro x (rfl | rfl) <;> norm_num) fun w hw ↦ ⟨-1, by simp, hw⟩
  have hr : rightBoundary (finalConfig 2 ω₀) = 1 := by
    rw [rightBoundary_def, hset]
    exact csSup_eq_of_forall_le_of_forall_lt_exists_gt (by simp)
      (by rintro x (rfl | rfl) <;> norm_num) fun w hw ↦ ⟨1, by simp, hw⟩
  have hf0 : finalConfig 2 ω₀ 0 = 0 := by rw [hfin, hcfg1 0]; simp
  have hmem0 : (0 : ℤ) ∈ limitShape 2 ω₀ := by
    rw [limitShape_def, hl, hr, Set.mem_Icc]; norm_num
  have hhole : holeVertex (finalConfig 2 ω₀) = 0 :=
    holeVertex_finalConfig_eq hmem0 hf0
  have hne : finalConfig 2 ω₀ ≠ Set.indicator (limitShape 2 ω₀) (fun _ ↦ 1) := by
    intro heq
    have h0 := congrFun heq 0
    rw [hf0, Set.indicator_of_mem hmem0] at h0
    norm_num at h0
  have hcoe : (Real.toNNReal ((1 - p) / 12) : ℝ) = (1 - p) / 12 :=
    Real.coe_toNNReal _ (div_nonneg (sub_nonneg.mpr hp1) (by norm_num))
  have hdirac : gaussianReal 0 (Real.toNNReal ((1 - p) / 12)) ≠ Measure.dirac 0 := by
    intro heq
    have hv : Real.toNNReal ((1 - p) / 12) ≠ 0 :=
      (Real.toNNReal_pos.mpr (by dsimp only [p]; norm_num)).ne'
    have hns : NullSingletonClass (gaussianReal 0 (Real.toNNReal ((1 - p) / 12))) :=
      nullSingletonClass_gaussianReal hv
    have h1 := congrArg (fun m : Measure ℝ ↦ m {0}) heq
    rw [hns.measure_singleton 0, Measure.dirac_apply' 0 (measurableSet_singleton 0)] at h1
    simp at h1
  refine ⟨p, hp0, hp1, ω₀, by norm_num, inferInstance, hstab, hl, hr, hf0, hhole, hne,
    fun ε hε ↦ tendsto_measureReal_limitShape hp0 hp1 hε,
    tendstoInDistribution_leftBoundary_fluct hp0 hp1 HasLaw.id,
    tendstoInDistribution_rightBoundary_fluct hp0 hp1 HasLaw.id, hcoe, hdirac⟩

end Papers.arxiv_2605_10361

end
