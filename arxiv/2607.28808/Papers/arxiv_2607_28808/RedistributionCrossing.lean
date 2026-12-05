module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justo E. Karell, "Spectral Analysis and
   Redistribution Thresholds for Cut-Cell Finite-Volume Methods", arXiv:2607.28808,
   https://arxiv.org/abs/2607.28808. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_28808.RedistributionCharPoly

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Complex.Conformal.Rouche
import TauCeti.Analysis.Polynomial.Order

/-!
# Exact `-1`-Eigenvalue Crossing and Localized Branch (`arXiv:2607.28808`, Section 3.2)

This module defines the exact `-1`-crossing root `q_-(alpha, L)` and finite-`alpha` redistribution
threshold `s_{-1}^{(N)}(alpha, L)` (`\eqref{eq:sNexact}`), proves its `O(alpha ^ 3)` expansion
around `leadingThreshold L` (`\eqref{eq:sNexp}`), establishes strict monotonicity and the large-`L`
limit of `leadingThreshold`, and isolates the localized negative real root `q_u` and its
`-(L - 1) * (1 - s) + O(alpha)` eigenvalue branch from Section 3.2 of Justo E. Karell,
*"Spectral Analysis and Redistribution Thresholds for Cut-Cell Finite-Volume Methods"*
(`arXiv:2607.28808`), in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `Papers.arxiv_2607_28808.crossingRoot`,
  `Papers.arxiv_2607_28808.exactRedistributionThreshold`,
  `Papers.arxiv_2607_28808.neg_one_mem_spectrum_blendedCellMergingMatrix_iff`,
  `Papers.arxiv_2607_28808.exactRedistributionThreshold_sub_isBigO`: exact `-1`-crossing formula
  `s_{-1}^{(N)}(alpha, L)` (`\eqref{eq:sNexact}`) and `O(alpha ^ 3)` expansion (`\eqref{eq:sNexp}`).
* `Papers.arxiv_2607_28808.leadingThreshold_strictMonoOn`,
  `Papers.arxiv_2607_28808.leadingThreshold_tendsto_atTop`: monotonicity and asymptotics of
  `s_0(L)`.
* `Papers.arxiv_2607_28808.localized_eigenvalue_branch`: existence, uniqueness inside the inner
  `O(alpha)` disc, `-(L - 1) * (1 - s) + O(alpha)` approximation, and crossing dichotomy for the
  localized eigenvalue branch.

## Source correspondence

* Section 3.2 (`\eqref{eq:sNexact}`, `\eqref{eq:sNexp}`, Theorem 3.2 `thm:criterion` localized
  branch): `crossingRoot`, `exactRedistributionThresholdNum`, `exactRedistributionThresholdDen`,
  `exactRedistributionThreshold`, `upwindMergedCharPoly_eval_crossingRoot`,
  `neg_one_mem_spectrum_blendedCellMergingMatrix_iff`,
  `exactRedistributionThreshold_sub_isBigO`, `leadingThreshold_strictMonoOn`,
  `leadingThreshold_tendsto_atTop`, `localized_eigenvalue_branch`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Metric Polynomial Topology
open scoped Asymptotics

namespace Papers.arxiv_2607_28808

/-! ### Exact `-1`-eigenvalue crossing formula and `O(alpha ^ 3)` expansion -/

/-- Exact root `q_-(alpha, L) = alpha * L / (alpha * L - 2)` corresponding to eigenvalue `-1`. -/
@[expose] def crossingRoot (alpha L : ℝ) : ℝ := alpha * L / (alpha * L - 2)

/-- Definitional equation for `crossingRoot`. -/
theorem crossingRoot_def (alpha L : ℝ) : crossingRoot alpha L = alpha * L / (alpha * L - 2) := rfl

/-- At `q = crossingRoot alpha L`, `eigenvalueOfRoot` equals `-1` whenever `alpha * L ≠ 0` and
`alpha * L - 2 ≠ 0`. -/
theorem eigenvalueOfRoot_crossingRoot {alpha L : ℝ} (hlam : alpha * L ≠ 0)
    (h2 : alpha * L - 2 ≠ 0) :
    eigenvalueOfRoot (alpha : ℂ) ((alpha * L : ℝ) : ℂ) (crossingRoot alpha L : ℂ) = -1 := by
  have hdiv : (alpha * L) / crossingRoot alpha L = alpha * L - 2 :=
    (div_eq_iff (div_ne_zero hlam h2)).mpr (mul_div_cancel₀ _ h2).symm
  rw [eigenvalueOfRoot_ofReal]
  exact_mod_cast (by rw [hdiv]; ring : 1 - alpha * L + (alpha * L) / crossingRoot alpha L = -1)

/-- Characterization of `eigenvalueOfRoot alpha (alpha * L) q = -1` for nonzero `q`. -/
theorem eigenvalueOfRoot_eq_neg_one_iff {alpha L : ℝ} (hlam : alpha * L ≠ 0)
    (h2 : alpha * L - 2 ≠ 0) {q : ℂ} (hq : q ≠ 0) :
    eigenvalueOfRoot (alpha : ℂ) ((alpha * L : ℝ) : ℂ) q = -1 ↔
      q = (crossingRoot alpha L : ℂ) := by
  have hαC : (alpha : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (left_ne_zero_of_mul hlam)
  have hLC : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (right_ne_zero_of_mul hlam)
  have h2C : (alpha : ℂ) * (L : ℂ) - 2 ≠ 0 := by exact_mod_cast h2
  rw [eigenvalueOfRoot_def, crossingRoot_def]; push_cast
  constructor <;> intro h
  · field_simp at h ⊢; linear_combination -h
  · rw [h]; field_simp; ring

/-- Numerator of the exact finite-`alpha` redistribution threshold `s_{-1}^{(N)}(alpha, L)`. -/
@[expose] def exactRedistributionThresholdNum (N : ℕ) (alpha L : ℝ) : ℝ :=
  let r := crossingRoot alpha L ^ (N - 2)
  (1 + alpha) * (L ^ 2 * alpha * r - L ^ 2 * alpha + 2 * L * alpha + 2 * L - 4)

/-- Definitional equation for `exactRedistributionThresholdNum`. -/
theorem exactRedistributionThresholdNum_def (N : ℕ) (alpha L : ℝ) :
    exactRedistributionThresholdNum N alpha L =
      (1 + alpha) * (L ^ 2 * alpha * crossingRoot alpha L ^ (N - 2) -
        L ^ 2 * alpha + 2 * L * alpha + 2 * L - 4) := rfl

/-- Denominator of the exact finite-`alpha` redistribution threshold `s_{-1}^{(N)}(alpha, L)`. -/
@[expose] def exactRedistributionThresholdDen (N : ℕ) (alpha L : ℝ) : ℝ :=
  let r := crossingRoot alpha L ^ (N - 2)
  L ^ 2 * alpha ^ 2 * r - L ^ 2 * alpha ^ 2 + L ^ 2 * alpha * r - L ^ 2 * alpha +
    L * alpha * r + 2 * L * alpha ^ 2 + 3 * L * alpha + 2 * L - 2 * alpha - 2

/-- Definitional equation for `exactRedistributionThresholdDen`. -/
theorem exactRedistributionThresholdDen_def (N : ℕ) (alpha L : ℝ) :
    exactRedistributionThresholdDen N alpha L =
      L ^ 2 * alpha ^ 2 * crossingRoot alpha L ^ (N - 2) - L ^ 2 * alpha ^ 2 +
        L ^ 2 * alpha * crossingRoot alpha L ^ (N - 2) - L ^ 2 * alpha +
        L * alpha * crossingRoot alpha L ^ (N - 2) + 2 * L * alpha ^ 2 + 3 * L * alpha +
        2 * L - 2 * alpha - 2 := rfl

/-- Exact finite-`alpha` eigenvalue-crossing threshold `s_{-1}^{(N)}(alpha, L)`. -/
@[expose] def exactRedistributionThreshold (N : ℕ) (alpha L : ℝ) : ℝ :=
  exactRedistributionThresholdNum N alpha L / exactRedistributionThresholdDen N alpha L

/-- Definitional equation for `exactRedistributionThreshold`. -/
theorem exactRedistributionThreshold_def (N : ℕ) (alpha L : ℝ) :
    exactRedistributionThreshold N alpha L =
      exactRedistributionThresholdNum N alpha L / exactRedistributionThresholdDen N alpha L := rfl

/-- Exact affine factorization of `upwindMergedCharPoly` at `q = crossingRoot alpha L`. -/
theorem upwindMergedCharPoly_eval_crossingRoot {N : ℕ} (hN : 4 ≤ N) {alpha L : ℝ}
    (h2 : alpha * L - 2 ≠ 0) (s : ℝ) :
    (upwindMergedCharPoly N (alpha : ℂ) (L : ℂ) (s : ℂ)).eval (crossingRoot alpha L : ℂ) =
      (((L * alpha / (L * alpha - 2) ^ 2 : ℝ) *
        (s * exactRedistributionThresholdDen N alpha L -
          exactRedistributionThresholdNum N alpha L) : ℝ) : ℂ) := by
  set r : ℝ := crossingRoot alpha L ^ (N - 2)
  have hpow1 : crossingRoot alpha L ^ (N - 1) = r * crossingRoot alpha L := by
    dsimp [r]; rw [← pow_succ, show N - 2 + 1 = N - 1 by omega]
  have hpow2 : crossingRoot alpha L ^ N = r * crossingRoot alpha L ^ 2 := by
    conv_lhs => rw [show N = (N - 2) + 2 by omega, pow_add]
  have h2' : L * alpha - 2 ≠ 0 := fun h0 ↦ h2 (by linear_combination h0)
  rw [upwindMergedCharPoly_eval]
  suffices hreal :
      s * crossingRoot alpha L *
          (L * alpha ^ 2 * (crossingRoot alpha L - 1) +
            L * alpha * (2 * crossingRoot alpha L ^ (N - 1) -
              crossingRoot alpha L ^ (N - 2) - 1) +
            L * (crossingRoot alpha L ^ (N - 1) - 1) + alpha * (1 - crossingRoot alpha L) +
            (1 - crossingRoot alpha L ^ (N - 1))) -
        L * (1 + alpha) * (alpha * (crossingRoot alpha L - 1) +
          crossingRoot alpha L ^ N - crossingRoot alpha L) =
      (L * alpha / (L * alpha - 2) ^ 2) *
        (s * exactRedistributionThresholdDen N alpha L -
          exactRedistributionThresholdNum N alpha L) by exact_mod_cast hreal
  rw [hpow1, hpow2, exactRedistributionThresholdDen_def, exactRedistributionThresholdNum_def]
  dsimp only [r]; rw [crossingRoot_def]; field_simp [h2, h2']; ring

/-- Exact `-1`-spectrum criterion: for `4 ≤ N`, `0 < alpha`, `0 < L`, `alpha * L < 2`, and
nonzero denominator, `-1` belongs to the spectrum of `blendedCellMergingMatrix` if and only if
`s = exactRedistributionThreshold N alpha L`. -/
theorem neg_one_mem_spectrum_blendedCellMergingMatrix_iff {N : ℕ} [NeZero N] (hN : 4 ≤ N)
    (c : Fin N) {alpha L : ℝ} (hα : 0 < alpha) (hL : 0 < L) (h2 : alpha * L < 2)
    (hden : exactRedistributionThresholdDen N alpha L ≠ 0) (s : ℝ) :
    (-1 : ℂ) ∈ spectrum ℂ
        ((blendedCellMergingMatrix N c alpha (alpha * L) s).map Complex.ofReal) ↔
      s = exactRedistributionThreshold N alpha L := by
  have h1α : 1 + alpha ≠ 0 := by linarith
  have hlam : alpha * L ≠ 0 := (mul_pos hα hL).ne'
  have h2ne : alpha * L - 2 ≠ 0 := by linarith
  have hq_ne : (crossingRoot alpha L : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (div_ne_zero hlam h2ne)
  have hdet := det_sub_blendedCellMergingMatrix_eval hN c h1α L s hq_ne
  have heig := eigenvalueOfRoot_crossingRoot hlam h2ne
  rw [show eigenvalueOfRoot alpha (alpha * L) (crossingRoot alpha L : ℂ) = -1 by simpa using heig,
    upwindMergedCharPoly_eval_crossingRoot hN h2ne s] at hdet
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, not_not]
  have hfac1 : (1 + (alpha : ℂ)) * (crossingRoot alpha L : ℂ) ^ N ≠ 0 :=
    mul_ne_zero (by exact_mod_cast h1α) (pow_ne_zero N hq_ne)
  have hfac2 : ((alpha * L : ℂ) ^ (N - 1)) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hlam)
  have hfac3 : L * alpha / (L * alpha - 2) ^ 2 ≠ 0 :=
    div_ne_zero (mul_pos hL hα).ne' (pow_ne_zero 2 (by linarith))
  constructor
  · intro hdet0
    rw [hdet0, zero_mul] at hdet
    have hreal0 : (L * alpha / (L * alpha - 2) ^ 2) *
        (s * exactRedistributionThresholdDen N alpha L -
          exactRedistributionThresholdNum N alpha L) = 0 :=
      Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hdet.symm).resolve_left hfac2)
    rw [exactRedistributionThreshold_def]
    exact eq_div_of_mul_eq hden (sub_eq_zero.mp ((mul_eq_zero.mp hreal0).resolve_left hfac3))
  · intro hs
    have hlin0 : s * exactRedistributionThresholdDen N alpha L -
        exactRedistributionThresholdNum N alpha L = 0 := by
      rw [hs, exactRedistributionThreshold_def, div_mul_cancel₀ _ hden, sub_self]
    rw [hlin0, mul_zero, Complex.ofReal_zero, mul_zero] at hdet
    exact (mul_eq_zero.mp hdet).resolve_right hfac1

/-- Asymptotic expansion `s_{-1}^{(N)}(alpha, L) = (L - 2) / (L - 1) - L * (L - 2) / (2 * (L - 1)^2)
* alpha ^ 2 + O(alpha ^ 3)` as `alpha → 0+` for fixed `4 ≤ N` and `2 < L`. -/
theorem exactRedistributionThreshold_sub_isBigO {N : ℕ} (hN : 4 ≤ N) {L : ℝ} (hL : 2 < L) :
    (fun alpha : ℝ ↦ exactRedistributionThreshold N alpha L -
        (leadingThreshold L - L * (L - 2) / (2 * (L - 1) ^ 2) * alpha ^ 2))
      =O[𝓝[>] 0] (fun alpha ↦ alpha ^ 3) := by
  have hLpos : 0 < L := by linarith
  have hL1 : 0 < L - 1 := by linarith
  let α₁ : ℝ := min (1 / L) ((L - 1) / (4 * L ^ 2 + 6 * L + 4))
  have hα₁_pos : 0 < α₁ := lt_min (div_pos one_pos hLpos) (div_pos hL1 (by positivity))
  let C_num : ℝ := L * (L - 2) ^ 2 * (L + 1) + L ^ 3 * (2 * L ^ 3 + 5 * L ^ 2 + 8 * L + 4)
  rw [Asymptotics.isBigO_iff]
  refine ⟨C_num / (2 * (L - 1) ^ 3), ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hα₁_pos] with alpha ⟨hα0, hα_lt⟩
  have hL2 : 0 < L - 2 := by linarith
  have hC_pos : 0 < C_num := by dsimp [C_num]; positivity
  have hαL_lt1 : alpha * L < 1 := (lt_div_iff₀ hLpos).mp (hα_lt.trans_le (min_le_left _ _))
  have hα_lt1 : alpha < 1 := by nlinarith
  have hq_abs : |crossingRoot alpha L| ≤ L * alpha := by
    rw [crossingRoot_def, abs_div, abs_of_pos (mul_pos hα0 hLpos),
      abs_of_neg (by linarith : alpha * L - 2 < 0)]
    exact (div_le_div_of_nonneg_left (by positivity) one_pos (by linarith)).trans_eq (by ring)
  set r : ℝ := crossingRoot alpha L ^ (N - 2)
  have hr_abs : |r| ≤ L ^ 2 * alpha ^ 2 := by
    dsimp [r]; rw [abs_pow, show N - 2 = (N - 4) + 2 by omega, pow_add]
    exact (mul_le_mul (pow_le_one₀ (abs_nonneg _) (hq_abs.trans (by linarith)))
      (pow_le_pow_left₀ (abs_nonneg _) hq_abs 2) (by positivity) zero_le_one).trans_eq (by ring)
  have hr_le1 : |r| ≤ 1 :=
    hr_abs.trans (by rw [← mul_pow]; exact pow_le_one₀ (by positivity) (by linarith))
  have hden_ge : L - 1 ≤ exactRedistributionThresholdDen N alpha L := by
    have hα2 : alpha ^ 2 ≤ alpha := by nlinarith
    have d1 : |L ^ 2 * alpha ^ 2 * r| ≤ L ^ 2 * alpha := by
      rw [abs_mul, abs_of_pos (by positivity)]; nlinarith [abs_nonneg r]
    have d2 : L ^ 2 * alpha ^ 2 ≤ L ^ 2 * alpha := mul_le_mul_of_nonneg_left hα2 (by positivity)
    have d3 : |L ^ 2 * alpha * r| ≤ L ^ 2 * alpha := by
      rw [abs_mul, abs_of_pos (by positivity)]; nlinarith [abs_nonneg r]
    have d4 : |L * alpha * r| ≤ L * alpha := by
      rw [abs_mul, abs_of_pos (by positivity)]; nlinarith [abs_nonneg r]
    have hlt_exp : 4 * (L ^ 2 * alpha) + 6 * (L * alpha) + 4 * alpha < L - 1 := by
      have h := (lt_div_iff₀ (by positivity : 0 < 4 * L ^ 2 + 6 * L + 4)).mp
        (hα_lt.trans_le (min_le_right _ _))
      linarith [show alpha * (4 * L ^ 2 + 6 * L + 4) =
        4 * (L ^ 2 * alpha) + 6 * (L * alpha) + 4 * alpha by ring]
    have hd5_nn : 0 ≤ 2 * L * alpha ^ 2 := by positivity
    have hLa_nn : 0 ≤ L * alpha := by positivity
    rw [exactRedistributionThresholdDen_def]
    change L - 1 ≤ L ^ 2 * alpha ^ 2 * r - L ^ 2 * alpha ^ 2 + L ^ 2 * alpha * r - L ^ 2 * alpha +
      L * alpha * r + 2 * L * alpha ^ 2 + 3 * L * alpha + 2 * L - 2 * alpha - 2
    linarith [(abs_le.mp d1).1, (abs_le.mp d3).1, (abs_le.mp d4).1]
  have hden_pos : 0 < exactRedistributionThresholdDen N alpha L := by linarith
  let P_rem : ℝ := L ^ 3 * alpha ^ 3 + L ^ 3 * alpha ^ 2 - 2 * L ^ 2 * alpha ^ 3 -
    L ^ 2 * alpha ^ 2 + 2 * L ^ 2 * alpha - 2 * L * alpha ^ 2 - 2 * L * alpha + 4 * L - 4
  have hid : exactRedistributionThreshold N alpha L -
      (leadingThreshold L - L * (L - 2) / (2 * (L - 1) ^ 2) * alpha ^ 2) =
      (-L * alpha ^ 3 * (L - 2) ^ 2 * (L * alpha + L - 1) + r * L * alpha * P_rem) /
      (2 * (L - 1) ^ 2 * exactRedistributionThresholdDen N alpha L) := by
    have hL1ne : L - 1 ≠ 0 := hL1.ne'
    have hden_ne : exactRedistributionThresholdDen N alpha L ≠ 0 := hden_pos.ne'
    rw [exactRedistributionThreshold_def, leadingThreshold_def]; field_simp
    rw [exactRedistributionThresholdNum_def, exactRedistributionThresholdDen_def]
    dsimp [r, P_rem]; ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_of_pos hα0, hid, abs_div]
  have hpoly_bound : |P_rem| ≤ 2 * L ^ 3 + 5 * L ^ 2 + 8 * L + 4 := by
    have hα2 : 0 ≤ alpha ^ 2 ∧ alpha ^ 2 ≤ 1 := ⟨by positivity, by nlinarith⟩
    have hα3 : 0 ≤ alpha ^ 3 ∧ alpha ^ 3 ≤ 1 := ⟨by positivity, by nlinarith⟩
    dsimp [P_rem]
    refine abs_le.mpr ⟨?_, ?_⟩ <;>
      nlinarith [mul_nonneg (by positivity : 0 ≤ L ^ 3) (sub_nonneg.mpr hα3.2),
        mul_nonneg (by positivity : 0 ≤ L ^ 3) (sub_nonneg.mpr hα2.2),
        mul_nonneg (sq_nonneg L) (sub_nonneg.mpr hα3.2),
        mul_nonneg (sq_nonneg L) (sub_nonneg.mpr hα2.2),
        mul_nonneg (sq_nonneg L) (sub_nonneg.mpr hα_lt1.le),
        mul_nonneg (by positivity : 0 ≤ L ^ 3) hα3.1,
        mul_nonneg (by positivity : 0 ≤ L ^ 3) hα2.1,
        mul_nonneg (sq_nonneg L) hα3.1, mul_nonneg (sq_nonneg L) hα2.1]
  have hnum_le : |-L * alpha ^ 3 * (L - 2) ^ 2 * (L * alpha + L - 1) + r * L * alpha * P_rem| ≤
      C_num * alpha ^ 3 := by
    have h1 : |-L * alpha ^ 3 * (L - 2) ^ 2 * (L * alpha + L - 1)| ≤
        L * (L - 2) ^ 2 * (L + 1) * alpha ^ 3 := by
      have hLa : 0 < L * alpha + L - 1 := by linarith [mul_pos hLpos hα0]
      have hLa_le : L * alpha + L - 1 ≤ L + 1 := by linarith
      rw [show -L * alpha ^ 3 * (L - 2) ^ 2 * (L * alpha + L - 1) =
          -(L * alpha ^ 3 * (L - 2) ^ 2 * (L * alpha + L - 1)) by ring,
        abs_neg, abs_of_pos (by positivity)]
      exact (mul_le_mul_of_nonneg_left hLa_le (by positivity)).trans_eq (by ring)
    have h2 : |r * L * alpha * P_rem| ≤
        L ^ 3 * (2 * L ^ 3 + 5 * L ^ 2 + 8 * L + 4) * alpha ^ 3 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos hLpos, abs_of_pos hα0]
      exact (mul_le_mul (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hr_abs hLpos.le) hα0.le) hpoly_bound (abs_nonneg _)
        (by positivity)).trans_eq (by ring)
    exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by dsimp [C_num]; ring))
  have hden_abs : 2 * (L - 1) ^ 3 ≤
      |2 * (L - 1) ^ 2 * exactRedistributionThresholdDen N alpha L| := by
    rw [abs_of_pos (by positivity)]; nlinarith [sq_nonneg (L - 1)]
  exact (div_le_div₀ (by positivity) hnum_le (by positivity) hden_abs).trans_eq (by ring)

/-- Strict monotonicity of `leadingThreshold L = (L - 2) / (L - 1)` on `(1, ∞)`. -/
theorem leadingThreshold_strictMonoOn : StrictMonoOn leadingThreshold (Set.Ioi 1) := by
  intro x hx y hy hxy
  have hx1 : 0 < x - 1 := sub_pos.mpr hx
  have hy1 : 0 < y - 1 := sub_pos.mpr hy
  have hrew : ∀ z : ℝ, z - 1 ≠ 0 → leadingThreshold z = 1 - 1 / (z - 1) := fun z hz ↦ by
    rw [leadingThreshold_def]; field_simp; ring
  rw [hrew x hx1.ne', hrew y hy1.ne']
  linarith [one_div_lt_one_div_of_lt hx1 (sub_lt_sub_right hxy 1)]

/-- `leadingThreshold L = (L - 2) / (L - 1) → 1` as `L → ∞`. -/
theorem leadingThreshold_tendsto_atTop : Tendsto leadingThreshold atTop (𝓝 1) := by
  have hev : (fun L : ℝ ↦ (1 : ℝ) - (L - 1)⁻¹) =ᶠ[atTop] leadingThreshold := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with L hL
    have hL1 : L - 1 ≠ 0 := (sub_pos.mpr hL).ne'
    rw [leadingThreshold_def]; field_simp; ring
  refine Tendsto.congr' hev ?_
  simpa [sub_eq_add_neg] using tendsto_const_nhds.sub
    (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_id))

/-! ### Localized negative-real root and eigenvalue branch -/

private lemma norm_five_real_monomials_le (c₀ c₁ c₂ c₃ c₄ : ℝ) (w : ℂ) (m n : ℕ) :
    ‖(c₀ : ℂ) + (c₁ : ℂ) * w + (c₂ : ℂ) * w ^ 2 + (c₃ : ℂ) * w ^ m + (c₄ : ℂ) * w ^ n‖ ≤
      |c₀| + |c₁| * ‖w‖ + |c₂| * ‖w‖ ^ 2 + |c₃| * ‖w‖ ^ m + |c₄| * ‖w‖ ^ n := by
  have h1 := norm_add_le (c₀ : ℂ) ((c₁ : ℂ) * w)
  have h2 := norm_add_le ((c₀ : ℂ) + (c₁ : ℂ) * w) ((c₂ : ℂ) * w ^ 2)
  have h3 := norm_add_le ((c₀ : ℂ) + (c₁ : ℂ) * w + (c₂ : ℂ) * w ^ 2) ((c₃ : ℂ) * w ^ m)
  have h4 := norm_add_le
    ((c₀ : ℂ) + (c₁ : ℂ) * w + (c₂ : ℂ) * w ^ 2 + (c₃ : ℂ) * w ^ m) ((c₄ : ℂ) * w ^ n)
  simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs] at h1 h2 h3 h4; linarith

private lemma finsum_poly_eval_ball_eq_single {P : Polynomial ℂ} (hP : P ≠ 0)
    {c z₀ : ℂ} {r : ℝ} (hz₀ : z₀ ∈ ball c r)
    (honly : ∀ z ∈ ball c r, z ≠ z₀ → P.eval z ≠ 0) :
    (∑ᶠ z ∈ ball c r, analyticOrderNatAt (fun w ↦ P.eval w) z) = P.rootMultiplicity z₀ := by
  have hord : ∀ z : ℂ, analyticOrderNatAt (fun w ↦ P.eval w) z = P.rootMultiplicity z :=
    fun z ↦ by
      simpa [analyticOrderNatAt] using congrArg ENat.toNat (Polynomial.analyticOrderAt_eval hP z)
  simp_rw [hord, finsum_mem_def]
  refine (finsum_eq_single _ z₀ fun z hz ↦ ?_).trans (Set.indicator_of_mem hz₀ _)
  by_cases hzb : z ∈ ball c r
  · rw [Set.indicator_of_mem hzb, Polynomial.rootMultiplicity_eq_zero (honly z hzb hz)]
  · exact Set.indicator_of_notMem hzb _

private lemma localized_branch_rem_bound {N : ℕ} (hN : 4 ≤ N) {L s alpha : ℝ}
    (hL : 2 < L) (hs : 0 < s ∧ s < 1) (hα0 : 0 < alpha) (hα_ball : 2 * L * alpha ≤ 1 / 4)
    {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) (2 * L * alpha)) :
    ‖(upwindMergedCharPoly N (alpha : ℂ) (L : ℂ) (s : ℂ)).eval w -
        (((L - (L - 1) * s : ℝ) : ℂ) * w + ((L * alpha : ℝ) : ℂ))‖ ≤
      (L + 12 * L ^ 2 + 12 * L ^ 3) * alpha ^ 2 := by
  rw [mem_closedBall_zero_iff] at hw
  have hw1 : ‖w‖ ≤ 1 := hw.trans (by linarith)
  have hLa_pos : 0 < L * alpha := mul_pos (by linarith) hα0
  have hLa1 : L * alpha ≤ 1 := by linarith
  have hα1 : alpha ≤ 1 := by nlinarith
  have hrew : (upwindMergedCharPoly N (alpha : ℂ) (L : ℂ) (s : ℂ)).eval w -
        (((L - (L - 1) * s : ℝ) : ℂ) * w + ((L * alpha : ℝ) : ℂ)) =
      ((L * alpha ^ 2 : ℝ) : ℂ) + ((alpha * (s * (1 - L) - L * alpha * (1 + s)) : ℝ) : ℂ) * w +
      ((s * alpha * (L * alpha - 1) : ℝ) : ℂ) * w ^ 2 + ((-s * L * alpha : ℝ) : ℂ) * w ^ (N - 1) +
      ((s * (2 * L * alpha + L - 1) - L * (1 + alpha) : ℝ) : ℂ) * w ^ N := by
    rw [upwindMergedCharPoly_eq_monomial_sum (by omega : 2 ≤ N)]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]; push_cast; ring
  have hc1 : |L * alpha ^ 2| ≤ L * alpha ^ 2 := le_of_eq (abs_of_pos (by positivity))
  have hc2 : |alpha * (s * (1 - L) - L * alpha * (1 + s))| * ‖w‖ ≤ 6 * L ^ 2 * alpha ^ 2 := by
    rw [abs_mul, abs_of_pos hα0]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by nlinarith [hs.1, hs.2, hLa1],
      by nlinarith [hs.1, hs.2, hLa_pos]⟩ : |s * (1 - L) - L * alpha * (1 + s)| ≤ 3 * L)
      hα0.le) hw (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hc3 : |s * alpha * (L * alpha - 1)| * ‖w‖ ^ 2 ≤ 4 * L ^ 2 * alpha ^ 2 := by
    have hsα : 0 ≤ s * alpha ∧ s * alpha ≤ 1 :=
      ⟨mul_nonneg hs.1.le hα0.le, by nlinarith [hs.2, hα1]⟩
    have hc : |s * alpha * (L * alpha - 1)| ≤ 1 :=
      abs_le.mpr ⟨by nlinarith [hsα.1, hsα.2, hLa_pos], by nlinarith [hsα.1, hsα.2, hLa1]⟩
    exact (mul_le_mul hc (pow_le_pow_left₀ (norm_nonneg _) hw 2)
      (by positivity) zero_le_one).trans_eq (by ring)
  have hc4 : |-s * L * alpha| * ‖w‖ ^ (N - 1) ≤ 2 * L ^ 2 * alpha ^ 2 := by
    have hc : |-s * L * alpha| ≤ L * alpha :=
      abs_le.mpr ⟨by nlinarith [hs.2, hLa_pos], by nlinarith [hs.1, hLa_pos]⟩
    have hwN1 : ‖w‖ ^ (N - 1) ≤ 2 * L * alpha := by
      conv_lhs => rw [show N - 1 = (N - 2) + 1 by omega, pow_add, pow_one]
      exact (mul_le_mul (pow_le_one₀ (norm_nonneg _) hw1) hw
        (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    exact (mul_le_mul hc hwN1 (by positivity) (by positivity)).trans_eq (by ring)
  have hc5 : |s * (2 * L * alpha + L - 1) - L * (1 + alpha)| * ‖w‖ ^ N ≤
      12 * L ^ 3 * alpha ^ 2 := by
    have hc : |s * (2 * L * alpha + L - 1) - L * (1 + alpha)| ≤ 3 * L :=
      abs_le.mpr ⟨by nlinarith [hs.1, hs.2], by nlinarith [hs.1, hs.2]⟩
    have hwN : ‖w‖ ^ N ≤ (2 * L * alpha) ^ 2 := by
      conv_lhs => rw [show N = (N - 2) + 2 by omega, pow_add]
      exact (mul_le_mul (pow_le_one₀ (norm_nonneg _) hw1)
        (pow_le_pow_left₀ (norm_nonneg _) hw 2) (by positivity) zero_le_one).trans_eq (one_mul _)
    exact (mul_le_mul hc hwN (by positivity) (by positivity)).trans_eq (by ring)
  rw [hrew]
  linarith [norm_five_real_monomials_le (L * alpha ^ 2)
    (alpha * (s * (1 - L) - L * alpha * (1 + s))) (s * alpha * (L * alpha - 1))
    (-s * L * alpha) (s * (2 * L * alpha + L - 1) - L * (1 + alpha)) w (N - 1) N]

private lemma localized_branch_root_unique {N : ℕ} (hN : 4 ≤ N) {L s alpha : ℝ}
    (hL : 2 < L) (hs : 0 < s ∧ s < 1) (hB : 7 / 4 ≤ L - (L - 1) * s)
    (hα0 : 0 < alpha) (hα_ball : 2 * L * alpha ≤ 1 / 4)
    (hα_loc : (L + 12 * L ^ 2 + 12 * L ^ 3) * alpha < L / 2)
    {q₁ q₂ : ℂ} (hq₁ : q₁ ∈ ball (0 : ℂ) (2 * L * alpha))
    (hq₂ : q₂ ∈ ball (0 : ℂ) (2 * L * alpha))
    (hr₁ : (upwindMergedCharPoly N (alpha : ℂ) (L : ℂ) (s : ℂ)).IsRoot q₁)
    (hr₂ : (upwindMergedCharPoly N (alpha : ℂ) (L : ℂ) (s : ℂ)).IsRoot q₂) : q₁ = q₂ := by
  classical
  let B : ℝ := L - (L - 1) * s; let R_α : ℝ := 2 * L * alpha
  have hB_pos : 0 < B := by dsimp [B]; linarith
  have hR_pos : 0 < R_α := by dsimp [R_α]; positivity
  set G : Polynomial ℂ := upwindMergedCharPoly N (alpha : ℂ) (L : ℂ) (s : ℂ)
  let f_lin : ℂ → ℂ := fun w ↦ (B : ℂ) * w + ((L * alpha : ℝ) : ℂ)
  let g_rem : ℂ → ℂ := fun w ↦ G.eval w - f_lin w
  have hGne : G ≠ 0 := fun h ↦ (by nlinarith [hB, hs.1, hs.2, hα_ball] :
      s * (2 * L * alpha + L - 1) - L * (1 + alpha) < 0).ne <| by
    have hc0 : G.coeff N = 0 := by simp [h]
    rw [upwindMergedCharPoly_coeff_top hN] at hc0; exact_mod_cast hc0
  have hf_an : AnalyticOnNhd ℂ f_lin (closedBall 0 R_α) := fun _ _ ↦
    (analyticAt_const.mul analyticAt_id).add analyticAt_const
  have hg_an : AnalyticOnNhd ℂ g_rem (closedBall 0 R_α) :=
    ((AnalyticOnNhd.eval_polynomial G).mono (Set.subset_univ _)).sub hf_an
  have hsphere : ∀ z ∈ sphere (0 : ℂ) R_α, ‖g_rem z‖ < ‖f_lin z‖ := fun z hz ↦ by
    have htri : ‖(B : ℂ) * z‖ ≤ ‖f_lin z‖ + ‖((L * alpha : ℝ) : ℂ)‖ :=
      (congrArg norm (by simp [f_lin] : (B : ℂ) * z = f_lin z - ((L * alpha : ℝ) : ℂ))).trans_le
        (norm_sub_le _ _)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hB_pos,
      mem_sphere_zero_iff_norm.mp hz, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)] at htri
    exact (localized_branch_rem_bound hN hL hs hα0 hα_ball (sphere_subset_closedBall hz)).trans_lt
      ((by nlinarith [hα_loc] :
        (L + 12 * L ^ 2 + 12 * L ^ 3) * alpha ^ 2 < (5 / 2 : ℝ) * L * alpha).trans_le
        (by dsimp [B, R_α] at htri; nlinarith))
  have hrouche := TauCeti.rouche_add hf_an hg_an hsphere
  rw [show (fun w ↦ f_lin w + g_rem w) = fun w ↦ G.eval w by ext w; simp [g_rem]] at hrouche
  let z₀ : ℂ := ((-(L * alpha / B) : ℝ) : ℂ)
  let P_lin : Polynomial ℂ := Polynomial.C (B : ℂ) * (Polynomial.X - Polynomial.C z₀)
  have hPlin_ne : P_lin ≠ 0 :=
    mul_ne_zero (Polynomial.C_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hB_pos.ne'))
      (Polynomial.X_sub_C_ne_zero z₀)
  have hz₀_ball : z₀ ∈ ball (0 : ℂ) R_α := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
    have := div_le_div_of_nonneg_left (by positivity : 0 ≤ L * alpha) (by norm_num) hB
    dsimp [B, R_α]; linarith
  have hsum_lin : (∑ᶠ z ∈ ball (0 : ℂ) R_α, analyticOrderNatAt f_lin z) = 1 := by
    rw [show f_lin = fun w ↦ P_lin.eval w by
      ext w; have hBC : (B : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hB_pos.ne'
      simp only [f_lin, P_lin, z₀, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
        Polynomial.eval_X]; push_cast; field_simp; ring,
      finsum_poly_eval_ball_eq_single hPlin_ne hz₀_ball fun z _ hz ↦ by
        simp only [P_lin, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
          Polynomial.eval_X]
        exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hB_pos.ne') (sub_ne_zero.mpr hz)]
    dsimp [P_lin]
    rw [Polynomial.rootMultiplicity_mul hPlin_ne, Polynomial.rootMultiplicity_C, zero_add,
      Polynomial.rootMultiplicity_X_sub_C]; simp
  rw [hsum_lin] at hrouche
  by_contra hne
  have ha_ne : G.eval 0 ≠ 0 := by
    rw [upwindMergedCharPoly_eval_zero (by omega)]
    exact mul_ne_zero (mul_ne_zero (by exact_mod_cast (by linarith : L ≠ 0))
      (by exact_mod_cast hα0.ne')) (by exact_mod_cast (by linarith : 1 + alpha ≠ 0))
  obtain ⟨S, hS, hSsum⟩ := ((AnalyticOnNhd.eval_polynomial G).mono (Set.subset_univ _))
    |>.exists_finset_finsum_analyticOrderNatAt_ball_eq_sum (mem_closedBall_self hR_pos.le) ha_ne
  rw [hrouche.symm] at hSsum
  have hord_G : ∀ z : ℂ, analyticOrderNatAt (fun w ↦ G.eval w) z = G.rootMultiplicity z :=
    fun z ↦ by
      simpa [analyticOrderNatAt] using congrArg ENat.toNat (Polynomial.analyticOrderAt_eval hGne z)
  have hsub : ({q₁, q₂} : Finset ℂ) ⊆ S := fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with hxq₁ | hx'
    · rw [hxq₁]; exact (hS q₁).2 ⟨hq₁, hr₁.eq_zero⟩
    · rw [Finset.mem_singleton.mp hx']; exact (hS q₂).2 ⟨hq₂, hr₂.eq_zero⟩
  have h2le : 2 ≤ ∑ z ∈ S, analyticOrderNatAt (fun w ↦ G.eval w) z := calc
    2 ≤ G.rootMultiplicity q₁ + G.rootMultiplicity q₂ := Nat.add_le_add
        ((Polynomial.rootMultiplicity_pos hGne).mpr hr₁)
        ((Polynomial.rootMultiplicity_pos hGne).mpr hr₂)
    _ = ∑ z ∈ ({q₁, q₂} : Finset ℂ), analyticOrderNatAt (fun w ↦ G.eval w) z := by
        rw [Finset.sum_pair hne, hord_G, hord_G]
    _ ≤ ∑ z ∈ S, analyticOrderNatAt (fun w ↦ G.eval w) z := Finset.sum_le_sum_of_subset hsub
  omega

/-- Existence, crossing dichotomy, and `-(L - 1) * (1 - s) + O(alpha)` eigenvalue approximation
for the localized negative real root `q_u ∈ (-2 * L * alpha, 0)` of `upwindMergedCharPoly`. -/
theorem localized_eigenvalue_branch {N : ℕ} (hN : 4 ≤ N) {L s alpha : ℝ}
    (hL : 2 < L) (hs : 0 < s ∧ s < 1)
    (hB : 7 / 4 ≤ L - (L - 1) * s ∧ L - (L - 1) * s ≤ 9 / 4)
    (hα0 : 0 < alpha) (hα_ball : 2 * L * alpha ≤ 1 / 4)
    (hα_loc : (L + 12 * L ^ 2 + 12 * L ^ 3) * alpha < L / 2)
    (hden : 0 < exactRedistributionThresholdDen N alpha L) :
    ∃ q_u : ℝ, q_u ∈ Set.Ioo (-2 * L * alpha) 0 ∧
      (upwindMergedCharPoly N (alpha : ℂ) (L : ℂ) (s : ℂ)).IsRoot (q_u : ℂ) ∧
      ‖eigenvalueOfRoot alpha (alpha * L) (q_u : ℂ) - ((-(L - 1) * (1 - s) : ℝ) : ℂ)‖ ≤
        (L + 9 / (2 * L) * (L + 12 * L ^ 2 + 12 * L ^ 3)) * alpha ∧
      (exactRedistributionThreshold N alpha L ≤ s →
        ‖eigenvalueOfRoot alpha (alpha * L) (q_u : ℂ)‖ ≤ 1) ∧
      (s < exactRedistributionThreshold N alpha L →
        1 < ‖eigenvalueOfRoot alpha (alpha * L) (q_u : ℂ)‖) := by
  have hLpos : 0 < L := by linarith
  let B : ℝ := L - (L - 1) * s; let R_α : ℝ := 2 * L * alpha
  let C_loc : ℝ := L + 12 * L ^ 2 + 12 * L ^ 3
  have hR_pos : 0 < R_α := by dsimp [R_α]; positivity
  set G : Polynomial ℂ := upwindMergedCharPoly N (alpha : ℂ) (L : ℂ) (s : ℂ)
  let G_real : ℝ → ℝ := fun x ↦ (G.eval (x : ℂ)).re
  have hG_real_cast : ∀ x : ℝ, (G_real x : ℂ) = G.eval (x : ℂ) := fun x ↦ by
    dsimp [G_real, G]; rw [upwindMergedCharPoly_eval]
    have h : (s : ℂ) * (x : ℂ) * ((L : ℂ) * (alpha : ℂ) ^ 2 * ((x : ℂ) - 1) +
        (L : ℂ) * (alpha : ℂ) * (2 * (x : ℂ) ^ (N - 1) - (x : ℂ) ^ (N - 2) - 1) +
        (L : ℂ) * ((x : ℂ) ^ (N - 1) - 1) + (alpha : ℂ) * (1 - (x : ℂ)) +
        (1 - (x : ℂ) ^ (N - 1))) - (L : ℂ) * (1 + (alpha : ℂ)) *
        ((alpha : ℂ) * ((x : ℂ) - 1) + (x : ℂ) ^ N - (x : ℂ)) =
      ((s * x * (L * alpha ^ 2 * (x - 1) + L * alpha * (2 * x ^ (N - 1) - x ^ (N - 2) - 1) +
        L * (x ^ (N - 1) - 1) + alpha * (1 - x) + (1 - x ^ (N - 1))) -
        L * (1 + alpha) * (alpha * (x - 1) + x ^ N - x) : ℝ) : ℂ) := by push_cast; rfl
    rw [h, Complex.ofReal_re]
  have hG_real_cont : Continuous G_real :=
    Complex.continuous_re.comp (G.continuous.comp Complex.continuous_ofReal)
  have hrem_re : ∀ x : ℝ, |x| ≤ R_α → |G_real x - (B * x + L * alpha)| ≤ C_loc * alpha ^ 2 := by
    intro x hx
    have hre : (G.eval (x : ℂ) - ((B : ℂ) * (x : ℂ) + ((L * alpha : ℝ) : ℂ))).re =
        G_real x - (B * x + L * alpha) := by simp [G_real]
    rw [← hre]; exact (Complex.abs_re_le_norm _).trans (localized_branch_rem_bound hN hL hs hα0
      hα_ball (by rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact hx))
  have hG_negR : G_real (-R_α) < 0 := by
    have hbd := hrem_re (-R_α) (by rw [abs_neg, abs_of_pos hR_pos])
    dsimp [B, R_α, C_loc] at hbd ⊢; nlinarith [(abs_le.mp hbd).2, hB.1, hα_loc]
  have hG_zero : 0 < G_real 0 := by
    dsimp [G_real]; rw [upwindMergedCharPoly_eval_zero (by omega)]
    have hre : (((L * alpha * (1 + alpha) : ℝ) : ℂ)).re = L * alpha * (1 + alpha) :=
      Complex.ofReal_re _
    push_cast at hre; rw [hre]; positivity
  obtain ⟨q_u, hqu_Icc, hqu_eq0⟩ := intermediate_value_Icc (by linarith : -R_α ≤ 0)
    hG_real_cont.continuousOn ⟨hG_negR.le, hG_zero.le⟩
  have hqu_gt : -R_α < q_u := lt_of_le_of_ne hqu_Icc.1 fun h ↦ by rw [← h] at hqu_eq0; linarith
  have hqu_lt : q_u < 0 := lt_of_le_of_ne hqu_Icc.2 fun h ↦ by rw [h] at hqu_eq0; linarith
  have hqu_root : G.IsRoot (q_u : ℂ) := by
    rw [Polynomial.IsRoot.def, ← hG_real_cast, hqu_eq0, Complex.ofReal_zero]
  have hqu_ball : (q_u : ℂ) ∈ ball (0 : ℂ) R_α := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_neg hqu_lt]; linarith
  have hmu_eq : eigenvalueOfRoot alpha (alpha * L) (q_u : ℂ) =
      ((1 - alpha * L + (alpha * L) / q_u : ℝ) : ℂ) := by
    simpa using eigenvalueOfRoot_ofReal alpha (alpha * L) q_u
  have hmu_asymp :
      ‖eigenvalueOfRoot alpha (alpha * L) (q_u : ℂ) - ((-(L - 1) * (1 - s) : ℝ) : ℂ)‖ ≤
        (L + 9 / (2 * L) * C_loc) * alpha := by
    set r_u : ℝ := G_real q_u - (B * q_u + L * alpha)
    have hru_abs : |r_u| ≤ C_loc * alpha ^ 2 :=
      hrem_re q_u (by rw [abs_of_neg hqu_lt]; linarith)
    have hBq_eq : B * q_u + L * alpha + r_u = 0 := by dsimp [r_u]; linarith
    have hru_lt : -r_u < (1 / 2 : ℝ) * (L * alpha) :=
      (neg_le_abs r_u).trans_lt (hru_abs.trans_lt (by dsimp [C_loc]; nlinarith [hα_loc]))
    have hBq_ge : (9 / 4 : ℝ) * q_u ≤ B * q_u := mul_le_mul_of_nonpos_right hB.2 hqu_lt.le
    have hqu_abs_ge : (2 / 9 : ℝ) * L * alpha ≤ |q_u| := by
      rw [abs_of_neg hqu_lt, show (2 / 9 : ℝ) * L * alpha = (2 / 9 : ℝ) * (L * alpha) by ring]
      linarith
    have hdiff_id : (1 - alpha * L + (alpha * L) / q_u) - (-(L - 1) * (1 - s)) =
        -alpha * L - r_u / q_u := by
      have hqu_ne : q_u ≠ 0 := hqu_lt.ne; dsimp [B] at hBq_eq; field_simp; linear_combination hBq_eq
    rw [hmu_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, hdiff_id]
    have hC_pos : 0 ≤ C_loc * alpha ^ 2 := mul_nonneg (by dsimp [C_loc]; positivity) (sq_nonneg _)
    have hdiv_le : |r_u / q_u| ≤ (9 / (2 * L)) * C_loc * alpha := by
      rw [abs_div]; exact (div_le_div₀ hC_pos hru_abs
        (mul_pos (mul_pos (by norm_num) hLpos) hα0) hqu_abs_ge).trans_eq (by field_simp)
    have htri : |-alpha * L - r_u / q_u| ≤ |r_u / q_u| + alpha * L := by
      rw [sub_eq_add_neg, add_comm]
      exact (abs_add_le _ _).trans_eq (by
        rw [show -alpha * L = -(alpha * L) by ring, abs_neg, abs_neg,
          abs_of_pos (mul_pos hα0 hLpos)])
    exact (htri.trans (add_le_add hdiv_le le_rfl)).trans_eq (by ring)
  let q_m : ℝ := crossingRoot alpha L
  have hqm_neg : q_m < 0 := by
    dsimp [q_m]; rw [crossingRoot_def]; exact div_neg_of_pos_of_neg (by positivity) (by linarith)
  have hqm_gt : -R_α < q_m := by
    dsimp [q_m]; rw [crossingRoot_def]
    have h1 : -L * alpha < alpha * L / (alpha * L - 2) := by
      rw [lt_div_iff_of_neg (by linarith : alpha * L - 2 < 0)]; nlinarith
    dsimp [R_α]; linarith
  have hG_qm : G_real q_m = (L * alpha / (L * alpha - 2) ^ 2) *
      (s * exactRedistributionThresholdDen N alpha L -
        exactRedistributionThresholdNum N alpha L) := by
    dsimp [G_real, G, q_m]
    rw [upwindMergedCharPoly_eval_crossingRoot hN (by linarith) s, Complex.ofReal_re]
  have hqm_val : 1 - alpha * L + (alpha * L) / q_m = -1 := by
    have hc := congrArg Complex.re
      (eigenvalueOfRoot_crossingRoot (mul_pos hα0 hLpos).ne' (by linarith : alpha * L - 2 ≠ 0))
    rw [eigenvalueOfRoot_ofReal, Complex.ofReal_re] at hc; simpa [q_m] using hc
  have hpref_pos : 0 < L * alpha / (L * alpha - 2) ^ 2 :=
    div_pos (by positivity) (sq_pos_of_ne_zero (by linarith))
  refine ⟨q_u, ⟨by dsimp [R_α] at hqu_gt; linarith, hqu_lt⟩, hqu_root, hmu_asymp,
    fun hs_ge ↦ ?_, fun hs_lt ↦ ?_⟩
  · have hG_qm_nn : 0 ≤ G_real q_m := by
      rw [hG_qm]; have hmul : exactRedistributionThresholdNum N alpha L ≤
          s * exactRedistributionThresholdDen N alpha L :=
        (div_le_iff₀ hden).mp (by rw [← exactRedistributionThreshold_def]; exact hs_ge)
      exact mul_nonneg hpref_pos.le (by linarith)
    obtain ⟨q', hq'_Icc, hq'_0⟩ := intermediate_value_Icc hqm_gt.le
      hG_real_cont.continuousOn ⟨hG_negR.le, hG_qm_nn⟩
    have hq'_lt0 : q' < 0 := hq'_Icc.2.trans_lt hqm_neg
    have hq'_gt : -R_α < q' := lt_of_le_of_ne hq'_Icc.1 fun h ↦ by rw [← h] at hq'_0; linarith
    have hq'_ball : (q' : ℂ) ∈ ball (0 : ℂ) R_α := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_neg hq'_lt0]; linarith
    have hqu_le_qm : q_u ≤ q_m := (Complex.ofReal_injective (localized_branch_root_unique hN hL hs
      hB.1 hα0 hα_ball hα_loc hqu_ball hq'_ball hqu_root
      (by rw [Polynomial.IsRoot.def, ← hG_real_cast, hq'_0, Complex.ofReal_zero]))) ▸ hq'_Icc.2
    rw [hmu_eq, Complex.norm_real, Real.norm_eq_abs]
    have hdiv_ge : (alpha * L) / q_m ≤ (alpha * L) / q_u := by
      have hpos : (alpha * L) / (-q_u) ≤ (alpha * L) / (-q_m) :=
        div_le_div_of_nonneg_left (by positivity) (neg_pos.mpr hqm_neg) (by linarith)
      simp only [div_neg] at hpos; linarith
    exact abs_le.mpr ⟨by linarith,
      (by linarith [div_neg_of_pos_of_neg (mul_pos hα0 hLpos) hqu_lt] :
        1 - alpha * L + (alpha * L) / q_u < 1).le⟩
  · have hG_qm_neg : G_real q_m < 0 := by
      rw [hG_qm]; have hmul : s * exactRedistributionThresholdDen N alpha L <
          exactRedistributionThresholdNum N alpha L :=
        (lt_div_iff₀ hden).mp (by rw [← exactRedistributionThreshold_def]; exact hs_lt)
      exact mul_neg_of_pos_of_neg hpref_pos (by linarith)
    obtain ⟨q', hq'_Icc, hq'_0⟩ := intermediate_value_Icc hqm_neg.le
      hG_real_cont.continuousOn ⟨hG_qm_neg.le, hG_zero.le⟩
    have hq'_gt_qm : q_m < q' := lt_of_le_of_ne hq'_Icc.1 fun h ↦ by rw [← h] at hq'_0; linarith
    have hq'_lt0 : q' < 0 := lt_of_le_of_ne hq'_Icc.2 fun h ↦ by rw [h] at hq'_0; linarith
    have hq'_ball : (q' : ℂ) ∈ ball (0 : ℂ) R_α := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_neg hq'_lt0]; linarith
    have hqm_lt_qu : q_m < q_u := (Complex.ofReal_injective (localized_branch_root_unique hN hL hs
      hB.1 hα0 hα_ball hα_loc hqu_ball hq'_ball hqu_root
      (by rw [Polynomial.IsRoot.def, ← hG_real_cast, hq'_0, Complex.ofReal_zero]))) ▸ hq'_gt_qm
    rw [hmu_eq, Complex.norm_real, Real.norm_eq_abs]
    have hdiv_lt : (alpha * L) / q_u < (alpha * L) / q_m := by
      have hpos : (alpha * L) / (-q_m) < (alpha * L) / (-q_u) :=
        (div_lt_div_iff_of_pos_left (by positivity) (neg_pos.mpr hqm_neg)
          (neg_pos.mpr hqu_lt)).mpr (by linarith)
      simp only [div_neg] at hpos; linarith
    rw [abs_of_neg (by linarith)]; linarith

end Papers.arxiv_2607_28808
